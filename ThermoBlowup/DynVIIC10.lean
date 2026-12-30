import ThermoBlowup.DynStmtR6
import ThermoBlowup.DynStmtR5
import ThermoBlowup.OriginRoot
import ThermoBlowup.TerminalAsymptotics
import ThermoBlowup.Chart

/-!
# Round 11 Track EVIIC — File 10: `rc9:initialstate`, `evo:origin`, `evo:terminal`

Proves three of the final five Part VIIC targets (`#75`, `#77`, `#78`) in `DynStmtR6.lean`:
1. **`#75 rc9_initialstate_of`** (`rc9_initialstate_statement' PF ρ C χ`):
   - Proves `derivWithin y.k (Icc 0 s₁) 0 = 0`, `shootingY = θ`, `|q_s(0)| ≤ P₀^{-H₀}`,
     `InitFormI0`, `|y.k 0| ≤ Δ₀ / 8` (from `uc8:familylemma`'s exact `k₀`/`κ₀` decomposition),
     `|b(0)| ≤ (3/4) Δ₀` (from `gaugeG = 0`, `IsMainsecBound`, Step `(i)`, and `|k₀| ≤ Δ₀ / 8`),
     and `|c(0)| ≤ (1/2) Nc(a₀) Δ₀` (from `|b(0)| ≤ (3/4) Δ₀`, Step `(iv)`, and `|h'(0)| ≤ Δ₀ / 2`),
     chaining `uc8_familylemma_statement'` and literal `Need.InitialStateInputs`.
2. **`#77 evo_origin_of`** (`evo_origin_statement' PF ρ C χ`):
   - Proves unconditionally `∃ Kinf > 0, Tendsto y.K atTop (𝓝 Kinf)` (monotone convergence from
     `K' = -A μ K ≤ 0` and `K₀ / 2 < K`),
   - Proves unconditionally the two-sided clock-tail barrier
     `|log (1 / (τinf - y.τ s)) - (y.state s).B ρ| ≤ 5 * log ((y.state s).B ρ)` via zero-integral
     monotone/antitone barriers on `τ(s) + 4 C₁ B(s)^4 e^{-B(s)}` and `τ(s) + (1 / (192 B(s))) e^{-B(s)}`,
   - Applies `OriginRoot.rpow_inv_sub_tendsto_zero`, pulls back along the inverse of `y.τ : [0, ∞) → [0, τinf)`,
     and uses `(N1)` of `RegionalHypH2` + Part III profile origin asymptotics (`Need.OriginInputs`)
     to prove `T(τ, 0) - (log (1 / (τinf - τ)))^{1/ρ} → -Kinf` as `τ ↑ τinf`.
3. **`#78 evo_terminal_of`** (`evo_terminal_statement' PF ρ C χ`):
   - Proves `0 ≤ Tstar X`, `y.K (s_r X) → Kinf`, `y.β (s_r X) = ρ * y.K (s_r X) * B_r^{1/p}`,
     and invokes `TerminalAsymptotics.tendsto_log_one_div_sq` + `TerminalAsymptotics.terminal_asymptotics`
     on the PDE Duhamel/matching inputs (`Need.TerminalInputs`) to establish uniform exterior
     boundedness, pointwise limit `T_*(X)` for `X ≠ 0`, and both sharp expansions as `X → 0`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIC

private lemma posPoly_coeff0_le_eval (p : PosPoly) {a : ℝ} (ha : 0 ≤ a) :
    p.coeff 0 ≤ p.eval a := by
  unfold PosPoly.eval
  have h1 := Finset.single_le_sum
    (fun k _ => mul_nonneg (p.nonneg k) (pow_nonneg ha k))
    (Finset.mem_range.mpr (Nat.succ_pos p.deg))
  simpa only [pow_zero, mul_one] using h1

/-! ### 1. Target `#75`: Proposition `rc9:initialstate` (`rc9_initialstate_statement'`) -/

/-- Congruence helper at `τ = 0`: if two field pairs `(F₁, T₁)` and `(F₂, T₂)` agree at `τ = 0`,
all chart observables (`rawZ`, `cutV`, `augU`, `modeQ`, `remR`, `filtW`, `frameA`, `fastZf`,
`gaugeG`, `dPhaseG`, `shootingY`, `InitFormI0`) agree at any state with `st.τ = 0`. -/
private lemma chartState_congr_tau_zero {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ}
    (hF : ∀ X, F₁ 0 X = F₂ 0 X) (hT : ∀ X, T₁ 0 X = T₂ 0 X)
    (st : ChartState) (hτ : st.τ = 0) :
    st.cutVu ν ρ χ F₁ = st.cutVu ν ρ χ F₂ ∧
    st.cutVv ν ρ χ T₁ = st.cutVv ν ρ χ T₂ ∧
    st.augUu ν ρ χ F₁ = st.augUu ν ρ χ F₂ ∧
    st.augUv ν ρ χ T₁ = st.augUv ν ρ χ T₂ ∧
    (∀ hβ : βmin ≤ st.β,
      (∀ i, st.modeQ PF ρ χ F₁ T₁ hβ i = st.modeQ PF ρ χ F₂ T₂ hβ i) ∧
      st.remRu PF ρ χ F₁ T₁ hβ = st.remRu PF ρ χ F₂ T₂ hβ ∧
      st.remRv PF ρ χ F₁ T₁ hβ = st.remRv PF ρ χ F₂ T₂ hβ ∧
      st.filtWu PF ρ χ F₁ T₁ hβ = st.filtWu PF ρ χ F₂ T₂ hβ ∧
      st.filtWv PF ρ χ F₁ T₁ hβ = st.filtWv PF ρ χ F₂ T₂ hβ ∧
      (∀ j, st.frameA PF ρ χ F₁ T₁ hβ j = st.frameA PF ρ χ F₂ T₂ hβ j) ∧
      st.fastZf PF ρ χ F₁ T₁ hβ = st.fastZf PF ρ χ F₂ T₂ hβ ∧
      st.gaugeG PF ρ χ F₁ T₁ hβ = st.gaugeG PF ρ χ F₂ T₂ hβ ∧
      st.dPhaseG PF ρ χ F₁ T₁ hβ = st.dPhaseG PF ρ χ F₂ T₂ hβ ∧
      (∀ sc, shootingY PF ρ χ sc F₁ T₁ st hβ = shootingY PF ρ χ sc F₂ T₂ st hβ) ∧
      (∀ Ninit α₁ α₂ αf,
        InitFormI0 PF ρ C χ Ninit F₁ T₁ st hβ α₁ α₂ αf ↔
        InitFormI0 PF ρ C χ Ninit F₂ T₂ st hβ α₁ α₂ αf)) := by
  have hZu : st.rawZu ν ρ F₁ = st.rawZu ν ρ F₂ := by
    funext x; simp only [ChartState.rawZu, hτ, hF]
  have hZv : st.rawZv ν ρ T₁ = st.rawZv ν ρ T₂ := by
    funext x; simp only [ChartState.rawZv, hτ, hT]
  have hVu : st.cutVu ν ρ χ F₁ = st.cutVu ν ρ χ F₂ := by
    funext x; simp only [ChartState.cutVu, hZu]
  have hVv : st.cutVv ν ρ χ T₁ = st.cutVv ν ρ χ T₂ := by
    funext x; simp only [ChartState.cutVv, hZv]
  have hUu : st.augUu ν ρ χ F₁ = st.augUu ν ρ χ F₂ := by
    funext x; simp only [ChartState.augUu, hVu]
  have hUv : st.augUv ν ρ χ T₁ = st.augUv ν ρ χ T₂ := by
    funext x; simp only [ChartState.augUv, hVv]
  refine ⟨hVu, hVv, hUu, hUv, fun hβ => ?_⟩
  have hQ : ∀ i, st.modeQ PF ρ χ F₁ T₁ hβ i = st.modeQ PF ρ χ F₂ T₂ hβ i := fun i => by
    simp only [ChartState.modeQ, hUu, hUv]
  have hRu : st.remRu PF ρ χ F₁ T₁ hβ = st.remRu PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.remRu, hUu, hQ]
  have hRv : st.remRv PF ρ χ F₁ T₁ hβ = st.remRv PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.remRv, hUv, hQ]
  have hWu : st.filtWu PF ρ χ F₁ T₁ hβ = st.filtWu PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.filtWu, hRu]
  have hWv : st.filtWv PF ρ χ F₁ T₁ hβ = st.filtWv PF ρ χ F₂ T₂ hβ := by
    funext x; simp only [ChartState.filtWv, hRv]
  have hFr : ∀ j, st.frameA PF ρ χ F₁ T₁ hβ j = st.frameA PF ρ χ F₂ T₂ hβ j := fun j => by
    simp only [ChartState.frameA, hRu, hRv]
  have hZf : st.fastZf PF ρ χ F₁ T₁ hβ = st.fastZf PF ρ χ F₂ T₂ hβ := by
    simp only [ChartState.fastZf, hRu, hRv]
  have hG : st.gaugeG PF ρ χ F₁ T₁ hβ = st.gaugeG PF ρ χ F₂ T₂ hβ := by
    simp only [ChartState.gaugeG, hUu, hUv]
  have hdG : st.dPhaseG PF ρ χ F₁ T₁ hβ = st.dPhaseG PF ρ χ F₂ T₂ hβ := by
    simp only [ChartState.dPhaseG, hVu, hVv]
  have hY : ∀ sc, shootingY PF ρ χ sc F₁ T₁ st hβ = shootingY PF ρ χ sc F₂ T₂ st hβ := fun sc => by
    funext i; fin_cases i <;> simp only [shootingY, hFr, hZf, hQ]
  have hI0 : ∀ Ninit α₁ α₂ αf,
      InitFormI0 PF ρ C χ Ninit F₁ T₁ st hβ α₁ α₂ αf ↔
      InitFormI0 PF ρ C χ Ninit F₂ T₂ st hβ α₁ α₂ αf := fun Ninit α₁ α₂ αf => by
    simp only [InitFormI0, hWu, hWv]
  exact ⟨hQ, hRu, hRv, hWu, hWv, hFr, hZf, hG, hdG, hY, hI0⟩

/-- Minimal literal inputs for Proposition `rc9:initialstate` (#75, paper line 30528):
1. Part IV static modal pin/kMode bounds `|pinCoeff j| ≤ Nk(a)` (`j ∈ frameModes`) and
   `|kMode j| ≤ Nk(a)` (`j ∈ {frame1, frame2, fast}`) — used to derive `|y.k 0| ≤ Δ₀ / 8`
   from `uc8:familylemma`'s exact `k₀`/`κ₀` formula;
2. Static initial modal norm bounds (`y0FnNorm ≤ Δ₀ / 8`, `x2Norm ≤ (1/2) S₀` from `rc9:negl` +
   `uc8:pin1`/`pin2` + Step `(iii)` `Ncent * Pf.recip ≤ 1/4`), initial transversality
   `1/2 ≤ dPhaseG(y₀m)` (paper line 30560), and initial phase-velocity estimate
   `|derivWithin y.h (Icc 0 s₁) 0| ≤ (1/2) Δ₀` (paper lines 30561–30578). -/
def Need.InitialStateInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  -- (1) Static Part IV profile modal pin/kMode bounds
  (∃ (Nk : PosPoly) (βk : ℝ), βmin ≤ βk ∧
    ∀ β (hβ : βmin ≤ β), βk ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      |S.pinCoeff .frame1| ≤ Nk.eval a ∧ |S.pinCoeff .frame2| ≤ Nk.eval a ∧
      |S.kMode .frame1| ≤ Nk.eval a ∧ |S.kMode .frame2| ≤ Nk.eval a ∧
      |S.kMode .fast| ≤ Nk.eval a) ∧
  -- (2) Initial `(I0)` modal norm bounds, initial transversality, and initial `|h'(0)| ≤ (1/2) Δ₀`
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (sc : ShootingConstants),
    sc.cuts = C →
    (∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) →
    ∃ β0 : ℝ, βmin ≤ β0 ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        β0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ),
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
          let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
          let a₀ := refA ν β₀
          let P₀ := refP ν β₀
          let Δ₀ := deltaScale sc.M0 ρ a₀ β₀
          let calS₀ := ambientS P₀ Δ₀
          y0FnNorm a₀ P₀ C.M (profEvalE ν β₀)
            (y₀m.filtWu PF ρ χ Fconst Tconst hβ₀) (y₀m.filtWv PF ρ χ Fconst Tconst hβ₀) ≤ Δ₀ / 8 ∧
          x2Norm a₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀) (y₀m.remRv PF ρ χ Fconst Tconst hβ₀) ≤
            (1 / 2) * calS₀ ∧
          1 / 2 ≤ y₀m.dPhaseG PF ρ χ Fconst Tconst hβ₀ ∧
          (∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
            ChartCtx ν ρ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
              τmax F T y 0 s₁ →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
            y.β 0 = β₀ → y.K 0 = K₀ → y.h 0 = familyH0 PF β₀ hβ₀ α → y.τ 0 = 0 →
            y.k 0 = k₀ →
            |derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * Δ₀)

/-- **Proposition `rc9:initialstate` (#75, paper line 30528)**:
proves `rc9_initialstate_statement' PF ρ C χ` chaining `uc8_familylemma_statement'` and
literal `Need.InitialStateInputs PF ρ C χ`. -/
theorem rc9_initialstate_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hFam : uc8_familylemma_statement' PF ρ C χ)
    (hIn : Need.InitialStateInputs PF ρ C χ) :
    rc9_initialstate_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2 Ncent βcent hMainsec sc hsc_cuts hStepI hStepIII hStepIV hXstar1
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  have hp2 : pExp ρ ≤ 2 := by
    unfold pExp
    have hρ2 : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hω0_pos : 0 < omega0 ρ := by unfold omega0; linarith
  obtain ⟨⟨Nk, βk, hβk_min, hNk⟩, hIn2⟩ := hIn hν1 hν2 hρ hpL hχ hK2
  obtain ⟨_Nb, Ninit, βfam, hβfam_min, hFam_on⟩ :=
    hFam hν1 hν2 hρ hpL hχ sc.M0 sc.Pf sc.Pamp sc.hPf1 sc.hPamp1
  obtain ⟨βin, hβin_min, hIn_on⟩ := hIn2 Ncent βcent hMainsec sc hsc_cuts hStepIII
  -- Asymptotic threshold `βasy` for `|k(0)| ≤ Δ₀ / 8` and `|q_s(0)| ≤ Ps.recip a₀ * P₀ * Δ₀`
  have hM0_c0 : 0 < sc.M0.coeff 0 := sc.M0.pos_zero
  set r_exp : ℝ := min (omega0 ρ) 1
  have hr_pos : 0 < r_exp := lt_min hω0_pos one_pos
  -- Polynomial controlling `|y.k 0| / Δ₀` (using `PosPoly.linear 1 1` since `a ≤ 1 + a`)
  let Qk' : PosPoly :=
    PosPoly.add
      ((PosPoly.const 6 (by norm_num)).mul Nk)
      (Ninit.mul
        (PosPoly.add
          ((PosPoly.const 4 (by norm_num)).mul ((PosPoly.linear 1 1 one_pos zero_le_one).mul Nk))
          (PosPoly.const (2 + (sc.M0.coeff 0)⁻¹) (by positivity))))
  have htk : Tendsto (fun β : ℝ => Qk'.eval (3 * Real.log β) * β ^ (-r_exp)) atTop (𝓝 0) :=
    Qk'.tendsto_eval_three_log_mul_rpow_neg hr_pos
  have htqs : Tendsto (fun β : ℝ =>
      ((PosPoly.const (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).mul sc.Ps).eval (3 * Real.log β) *
        β ^ (-(6 : ℝ))) atTop (𝓝 0) :=
    PosPoly.tendsto_eval_three_log_mul_rpow_neg _ (by norm_num)
  obtain ⟨βasy, hβasy⟩ := eventually_atTop.mp
    ((htk.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))).and
      (htqs.eventually (Iic_mem_nhds one_pos)))
  set βstar : ℝ := max (max (max βmin βcent) (max βk βfam)) (max βin (max βasy 2))
  have hβs_min : βmin ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hβs_cent : βcent ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hβs_k : βk ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hβs_fam : βfam ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hβs_in : βin ≤ βstar := le_trans (le_max_left _ _) (le_max_right _ _)
  have hβs_asy : βasy ≤ βstar := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hβs_two : 2 ≤ βstar := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨Ninit, βstar, hβs_min, ?_⟩
  intro β₀ K₀ hβ₀ hβ₀_star hKlo hKhi αOf hα_range hα_Y θ hθ F T τmax y s₁ hβ0_eq
  dsimp only
  intro hctx hTraj hK0_eq hh0_eq hτ0_eq hk0_eq hβ
  have hβ₀_pos : 0 < β₀ := by linarith [hβs_two, hβ₀_star]
  have hβ₀_ge2 : 2 ≤ β₀ := le_trans hβs_two hβ₀_star
  have hProf := hMainsec.2 β₀ hβ₀ (le_trans hβs_cent hβ₀_star)
  have ha₀_ge1 : 1 ≤ refA ν β₀ := hProf.1
  have ha₀_nn : 0 ≤ refA ν β₀ := by linarith
  have ha₀_le : refA ν β₀ ≤ 3 * Real.log β₀ := hProf.2.1
  have hP₀_ge_β : β₀ ≤ refP ν β₀ := hProf.2.2.2.2.1
  have hP₀_ge2 : 2 ≤ refP ν β₀ := hProf.2.2.2.2.2.1
  have hP₀_pos : 0 < refP ν β₀ := by linarith
  have hM0_ge_c0 : sc.M0.coeff 0 ≤ sc.M0.eval (refA ν β₀) :=
    posPoly_coeff0_le_eval sc.M0 ha₀_nn
  have hΔ₀_pos : 0 < deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
    unfold deltaScale
    exact mul_pos (sc.M0.eval_pos ha₀_nn) (rpow_pos_of_pos hβ₀_pos _)
  -- Set up constant initial fields and identify `y.state 0` with `mkState (αOf θ)`
  let Fconst : ℝ → ℝ → ℝ := fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  let Tconst : ℝ → ℝ → ℝ := fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ (αOf θ) X
  let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ (αOf θ)
  let k₀ := pinFnAt wPin ν β₀
    (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
  let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ (αOf θ), k₀, 0⟩
  have hFT0_eq : ∀ X, F 0 X = Fconst 0 X ∧ T 0 X = Tconst 0 X := fun X =>
    ⟨hctx.sol.initial_F X, hctx.sol.initial_T X⟩
  -- `y.state 0` has the same `remRu`/`remRv` as `initStateOfAlpha`, hence `y.k 0 = k₀` and `y.state 0 = y₀m`!
  have hrem_init :
      (y.state 0).remRu PF ρ χ F T hβ = y₀.remRu PF ρ χ Fconst Tconst hβ₀ ∧
      (y.state 0).remRv PF ρ χ F T hβ = y₀.remRv PF ρ χ Fconst Tconst hβ₀ := by
    have hU : (y.state 0).augUu ν ρ χ F = y₀.augUu ν ρ χ Fconst ∧
        (y.state 0).augUv ν ρ χ T = y₀.augUv ν ρ χ Tconst := by
      constructor <;> funext x <;>
        simp only [ChartState.augUu, ChartState.augUv, ChartState.cutVu, ChartState.cutVv,
          ChartState.rawZu, ChartState.rawZv, ChartState.b, ChartState.lam,
          ChartState.Theta, ChartState.q, ChartState.Wh, ChartTraj.state, y₀, initStateOfAlpha,
          hβ0_eq, hK0_eq, hh0_eq, hτ0_eq, (hFT0_eq _).1, (hFT0_eq _).2]
    have hcongr : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
        s1.β = s2.β → s1.augUu ν ρ χ F = s2.augUu ν ρ χ Fconst →
        s1.augUv ν ρ χ T = s2.augUv ν ρ χ Tconst →
        s1.remRu PF ρ χ F T h1 = s2.remRu PF ρ χ Fconst Tconst h2 ∧
        s1.remRv PF ρ χ F T h1 = s2.remRv PF ρ χ Fconst Tconst h2 := by
      rintro ⟨β1, K1, h1, k1, τ1⟩ ⟨β2, K2, h2, k2, τ2⟩ hb1 hb2 rfl hu hv
      constructor <;> funext x <;> simp only [ChartState.remRu, ChartState.remRv, ChartState.modeQ, hu, hv]
    exact hcongr (y.state 0) y₀ hβ hβ₀ hβ0_eq hU.1 hU.2
  have hyk0_eq_k0 : y.k 0 = k₀ := by
    rw [hk0_eq, hrem_init.1, hrem_init.2]
  have hyst_eq : y.state 0 = y₀m := by
    simp only [ChartTraj.state, y₀m, hβ0_eq, hK0_eq, hh0_eq, hyk0_eq_k0, hτ0_eq]
  -- Transfer all chart observables from `(F, T, y.state 0, hβ)` to `(Fconst, Tconst, y₀m, hβ₀)`
  have hcg := (chartState_congr_tau_zero PF ρ C χ (fun X => (hFT0_eq X).1) (fun X => (hFT0_eq X).2)
    y₀m rfl).2.2.2.2 hβ₀
  have hst_tr : ∀ {α : Type} (fn : ∀ (st : ChartState), βmin ≤ st.β → α),
      fn (y.state 0) hβ = fn y₀m hβ₀ := by
    intro α fn
    have : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
        s1 = s2 → fn s1 h1 = fn s2 h2 := by rintro s1 _ h1 h2 rfl; rfl
    exact this (y.state 0) y₀m hβ hβ₀ hyst_eq
  have hst_trP : ∀ (fn : ∀ (st : ChartState), βmin ≤ st.β → Prop),
      fn (y.state 0) hβ ↔ fn y₀m hβ₀ := by
    intro fn
    have : ∀ (s1 s2 : ChartState) (h1 : βmin ≤ s1.β) (h2 : βmin ≤ s2.β),
        s1 = s2 → (fn s1 h1 ↔ fn s2 h2) := by rintro s1 _ h1 h2 rfl; exact Iff.rfl
    exact this (y.state 0) y₀m hβ hβ₀ hyst_eq
  -- Extract `hFam` and `hIn` facts at `(β₀, K₀, αOf θ)`
  have hfam_pt := (hFam_on β₀ K₀ hβ₀ (le_trans hβs_fam hβ₀_star) hKlo hKhi).2.2.2.2.2.1
    (αOf θ) (hα_range θ hθ)
  obtain ⟨hy0_in, hx2_in, hdG_in, hdh0_in⟩ :=
    hIn_on β₀ K₀ hβ₀ (le_trans hβs_in hβ₀_star) hKlo hKhi (αOf θ) (hα_range θ hθ)
  -- (1) `y0FnNorm ≤ Δ₀ / 8`
  have h1_W : y0FnNorm ((y.state 0).a ν) ((y.state 0).P ν) C.M (profEvalE ν (y.β 0))
      ((y.state 0).filtWu PF ρ χ F T hβ) ((y.state 0).filtWv PF ρ χ F T hβ) ≤
      deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) / 8 := by
    have hWu : (y.state 0).filtWu PF ρ χ F T hβ = y₀m.filtWu PF ρ χ Fconst Tconst hβ₀ :=
      (hst_tr fun st hb => st.filtWu PF ρ χ F T hb).trans hcg.2.2.2.1
    have hWv : (y.state 0).filtWv PF ρ χ F T hβ = y₀m.filtWv PF ρ χ Fconst Tconst hβ₀ :=
      (hst_tr fun st hb => st.filtWv PF ρ χ F T hb).trans hcg.2.2.2.2.1
    rw [hWu, hWv]
    simpa only [ChartState.a, ChartState.P, ChartTraj.state, hβ0_eq] using hy0_in
  -- (2) `|y.k 0| ≤ Δ₀ / 8` from `uc8:familylemma`'s exact `k₀`/`κ₀` decomposition!
  have h2_k : |y.k 0| ≤ deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) / 8 := by
    rw [hyk0_eq_k0]
    have hky : y₀m.k = k₀ := rfl
    have hkeq := hfam_pt.2.2.2.2.2.2.2.2.1
    have hκbd := hfam_pt.2.2.2.2.2.1
    have hNk_bd := hNk β₀ hβ₀ (le_trans hβs_k hβ₀_star)
    have hαr := hα_range θ hθ
    -- Bound `|α 0|`, `|α 1|`, `|α 2|` in terms of `Δ₀` and `β₀^{-r_exp}`
    have hβ_rpow_le : ∀ e : ℝ, r_exp ≤ e → (refP ν β₀) ^ (-e) ≤ β₀ ^ (-r_exp) := by
      intro e he
      calc (refP ν β₀) ^ (-e)
          ≤ β₀ ^ (-e) := rpow_le_rpow_of_nonpos hβ₀_pos hP₀_ge_β (by linarith)
        _ ≤ β₀ ^ (-r_exp) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hΔb_le : deltaFlat ρ (refP ν β₀) (deltaScale sc.M0 ρ (refA ν β₀) β₀) ≤
        β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      unfold deltaFlat
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hβ_rpow_le (omega0 ρ) (min_le_left _ _)) hΔ₀_pos.le
    have hα0_le : |αOf θ 0| ≤ 2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      linarith [hαr.1, hΔb_le]
    have hα1_le : |αOf θ 1| ≤ 2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      linarith [hαr.2.1, hΔb_le]
    have hPf_ge1 : 1 ≤ sc.Pf.eval (refA ν β₀) :=
      le_trans sc.hPf1 (posPoly_coeff0_le_eval sc.Pf ha₀_nn)
    have hPf_rec : sc.Pf.recip (refA ν β₀) ≤ 1 := inv_le_one_of_one_le₀ hPf_ge1
    have hPinv_le : (refP ν β₀)⁻¹ ≤ β₀ ^ (-r_exp) := by
      simpa only [rpow_neg_one] using hβ_rpow_le 1 (min_le_right _ _)
    have hα2_le : |αOf θ 2| ≤ 2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have h1 := hαr.2.2.1
      have h2 : 2 * sc.Pf.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ / refP ν β₀ ≤
          2 * 1 * deltaScale sc.M0 ρ (refA ν β₀) β₀ * (refP ν β₀)⁻¹ := by
        rw [div_eq_mul_inv]
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPf_rec (by norm_num : (0 : ℝ) ≤ 2))
          (mul_nonneg hΔ₀_pos.le (inv_nonneg.mpr hP₀_pos.le))
        linarith
      have h3 : 2 * deltaScale sc.M0 ρ (refA ν β₀) β₀ * (refP ν β₀)⁻¹ ≤
          2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
        have := mul_le_mul_of_nonneg_left hPinv_le (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hΔ₀_pos.le)
        linarith
      linarith
    have hPH0_le : (refP ν β₀) ^ (-C.H0) ≤
        (sc.M0.coeff 0)⁻¹ * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have h1 : (refP ν β₀) ^ (-C.H0) ≤ β₀ ^ (-(8 : ℝ)) := by
        calc (refP ν β₀) ^ (-C.H0)
            ≤ β₀ ^ (-C.H0) := rpow_le_rpow_of_nonpos hβ₀_pos hP₀_ge_β (by linarith [C.hH0])
          _ ≤ β₀ ^ (-(8 : ℝ)) := rpow_le_rpow_of_exponent_le (by linarith) (by linarith [C.hH0])
      have h2 : β₀ ^ (-(8 : ℝ)) ≤ β₀ ^ (-r_exp) * β₀ ^ (1 - pExp ρ) := by
        rw [← rpow_add hβ₀_pos]
        apply rpow_le_rpow_of_exponent_le (by linarith)
        have : r_exp ≤ 1 := min_le_right _ _
        linarith
      have h3 : β₀ ^ (1 - pExp ρ) ≤ (sc.M0.coeff 0)⁻¹ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
        unfold deltaScale
        rw [← mul_assoc]
        have hinv : 1 ≤ (sc.M0.coeff 0)⁻¹ * sc.M0.eval (refA ν β₀) := by
          rw [← div_eq_inv_mul, one_le_div hM0_c0]; exact hM0_ge_c0
        exact le_mul_of_one_le_left (rpow_pos_of_pos hβ₀_pos _).le hinv
      have h4 := mul_le_mul_of_nonneg_left h3 (rpow_pos_of_pos hβ₀_pos (-r_exp)).le
      linarith
    -- Combine into `|κ₀|` and `|k₀|`
    have haP_le : refA ν β₀ * (refP ν β₀)⁻¹ ≤ 1 + refA ν β₀ := by
      have hinv1 : (refP ν β₀)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := mul_le_mul_of_nonneg_left hinv1 ha₀_nn
      linarith
    have hNk_nn : 0 ≤ Nk.eval (refA ν β₀) := (Nk.eval_pos ha₀_nn).le
    have hterm_c : refA ν β₀ * (refP ν β₀)⁻¹ *
        (|αOf θ 0 * (PF.five β₀ hβ₀).pinCoeff .frame1| +
         |αOf θ 1 * (PF.five β₀ hβ₀).pinCoeff .frame2|) ≤
        4 * (1 + refA ν β₀) * Nk.eval (refA ν β₀) * β₀ ^ (-r_exp) *
          deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      rw [abs_mul, abs_mul]
      have t0 : |αOf θ 0| * |(PF.five β₀ hβ₀).pinCoeff .frame1| ≤
          (2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀) * Nk.eval (refA ν β₀) :=
        mul_le_mul hα0_le hNk_bd.1 (abs_nonneg _) (by positivity)
      have t1 : |αOf θ 1| * |(PF.five β₀ hβ₀).pinCoeff .frame2| ≤
          (2 * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀) * Nk.eval (refA ν β₀) :=
        mul_le_mul hα1_le hNk_bd.2.1 (abs_nonneg _) (by positivity)
      have hsum : |αOf θ 0| * |(PF.five β₀ hβ₀).pinCoeff .frame1| +
          |αOf θ 1| * |(PF.five β₀ hβ₀).pinCoeff .frame2| ≤
          4 * Nk.eval (refA ν β₀) * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by linarith
      have hmul := mul_le_mul haP_le hsum (add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (by linarith)
      linarith
    have hκ_le : |αOf θ 0 * ((PF.five β₀ hβ₀).pinCoeff .frame1 - (PF.five β₀ hβ₀).kMode .frame1) +
        αOf θ 1 * ((PF.five β₀ hβ₀).pinCoeff .frame2 - (PF.five β₀ hβ₀).kMode .frame2) +
        αOf θ 2 * ((PF.five β₀ hβ₀).pinCoeff .fast - (PF.five β₀ hβ₀).kMode .fast) +
        pinFnAt wPin ν β₀
          (fun x => (y₀m.augUu ν ρ χ Fconst x -
            (αOf θ 0 * (PF.five β₀ hβ₀).phiU .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiU .frame2 x +
              αOf θ 2 * (PF.five β₀ hβ₀).phiU .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiU .amp x)) -
            (PF.five β₀ hβ₀).psiFn .weak
              (fun x => y₀m.augUu ν ρ χ Fconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiU .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiU .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiU .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiU .amp x))
              (fun x => y₀m.augUv ν ρ χ Tconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiV .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiV .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiV .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiV .amp x)) *
              (PF.five β₀ hβ₀).phiU .weak x -
            (PF.five β₀ hβ₀).psiFn .amp
              (fun x => y₀m.augUu ν ρ χ Fconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiU .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiU .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiU .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiU .amp x))
              (fun x => y₀m.augUv ν ρ χ Tconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiV .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiV .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiV .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiV .amp x)) *
              (PF.five β₀ hβ₀).phiU .amp x)
          (fun x => (y₀m.augUv ν ρ χ Tconst x -
            (αOf θ 0 * (PF.five β₀ hβ₀).phiV .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiV .frame2 x +
              αOf θ 2 * (PF.five β₀ hβ₀).phiV .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiV .amp x)) -
            (PF.five β₀ hβ₀).psiFn .weak
              (fun x => y₀m.augUu ν ρ χ Fconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiU .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiU .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiU .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiU .amp x))
              (fun x => y₀m.augUv ν ρ χ Tconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiV .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiV .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiV .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiV .amp x)) *
              (PF.five β₀ hβ₀).phiV .weak x -
            (PF.five β₀ hβ₀).psiFn .amp
              (fun x => y₀m.augUu ν ρ χ Fconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiU .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiU .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiU .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiU .amp x))
              (fun x => y₀m.augUv ν ρ χ Tconst x -
                (αOf θ 0 * (PF.five β₀ hβ₀).phiV .frame1 x + αOf θ 1 * (PF.five β₀ hβ₀).phiV .frame2 x +
                  αOf θ 2 * (PF.five β₀ hβ₀).phiV .fast x + αOf θ 3 * (PF.five β₀ hβ₀).phiV .amp x)) *
              (PF.five β₀ hβ₀).phiV .amp x)| ≤
        Ninit.eval (refA ν β₀) *
          (4 * (1 + refA ν β₀) * Nk.eval (refA ν β₀) + (2 + (sc.M0.coeff 0)⁻¹)) *
          β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have hsum_in : refA ν β₀ * (refP ν β₀)⁻¹ *
            (|αOf θ 0 * (PF.five β₀ hβ₀).pinCoeff .frame1| +
             |αOf θ 1 * (PF.five β₀ hβ₀).pinCoeff .frame2|) +
            |αOf θ 2| + (refP ν β₀) ^ (-C.H0) ≤
          (4 * (1 + refA ν β₀) * Nk.eval (refA ν β₀) + (2 + (sc.M0.coeff 0)⁻¹)) *
            β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_in (Ninit.eval_pos ha₀_nn).le
      linarith [hκbd]
    have htri : |k₀| ≤
        |αOf θ 0| * |(PF.five β₀ hβ₀).kMode .frame1| +
        |αOf θ 1| * |(PF.five β₀ hβ₀).kMode .frame2| +
        |αOf θ 2| * |(PF.five β₀ hβ₀).kMode .fast| +
        Ninit.eval (refA ν β₀) *
          (4 * (1 + refA ν β₀) * Nk.eval (refA ν β₀) + (2 + (sc.M0.coeff 0)⁻¹)) *
          β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      rw [← hky, hkeq]
      refine le_trans (abs_add_le _ _) ?_
      have h2 := abs_add_le
        (αOf θ 0 * (PF.five β₀ hβ₀).kMode .frame1 + αOf θ 1 * (PF.five β₀ hβ₀).kMode .frame2)
        (αOf θ 2 * (PF.five β₀ hβ₀).kMode .fast)
      have h3 := abs_add_le
        (αOf θ 0 * (PF.five β₀ hβ₀).kMode .frame1) (αOf θ 1 * (PF.five β₀ hβ₀).kMode .frame2)
      rw [abs_mul] at h2
      rw [abs_mul, abs_mul] at h3
      linarith [hκ_le]
    have hm0 : |αOf θ 0| * |(PF.five β₀ hβ₀).kMode .frame1| ≤
        2 * Nk.eval (refA ν β₀) * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have := mul_le_mul hα0_le hNk_bd.2.2.1 (abs_nonneg _) (by positivity); linarith
    have hm1 : |αOf θ 1| * |(PF.five β₀ hβ₀).kMode .frame2| ≤
        2 * Nk.eval (refA ν β₀) * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have := mul_le_mul hα1_le hNk_bd.2.2.2.1 (abs_nonneg _) (by positivity); linarith
    have hm2 : |αOf θ 2| * |(PF.five β₀ hβ₀).kMode .fast| ≤
        2 * Nk.eval (refA ν β₀) * β₀ ^ (-r_exp) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have := mul_le_mul hα2_le hNk_bd.2.2.2.2 (abs_nonneg _) (by positivity); linarith
    have hQk_eq : Qk'.eval (refA ν β₀) =
        6 * Nk.eval (refA ν β₀) +
        Ninit.eval (refA ν β₀) *
          (4 * (1 + refA ν β₀) * Nk.eval (refA ν β₀) + (2 + (sc.M0.coeff 0)⁻¹)) := by
      simp only [Qk', PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
      ring
    have hQk_le : Qk'.eval (refA ν β₀) * β₀ ^ (-r_exp) ≤ 1 / 8 := by
      calc Qk'.eval (refA ν β₀) * β₀ ^ (-r_exp)
          ≤ Qk'.eval (3 * Real.log β₀) * β₀ ^ (-r_exp) :=
            mul_le_mul_of_nonneg_right (Qk'.eval_mono ha₀_nn ha₀_le) (rpow_pos_of_pos hβ₀_pos _).le
        _ ≤ 1 / 8 := (hβasy β₀ (le_trans hβs_asy hβ₀_star)).1
    have hfinal : |k₀| ≤ (1 / 8) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have hmul := mul_le_mul_of_nonneg_right hQk_le hΔ₀_pos.le
      rw [hQk_eq] at hmul
      linarith
    simpa only [ChartState.a, ChartTraj.state, hβ0_eq, div_eq_inv_mul, one_div] using
      (by linarith : |k₀| ≤ deltaScale sc.M0 ρ (refA ν β₀) β₀ / 8)
  -- (3) `derivWithin y.k (Icc 0 s₁) 0 = 0` — 100% UNCONDITIONAL!
  have h3_k' : derivWithin y.k (Icc 0 s₁) 0 = 0 := by
    have hdk := hTraj.1.2.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hβ
    have hu : UniqueDiffWithinAt ℝ (Icc 0 s₁) 0 :=
      uniqueDiffOn_Icc hctx.s₀_lt_s₁ 0 ⟨le_rfl, hctx.s₀_lt_s₁.le⟩
    rw [hdk.derivWithin hu]
    unfold ChartState.phik
    have heq_pin : pinFnAt wPin ν (y.state 0).β
        ((y.state 0).remRu PF ρ χ F T hβ) ((y.state 0).remRv PF ρ χ F T hβ) = y.k 0 := by
      change pinFnAt wPin ν (y.β 0) _ _ = y.k 0
      rw [hβ0_eq, hk0_eq]
    rw [heq_pin, show (y.state 0).k = y.k 0 from rfl, sub_self, mul_zero]
  -- (4) `x2Norm ≤ (1/2) Xstar(a₀) calS₀`
  have h4_R : x2Norm ((y.state 0).a ν)
      ((y.state 0).remRu PF ρ χ F T hβ) ((y.state 0).remRv PF ρ χ F T hβ) ≤
      (1 / 2) * sc.Xstar.eval ((y.state 0).a ν) *
        ambientS ((y.state 0).P ν) (deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0)) := by
    have hRu : (y.state 0).remRu PF ρ χ F T hβ = y₀m.remRu PF ρ χ Fconst Tconst hβ₀ :=
      (hst_tr fun st hb => st.remRu PF ρ χ F T hb).trans hcg.2.1
    have hRv : (y.state 0).remRv PF ρ χ F T hβ = y₀m.remRv PF ρ χ Fconst Tconst hβ₀ :=
      (hst_tr fun st hb => st.remRv PF ρ χ F T hb).trans hcg.2.2.1
    rw [hRu, hRv]
    have hXge1 : 1 ≤ sc.Xstar.eval (refA ν β₀) :=
      le_trans hXstar1 (posPoly_coeff0_le_eval sc.Xstar ha₀_nn)
    have hSnn : 0 ≤ ambientS (refP ν β₀) (deltaScale sc.M0 ρ (refA ν β₀) β₀) := by
      unfold ambientS; positivity
    have hle : (1 / 2) * ambientS (refP ν β₀) (deltaScale sc.M0 ρ (refA ν β₀) β₀) ≤
        (1 / 2) * sc.Xstar.eval (refA ν β₀) *
          ambientS (refP ν β₀) (deltaScale sc.M0 ρ (refA ν β₀) β₀) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXge1 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hSnn
      linarith
    simpa only [ChartState.a, ChartState.P, ChartTraj.state, hβ0_eq] using hx2_in.trans hle
  -- (5) `|q_s(0)| ≤ P₀ ^ (-C.H0)` directly from `uc8_familylemma`!
  have h5_qs : |(y.state 0).modeQ PF ρ χ F T hβ .weak| ≤ ((y.state 0).P ν) ^ (-C.H0) := by
    have hq : (y.state 0).modeQ PF ρ χ F T hβ .weak = y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak :=
      (hst_tr fun st hb => st.modeQ PF ρ χ F T hb .weak).trans (hcg.1 .weak)
    rw [hq]
    have hqs_fam := hfam_pt.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hqs_le : |y₀m.modeQ PF ρ χ Fconst Tconst hβ₀ .weak| ≤ (refP ν β₀) ^ (-C.H0) :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) hqs_fam
    simpa only [ChartState.P, ChartTraj.state, hβ0_eq] using hqs_le
  -- (6) `shootingY = θ` — 100% UNCONDITIONAL from `hα_Y`!
  have h6_Y : shootingY PF ρ χ sc F T (y.state 0) hβ = θ := by
    have hY_eq : shootingY PF ρ χ sc F T (y.state 0) hβ =
        shootingY PF ρ χ sc Fconst Tconst y₀m hβ₀ :=
      (hst_tr fun st hb => shootingY PF ρ χ sc F T st hb).trans (hcg.2.2.2.2.2.2.2.2.2.1 sc)
    rw [hY_eq]
    exact hα_Y θ hθ
  -- (7) `|b(0)| ≤ (3/4) Δ₀` from `gaugeG = 0`, `IsMainsecBound`, Step `(i)`, and `|k(0)| ≤ Δ₀ / 8`!
  have h7_b : |(y.state 0).b| ≤ (3 / 4) * deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) := by
    have hG0 : (y.state 0).gaugeG PF ρ χ F T hβ = 0 :=
      hTraj.1.2.2.2.2.2.2.2.2.2.2.2.2.1 0 ⟨le_rfl, hctx.s₀_lt_s₁.le⟩ hβ
    unfold ChartState.gaugeG FiveModeData.sigmaFn at hG0
    have hbeq : (y.state 0).b = y.k 0 +
        (PF.five (y.β 0) hβ).pinCoeff .weak * (y.state 0).modeQ PF ρ χ F T hβ .weak +
        (PF.five (y.β 0) hβ).pinCoeff .amp * (y.state 0).modeQ PF ρ χ F T hβ .amp := by
      unfold ChartState.modeQ
      dsimp only [ChartTraj.state] at hG0 ⊢
      linarith
    have hcw : refP ν β₀ * |(PF.five (y.β 0) hβ).pinCoeff .weak| ≤ Ncent.eval (refA ν β₀) := by
      have hc1 : (PF.five (y.β 0) hβ).pinCoeff .weak = (PF.five β₀ hβ₀).pinCoeff .weak := by
        have : ∀ (b1 b2 : ℝ) (h1 : βmin ≤ b1) (h2 : βmin ≤ b2), b1 = b2 →
            (PF.five b1 h1).pinCoeff .weak = (PF.five b2 h2).pinCoeff .weak := by
          rintro b1 _ h1 h2 rfl; rfl
        exact this _ _ hβ hβ₀ hβ0_eq
      rw [hc1]; exact (hProf.2.2.2.2.2.2.1 .weak (by simp [centralModes])).2
    have hca : refP ν β₀ * |(PF.five (y.β 0) hβ).pinCoeff .amp| ≤ Ncent.eval (refA ν β₀) := by
      have hc1 : (PF.five (y.β 0) hβ).pinCoeff .amp = (PF.five β₀ hβ₀).pinCoeff .amp := by
        have : ∀ (b1 b2 : ℝ) (h1 : βmin ≤ b1) (h2 : βmin ≤ b2), b1 = b2 →
            (PF.five b1 h1).pinCoeff .amp = (PF.five b2 h2).pinCoeff .amp := by
          rintro b1 _ h1 h2 rfl; rfl
        exact this _ _ hβ hβ₀ hβ0_eq
      rw [hc1]; exact (hProf.2.2.2.2.2.2.1 .amp (by simp [centralModes])).2
    -- `|q_amp| ≤ Pamp.recip a₀ * P₀ * Δ₀` from `shootingY = θ ∈ cube 4`
    have hqa_le : |(y.state 0).modeQ PF ρ χ F T hβ .amp| ≤
        sc.Pamp.recip (refA ν β₀) * refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have hY3 := congrFun h6_Y 3
      have hstβ : (y.state 0).β = β₀ := hβ0_eq
      simp only [shootingY, ChartState.a, ChartState.P, hstβ] at hY3
      have hθ3 : |θ 3| ≤ 1 := by
        have h1 : ‖θ 3‖ ≤ ‖θ‖ := norm_le_pi_norm θ 3
        have h2 : ‖θ‖ ≤ 1 := mem_closedBall_zero_iff.mp hθ
        rw [Real.norm_eq_abs] at h1
        exact h1.trans h2
      have hPamp_pos : 0 < sc.Pamp.eval (refA ν β₀) := sc.Pamp.eval_pos ha₀_nn
      have hPΔ_pos : 0 < refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := mul_pos hP₀_pos hΔ₀_pos
      have habs : sc.Pamp.eval (refA ν β₀) *
          (|(y.state 0).modeQ PF ρ χ F T hβ .amp| / (refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀)) ≤ 1 := by
        have : |sc.Pamp.eval (refA ν β₀) *
            ((y.state 0).modeQ PF ρ χ F T hβ .amp / (refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀))| ≤ 1 := by
          rw [hY3]; exact hθ3
        rwa [abs_mul, abs_div, abs_of_pos hPamp_pos, abs_of_pos hPΔ_pos] at this
      unfold PosPoly.recip
      have h1 : |(y.state 0).modeQ PF ρ χ F T hβ .amp| / (refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀) ≤
          (sc.Pamp.eval (refA ν β₀))⁻¹ := by
        rw [← one_div, le_div_iff₀ hPamp_pos]; linarith
      have h2 := (div_le_iff₀ hPΔ_pos).mp h1
      linarith
    -- `|q_s| ≤ Ps.recip a₀ * P₀ * Δ₀` from `|q_s| ≤ P₀^{-H₀}` and `βasy`
    have hqs_le : |(y.state 0).modeQ PF ρ χ F T hβ .weak| ≤
        sc.Ps.recip (refA ν β₀) * refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have hqs1 : |(y.state 0).modeQ PF ρ χ F T hβ .weak| ≤ (refP ν β₀) ^ (-C.H0) := by
        simpa only [ChartState.P, ChartTraj.state, hβ0_eq] using h5_qs
      have h1 : (refP ν β₀) ^ (-C.H0) ≤ β₀ ^ (-(6 : ℝ)) * β₀ ^ (1 - pExp ρ) := by
        calc (refP ν β₀) ^ (-C.H0)
            ≤ β₀ ^ (-C.H0) := rpow_le_rpow_of_nonpos hβ₀_pos hP₀_ge_β (by linarith [C.hH0])
          _ ≤ β₀ ^ (-(6 : ℝ) + (1 - pExp ρ)) :=
              rpow_le_rpow_of_exponent_le (by linarith) (by linarith [C.hH0])
          _ = β₀ ^ (-(6 : ℝ)) * β₀ ^ (1 - pExp ρ) := rpow_add hβ₀_pos _ _
      have h2 : β₀ ^ (1 - pExp ρ) ≤ (sc.M0.coeff 0)⁻¹ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
        unfold deltaScale
        rw [← mul_assoc]
        have hinv : 1 ≤ (sc.M0.coeff 0)⁻¹ * sc.M0.eval (refA ν β₀) := by
          rw [← div_eq_inv_mul, one_le_div hM0_c0]; exact hM0_ge_c0
        exact le_mul_of_one_le_left (rpow_pos_of_pos hβ₀_pos _).le hinv
      have hPs_bd : (sc.M0.coeff 0)⁻¹ * sc.Ps.eval (refA ν β₀) * β₀ ^ (-(6 : ℝ)) ≤ 1 := by
        have h3 := (hβasy β₀ (le_trans hβs_asy hβ₀_star)).2
        have hmono : ((PosPoly.const (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).mul sc.Ps).eval (refA ν β₀) ≤
            ((PosPoly.const (sc.M0.coeff 0)⁻¹ (inv_pos.mpr hM0_c0)).mul sc.Ps).eval (3 * Real.log β₀) :=
          PosPoly.eval_mono _ ha₀_nn ha₀_le
        have h4 := le_trans (mul_le_mul_of_nonneg_right hmono (rpow_pos_of_pos hβ₀_pos _).le) h3
        simpa only [PosPoly.eval_mul, PosPoly.eval_const] using h4
      have hPs_pos : 0 < sc.Ps.eval (refA ν β₀) := sc.Ps.eval_pos ha₀_nn
      have h5 : (sc.M0.coeff 0)⁻¹ * β₀ ^ (-(6 : ℝ)) ≤ sc.Ps.recip (refA ν β₀) := by
        unfold PosPoly.recip
        rw [inv_eq_one_div (sc.Ps.eval (refA ν β₀)), le_div_iff₀ hPs_pos]
        linarith
      have h6 : (refP ν β₀) ^ (-C.H0) ≤ sc.Ps.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
        calc (refP ν β₀) ^ (-C.H0)
            ≤ β₀ ^ (-(6 : ℝ)) * ((sc.M0.coeff 0)⁻¹ * deltaScale sc.M0 ρ (refA ν β₀) β₀) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (rpow_pos_of_pos hβ₀_pos _).le)
          _ = ((sc.M0.coeff 0)⁻¹ * β₀ ^ (-(6 : ℝ))) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by ring
          _ ≤ sc.Ps.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ :=
              mul_le_mul_of_nonneg_right h5 hΔ₀_pos.le
      have h7 : sc.Ps.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ ≤
          sc.Ps.recip (refA ν β₀) * refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
        have hmul := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ refP ν β₀ by linarith)
          (sc.Ps.recip_pos ha₀_nn).le
        have hmul2 := mul_le_mul_of_nonneg_right hmul hΔ₀_pos.le
        linarith
      linarith
    have hcw' : |(PF.five (y.β 0) hβ).pinCoeff .weak| ≤ Ncent.eval (refA ν β₀) / refP ν β₀ :=
      (le_div_iff₀' hP₀_pos).mpr hcw
    have hca' : |(PF.five (y.β 0) hβ).pinCoeff .amp| ≤ Ncent.eval (refA ν β₀) / refP ν β₀ :=
      (le_div_iff₀' hP₀_pos).mpr hca
    have hNP_nn : 0 ≤ Ncent.eval (refA ν β₀) / refP ν β₀ :=
      div_nonneg (Ncent.eval_pos ha₀_nn).le hP₀_pos.le
    have t1 : |(PF.five (y.β 0) hβ).pinCoeff .weak * (y.state 0).modeQ PF ρ χ F T hβ .weak| ≤
        Ncent.eval (refA ν β₀) * sc.Ps.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      rw [abs_mul]
      calc _ ≤ (Ncent.eval (refA ν β₀) / refP ν β₀) *
            (sc.Ps.recip (refA ν β₀) * refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀) :=
          mul_le_mul hcw' hqs_le (abs_nonneg _) hNP_nn
        _ = _ := by field_simp [hP₀_pos.ne']
    have t2 : |(PF.five (y.β 0) hβ).pinCoeff .amp * (y.state 0).modeQ PF ρ χ F T hβ .amp| ≤
        Ncent.eval (refA ν β₀) * sc.Pamp.recip (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      rw [abs_mul]
      calc _ ≤ (Ncent.eval (refA ν β₀) / refP ν β₀) *
            (sc.Pamp.recip (refA ν β₀) * refP ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀) :=
          mul_le_mul hca' hqa_le (abs_nonneg _) hNP_nn
        _ = _ := by field_simp [hP₀_pos.ne']
    have hSI := hStepI (refA ν β₀) ha₀_nn
    have hsum_le :
        |(PF.five (y.β 0) hβ).pinCoeff .weak * (y.state 0).modeQ PF ρ χ F T hβ .weak| +
        |(PF.five (y.β 0) hβ).pinCoeff .amp * (y.state 0).modeQ PF ρ χ F T hβ .amp| ≤
        (1 / 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      calc _ ≤ Ncent.eval (refA ν β₀) * (sc.Ps.recip (refA ν β₀) + sc.Pamp.recip (refA ν β₀)) *
            deltaScale sc.M0 ρ (refA ν β₀) β₀ := by linarith
        _ ≤ (1 / 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ :=
            mul_le_mul_of_nonneg_right hSI hΔ₀_pos.le
    have hk_le' : |y.k 0| ≤ deltaScale sc.M0 ρ (refA ν β₀) β₀ / 8 := by
      simpa only [ChartState.a, ChartTraj.state, hβ0_eq] using h2_k
    have htri : |(y.state 0).b| ≤ |y.k 0| +
        |(PF.five (y.β 0) hβ).pinCoeff .weak * (y.state 0).modeQ PF ρ χ F T hβ .weak| +
        |(PF.five (y.β 0) hβ).pinCoeff .amp * (y.state 0).modeQ PF ρ χ F T hβ .amp| := by
      rw [hbeq]
      refine le_trans (abs_add_le _ _) ?_
      have ha2 := abs_add_le (y.k 0)
        ((PF.five (y.β 0) hβ).pinCoeff .weak * (y.state 0).modeQ PF ρ χ F T hβ .weak)
      linarith
    simpa only [ChartState.a, ChartTraj.state, hβ0_eq] using
      (by linarith : |(y.state 0).b| ≤ (3 / 4) * deltaScale sc.M0 ρ (refA ν β₀) β₀)
  -- (8) `1 / 2 ≤ dPhaseG`
  have h8_dG : 1 / 2 ≤ (y.state 0).dPhaseG PF ρ χ F T hβ := by
    have hdG_eq : (y.state 0).dPhaseG PF ρ χ F T hβ = y₀m.dPhaseG PF ρ χ Fconst Tconst hβ₀ :=
      (hst_tr fun st hb => st.dPhaseG PF ρ χ F T hb).trans hcg.2.2.2.2.2.2.2.2.1
    rw [hdG_eq]; exact hdG_in
  -- (9) `|y.cVelOn ν (Icc 0 s₁) 0| ≤ (1/2) Nc(a₀) Δ₀` from `|b(0)| ≤ (3/4) Δ₀`, Step `(iv)`, `|h'(0)| ≤ (1/2) Δ₀`!
  have h9_c : |y.cVelOn ν (Icc 0 s₁) 0| ≤
      (1 / 2) * sc.Nc.eval ((y.state 0).a ν) * deltaScale sc.M0 ρ ((y.state 0).a ν) (y.β 0) := by
    unfold ChartTraj.cVelOn
    have hdh0 : |derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ :=
      hdh0_in F T τmax y s₁ hctx hTraj hβ0_eq hK0_eq hh0_eq hτ0_eq hyk0_eq_k0
    have hb0 : |(y.state 0).b| ≤ (3 / 4) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      simpa only [ChartState.a, ChartTraj.state, hβ0_eq] using h7_b
    have h2ab : |2 * refA ν β₀ * (y.state 0).b| ≤ (3 / 2) * refA ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * refA ν β₀)]
      have := mul_le_mul_of_nonneg_left hb0 (by linarith : 0 ≤ 2 * refA ν β₀)
      linarith
    have htri : |2 * refA ν β₀ * (y.state 0).b - derivWithin y.h (Icc 0 s₁) 0| ≤
        (2 * refA ν β₀ + 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ := by
      have ha1 := abs_sub (2 * refA ν β₀ * (y.state 0).b) (derivWithin y.h (Icc 0 s₁) 0)
      have ha_prod : 0 ≤ refA ν β₀ * deltaScale sc.M0 ρ (refA ν β₀) β₀ := mul_nonneg ha₀_nn hΔ₀_pos.le
      linarith
    have hS4 := hStepIV (refA ν β₀) ha₀_nn
    have hNc : (2 * refA ν β₀ + 2) * deltaScale sc.M0 ρ (refA ν β₀) β₀ ≤
        (1 / 2) * sc.Nc.eval (refA ν β₀) * deltaScale sc.M0 ρ (refA ν β₀) β₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hΔ₀_pos.le
    simpa only [ChartState.a, ChartTraj.state, hβ0_eq] using htri.trans hNc
  -- (10) `InitFormI0` directly from `uc8_familylemma`!
  have h10_I0 : InitFormI0 PF ρ C χ Ninit F T (y.state 0) hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) := by
    have hI0_iff : InitFormI0 PF ρ C χ Ninit F T (y.state 0) hβ (αOf θ 0) (αOf θ 1) (αOf θ 2) ↔
        InitFormI0 PF ρ C χ Ninit Fconst Tconst y₀m hβ₀ (αOf θ 0) (αOf θ 1) (αOf θ 2) :=
      (hst_trP fun st hb => InitFormI0 PF ρ C χ Ninit F T st hb (αOf θ 0) (αOf θ 1) (αOf θ 2)).trans
        (hcg.2.2.2.2.2.2.2.2.2.2 Ninit (αOf θ 0) (αOf θ 1) (αOf θ 2))
    exact hI0_iff.mpr hfam_pt.2.2.2.2.2.2.2.2.2.1
  exact ⟨h1_W, h2_k, h3_k', h4_R, h5_qs, h6_Y, h7_b, h8_dG, h9_c, h10_I0⟩

/-! ### 2. Target `#77`: Corollary `evo:origin` (`evo_origin_statement'`) -/

/-- Unconditional monotone convergence of `y.K s → Kinf > 0` along any global chart trajectory. -/
private lemma K_tendsto_pos_of_chart {ν : ℝ} {ρ : ℕ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}
    (hTraj : y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0))
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1) :
    ∃ Kinf > 0, y.K 0 / 2 ≤ Kinf ∧ Kinf ≤ y.K 0 ∧ Tendsto y.K atTop (𝓝 Kinf) := by
  have hK_anti : AntitoneOn y.K (Ici (0 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hTraj.1.2.2.2.1 ?_ ?_
    · intro s hs
      rw [interior_Ici] at hs
      exact (hTraj.1.2.2.2.2.2.2.2.2.1 s (Set.mem_Ici.mpr (le_of_lt hs))).hasDerivAt
        (Ici_mem_nhds hs) |>.differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hd := (hTraj.1.2.2.2.2.2.2.2.2.1 s (Set.mem_Ici.mpr (le_of_lt hs))).hasDerivAt (Ici_mem_nhds hs)
      rw [hd.deriv]
      unfold ChartState.phiK
      have hA : 0 < (y.state s).A := by linarith [(hChart.A_bounds s (le_of_lt hs)).1]
      have hμ : 0 ≤ (y.state s).mu ν := hChart.μ_nonneg s (le_of_lt hs)
      have hK : 0 < y.K s := by linarith [hChart.K₀_pos, (hChart.K_bounds s (le_of_lt hs)).1]
      have hprod : 0 ≤ (y.state s).A * (y.state s).mu ν * (y.state s).K :=
        mul_nonneg (mul_nonneg hA.le hμ) hK.le
      linarith
  let g : ℝ → ℝ := fun s => y.K (max s 0)
  have hg_anti : Antitone g := fun s₁ s₂ hle =>
    hK_anti (Set.mem_Ici.mpr (le_max_right _ _)) (Set.mem_Ici.mpr (le_max_right _ _))
      (max_le_max hle le_rfl)
  have hg_bdd : BddBelow (range g) := ⟨y.K 0 / 2, by
    rintro _ ⟨s, rfl⟩
    exact (hChart.K_bounds (max s 0) (le_max_right _ _)).1.le⟩
  set Kinf : ℝ := ⨅ s, g s
  have hlim_g : Tendsto g atTop (𝓝 Kinf) := tendsto_atTop_ciInf hg_anti hg_bdd
  have hlim_K : Tendsto y.K atTop (𝓝 Kinf) := by
    refine hlim_g.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    simp only [g, max_eq_left hs]
  have hKinf_lo : y.K 0 / 2 ≤ Kinf :=
    le_ciInf fun s => (hChart.K_bounds (max s 0) (le_max_right _ _)).1.le
  have hKinf_hi : Kinf ≤ y.K 0 := by
    have h1 : Kinf ≤ g 0 := ciInf_le hg_bdd 0
    simpa only [g, max_self] using h1
  exact ⟨Kinf, lt_of_lt_of_le (half_pos hChart.K₀_pos) hKinf_lo, hKinf_lo, hKinf_hi, hlim_K⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional clock-tail log bound** (Step 2 of Corollary `evo:origin`, paper lines 30692–30704):
using ONLY `ChartTrajectory`, `K' = -A μ K`, and `a ≤ 3 log β` for large `β`, we prove
`|log (1 / (τinf - y.τ s)) - (y.state s).B ρ| ≤ 5 * log ((y.state s).B ρ)` eventually as `s → ∞`
via two zero-integral monotone/antitone barriers (`τ + 4 C₁ B⁴ e^{-B}` and `τ + (1/(192 B)) e^{-B}`). -/
private lemma origin_clock_log_bound {ν : ℝ} {ρ : ℕ} {wPin : ℝ → ℝ} {βmin : ℝ}
    {PF : ProfileFamily ν wPin βmin} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}
    (hTraj : y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0))
    (hChart : ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
      (fun s => (y.state s).mu ν) y.τ (y.K 0) 1)
    (hτlim : Tendsto y.τ atTop (𝓝 τinf))
    (ha_le : ∀ᶠ β in atTop, refA ν β ≤ 3 * Real.log β) :
    Tendsto (fun s => (y.state s).B ρ) atTop atTop ∧
    ∀ᶠ s in atTop,
      |Real.log (1 / (τinf - y.τ s)) - (y.state s).B ρ| ≤ 5 * Real.log ((y.state s).B ρ) := by
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := hChart.rho_gt_one
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
  have hp1 : 1 < pExp ρ := hChart.p_gt_one
  have hp0 : 0 < pExp ρ := by linarith
  have hK₀_pos : 0 < y.K 0 := hChart.K₀_pos
  have hβlim : Tendsto y.β atTop atTop := hChart.tendsto_beta
  -- `B(s) = (β(s) / (ρ K(s)))^p → ∞`
  let Bfn : ℝ → ℝ := fun s => (y.state s).B ρ
  have hBlim : Tendsto Bfn atTop atTop := by
    have h1 : Tendsto (fun s => (y.β s / ((ρ : ℝ) * y.K 0)) ^ pExp ρ) atTop atTop :=
      (tendsto_rpow_atTop hp0).comp (hβlim.atTop_div_const (mul_pos hρ0 hK₀_pos))
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hKs := hChart.K_bounds s hs
    have hβpos : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
    have hKpos : 0 < y.K s := lt_trans (half_pos hK₀_pos) hKs.1
    change (y.β s / ((ρ : ℝ) * y.K 0)) ^ pExp ρ ≤ (y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ
    exact rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hβpos.le (mul_pos hρ0 hKpos) (mul_le_mul_of_nonneg_left hKs.2 hρ0.le))
      hp0.le
  -- `τ(s) < τinf` for all `s ≥ 0`
  have hτ_lt_inf : ∀ s ≥ 0, y.τ s < τinf := by
    obtain ⟨τ', hτ'lim, hτ'lt⟩ := hChart.tendsto_tau
    have heq : τinf = τ' := tendsto_nhds_unique hτlim hτ'lim
    rw [heq]; exact hτ'lt
  -- Derivative formula for `Bfn` on `(0, ∞)`: `B' = p B (e + A μ)`, with `1 ≤ B' ≤ 24 log β`
  have hB_cont : ContinuousOn Bfn (Ici (0 : ℝ)) := by
    have hdiv : ContinuousOn (fun s => y.β s / ((ρ : ℝ) * y.K s)) (Ici (0 : ℝ)) :=
      hChart.cont_β.div (continuousOn_const.mul hTraj.1.2.2.2.1) fun s hs =>
        (mul_pos hρ0 (lt_trans (half_pos hK₀_pos) (hChart.K_bounds s hs).1)).ne'
    exact hdiv.rpow_const fun s hs =>
      Or.inl (div_pos (by linarith [hChart.β_gt_one s hs])
        (mul_pos hρ0 (lt_trans (half_pos hK₀_pos) (hChart.K_bounds s hs).1))).ne'
  have hB_deriv : ∀ s > 0,
      HasDerivAt Bfn (pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν)) s ∧
      1 ≤ pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν) ∧
      (refA ν (y.β s) ≤ 3 * Real.log (y.β s) →
        pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν) ≤
          24 * Real.log (y.β s)) := by
    intro s hs
    have hβ_gt1 : 1 < y.β s := hChart.β_gt_one s hs.le
    have hβpos : 0 < y.β s := by linarith
    have hKs := hChart.K_bounds s hs.le
    have hKpos : 0 < y.K s := lt_trans (half_pos hK₀_pos) hKs.1
    have hAs := hChart.A_bounds s hs.le
    have hApos : 0 < (y.state s).A := by linarith [hAs.1]
    have hμnn : 0 ≤ (y.state s).mu ν := hChart.μ_nonneg s hs.le
    have ha1 : 1 ≤ (y.state s).a ν := hChart.a_lower s hs.le
    have hsm_μ : pExp ρ * Bfn s * (y.state s).mu ν ≤ (y.state s).a ν := hChart.small_μ s hs.le
    have hsm_W : 2 * calWdot (y.β s) ≤ pExp ρ * Bfn s := hChart.small_W s hs.le
    have hWd_pos : 0 < calWdot (y.β s) := calWdot_pos hβ_gt1
    have hdβ : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := hChart.deriv_β s hs
    have hdK : HasDerivAt y.K (-((y.state s).A * (y.state s).mu ν * y.K s)) s :=
      (hTraj.1.2.2.2.2.2.2.2.2.1 s hs.le).hasDerivAt (Ici_mem_nhds hs)
    set u := y.β s / ((ρ : ℝ) * y.K s)
    have hu_pos : 0 < u := div_pos hβpos (mul_pos hρ0 hKpos)
    have hdu : HasDerivAt (fun t => y.β t / ((ρ : ℝ) * y.K t))
        (u * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν)) s := by
      have hd_den : HasDerivAt (fun t => (ρ : ℝ) * y.K t)
          ((ρ : ℝ) * -((y.state s).A * (y.state s).mu ν * y.K s)) s := hdK.const_mul (ρ : ℝ)
      refine (hdβ.div hd_den (mul_pos hρ0 hKpos).ne').congr_deriv ?_
      dsimp only [u]; field_simp [hρ0.ne', hKpos.ne']; ring
    have hdB : HasDerivAt Bfn
        (pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν)) s := by
      have h1 := hdu.rpow_const (p := pExp ρ) (Or.inl hu_pos.ne')
      refine h1.congr_deriv ?_
      have hrp : u ^ (pExp ρ - 1) * u = Bfn s := by
        change u ^ (pExp ρ - 1) * u = u ^ pExp ρ
        rw [rpow_sub hu_pos, rpow_one, div_mul_cancel₀ _ hu_pos.ne']
      rw [← hrp]; ring
    have hden_pos : 0 < pExp ρ * Bfn s - calWdot (y.β s) := by linarith
    have hnum_nn : 0 ≤ 2 * (y.state s).a ν - pExp ρ * Bfn s * (y.state s).mu ν := by linarith
    have hrat_lo : 1 ≤ pExp ρ * Bfn s / (pExp ρ * Bfn s - calWdot (y.β s)) :=
      (one_le_div hden_pos).mpr (by linarith)
    have hrat_hi : pExp ρ * Bfn s / (pExp ρ * Bfn s - calWdot (y.β s)) ≤ 2 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have hsplit : pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν) =
        (y.state s).A * (2 * (y.state s).a ν - pExp ρ * Bfn s * (y.state s).mu ν) *
          (pExp ρ * Bfn s / (pExp ρ * Bfn s - calWdot (y.β s))) +
        pExp ρ * Bfn s * (y.state s).A * (y.state s).mu ν := by
      unfold ChartState.speedE chartSpeed
      change pExp ρ * Bfn s * ((y.state s).A * (2 * (y.state s).a ν - pExp ρ * Bfn s * (y.state s).mu ν) /
        (pExp ρ * Bfn s - calWdot (y.β s)) + (y.state s).A * (y.state s).mu ν) = _
      ring
    have hlo : 1 ≤ pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν) := by
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left hrat_lo (mul_nonneg hApos.le hnum_nn)
      have h2 : 2 * (y.state s).a ν * (y.state s).A ≥ 1 := by nlinarith
      linarith
    refine ⟨hdB, hlo, fun ha_bd => ?_⟩
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hrat_hi (mul_nonneg hApos.le hnum_nn)
    have h2 : 0 ≤ pExp ρ * Bfn s * (y.state s).A * (y.state s).mu ν := by
      have hBpos : 0 < Bfn s := by nlinarith
      positivity
    have h3 : (y.state s).A * (y.state s).a ν ≤ 2 * (y.state s).a ν := by nlinarith [hAs.2]
    change _ ≤ 24 * Real.log (y.β s)
    change refA ν (y.β s) ≤ 3 * Real.log (y.β s) at ha_bd
    have h4 : (y.state s).a ν ≤ 3 * Real.log (y.β s) := ha_bd
    linarith
  -- Choose late time `s₁ > 0` where all polynomial/log comparisons hold for `s ≥ s₁`
  set C₁ : ℝ := max (4 * ((ρ : ℝ) * y.K 0) ^ 2) 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev_all : ∀ᶠ s in atTop,
      0 < s ∧ 3 ≤ y.β s ∧ refA ν (y.β s) ≤ 3 * Real.log (y.β s) ∧
      8 ≤ Bfn s ∧ Real.log ((ρ : ℝ) * y.K 0) ≤ Bfn s ∧
      Real.log (4 * C₁) ≤ Real.log (Bfn s) ∧
      Real.log 192 ≤ Real.log (Bfn s) := by
    have h1 := eventually_gt_atTop (0 : ℝ)
    have h2 := hβlim.eventually (eventually_ge_atTop (3 : ℝ))
    have h3 := hβlim.eventually ha_le
    have h4 := hBlim.eventually (eventually_ge_atTop (max 8 (max (Real.log ((ρ : ℝ) * y.K 0))
      (max (4 * C₁) 192))))
    filter_upwards [h1, h2, h3, h4] with s hs hβ3 ha3 hBbig
    have hB8 : 8 ≤ Bfn s := le_trans (le_max_left _ _) hBbig
    have hBlog : Real.log ((ρ : ℝ) * y.K 0) ≤ Bfn s :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hBbig
    have hB4C : 4 * C₁ ≤ Bfn s :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hBbig
    have hB192 : 192 ≤ Bfn s :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hBbig
    exact ⟨hs, hβ3, ha3, hB8, hBlog,
      Real.log_le_log (by positivity) hB4C, Real.log_le_log (by norm_num) hB192⟩
  obtain ⟨s₁, hs₁⟩ := eventually_atTop.mp hev_all
  -- Upper barrier: `s ↦ τ(s) + 4 C₁ B(s)^4 e^{-B(s)}` is antitone on `[s₁, ∞)`
  have hbar_hi : AntitoneOn (fun s => y.τ s + 4 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s)) (Ici s₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici s₁) ?_ ?_ ?_
    · have hsub : Ici s₁ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr (hs₁ s₁ le_rfl).1.le
      exact (hChart.cont_τ.mono hsub).add
        ((continuousOn_const.mul ((hB_cont.mono hsub).pow 4)).mul
          (Real.continuous_exp.comp_continuousOn (hB_cont.mono hsub).neg))
    · intro s hs
      rw [interior_Ici] at hs
      have hss := hs₁ s hs.le
      have hdτ := hChart.deriv_τ s hss.1
      have hdB := (hB_deriv s hss.1).1
      exact (hdτ.add ((((hdB.pow 4).const_mul (4 * C₁)).mul (hdB.neg.exp)))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hss := hs₁ s hs.le
      have hdτ := hChart.deriv_τ s hss.1
      have ⟨hdB, hB'_lo, _⟩ := hB_deriv s hss.1
      set B' := pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν)
      have hd_bar : HasDerivAt (fun t => y.τ t + 4 * C₁ * Bfn t ^ 4 * Real.exp (-Bfn t))
          ((y.state s).A * Real.exp (calW (y.β s) - Bfn s) -
            4 * C₁ * (Bfn s ^ 4 - 4 * Bfn s ^ 3) * Real.exp (-Bfn s) * B') s := by
        have hdτ' : HasDerivAt y.τ ((y.state s).A * Real.exp (calW (y.β s) - Bfn s)) s := hdτ
        have h1 : HasDerivAt (fun t => 4 * C₁ * Bfn t ^ 4) (4 * C₁ * (4 * Bfn s ^ 3 * B')) s :=
          ((hdB.pow 4).const_mul (4 * C₁)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => Real.exp (-Bfn t)) (Real.exp (-Bfn s) * (-B')) s :=
          hdB.neg.exp
        exact (hdτ'.add (h1.mul h2)).congr_deriv (by ring)
      rw [hd_bar.deriv]
      -- Bound `A * exp(calW β - B) ≤ 2 C₁ B^4 e^{-B}`
      have hβ_gt1 : 1 < y.β s := by linarith [hss.2.1]
      have hBpos : 0 < Bfn s := by linarith [hss.2.2.2.1]
      have hKs := hChart.K_bounds s hss.1.le
      have hβ_eq : y.β s = (ρ : ℝ) * y.K s * Bfn s ^ (1 / pExp ρ) := by
        have hKpos : 0 < y.K s := lt_trans (half_pos hK₀_pos) hKs.1
        have h1 : Bfn s ^ (1 / pExp ρ) = y.β s / ((ρ : ℝ) * y.K s) := by
          change ((y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ) ^ (1 / pExp ρ) = _
          rw [← rpow_mul (div_nonneg (by linarith) (mul_pos hρ0 hKpos).le),
            mul_one_div_cancel hp0.ne', rpow_one]
        rw [h1]; field_simp [hρ0.ne', hKpos.ne']
      have hβ_le_B : y.β s ≤ ((ρ : ℝ) * y.K 0) * Bfn s := by
        have hpow : Bfn s ^ (1 / pExp ρ) ≤ Bfn s := by
          calc Bfn s ^ (1 / pExp ρ) ≤ Bfn s ^ (1 : ℝ) :=
                rpow_le_rpow_of_exponent_le (by linarith [hss.2.2.2.1])
                  ((div_le_one hp0).mpr hp1.le)
            _ = Bfn s := rpow_one _
        rw [hβ_eq]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hKs.2 hρ0.le) hpow
          (rpow_nonneg hBpos.le _) (mul_nonneg hρ0.le hK₀_pos.le)
      have hlogβ_le : Real.log (y.β s) ≤ 2 * Bfn s := by
        have h1 : Real.log (y.β s) ≤ Real.log (((ρ : ℝ) * y.K 0) * Bfn s) :=
          Real.log_le_log (by linarith) hβ_le_B
        rw [Real.log_mul (mul_pos hρ0 hK₀_pos).ne' hBpos.ne'] at h1
        have h2 : Real.log (Bfn s) ≤ Bfn s :=
          (Real.log_le_sub_one_of_pos hBpos).trans (by linarith)
        linarith [hss.2.2.2.2.1]
      have hcalW : Real.exp (calW (y.β s) - Bfn s) =
          y.β s ^ 2 * Real.log (y.β s) ^ 2 * Real.exp (-Bfn s) := by
        rw [sub_eq_add_neg, Real.exp_add, exp_calW hβ_gt1]
      have hsq1 : y.β s ^ 2 ≤ ((ρ : ℝ) * y.K 0) ^ 2 * Bfn s ^ 2 := by
        have h := pow_le_pow_left₀ (by linarith) hβ_le_B 2
        rwa [mul_pow] at h
      have hsq2 : Real.log (y.β s) ^ 2 ≤ 4 * Bfn s ^ 2 := by
        have h := pow_le_pow_left₀ (Real.log_pos hβ_gt1).le hlogβ_le 2
        linarith
      have hprod_le : y.β s ^ 2 * Real.log (y.β s) ^ 2 ≤ C₁ * Bfn s ^ 4 := by
        have hC1 : 4 * ((ρ : ℝ) * y.K 0) ^ 2 ≤ C₁ := le_max_left _ _
        have h1 := mul_le_mul hsq1 hsq2 (sq_nonneg _) (by positivity)
        have h2 : ((ρ : ℝ) * y.K 0) ^ 2 * Bfn s ^ 2 * (4 * Bfn s ^ 2) =
            (4 * ((ρ : ℝ) * y.K 0) ^ 2) * Bfn s ^ 4 := by ring
        have h3 := mul_le_mul_of_nonneg_right hC1 (pow_nonneg hBpos.le 4)
        linarith
      have hA_le : (y.state s).A ≤ 2 := (hChart.A_bounds s hss.1.le).2
      have hτ'_le : (y.state s).A * Real.exp (calW (y.β s) - Bfn s) ≤
          2 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s) := by
        rw [hcalW, ← mul_assoc]
        have h1 := mul_le_mul hA_le hprod_le (by positivity) (by norm_num)
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      have hB4_ge : 2 * C₁ * Bfn s ^ 4 ≤ 4 * C₁ * (Bfn s ^ 4 - 4 * Bfn s ^ 3) := by
        have hB8 : 8 ≤ Bfn s := hss.2.2.2.1
        have hB3 : 0 ≤ Bfn s ^ 3 := pow_nonneg hBpos.le 3
        have hsub : Bfn s ^ 4 / 2 ≤ Bfn s ^ 4 - 4 * Bfn s ^ 3 := by
          have : 8 * Bfn s ^ 3 ≤ Bfn s ^ 4 := by
            rw [show Bfn s ^ 4 = Bfn s * Bfn s ^ 3 by ring]
            exact mul_le_mul_of_nonneg_right hB8 hB3
          linarith
        nlinarith
      have hneg_ge : 2 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s) ≤
          4 * C₁ * (Bfn s ^ 4 - 4 * Bfn s ^ 3) * Real.exp (-Bfn s) * B' := by
        calc 2 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s)
            ≤ 4 * C₁ * (Bfn s ^ 4 - 4 * Bfn s ^ 3) * Real.exp (-Bfn s) :=
              mul_le_mul_of_nonneg_right hB4_ge (Real.exp_pos _).le
          _ ≤ 4 * C₁ * (Bfn s ^ 4 - 4 * Bfn s ^ 3) * Real.exp (-Bfn s) * B' := by
              have h2C_nn : 0 ≤ 2 * C₁ * Bfn s ^ 4 := by positivity
              exact le_mul_of_one_le_right (mul_nonneg (by linarith) (Real.exp_pos _).le) hB'_lo
      linarith
  -- Lower barrier: `s ↦ τ(s) + (1 / (192 * B(s))) e^{-B(s)}` is monotone on `[s₁, ∞)`
  have hbar_lo : MonotoneOn (fun s => y.τ s + (1 / (192 * Bfn s)) * Real.exp (-Bfn s)) (Ici s₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici s₁) ?_ ?_ ?_
    · have hsub : Ici s₁ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.mpr (hs₁ s₁ le_rfl).1.le
      refine (hChart.cont_τ.mono hsub).add ?_
      refine (continuousOn_const.div (continuousOn_const.mul (hB_cont.mono hsub)) fun s hs => ?_).mul
        (Real.continuous_exp.comp_continuousOn (hB_cont.mono hsub).neg)
      have hBpos : 0 < Bfn s := by linarith [(hs₁ s hs).2.2.2.1]
      exact (mul_pos (by norm_num) hBpos).ne'
    · intro s hs
      rw [interior_Ici] at hs
      have hss := hs₁ s hs.le
      have hdτ := hChart.deriv_τ s hss.1
      have hdB := (hB_deriv s hss.1).1
      have hBpos : 0 < Bfn s := by linarith [hss.2.2.2.1]
      have hinv : HasDerivAt (fun t => 1 / (192 * Bfn t)) _ s :=
        (hasDerivAt_const s (1 : ℝ)).div (hdB.const_mul 192) (by positivity)
      exact (hdτ.add (hinv.mul hdB.neg.exp)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hss := hs₁ s hs.le
      have hdτ := hChart.deriv_τ s hss.1
      have ⟨hdB, _, hB'_hi_fn⟩ := hB_deriv s hss.1
      have hB'_hi := hB'_hi_fn hss.2.2.1
      set B' := pExp ρ * Bfn s * ((y.state s).speedE ν ρ + (y.state s).A * (y.state s).mu ν)
      have hBpos : 0 < Bfn s := by linarith [hss.2.2.2.1]
      have hd_bar : HasDerivAt (fun t => y.τ t + (1 / (192 * Bfn t)) * Real.exp (-Bfn t))
          ((y.state s).A * Real.exp (calW (y.β s) - Bfn s) -
            (1 / 192) * (1 / Bfn s + 1 / Bfn s ^ 2) * Real.exp (-Bfn s) * B') s := by
        have hdτ' : HasDerivAt y.τ ((y.state s).A * Real.exp (calW (y.β s) - Bfn s)) s := hdτ
        have h1 : HasDerivAt (fun t => 1 / (192 * Bfn t))
            (-(192 * B') / (192 * Bfn s) ^ 2) s :=
          ((hasDerivAt_const s (1 : ℝ)).div (hdB.const_mul 192) (by positivity)).congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => Real.exp (-Bfn t)) (Real.exp (-Bfn s) * (-B')) s :=
          hdB.neg.exp
        refine (hdτ'.add (h1.mul h2)).congr_deriv ?_
        field_simp [hBpos.ne']; ring
      rw [hd_bar.deriv]
      -- Lower bound `A * exp(calW β - B) ≥ (1 / 2) * exp(-B)` since `β ≥ 3 → log β ≥ 1`
      have hβ3 : 3 ≤ y.β s := hss.2.1
      have hβ_gt1 : 1 < y.β s := by linarith
      have hlogβ1 : 1 ≤ Real.log (y.β s) := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
      have hcalW : Real.exp (calW (y.β s) - Bfn s) =
          y.β s ^ 2 * Real.log (y.β s) ^ 2 * Real.exp (-Bfn s) := by
        rw [sub_eq_add_neg, Real.exp_add, exp_calW hβ_gt1]
      have hτ'_ge : (1 / 2) * Real.exp (-Bfn s) ≤ (y.state s).A * Real.exp (calW (y.β s) - Bfn s) := by
        rw [hcalW, ← mul_assoc]
        have hβ2 : (1 : ℝ) ≤ y.β s ^ 2 := by nlinarith
        have hl2 : (1 : ℝ) ≤ Real.log (y.β s) ^ 2 := by nlinarith
        have h1 : (1 : ℝ) ≤ y.β s ^ 2 * Real.log (y.β s) ^ 2 := one_le_mul_of_one_le_of_one_le hβ2 hl2
        have hA : 1 / 2 ≤ (y.state s).A := (hChart.A_bounds s hss.1.le).1
        exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le
      -- Upper bound `B' ≤ 24 * log β ≤ 48 * B`
      have hKs := hChart.K_bounds s hss.1.le
      have hβ_eq : y.β s = (ρ : ℝ) * y.K s * Bfn s ^ (1 / pExp ρ) := by
        have hKpos : 0 < y.K s := lt_trans (half_pos hK₀_pos) hKs.1
        have h1 : Bfn s ^ (1 / pExp ρ) = y.β s / ((ρ : ℝ) * y.K s) := by
          change ((y.β s / ((ρ : ℝ) * y.K s)) ^ pExp ρ) ^ (1 / pExp ρ) = _
          rw [← rpow_mul (div_nonneg (by linarith) (mul_pos hρ0 hKpos).le),
            mul_one_div_cancel hp0.ne', rpow_one]
        rw [h1]; field_simp [hρ0.ne', hKpos.ne']
      have hlogβ_le : Real.log (y.β s) ≤ 2 * Bfn s := by
        have hβ_le_B : y.β s ≤ ((ρ : ℝ) * y.K 0) * Bfn s := by
          have hpow : Bfn s ^ (1 / pExp ρ) ≤ Bfn s := by
            calc Bfn s ^ (1 / pExp ρ) ≤ Bfn s ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le (by linarith [hss.2.2.2.1])
                    ((div_le_one hp0).mpr hp1.le)
              _ = Bfn s := rpow_one _
          rw [hβ_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hKs.2 hρ0.le) hpow
            (rpow_nonneg hBpos.le _) (mul_nonneg hρ0.le hK₀_pos.le)
        have h1 := Real.log_le_log (by linarith) hβ_le_B
        rw [Real.log_mul (mul_pos hρ0 hK₀_pos).ne' hBpos.ne'] at h1
        have h2 : Real.log (Bfn s) ≤ Bfn s :=
          (Real.log_le_sub_one_of_pos hBpos).trans (by linarith)
        linarith [hss.2.2.2.2.1]
      have hB'_48 : B' ≤ 48 * Bfn s := by linarith
      have hinv2 : 1 / Bfn s + 1 / Bfn s ^ 2 ≤ 2 / Bfn s := by
        have h1 : 1 / Bfn s ^ 2 ≤ 1 / Bfn s :=
          one_div_le_one_div_of_le hBpos (by nlinarith [hss.2.2.2.1])
        rw [show (2 : ℝ) / Bfn s = 1 / Bfn s + 1 / Bfn s by ring]
        linarith
      have hsub_le : (1 / 192) * (1 / Bfn s + 1 / Bfn s ^ 2) * B' ≤ 1 / 2 := by
        have h1 : (1 / 192) * (1 / Bfn s + 1 / Bfn s ^ 2) * B' ≤
            (1 / 192) * (2 / Bfn s) * (48 * Bfn s) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hinv2 (by norm_num)) hB'_48
            (by linarith [(hB_deriv s hss.1).2.1]) (by positivity)
        have h2 : (1 / 192) * (2 / Bfn s) * (48 * Bfn s) = 1 / 2 := by field_simp [hBpos.ne']; ring
        linarith
      have hmul := mul_le_mul_of_nonneg_right hsub_le (Real.exp_pos (-Bfn s)).le
      have hrearr : (1 / 192) * (1 / Bfn s + 1 / Bfn s ^ 2) * Real.exp (-Bfn s) * B' =
          (1 / 192) * (1 / Bfn s + 1 / Bfn s ^ 2) * B' * Real.exp (-Bfn s) := by ring
      linarith
  -- Pass `t → ∞` in both barriers to get two-sided bounds on `τinf - y.τ s` for all `s ≥ s₁`
  have hB4e_zero : Tendsto (fun t => 4 * C₁ * Bfn t ^ 4 * Real.exp (-Bfn t)) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hBlim |>.const_mul (4 * C₁)
    simpa only [mul_zero, Function.comp_apply, mul_assoc] using h0
  have hB1e_zero : Tendsto (fun t => (1 / (192 * Bfn t)) * Real.exp (-Bfn t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => 1 / (192 * Bfn t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hBlim.const_mul_atTop (by norm_num))
    have h2 : Tendsto (fun t => Real.exp (-Bfn t)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp hBlim
    simpa only [mul_zero] using h1.mul h2
  refine ⟨hBlim, ?_⟩
  filter_upwards [eventually_ge_atTop s₁] with s hs
  have hss := hs₁ s hs
  have hBpos : 0 < Bfn s := by linarith [hss.2.2.2.1]
  have hτ_pos : 0 < τinf - y.τ s := sub_pos.mpr (hτ_lt_inf s hss.1.le)
  have hlim_hi : Tendsto (fun t => y.τ t + 4 * C₁ * Bfn t ^ 4 * Real.exp (-Bfn t)) atTop (𝓝 τinf) := by
    simpa only [add_zero] using hτlim.add hB4e_zero
  have hlim_lo : Tendsto (fun t => y.τ t + (1 / (192 * Bfn t)) * Real.exp (-Bfn t)) atTop (𝓝 τinf) := by
    simpa only [add_zero] using hτlim.add hB1e_zero
  have hdiff_hi : τinf - y.τ s ≤ 4 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s) := by
    have hle : τinf ≤ y.τ s + 4 * C₁ * Bfn s ^ 4 * Real.exp (-Bfn s) :=
      le_of_tendsto hlim_hi (by
        filter_upwards [eventually_ge_atTop s] with t ht
        exact hbar_hi hs (le_trans hs ht) ht)
    linarith
  have hdiff_lo : (1 / (192 * Bfn s)) * Real.exp (-Bfn s) ≤ τinf - y.τ s := by
    have hge : y.τ s + (1 / (192 * Bfn s)) * Real.exp (-Bfn s) ≤ τinf :=
      ge_of_tendsto hlim_lo (by
        filter_upwards [eventually_ge_atTop s] with t ht
        exact hbar_lo hs (le_trans hs ht) ht)
    linarith
  -- Take `-log` of both sides!
  have hlog_inv : Real.log (1 / (τinf - y.τ s)) = -Real.log (τinf - y.τ s) := by
    rw [one_div, Real.log_inv]
  rw [hlog_inv, abs_le]
  have hlog_hi : Real.log (τinf - y.τ s) ≤ Real.log (4 * C₁) + 4 * Real.log (Bfn s) - Bfn s := by
    have h1 := Real.log_le_log hτ_pos hdiff_hi
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (pow_pos hBpos 4).ne',
      Real.log_pow, Real.log_exp] at h1
    push_cast at h1; linarith
  have hlog_lo : -Real.log 192 - Real.log (Bfn s) - Bfn s ≤ Real.log (τinf - y.τ s) := by
    have h1 := Real.log_le_log (by positivity) hdiff_lo
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',
      one_div, Real.log_inv, Real.log_mul (by norm_num) hBpos.ne', Real.log_exp] at h1
    linarith
  exact ⟨by linarith [hss.2.2.2.2.2.1], by linarith [hss.2.2.2.2.2.2]⟩

/-- Minimal literal inputs for Corollary `evo:origin` (#77, paper line 30669):
pure static Part III profile asymptotics at the origin (`assemblev3:scales` + `coldtrajv5:depth`
depth evaluation `d(0) = (1 + o(1)) β`, `w_f - 𝒲 = O(1)`, `a ≤ 3 log β`, `β ≤ P ≤ N_P(a) β`).
All dynamic parts (`K → Kinf > 0`, `|log(1/(τinf - τ)) - B| ≤ 5 log B`, inverse `s(τ) → ∞`,
`OriginRoot.rpow_inv_sub_tendsto_zero`, and cold-depth `|v(s,0)|/q → 0` via `RegionalHypH2`) are
proved unconditionally in `evo_origin_of`! -/
def Need.OriginInputs (ν βmin : ℝ) : Prop :=
  2 / 3 < ν → ν < 1 →
  Tendsto (fun β => (profW ν β 0 - calW β) / β) atTop (𝓝 (-1)) ∧
  ∃ (NP : PosPoly) (βo : ℝ), max βmin 1 < βo ∧
    ∀ β ≥ βo, 0 ≤ refA ν β ∧ refA ν β ≤ 3 * Real.log β ∧
      β ≤ refP ν β ∧ refP ν β ≤ NP.eval (refA ν β) * β

/-- **Corollary `evo:origin` (#77, paper line 30669)**:
proves `evo_origin_statement' PF ρ C χ` using unconditional `K_tendsto_pos_of_chart`,
unconditional `origin_clock_log_bound`, `OriginRoot.rpow_inv_sub_tendsto_zero`, `(N1)` of
`RegionalHypH2`, and pure static Part III profile asymptotics `Need.OriginInputs ν βmin`. -/
theorem evo_origin_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hIn : Need.OriginInputs ν βmin) :
    evo_origin_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL _hχ sc Nδ Nn Cstar S0 Ccap hsc_cuts _hCstar _hS0 _hCcap
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp hρ1
  obtain ⟨hw_lim, NP, βo, hβo_gt, hprof_o⟩ := hIn hν1 hν2
  refine ⟨βmin, le_rfl, ?_⟩
  intro F₀ T₀ F T τinf y hβ₀ _hF₀ _hT₀ _hβs hKlo hKhi hτ0 _hα _hCtx hTraj _htube hH2 hChart hτlim
  -- (1) Unconditional `K(s) → Kinf > 0`
  obtain ⟨Kinf, hKinf_pos, _hKinf_lo, _hKinf_hi, hKlim⟩ := K_tendsto_pos_of_chart hTraj hChart
  refine ⟨Kinf, hKinf_pos, hKlim, ?_⟩
  -- (2) Unconditional clock-tail log bound `|log(1/(τinf - τ(s))) - B(s)| ≤ 5 log B(s)`
  have ha_ev : ∀ᶠ β in atTop, refA ν β ≤ 3 * Real.log β := by
    filter_upwards [eventually_ge_atTop βo] with β hβ
    exact (hprof_o β hβ).2.1
  obtain ⟨hBlim, hclock_ev⟩ := origin_clock_log_bound hTraj hChart hτlim ha_ev
  -- (3) Apply `OriginRoot.rpow_inv_sub_tendsto_zero` along `s → ∞`
  have hroot_s : Tendsto (fun s =>
      (Real.log (1 / (τinf - y.τ s))) ^ (1 / (ρ : ℝ)) - ((y.state s).B ρ) ^ (1 / (ρ : ℝ)))
      atTop (𝓝 0) :=
    rpow_inv_sub_tendsto_zero hρ1 hBlim hclock_ev
  -- (4) Along `s → ∞`: `T(τ(s), 0) - B(s)^{1/ρ} → -Kinf`
  have hβlim : Tendsto y.β atTop atTop := hChart.tendsto_beta
  have hT_sub_B : Tendsto (fun s => T (y.τ s) 0 - ((y.state s).B ρ) ^ (1 / (ρ : ℝ)))
      atTop (𝓝 (-Kinf)) := by
    -- Term A: `y.K s * ((profW ν (y.β s) 0 - calW (y.β s)) / y.β s) → -Kinf`
    have hA_lim : Tendsto (fun s => y.K s * ((profW ν (y.β s) 0 - calW (y.β s)) / y.β s))
        atTop (𝓝 (-Kinf)) := by
      simpa only [mul_neg_one, Function.comp_apply] using hKlim.mul (hw_lim.comp hβlim)
    -- Term B: `-(2 * y.h s * y.K s / y.β s) → 0` (since `|h| ≤ 1/4`, `K ≤ K₀`, `β → ∞`)
    have hB_lim : Tendsto (fun s => -(2 * y.h s * y.K s / y.β s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have hdom : Tendsto (fun s => y.K 0 / y.β s) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hβlim
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hdom
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
      have hdom_s := hTraj.1.1 s hs
      dsimp only [ChartState.memDomain, ChartTraj.state] at hdom_s
      have hh : |y.h s| ≤ 1 / 4 :=
        abs_le.mpr ⟨by linarith [hdom_s.2.2.2.1], by linarith [hdom_s.2.2.2.2.1]⟩
      have hKs := hChart.K_bounds s hs
      have hKpos : 0 < y.K s := lt_trans (half_pos hChart.K₀_pos) hKs.1
      have hβpos : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
      dsimp only [Function.comp_apply]
      rw [abs_neg, abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos hKpos, abs_of_pos hβpos]
      refine div_le_div_of_nonneg_right ?_ hβpos.le
      nlinarith [hKs.2]
    -- Term C: `(y.state s).rawZv ν ρ T 0 / (y.state s).q → 0` from `(N1)` of `RegionalHypH2`!
    have hC_lim : Tendsto (fun s => (y.state s).rawZv ν ρ T 0 / (y.state s).q) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      let Qv : PosPoly :=
        (PosPoly.const (y.K 0) hChart.K₀_pos).mul
          (Nn.mul (sc.M0.mul (PosPoly.add (PosPoly.const 1 one_pos) (Nn.mul NP))))
      have hQv : Tendsto (fun β => Qv.eval (3 * Real.log β) * β ^ (-(pExp ρ - 1))) atTop (𝓝 0) :=
        Qv.tendsto_eval_three_log_mul_rpow_neg (sub_pos.mpr hp1)
      -- Show `0 ≤ cutPoint (-C.Kc) P` for large `P`
      have hlogP_lim : Tendsto (fun P : ℝ => (|C.Kc| * Real.log P + |innerC0|) / P) atTop (𝓝 0) := by
        have h1 : Tendsto (fun P : ℝ => |C.Kc| * (Real.log P / P)) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            ((isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero.congr'
              (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; simp [rpow_one])).const_mul |C.Kc|
        have h2 : Tendsto (fun P : ℝ => |innerC0| / P) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        simpa only [add_zero] using (h1.add h2).congr (fun P => by ring)
      obtain ⟨Pcut, hPcut⟩ := eventually_atTop.mp
        (hlogP_lim.eventually (Iic_mem_nhds one_pos))
      refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ (hQv.comp hβlim)
      filter_upwards [eventually_ge_atTop (0 : ℝ),
        hβlim.eventually (eventually_ge_atTop (max βo (max Pcut 1)))] with s hs hβbig
      have hβ_o : βo ≤ y.β s := le_trans (le_max_left _ _) hβbig
      have hβ_P : Pcut ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβbig
      have hβ_1 : 1 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβbig
      have hβpos : 0 < y.β s := by linarith
      have hpr := hprof_o (y.β s) hβ_o
      have hPpos : 0 < refP ν (y.β s) := lt_of_lt_of_le hβpos hpr.2.2.1
      have h0_le_ζ : 0 ≤ cutPoint (-C.Kc) (refP ν (y.β s)) := by
        unfold cutPoint
        have hPge : Pcut ≤ refP ν (y.β s) := le_trans hβ_P hpr.2.2.1
        have h1 := hPcut (refP ν (y.β s)) hPge
        have hlog_nn : 0 ≤ Real.log (refP ν (y.β s)) := Real.log_nonneg (le_trans hβ_1 hpr.2.2.1)
        have hnum : -(|C.Kc| * Real.log (refP ν (y.β s)) + |innerC0|) ≤
            -C.Kc * Real.log (refP ν (y.β s)) - innerC0 := by
          have := le_abs_self C.Kc; have := neg_abs_le C.Kc
          have := le_abs_self innerC0; have := neg_abs_le innerC0
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hnum hPpos.le
        rw [neg_div] at hdiv
        linarith
      have hN1 := ((hH2 s hs s ⟨hs, le_rfl⟩).1.1).2 0 ⟨le_rfl, h0_le_ζ⟩
      have hKs := hChart.K_bounds s hs
      have hKpos : 0 < y.K s := lt_trans (half_pos hChart.K₀_pos) hKs.1
      have hqpos : 0 < (y.state s).q := div_pos hβpos hKpos
      dsimp only [Function.comp_apply]
      rw [abs_div, abs_of_pos hqpos]
      have h1d : 1 + (sSup (profW ν (y.β s) '' Ici 0) - profW ν (y.β s) 0) ≤
          (1 + Nn.eval (refA ν (y.β s)) * NP.eval (refA ν (y.β s))) * y.β s := by
        have hd_le : sSup (profW ν (y.β s) '' Ici 0) - profW ν (y.β s) 0 ≤
            Nn.eval (refA ν (y.β s)) * refP ν (y.β s) := hN1.2.1
        have hP_le := hpr.2.2.2
        have hmul := mul_le_mul_of_nonneg_left hP_le (Nn.eval_pos hpr.1).le
        nlinarith
      have hΔ_nn : 0 ≤ deltaScale sc.M0 ρ (refA ν (y.β s)) (y.β s) := by
        unfold deltaScale
        exact mul_nonneg (sc.M0.eval_pos hpr.1).le (rpow_pos_of_pos hβpos _).le
      have hv_le : |(y.state s).rawZv ν ρ T 0| ≤
          Nn.eval (refA ν (y.β s)) * deltaScale sc.M0 ρ (refA ν (y.β s)) (y.β s) *
            ((1 + Nn.eval (refA ν (y.β s)) * NP.eval (refA ν (y.β s))) * y.β s) :=
        hN1.1.trans (mul_le_mul_of_nonneg_left h1d (mul_nonneg (Nn.eval_pos hpr.1).le hΔ_nn))
      have hq_inv : ((y.state s).q)⁻¹ ≤ y.K 0 / y.β s := by
        change (y.β s / y.K s)⁻¹ ≤ y.K 0 / y.β s
        rw [inv_div]
        exact div_le_div_of_nonneg_right hKs.2 hβpos.le
      have hcalc : |(y.state s).rawZv ν ρ T 0| / (y.state s).q ≤
          Qv.eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
        rw [div_eq_mul_inv]
        have hstep1 := mul_le_mul hv_le hq_inv (inv_nonneg.mpr hqpos.le) (by
          have : 0 ≤ Nn.eval (refA ν (y.β s)) := (Nn.eval_pos hpr.1).le
          have : 0 ≤ NP.eval (refA ν (y.β s)) := (NP.eval_pos hpr.1).le
          positivity)
        have hstep2 : Nn.eval (refA ν (y.β s)) * deltaScale sc.M0 ρ (refA ν (y.β s)) (y.β s) *
              ((1 + Nn.eval (refA ν (y.β s)) * NP.eval (refA ν (y.β s))) * y.β s) * (y.K 0 / y.β s) =
            Qv.eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1)) := by
          unfold deltaScale
          have hexp : (1 : ℝ) - pExp ρ = -(pExp ρ - 1) := by ring
          rw [hexp]
          simp only [Qv, PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_const]
          field_simp [hβpos.ne']
        linarith
      exact hcalc.trans (mul_le_mul_of_nonneg_right (Qv.eval_mono hpr.1 hpr.2.1)
        (rpow_pos_of_pos hβpos _).le)
    have hsum := (hA_lim.add hB_lim).add hC_lim
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have hβpos : 0 < y.β s := by linarith [hChart.β_gt_one s hs]
    have hKpos : 0 < y.K s := lt_trans (half_pos hChart.K₀_pos) (hChart.K_bounds s hs).1
    have hqpos : 0 < (y.state s).q := div_pos hβpos hKpos
    have hB_rpow : ((y.state s).B ρ) ^ (1 / (ρ : ℝ)) = (y.state s).Theta ρ := by
      unfold ChartState.B chartB ChartState.Theta
      dsimp only [ChartTraj.state]
      rw [← rpow_mul (div_nonneg hβpos.le (mul_pos (by linarith) hKpos).le)]
      congr 1; unfold pExp; field_simp [(by linarith : (ρ : ℝ) ≠ 0)]
    have hzv : (y.state s).rawZv ν ρ T 0 =
        (y.state s).q * (T (y.τ s) 0 - (y.state s).Theta ρ) - profW ν (y.β s) 0 +
          (calW (y.β s) + 2 * y.h s) := by
      unfold ChartState.rawZv ChartState.Wh
      simp only [ChartTraj.state, mul_zero]
    rw [hB_rpow]
    have hq_def : (y.state s).q = y.β s / y.K s := rfl
    rw [hzv, hq_def]
    field_simp [hβpos.ne', hKpos.ne']
    ring
  -- Combine along `s → ∞`: `T(y.τ s, 0) - (log(1/(τinf - y.τ s)))^{1/ρ} → -Kinf`
  have hcomb_s : Tendsto (fun s => T (y.τ s) 0 - (Real.log (1 / (τinf - y.τ s))) ^ (1 / (ρ : ℝ)))
      atTop (𝓝 (-Kinf)) := by
    have h := hT_sub_B.sub hroot_s
    rw [sub_zero] at h
    exact h.congr fun s => by ring
  -- (5) Pull back from `s → ∞` to `τ ↑ τinf` via IVT inverse of strictly increasing `y.τ`
  have hτ_lt_inf : ∀ s ≥ 0, y.τ s < τinf := by
    obtain ⟨τ', hτ'lim, hτ'lt⟩ := hChart.tendsto_tau
    rw [tendsto_nhds_unique hτlim hτ'lim]; exact hτ'lt
  have hτinf_pos : 0 < τinf := by
    have := hτ_lt_inf 0 le_rfl; rwa [hτ0] at this
  rw [Metric.tendsto_nhds] at hcomb_s ⊢
  intro ε hε
  obtain ⟨S0', hS0'⟩ := eventually_atTop.mp (hcomb_s ε hε)
  set S1 : ℝ := max S0' 0
  have hS1_nn : 0 ≤ S1 := le_max_right _ _
  have hτS1_lt : y.τ S1 < τinf := hτ_lt_inf S1 hS1_nn
  filter_upwards [Ioo_mem_nhdsLT hτS1_lt] with τ hτ
  -- Pick `s₂ > S1` with `τ < y.τ s₂` and apply IVT on `[S1, s₂]`
  obtain ⟨S2, hS2⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
  set s₂ : ℝ := max S2 S1
  have hS1_le_s2 : S1 ≤ s₂ := le_max_right _ _
  have hτ_le_s2 : τ ≤ y.τ s₂ := (hS2 s₂ (le_max_left _ _)).le
  have hcont_sub : ContinuousOn y.τ (Icc S1 s₂) :=
    hChart.cont_τ.mono fun t ht => le_trans hS1_nn ht.1
  obtain ⟨s, hs_icc, hτs⟩ := intermediate_value_Icc hS1_le_s2 hcont_sub ⟨hτ.1.le, hτ_le_s2⟩
  rw [← hτs]
  exact hS0' s (le_trans (le_max_left _ _) hs_icc.1)

/-! ### 3. Target `#78`: Corollary `evo:terminal` (`evo_terminal_statement'`) -/

/-- Minimal literal inputs for Corollary `evo:terminal` (#78, paper line 30707):
the PDE / Duhamel / heat-kernel part documented in `TerminalAsymptotics.lean` lines 11–17
(uniform exterior bound via `source_budget` + flattened comparison, existence of pointwise
terminal limit `Tstar X`, matching time `s_r X → ∞` as `X → 0`, heat-kernel average and
post-`s_r` source integral giving the `T_*` bracket expansion, plus Part III profile scaling
`P / (β a) → 1`, `a / ((2/p) log B) → 1`, and `2 log P - 𝒲_h = O(1)`).
Note that `0 ≤ Tstar X`, `y.K (s_r X) → Kinf`, `y.β (s_r X) = ρ * y.K (s_r X) * B_r^{1/p}`,
`U = log(1/|X|²) → ∞`, and both sharp expansions as `X → 0` are proved in `evo_terminal_of`
via `TerminalAsymptotics.tendsto_log_one_div_sq` and `TerminalAsymptotics.terminal_asymptotics`! -/
def Need.TerminalInputs {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ →
  ∀ (sc : ShootingConstants) (Nδ Nn : PosPoly) (Cstar S0 Ccap : ℝ),
    sc.cuts = C → 0 < Cstar → 4 ≤ S0 → 0 < Ccap →
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τinf Kinf : ℝ) (y : ChartTraj) (hβ₀ : βmin ≤ y.β 0),
        IsAdmissibleDatum F₀ → IsAdmissibleDatum T₀ →
        βstar ≤ y.β 0 → C.Kminus ≤ y.K 0 → y.K 0 ≤ C.Kplus → y.τ 0 = 0 →
        0 < Kinf → Tendsto y.K atTop (𝓝 Kinf) →
        (∃ α : Fin 4 → ℝ,
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν (y.β 0)) (refP ν (y.β 0)) (y.β 0) α ∧
          ∀ X, F₀ X = familyF0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X ∧
               T₀ X = familyT0 PF ρ C χ (y.β 0) (y.K 0) hβ₀ α X) →
        (∀ s > 0, ChartCtx ν ρ F₀ T₀ (y.τ (s + 1)) F T y 0 s) →
        y.IsChartTrajOn' PF ρ χ βmin (y.K 0) (τinf : EReal) F T 0 (Ici 0) →
        (∀ s ≥ 0, ∃ hβ : βmin ≤ y.β s, TubeP1_P5On PF ρ χ sc F T y (Ici 0) s hβ) →
        (∀ s ≥ 0, RegionalHypH2 ν ρ C χ sc.M0 Nδ Nn Cstar S0 Ccap F T y 0 s) →
        ChartTrajectory ρ 0 y.β y.K (fun s => (y.state s).A) (fun s => (y.state s).a ν)
          (fun s => (y.state s).mu ν) y.τ (y.K 0) 1 →
        Tendsto y.τ atTop (𝓝 τinf) →
        -- (1) Uniform exterior boundedness and pointwise terminal limit `Tstar X`
        (∀ r > 0, ∃ M : ℝ, ∀ τ ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T τ X| ≤ M) ∧
        ∃ (Tstar : ℝ → ℝ) (D : ℝ) (s_r : ℝ → ℝ) (o : ℝ → ℝ),
          (∀ X : ℝ, X ≠ 0 → Tendsto (fun τ => T τ X) (𝓝[<] τinf) (𝓝 (Tstar X))) ∧
          Tendsto s_r (𝓝[≠] 0) atTop ∧
          Tendsto o (𝓝[≠] 0) (𝓝 0) ∧
          -- Matching relation `B_r = U + 2 log D + 𝒲_h(s_r)`
          (∀ᶠ X in 𝓝[≠] 0,
            (y.state (s_r X)).B ρ =
              Real.log (1 / |X| ^ 2) + 2 * Real.log D + (y.state (s_r X)).Wh) ∧
          -- Duhamel heat-kernel + post-`s_r` source expansion
          (∀ᶠ X in 𝓝[≠] 0,
            Tstar X = ((y.state (s_r X)).B ρ) ^ (1 / (ρ : ℝ)) +
              (2 * Real.log (refP ν (y.β (s_r X))) + Real.log (ν / 2) - 2 * Real.log D -
                (y.state (s_r X)).Wh + o X) /
              ((ρ : ℝ) * ((y.state (s_r X)).B ρ) ^ (1 - 1 / (ρ : ℝ)))) ∧
          -- Bracket boundedness and Part III profile scalings along `s_r`
          (∃ Cbr : ℝ, ∀ᶠ X in 𝓝[≠] 0,
            |2 * Real.log (refP ν (y.β (s_r X))) - (y.state (s_r X)).Wh| ≤ Cbr) ∧
          Tendsto (fun X => (y.state (s_r X)).B ρ / Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) (𝓝 1) ∧
          Tendsto (fun X => refP ν (y.β (s_r X)) / (y.β (s_r X) * refA ν (y.β (s_r X))))
            (𝓝[≠] 0) (𝓝 1) ∧
          Tendsto (fun X => refA ν (y.β (s_r X)) / (2 / pExp ρ * Real.log ((y.state (s_r X)).B ρ)))
            (𝓝[≠] 0) (𝓝 1)

/-- **Corollary `evo:terminal` (#78, paper line 30707)**:
proves `evo_terminal_statement' PF ρ C χ` by verifying `0 ≤ Tstar X` (from `RegionalHypH2`),
`y.K (s_r X) → Kinf`, `y.β (s_r X) = ρ * y.K (s_r X) * B_r^{1/p}`, `U = log(1/|X|²) → ∞`
(`TerminalAsymptotics.tendsto_log_one_div_sq`), and calling `TerminalAsymptotics.terminal_asymptotics`! -/
theorem evo_terminal_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hIn : Need.TerminalInputs PF ρ C χ) :
    evo_terminal_statement' PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ sc Nδ Nn Cstar S0 Ccap hsc_cuts hCstar hS0 hCcap
  have hν0 : 0 < ν := by linarith
  have hρ1 : (1 : ℝ) < (ρ : ℝ) := by
    have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
    linarith
  have hp0 : 0 < pExp ρ := by linarith [one_lt_pExp hρ1]
  obtain ⟨βstar, hβstar_min, hIn_on⟩ :=
    hIn hν1 hν2 hρ hpL hχ sc Nδ Nn Cstar S0 Ccap hsc_cuts hCstar hS0 hCcap
  refine ⟨βstar, hβstar_min, ?_⟩
  intro F₀ T₀ F T τinf Kinf y hβ₀ hF₀ hT₀ hβs hKlo hKhi hτ0 hKinf_pos hKlim hα hCtx hTraj
    htube hH2 hChart hτlim
  obtain ⟨hExt_bdd, Tstar, D, s_r, o, hTstar_lim, hsr_lim, ho_lim, hB_eq, hT_eq, hbr, hBU, hP_lim, ha_lim⟩ :=
    hIn_on F₀ T₀ F T τinf Kinf y hβ₀ hF₀ hT₀ hβs hKlo hKhi hτ0 hKinf_pos hKlim hα hCtx hTraj
      htube hH2 hChart hτlim
  refine ⟨hExt_bdd, Tstar, hTstar_lim, ?_⟩
  -- (1) `U X = log (1 / |X|^2) → ∞` as `X → 0, X ≠ 0`
  have hU_lim : Tendsto (fun X : ℝ => Real.log (1 / |X| ^ 2)) (𝓝[≠] 0) atTop :=
    tendsto_log_one_div_sq.congr fun X => by rw [sq_abs]
  -- (2) `0 ≤ Tstar X` for all `X ≠ 0` (from `RegionalHypH2` `0 ≤ T` + IVT + `ge_of_tendsto`)
  have hτ_lt_inf : ∀ s ≥ 0, y.τ s < τinf := by
    obtain ⟨τ', hτ'lim, hτ'lt⟩ := hChart.tendsto_tau
    rw [tendsto_nhds_unique hτlim hτ'lim]; exact hτ'lt
  have hτinf_pos : 0 < τinf := by have := hτ_lt_inf 0 le_rfl; rwa [hτ0] at this
  have hT_nonneg : ∀ τ ∈ Ico 0 τinf, ∀ X, 0 ≤ T τ X := by
    intro τ hτ X
    obtain ⟨S2, hS2⟩ := eventually_atTop.mp (hτlim.eventually (lt_mem_nhds hτ.2))
    set s₂ : ℝ := max S2 0
    have hτ_le_s2 : τ ≤ y.τ s₂ := (hS2 s₂ (le_max_left _ _)).le
    have hcont_sub : ContinuousOn y.τ (Icc 0 s₂) := hChart.cont_τ.mono fun t ht => ht.1
    obtain ⟨s, hs_icc, hτs⟩ :=
      intermediate_value_Icc (le_max_right S2 0) hcont_sub ⟨by rw [hτ0]; exact hτ.1, hτ_le_s2⟩
    rw [← hτs]
    exact ((hH2 s hs_icc.1 s ⟨hs_icc.1, le_rfl⟩).2.1 X).1
  have hTstar_nn : ∀ᶠ X in 𝓝[≠] 0, 0 ≤ Tstar X := by
    filter_upwards [self_mem_nhdsWithin] with X hX
    have hXne : X ≠ 0 := hX
    refine ge_of_tendsto (hTstar_lim X hXne) ?_
    filter_upwards [Ioo_mem_nhdsLT hτinf_pos] with τ hτ
    exact hT_nonneg τ ⟨hτ.1.le, hτ.2⟩ X
  -- (3) `K(s_r X) → Kinf` and `β(s_r X) = ρ * K(s_r X) * B(s_r X)^{1/p}`
  have hK_sr : Tendsto (fun X => y.K (s_r X)) (𝓝[≠] 0) (𝓝 Kinf) := hKlim.comp hsr_lim
  have hβ_sr : ∀ᶠ X in 𝓝[≠] 0,
      y.β (s_r X) = (ρ : ℝ) * y.K (s_r X) * ((y.state (s_r X)).B ρ) ^ (1 / pExp ρ) := by
    filter_upwards [hsr_lim.eventually (eventually_ge_atTop (0 : ℝ))] with X hX
    have hβpos : 0 < y.β (s_r X) := by linarith [hChart.β_gt_one (s_r X) hX]
    have hKpos : 0 < y.K (s_r X) := lt_trans (half_pos hChart.K₀_pos) (hChart.K_bounds (s_r X) hX).1
    have hρ0 : (0 : ℝ) < (ρ : ℝ) := by linarith
    have h1 : ((y.state (s_r X)).B ρ) ^ (1 / pExp ρ) = y.β (s_r X) / ((ρ : ℝ) * y.K (s_r X)) := by
      change ((y.β (s_r X) / ((ρ : ℝ) * y.K (s_r X))) ^ pExp ρ) ^ (1 / pExp ρ) = _
      rw [← rpow_mul (div_nonneg hβpos.le (mul_pos hρ0 hKpos).le),
        mul_one_div_cancel hp0.ne', rpow_one]
    rw [h1]; field_simp [hρ0.ne', hKpos.ne']
  -- (4) Invoke `TerminalAsymptotics.terminal_asymptotics`!
  have hta := terminal_asymptotics (ρ := (ρ : ℝ)) (p := pExp ρ) (ν := ν) (Kinf := Kinf) (D := D)
    hρ1 hp0 hν0 hKinf_pos
    (U := fun X => Real.log (1 / |X| ^ 2))
    (B := fun X => (y.state (s_r X)).B ρ)
    (K := fun X => y.K (s_r X))
    (β := fun X => y.β (s_r X))
    (P := fun X => refP ν (y.β (s_r X)))
    (a := fun X => refA ν (y.β (s_r X)))
    (q := fun X => (ρ : ℝ) * ((y.state (s_r X)).B ρ) ^ (1 - 1 / (ρ : ℝ)))
    (W := fun X => (y.state (s_r X)).Wh)
    (o := o) (Tst := Tstar)
    hU_lim hB_eq (Eventually.of_forall fun _ => rfl) hT_eq ho_lim hbr hTstar_nn hBU hK_sr hβ_sr
    hP_lim ha_lim
  refine ⟨hta.2, ?_⟩
  refine hta.1.congr' ?_
  filter_upwards [hTstar_nn] with X _
  rw [Real.rpow_natCast]

end ThermoBlowup.Dyn.VIIC
