/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:rawX`: the raw ambient scale along the chart

**`fimiv7_rawX_chart`**: under the chart gauge, the conditional regional hypotheses and the exact
constraint gauge `d = 0`, `‖R‖_{X²} ≤ N(a)PΔ` and `‖W‖_{X²} ≤ N(a)PΔ`; also `Σ|q_i| ≤ N(a)PΔ` and
`|k| ≤ N(a)Δ`.
-/
import ThermoBlowup.FilteredChart

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.DynCold

/-- Real pairs with column bounds, as complex pairs: the norm in `X²`. -/
lemma norm_refCol_le {ν β P H J K M Av As Af At Ad Am An : ℝ} {Aq : ℕ → ℝ} {E : ℝ → ℝ}
    {du dv : ℝ → ℂ} (ha : 0 < refA ν β)
    (hdom : refColAt ν β (refA ν β) ∈ (ouDomain ha).prod (ouDomain ha))
    (hrep : ∀ x, 0 ≤ x → ouRep ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
      ouRep ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ))
    (h : ColBound (refA ν β) P ν H J K M E Av As Af At Ad Am An Aq (fun x => (refFaU ν β x : ℂ))
      (fun x => (refFaV ν β x : ℂ)) du dv) : ‖refColAt ν β (refA ν β)‖ ≤ At := by
  obtain ⟨r1, r2, r3, -⟩ := h.real_norms ha.le
  have fF := R10.pairFormDomain.of_ouDomain hdom
  have e : refColAt ν β (refA ν β) = toX2 (refA ν β) (refFaU ν β) (refFaV ν β) := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · refine EventuallyEq.trans ?_ r1.symm
      filter_upwards [(ouRep_spec ha fF.1).2.1, ae_pos_ouMeasure (refA ν β)] with x h1 hx
      rw [h1, (hrep x hx.le).1]
    · refine EventuallyEq.trans ?_ r2.symm
      filter_upwards [(ouRep_spec ha fF.2).2.1, ae_pos_ouMeasure (refA ν β)] with x h1 hx
      rw [h1, (hrep x hx.le).2]
  rw [e]; exact r3

set_option maxHeartbeats 2000000 in
/-- **Lemma `fimiv7:rawX` (The raw ambient scale)** along the chart of the physical solution, for the
constructed family. Assume (H1) and (H2) — the chart gauge and the conditional regional hypotheses
(`RawRegional`) — and (H3): at the time `s`, `W` and `R` are built by `(filteredprepv6:definitions)` from
`V = χ(λx)Z`, the phase `b` of the chart and a filter variable `k` with the exact constraint `d = 0`,
i.e. `b = k + Σc_iq_i`. Then `‖R‖_{X²} ≤ N(a)PΔ` and `‖W‖_{X²} ≤ N(a)PΔ`; moreover `Σ|q_i| ≤ N(a)PΔ` and
`|k| ≤ N(a)Δ`. -/
theorem fimiv7_rawX_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹) {lamS lamA : ℝ → ℝ} (hlam : CentralEigenvalues ν lamS lamA)
    {ω : ℝ → ℝ} (hω : IsPinWeight ω) (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp)
    (hJf : H ≤ Q.Jf) {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ (D : ProfileCoupledData ν (y.β s) (refA ν (y.β s)))
          (φS φA : (ouDomain D.ha).prod (ouDomain D.ha))
          (ψS ψA : H2Space (refA ν (y.β s)) →L[ℂ] ℂ),
          CentralPair D (lamS (y.β s)) (lamA (y.β s)) φS φA ψS ψA →
        ∀ (k cS cA qS qA : ℂ) (χS χA R W : H2Space (refA ν (y.β s))),
          FilteredField D ω φS φA ψS ψA (toX2 (refA ν (y.β s)) ((y.state s).cutVu ν ρ χ F)
            ((y.state s).cutVv ν ρ χ T)) (((y.state s).b : ℝ) : ℂ) k cS cA qS qA 0 χS χA R W →
        ∀ a P Δ : ℝ, a = refA ν (y.β s) → P = Dyn.refP ν (y.β s) → Δ = Q.Δ ν ρ (y.state s) →
          ‖R‖ ≤ N.eval a * (P * Δ) ∧ ‖W‖ ≤ N.eval a * (P * Δ) ∧
            ‖qS‖ + ‖qA‖ ≤ N.eval a * (P * Δ) ∧ ‖k‖ ≤ N.eval a * Δ := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨Kc₁, h1⟩ := filteredprepv6_rawreserve_chart hν1 hν2 hρ hp hlam Q hH hJsp hJf hχ
  obtain ⟨Kc₂, h1'⟩ := raw_colBound_chart hν1 hν2 hρ hp Q hH hJsp hJf hχ
  obtain ⟨K₁, h2⟩ := colBound_family hν1 hν2 hlam hω H Jsp 0 (by linarith) (by linarith)
  obtain ⟨C, n, Cq, hC1, -, β₁, h3⟩ := h2 K₁ le_rfl
  obtain ⟨κ, C₂, -, hC₂, β₂, h4⟩ := central_raw_family hν1 hν2 hlam (H₁ := 1) (K₁ := 101) le_rfl le_rfl
  obtain ⟨β₃, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₄, h5⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  refine ⟨max Kc₁ Kc₂, fun Kc hKc Kh hKh Kg hKg Kout hKout => ?_⟩
  obtain ⟨N₁, β₅, hβ₅, h6⟩ := h1 Kc ((le_max_left _ _).trans hKc) Kh hKh Kg hKg Kout hKout
  obtain ⟨p0, p0q, β₆, hβ₆, h7⟩ := h1' Kc ((le_max_right _ _).trans hKc) Kh hKh Kg hKg Kout hKout Kg le_rfl
  -- the polynomials: `X = N₁(1 + N_g) + N_g + Ca^n + C₂a³⁵ + 1`
  obtain ⟨p1, hp1⟩ := posPoly_mul_le N₁ ((PosPoly.const 1 one_pos).add Q.Ng)
  obtain ⟨p2, hp2⟩ := exists_posPoly_ge C n
  obtain ⟨p3, hp3⟩ := exists_posPoly_ge C₂ 35
  obtain ⟨X, hX⟩ : ∃ X : PosPoly, X = ((((p1.add Q.Ng).add p2).add p3).add p0).add
    (PosPoly.const 1 one_pos) := ⟨_, rfl⟩
  obtain ⟨X2, hX2⟩ := posPoly_mul_le X X
  obtain ⟨X3, hX3⟩ := posPoly_mul_le X2 X
  obtain ⟨N, hN⟩ := posPoly_scale_le 10 (by norm_num) 0 X3
  refine ⟨N, max β₅ (max (max β₁ β₂) (max (max β₃ β₄) β₆)), lt_of_lt_of_le hβ₅ (le_max_left _ _), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ HR s hs D φS φA ψS ψA HP k cS cA qS qA χS χA R W HF a P Δ ea eP eΔ
  simp only [max_le_iff] at hβ
  obtain ⟨hb5, ⟨hb1, hb2⟩, ⟨hb3, hb4⟩, hb6⟩ := hβ
  have hmono := beta_mono HR.ctx (by linarith) (fun t ht => (HR.gauge t ht).2.2.1)
  have hβs := hmono s hs
  have F0 := hC (y.β s) (hb3.trans hβs) ν hνI
  have ha5 : 50000 ≤ a := by rw [ea]; exact F0.ha
  have hPb : 10 ^ 8 ≤ P := by rw [eP]; exact F0.hPb
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hβ0 : 0 < y.β s := by linarith
  have hΔ0 : 0 ≤ Δ := by
    rw [eΔ]
    refine mul_nonneg (Q.M₀.eval_nonneg ?_) (Real.rpow_nonneg hβ0.le _)
    show 0 ≤ refA ν (y.β s)
    rw [← ea]; exact ha0
  have hS0 : 0 ≤ P * Δ := by positivity
  -- the values at `a`
  obtain ⟨x, hx⟩ : ∃ x, x = X.eval a := ⟨_, rfl⟩
  have e0 := p1.eval_nonneg ha0
  have e1 := Q.Ng.eval_nonneg ha0
  have e2 := p2.eval_nonneg ha0
  have e3 := p3.eval_nonneg ha0
  have e4 := p0.eval_nonneg ha0
  have hxe : x = p1.eval a + Q.Ng.eval a + p2.eval a + p3.eval a + p0.eval a + 1 := by
    rw [hx, hX]; simp only [PosPoly.eval_add, PosPoly.eval_const]
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hNx : 10 * (x * x * x) ≤ N.eval a := by
    have k1 := hX2 a ha1
    have k2 := hX3 a ha1
    have k3 := hN a ha1
    rw [pow_zero, mul_one] at k3
    rw [← hx] at k1 k2
    have k4 := mul_le_mul_of_nonneg_right k1 hx0
    linarith
  have hxx : x ≤ x * x := le_mul_of_one_le_left hx0 hx1
  have hxxx : x * x ≤ x * x * x := le_mul_of_one_le_right (by positivity) hx1
  -- the phase of the chart
  have hb : ‖(((y.state s).b : ℝ) : ℂ)‖ ≤ Q.Ng.eval a * Δ := by
    rw [Complex.norm_real, Real.norm_eq_abs, ea, eΔ]
    have h7' := (HR.gauge s hs).2.2.2.2
    refine le_trans ?_ h7'
    have h8 := abs_nonneg (y.h s)
    have h9 := abs_nonneg (y.cVel ν s)
    linarith
  -- the modal budget
  obtain ⟨-, -, hmod⟩ := h6 F₀ T₀ F T τmax y s₀ s₁ hb5 HR s hs a P Δ _ _ ea eP eΔ rfl rfl
  have hQ := hmod D φS φA ψS ψA HP _ (Q.Ng.eval a) e1 hb
  rw [← HF.hqS, ← HF.hqA] at hQ
  have hQx : ‖qS‖ + ‖qA‖ ≤ x * (P * Δ) := by
    refine hQ.trans (mul_le_mul_of_nonneg_right ?_ hS0)
    have := hp1 a ha1
    rw [PosPoly.eval_add, PosPoly.eval_const] at this
    linarith
  have hqS := norm_nonneg qS
  have hqA := norm_nonneg qA
  -- the columns
  obtain ⟨cF, cχ⟩ := h3 (y.β s) (hb1.trans hβs) D P (C * refA ν (y.β s) ^ n) (refMu ν (y.β s)) eP rfl rfl
  obtain ⟨-, ccS, -⟩ := cχ _ φS HP.eigS (Or.inl ⟨rfl, HP.normS⟩) cS χS (by rw [HF.hcS, eP]) HF.hχS
  obtain ⟨-, ccA, -⟩ := cχ _ φA HP.eigA (Or.inr ⟨rfl, HP.normA⟩) cA χA (by rw [HF.hcA, eP]) HF.hχA
  obtain ⟨hFdom, hFrep, -⟩ := h5 (y.β s) (hb4.trans hβs) ν hνI D.ha
  have hCx : C * refA ν (y.β s) ^ n ≤ x := by
    have := hp2 a ha0
    rw [← ea]; linarith
  have nF : ‖refColAt ν (y.β s) (refA ν (y.β s))‖ ≤ x * P :=
    (norm_refCol_le D.ha hFdom hFrep cF).trans (mul_le_mul_of_nonneg_right hCx hP0.le)
  have nA : ‖(φA : H2Space (refA ν (y.β s)))‖ ≤ x := by
    have h7' := ((h4 (y.β s) (hb2.trans hβs) D).2 _ φA HP.eigA (Or.inr ⟨rfl, HP.normA⟩)).1
    have h8 := hp3 a ha0
    have h9 : C₂ * refA ν (y.β s) ^ 35 = C₂ * a ^ 35 := by rw [ea]
    linarith
  have nS : ‖(φS : H2Space (refA ν (y.β s)))‖ ≤ x := by rw [HP.normS]; exact hx1
  have ncS : ‖cS‖ ≤ x / P := ccS.trans (div_le_div_of_nonneg_right hCx hP0.le)
  have ncA : ‖cA‖ ≤ x / P := ccA.trans (div_le_div_of_nonneg_right hCx hP0.le)
  -- the norm of `V`
  have nV : ‖toX2 (refA ν (y.β s)) ((y.state s).cutVu ν ρ χ F) ((y.state s).cutVv ν ρ χ T)‖ ≤
      x * (P * Δ) := by
    obtain ⟨-, -, -, -, -, -, -, hcol⟩ := h7 F₀ T₀ F T τmax y s₀ s₁ hb6 HR s hs _ P _ Δ _ _ rfl eP rfl eΔ
      rfl rfl
    refine ((hcol 0).real_norms (by rw [← ea]; exact ha0)).2.2.1.trans
      (mul_le_mul_of_nonneg_right ?_ hS0)
    rw [← ea]; linarith
  have hbx : ‖(((y.state s).b : ℝ) : ℂ)‖ ≤ x * Δ :=
    hb.trans (mul_le_mul_of_nonneg_right (by linarith) hΔ0)
  have nR : ‖R‖ ≤ 4 * (x * x * x) * (P * Δ) := by
    rw [HF.hR]
    refine (norm_sub_le _ _).trans ?_
    have k1 := norm_add_le (toX2 (refA ν (y.β s)) ((y.state s).cutVu ν ρ χ F)
      ((y.state s).cutVv ν ρ χ T)) ((((y.state s).b : ℝ) : ℂ) • refColAt ν (y.β s) (refA ν (y.β s)))
    have k2 := norm_add_le (qS • (φS : H2Space (refA ν (y.β s))))
      (qA • (φA : H2Space (refA ν (y.β s))))
    rw [norm_smul] at k1
    rw [norm_smul, norm_smul] at k2
    have k3 := mul_le_mul hbx nF (norm_nonneg _) (by positivity)
    have k4 := mul_le_mul_of_nonneg_left nS hqS
    have k5 := mul_le_mul_of_nonneg_left nA hqA
    have k6 := mul_le_mul_of_nonneg_right hQx hx0
    have k7 := mul_le_mul_of_nonneg_right hxx hS0
    have k8 := mul_le_mul_of_nonneg_right hxxx hS0
    linarith
  -- the filter variable
  have hk : k = (((y.state s).b : ℝ) : ℂ) - (cS * qS + cA * qA) := by
    have := HF.hd
    linear_combination this
  have nk : ‖k‖ ≤ 2 * (x * x) * Δ := by
    rw [hk]
    refine (norm_sub_le _ _).trans ?_
    have k2 := norm_add_le (cS * qS) (cA * qA)
    rw [norm_mul, norm_mul] at k2
    have k3 := mul_le_mul_of_nonneg_right ncS hqS
    have k4 := mul_le_mul_of_nonneg_right ncA hqA
    have k5 := mul_le_mul_of_nonneg_left hQx (by positivity : 0 ≤ x / P)
    have k6 : x / P * (x * (P * Δ)) = x * x * Δ := by field_simp
    have k7 := mul_le_mul_of_nonneg_right hxx hΔ0
    linarith
  refine ⟨nR.trans (mul_le_mul_of_nonneg_right ?_ hS0), ?_,
    hQx.trans (mul_le_mul_of_nonneg_right ?_ hS0), nk.trans (mul_le_mul_of_nonneg_right ?_ hΔ0)⟩
  · have : 0 ≤ x * x * x := by positivity
    linarith
  · rw [HF.hW]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have k3 := mul_le_mul nk nF (norm_nonneg _) (by positivity)
    have k4 := mul_le_mul_of_nonneg_right hNx hS0
    have k5 : 0 ≤ x * x * x * (P * Δ) := by positivity
    linarith
  · have : 0 ≤ x * x * x := by positivity
    linarith
  · have : 0 ≤ x * x * x := by positivity
    linarith

end ThermoBlowup.CentralCol
