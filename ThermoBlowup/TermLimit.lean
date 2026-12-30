import ThermoBlowup.TermExterior

/-!
# Corollary `evo:terminal`: boundedness away from the origin and the terminal limit

* `exterior_bounded`: `T` is bounded on `[0, τ_∞) × {|X| ≥ r}` for every `r > 0`;
* `terminal_limit`: `T(τ, X)` converges as `τ ↑ τ_∞` for every `X ≠ 0`.
-/

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.Terminal

namespace TCtx

variable {ν : ℝ} {ρ : ℕ} {C : CutsData} {χ : ℝ → ℝ} {M₀ Nδ Nn : PosPoly}
  {Cstar S0 Ccap Fs : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ} {τinf : ℝ} {y : ChartTraj}

section

variable (H : TCtx ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap Fs F₀ T₀ F T τinf y)
include H

lemma Fs0 : 0 ≤ Fs :=
  (H.nnF _ (H.τmem le_rfl) 0).1.trans (H.nnF _ (H.τmem le_rfl) 0).2

lemma B_tendsto : Tendsto (tB ρ y.β y.K) atTop atTop := by
  have h1 : ∀ s ≥ 1, tB ρ y.β y.K 1 + (s - 1) ≤ tB ρ y.β y.K s := by
    intro s hs
    have hmono : MonotoneOn (fun t => tB ρ y.β y.K t - t) (Ici 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
      · exact (H.ch.cont_B.mono (Ici_subset_Ici.mpr zero_le_one)).sub continuousOn_id
      · intro t ht
        rw [interior_Ici] at ht
        exact ((H.ch.hasDerivAt_B (zero_lt_one.trans ht)).fun_sub
          (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have h0 : (0 : ℝ) < t := zero_lt_one.trans ht
        rw [((H.ch.hasDerivAt_B h0).fun_sub (hasDerivAt_id' t)).deriv]
        linarith [H.ch.dB_ge h0.le, H.ch.a1 h0.le]
    have := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
    simp only at this
    linarith
  rw [tendsto_atTop]
  intro M
  filter_upwards [eventually_ge_atTop (max 1 (M - tB ρ y.β y.K 1 + 1))] with s hs
  have h2 := h1 s ((le_max_left _ _).trans hs)
  have h3 := (le_max_right (1 : ℝ) (M - tB ρ y.β y.K 1 + 1)).trans hs
  linarith

lemma beta_tendsto : Tendsto y.β atTop atTop := H.ch.ch.tendsto_beta

lemma late {P : ℝ → Prop} (hP : ∀ᶠ β in atTop, P β) : ∃ σ : ℝ, 0 < σ ∧ ∀ s ≥ σ, P (y.β s) := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (H.beta_tendsto.eventually hP)
  exact ⟨max S 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun s hs =>
    hS s ((le_max_left _ _).trans hs)⟩

/-- The exterior source: `λ²S ≤ 2F_*e^{L + tT^ρ}` where `T ≤ tT`. -/
lemma ext_src {s Y : ℝ} (hs : 0 ≤ s) (hT : T (y.τ s) Y ≤ tT ρ y.β y.K s) :
    (y.state s).A * Real.exp (tL ρ y.β y.K s) *
      (F (y.τ s) Y * expPow ρ (T (y.τ s) Y)) ≤
      2 * Fs * Real.exp (tL ρ y.β y.K s + tT ρ y.β y.K s ^ ρ) := by
  have h1 := H.nnF _ (H.τmem hs) Y
  have h2 := H.nnT _ (H.τmem hs) Y
  have h3 : expPow ρ (T (y.τ s) Y) ≤ Real.exp (tT ρ y.β y.K s ^ ρ) :=
    Real.exp_le_exp.mpr (pow_le_pow_left₀ h2 hT ρ)
  have hA : (y.state s).A ≤ 2 := (H.ch.ch.A_bounds s hs).2
  have h4 : F (y.τ s) Y * expPow ρ (T (y.τ s) Y) ≤ Fs * Real.exp (tT ρ y.β y.K s ^ ρ) :=
    mul_le_mul h1.2 h3 (expPow_pos _ _).le H.Fs0
  have h5 : (y.state s).A * Real.exp (tL ρ y.β y.K s) ≤ 2 * Real.exp (tL ρ y.β y.K s) :=
    mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
  have h6 := mul_le_mul h5 h4 (mul_nonneg h1.1 (expPow_pos _ _).le) (by positivity)
  refine h6.trans (le_of_eq ?_)
  rw [Real.exp_add]; ring

/-- The exterior budget as a function of the chart time. -/
lemma E2_spec {X₀ σ : ℝ} (hσ : 0 ≤ σ) (hst : ∀ s ≥ σ, StatX ν ρ C M₀ Nδ X₀ (y.β s)) :
    ∀ s > σ, HasDerivAt (fun t => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ)))))
        (deriv (fun t => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ))))) s) s ∧
      2 * Fs * Real.exp (tL ρ y.β y.K s + tT ρ y.β y.K s ^ ρ) ≤
        -deriv (fun t => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ))))) s := by
  intro s hs
  have hs0 : 0 < s := lt_of_le_of_lt hσ hs
  have h1 := hst s hs.le
  obtain ⟨E', h2, h3⟩ := H.ch.ext_budget H.Fs0 hs0 (H.good hs0.le h1)
    (h1.big _ (H.Kmem hs0.le).1 (H.Kmem hs0.le).2).2.2.1
  rw [h2.deriv]
  exact ⟨h2, h3⟩

lemma slice {a : ℝ} (ha : a ∈ Ico 0 τinf) : Continuous (T a) ∧ ∃ M, ∀ Y, |T a Y| ≤ M := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (H.τlim.eventually (lt_mem_nhds ha.2))
  have h1 : a < y.τ (max S 1 + 1) := hS _ (by linarith [le_max_left S 1])
  have hsol := H.sol (max S 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have ha' : a ∈ Ico 0 (y.τ (max S 1 + 1)) := ⟨ha.1, h1⟩
  refine ⟨DuhamelHyp.slice hsol.cont_T ha', ?_⟩
  obtain ⟨M, hM⟩ := hsol.bounded a ha'
  exact ⟨M, fun Y => (hM a ⟨ha.1, le_rfl⟩ Y).2⟩

/-- The source part of the Duhamel formula from the chart time `σ` at `|X| ≥ r`, with the exterior
budget. -/
theorem src_ext : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {r σ X t hh : ℝ}, 0 < r → 0 ≤ σ → r ≤ |X| →
    (∀ s ≥ σ, StatX ν ρ C M₀ Nδ (r / 2) (y.β s)) →
    (∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s) →
    τinf - y.τ σ ≤ hh → t ∈ Ioo (y.τ σ) τinf →
    0 ≤ T t X - (∫ Y, heatKernel (t - y.τ σ) (X - Y) * T (y.τ σ) Y) ∧
    T t X - (∫ Y, heatKernel (t - y.τ σ) (X - Y) * T (y.τ σ) Y) ≤
      8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K σ / (4 * (ρ : ℝ)))) +
        farK r hh * (Fs * (4 * (r / 2) + C₂ * hh / (r / 2))) := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := fuel_cut_budget
  refine ⟨C₂, hC₂0, ?_⟩
  intro r σ X t hh hr hσ hX hst hext hhh ht
  have hE2 := H.E2_spec hσ hst
  have hρ0 : (0 : ℝ) < ρ := by linarith [H.ch.rho2]
  refine H.ch.source_after hC₂0 hC₂ H.ν0.le H.hν.2 H.τlim H.τ0 H.sol H.nnF hσ hr hX hhh
    (E := fun t => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K t / (4 * (ρ : ℝ))))) ?_
    (fun s hs => (hE2 s hs).1) (fun s _ => ?_) (fun s hs Y hY => ?_) ht
  · exact continuousOn_const.mul
      (((H.ch.cont_B.mono (Ici_subset_Ici.mpr hσ)).div_const _).neg.rexp)
  · have := H.Fs0; positivity
  · have hs0 : 0 ≤ s := hσ.trans (le_of_lt hs)
    exact (H.ext_src hs0 (H.le_tT (by positivity) hext hs0 (hst s (le_of_lt hs)) hY)).trans
      (hE2 s hs).2

/-- **Corollary `evo:terminal`, first part.** `T` is bounded on `[0, τ_∞) × {|X| ≥ r}`. -/
theorem exterior_bounded (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s)
    {r : ℝ} (hr : 0 < r) :
    ∃ M : ℝ, ∀ t ∈ Ico 0 τinf, ∀ X : ℝ, r ≤ |X| → |T t X| ≤ M := by
  obtain ⟨C₂, hC₂0, hsrc⟩ := H.src_ext
  obtain ⟨σ, hσ, hst⟩ := H.late (ev_statX H.hν H.hρ C M₀ Nδ (by positivity : (0 : ℝ) < r / 2))
  have hsol := H.sol σ hσ
  have hmem : y.τ σ ∈ Ico 0 (y.τ (σ + 1)) :=
    ⟨(H.τmem hσ.le).1, H.ch.tau_mono hσ.le (by linarith)⟩
  obtain ⟨M, hM⟩ := hsol.bounded _ hmem
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM _ ⟨hmem.1, le_rfl⟩ 0).2
  have hg : Continuous (T (y.τ σ)) := (H.slice (H.τmem hσ.le)).1
  obtain ⟨N, hN⟩ : ∃ N, N = 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K σ / (4 * (ρ : ℝ)))) +
        farK r τinf * (Fs * (4 * (r / 2) + C₂ * τinf / (r / 2))) := ⟨_, rfl⟩
  have hτi : 0 < τinf := lt_of_le_of_lt (H.τmem le_rfl).1 (H.τmem le_rfl).2
  have hN0 : 0 ≤ N := by
    rw [hN]
    have h1 := H.Fs0
    have h2 := farK_nonneg hr τinf
    positivity
  refine ⟨M + N, fun t ht X hX => ?_⟩
  rcases le_or_gt t (y.τ σ) with h1 | h1
  · linarith [(hM t ⟨ht.1, h1⟩ X).2]
  · have h2 := hsrc (hh := τinf) hr hσ.le hX hst hext (by linarith [(H.τmem hσ.le).1]) ⟨h1, ht.2⟩
    rw [← hN] at h2
    have h3 := abs_heatConv_le (by linarith : 0 < t - y.τ σ) hg.aestronglyMeasurable
      (fun Y => (hM _ ⟨hmem.1, le_rfl⟩ Y).2) X
    have h4 := abs_le.mp h3
    rw [abs_le]
    constructor <;> linarith [h4.1, h4.2, h2.1, h2.2]

/-- **Corollary `evo:terminal`, the terminal limit.** `T(τ, X)` converges as `τ ↑ τ_∞` for
`X ≠ 0`. -/
theorem terminal_limit (hext : ∀ s ≥ 0, ∀ X, 2 * C.R ≤ |X| → T (y.τ s) X ≤ tT ρ y.β y.K s)
    {X : ℝ} (hX : X ≠ 0) : ∃ L, Tendsto (fun t => T t X) (𝓝[<] τinf) (𝓝 L) := by
  obtain ⟨C₂, hC₂0, hsrc⟩ := H.src_ext
  have hr : 0 < |X| := abs_pos.mpr hX
  have hρ0 : (0 : ℝ) < ρ := by linarith [H.ch.rho2]
  have hτi : 0 < τinf := lt_of_le_of_lt (H.τmem le_rfl).1 (H.τmem le_rfl).2
  refine exists_limit_of_duhamel (fun a ha => H.slice ha) fun ε hε => ?_
  -- the exterior budget and the far factor tend to zero
  have h1 : Tendsto (fun s => 8 * ρ * Fs * Real.exp (-(tB ρ y.β y.K s / (4 * (ρ : ℝ))))) atTop
      (𝓝 0) := by
    have h2 : Tendsto (fun s => tB ρ y.β y.K s / (4 * (ρ : ℝ))) atTop atTop :=
      H.B_tendsto.atTop_div_const (by positivity)
    have h3 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul (8 * ρ * Fs)
    simpa using h3
  have h4 : Tendsto (fun s => farK |X| (τinf - y.τ s) *
      (Fs * (4 * (|X| / 2) + C₂ * τinf / (|X| / 2)))) atTop (𝓝 0) := by
    have h5 : Tendsto (fun s => τinf - y.τ s) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have := H.τlim.const_sub τinf; simpa using this
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
        exact mem_Ioi.mpr (by linarith [(H.τmem hs).2])
    have h6 := ((tendsto_exp_neg_div (half_pos hr)).comp h5).const_mul (1 / (|X| / 2))
    have h7 := h6.mul_const (Fs * (4 * (|X| / 2) + C₂ * τinf / (|X| / 2)))
    rw [mul_zero, zero_mul] at h7
    refine h7.congr fun s => ?_
    simp only [Function.comp_apply]
    unfold farK
    rw [neg_div]
  obtain ⟨σ₀, hσ₀, hst⟩ := H.late (ev_statX H.hν H.hρ C M₀ Nδ (by positivity : (0 : ℝ) < |X| / 2))
  obtain ⟨σ, hσ1, hσ2, hσ3⟩ := ((eventually_ge_atTop σ₀).and
    ((h1.eventually (gt_mem_nhds (half_pos hε))).and
      (h4.eventually (gt_mem_nhds (half_pos hε))))).exists
  have hσ : 0 ≤ σ := hσ₀.le.trans hσ1
  refine ⟨y.τ σ, H.τmem hσ, fun t ht => ?_⟩
  have h8 := hsrc (hh := τinf - y.τ σ) hr hσ le_rfl (fun s hs => hst s (hσ1.trans hs)) hext le_rfl ht
  rw [abs_of_nonneg h8.1]
  refine h8.2.trans ?_
  have h9 : farK |X| (τinf - y.τ σ) * (Fs * (4 * (|X| / 2) + C₂ * (τinf - y.τ σ) / (|X| / 2))) ≤
      farK |X| (τinf - y.τ σ) * (Fs * (4 * (|X| / 2) + C₂ * τinf / (|X| / 2))) := by
    apply mul_le_mul_of_nonneg_left _ (farK_nonneg hr _)
    apply mul_le_mul_of_nonneg_left _ H.Fs0
    have : C₂ * (τinf - y.τ σ) / (|X| / 2) ≤ C₂ * τinf / (|X| / 2) := by
      apply div_le_div_of_nonneg_right _ (half_pos hr).le
      exact mul_le_mul_of_nonneg_left (by linarith [(H.τmem hσ).1]) hC₂0
    linarith
  linarith

end

end TCtx

end ThermoBlowup.Terminal
