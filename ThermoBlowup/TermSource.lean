import ThermoBlowup.TermChart

/-!
# Corollary `evo:terminal`: the heat produced after a chart time

Along a global chart trajectory of a classical solution which exists on `[0, τ_∞)`:

* `exists_chart_time`: every physical time in `(τ(σ), τ_∞)` is `τ(s)` for some `s > σ`;
* `source_after`: if `λ²S(τ(s), Y) ≤ -E'(s)` for `s > σ`, `|Y| ≥ r/2`, then for `|X| ≥ r` and all
  later times the source part of the Duhamel formula is at most
  `E(σ) + (2/r)e^{-r²/(32h)}F_*(2r + 2C₂h/r)`, `h ≥ τ_∞ - τ(σ)`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Terminal

namespace TChart

variable {ρ : ℕ} {β K A a μ τ : ℝ → ℝ} {K₀ : ℝ} {ν : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}

section

variable (h : TChart ρ β K A a μ τ K₀)
include h

lemma tau_lt {τinf s : ℝ} (hτ : Tendsto τ atTop (𝓝 τinf)) (hs : 0 ≤ s) : τ s < τinf := by
  obtain ⟨τ', h1, h2⟩ := h.ch.tendsto_tau
  rw [tendsto_nhds_unique hτ h1]
  exact h2 s hs

lemma tau_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) : τ s < τ t :=
  h.ch.strictMonoOn_tau (mem_Ici.mpr hs) (mem_Ici.mpr (hs.trans hst.le)) hst

/-- Every physical time in `(τ(σ), τ_∞)` is reached at a chart time `> σ`. -/
lemma exists_chart_time {τinf σ t : ℝ} (hτ : Tendsto τ atTop (𝓝 τinf)) (hσ : 0 ≤ σ)
    (ht : t ∈ Ioo (τ σ) τinf) : ∃ s, σ < s ∧ τ s = t := by
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hτ.eventually (lt_mem_nhds ht.2))
  set s₂ := max S σ with hs₂
  have h1 : t < τ s₂ := hS s₂ (le_max_left _ _)
  have h2 : ContinuousOn τ (Icc σ s₂) := h.ch.cont_τ.mono fun x hx => hσ.trans hx.1
  obtain ⟨s, hs, hst⟩ := intermediate_value_Icc (le_max_right S σ) h2 ⟨ht.1.le, h1.le⟩
  refine ⟨s, lt_of_le_of_ne hs.1 ?_, hst⟩
  intro heq
  rw [← heq] at hst
  exact ht.1.ne hst

/-- **The heat produced after the chart time `σ`** (see the module docstring). -/
theorem source_after {C₂ : ℝ} (hC₂0 : 0 ≤ C₂)
    (hC₂ : ∀ {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν g F₀ T₀ τmax F T → 0 ≤ ν → ν ≤ 1 → Continuous g →
      ∀ {Fs : ℝ}, (∀ τ ∈ Ico 0 τmax, ∀ X, 0 ≤ F τ X ∧ F τ X ≤ Fs) →
      ∀ {R a t : ℝ}, 0 < R → 0 ≤ a → a ≤ t → t < τmax →
        ∫ s in a..t, (∫ y, cutoffR R y * (F s y * g (T s y))) ≤
          Fs * (4 * R + C₂ * (t - a) / R))
    (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) {τinf Fs : ℝ} (hτ : Tendsto τ atTop (𝓝 τinf)) (hτ0 : τ 0 = 0)
    (hsol : ∀ s > 0, IsClassicalSolution ν (expPow ρ) F₀ T₀ (τ (s + 1)) F T)
    (hF : ∀ t ∈ Ico 0 τinf, ∀ X, 0 ≤ F t X ∧ F t X ≤ Fs)
    {σ r hh X : ℝ} (hσ : 0 ≤ σ) (hr : 0 < r) (hX : r ≤ |X|) (hhh : τinf - τ σ ≤ hh)
    {E E' : ℝ → ℝ} (hEc : ContinuousOn E (Ici σ)) (hEd : ∀ s > σ, HasDerivAt E (E' s) s)
    (hE0 : ∀ s ≥ σ, 0 ≤ E s)
    (hNE : ∀ s > σ, ∀ Y, r / 2 ≤ |Y| →
      A s * Real.exp (tL ρ β K s) * (F (τ s) Y * expPow ρ (T (τ s) Y)) ≤ -E' s)
    {t : ℝ} (ht : t ∈ Ioo (τ σ) τinf) :
    0 ≤ T t X - (∫ Y, heatKernel (t - τ σ) (X - Y) * T (τ σ) Y) ∧
    T t X - (∫ Y, heatKernel (t - τ σ) (X - Y) * T (τ σ) Y) ≤
      E σ + farK r hh * (Fs * (4 * (r / 2) + C₂ * hh / (r / 2))) := by
  obtain ⟨s₂, hσs, hs₂⟩ := h.exists_chart_time hτ hσ ht
  have hs₂0 : 0 < s₂ := lt_of_le_of_lt hσ hσs
  have hsol₂ := hsol s₂ hs₂0
  have hτm : τ s₂ < τ (s₂ + 1) := h.tau_mono hs₂0.le (by linarith)
  have hlt : τ (s₂ + 1) < τinf := h.tau_lt hτ (by linarith)
  have hτσ0 : 0 ≤ τ σ := by
    rw [← hτ0]
    exact h.ch.strictMonoOn_tau.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hσ) hσ
  have hFs : ∀ t ∈ Ico 0 (τ (s₂ + 1)), ∀ X, 0 ≤ F t X ∧ F t X ≤ Fs := fun t ht X =>
    hF t ⟨ht.1, ht.2.trans hlt⟩ X
  have hFs0 : 0 ≤ Fs := (hFs (τ σ) ⟨hτσ0, (h.tau_mono hσ hσs).trans hτm⟩ 0).1.trans
    (hFs (τ σ) ⟨hτσ0, (h.tau_mono hσ hσs).trans hτm⟩ 0).2
  have hg : Continuous (expPow ρ) := by unfold expPow; fun_prop
  have hS0 : ∀ t ∈ Ico 0 (τ (s₂ + 1)), ∀ Y, 0 ≤ F t Y * expPow ρ (T t Y) := fun t ht Y =>
    mul_nonneg (hFs t ht Y).1 (expPow_pos _ _).le
  have hat : τ σ < τ s₂ := h.tau_mono hσ hσs
  have hduh := hsol₂.temperature_duhamel_from hg hτσ0 hat hτm X
  have hlag : τ s₂ - τ σ ≤ hh := by rw [hs₂]; linarith [ht.2]
  have hr2 : 0 < r / 2 := by positivity
  have hm : ∫ s in (τ σ)..(τ s₂), (∫ Y, cutoffR (r / 2) Y * (F s Y * expPow ρ (T s Y))) ≤
      Fs * (4 * (r / 2) + C₂ * hh / (r / 2)) := by
    refine (hC₂ hsol₂ hν0 hν1 hg hFs hr2 hτσ0 hat.le hτm).trans ?_
    apply mul_le_mul_of_nonneg_left _ hFs0
    have h1 : C₂ * (τ s₂ - τ σ) / (r / 2) ≤ C₂ * hh / (r / 2) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlag hC₂0) hr2.le
    linarith
  have hΛ : ∀ s ∈ Ioo σ s₂, 0 < A s * Real.exp (tL ρ β K s) := fun s hs =>
    mul_pos (h.A0 (hσ.trans hs.1.le)) (Real.exp_pos _)
  have hsrc := source_chart_bound (X := X) (r := r) (h := hh)
    (m := Fs * (4 * (r / 2) + C₂ * hh / (r / 2))) hsol₂ hg hS0
    (τc := τ) (Λ := fun s => A s * Real.exp (tL ρ β K s)) (E := E) (E' := E')
    (N := fun s => -E' s / (A s * Real.exp (tL ρ β K s))) hσs
    (h.ch.cont_τ.mono fun x hx => hσ.trans hx.1)
    (fun s hs => h.hasDerivAt_tau (lt_of_le_of_lt hσ hs.1)) hΛ
    (hEc.mono fun x hx => hx.1) (fun s hs => hEd s hs.1)
    (fun s hs Y hY => by
      rw [le_div_iff₀ (hΛ s hs)]
      have := hNE s hs.1 Y hY
      linarith)
    (fun s hs => by rw [div_mul_cancel₀ _ (hΛ s hs).ne']) hτσ0 hτm hr hX hlag hm
  rw [hs₂] at hduh hsrc
  rw [hduh, add_sub_cancel_left]
  constructor
  · refine intervalIntegral.integral_nonneg ht.1.le fun s hs => integral_nonneg fun Y => ?_
    refine mul_nonneg (heatKernel_nonneg _ _) (hS0 s ⟨hτσ0.trans hs.1, ?_⟩ Y)
    exact lt_of_le_of_lt hs.2 (by rw [← hs₂]; exact hτm)
  · have := hE0 s₂ hσs.le
    linarith

end

end TChart

end ThermoBlowup.Terminal
