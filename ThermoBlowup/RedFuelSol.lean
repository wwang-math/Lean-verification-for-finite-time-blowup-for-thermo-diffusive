/-
Copyright (c) 2026. All rights reserved.

# The classical fuel and thermal resolvent solutions at the cold cut (`lowv4:reduction`)

For a continuous source `g` (as an element of `X = L²((0,∞), e^{-ax²/2})`), the Hermite
resolvent solutions `u = Φ_z g` of `(z - T)u = g`, `T = ν∂² - ax∂ + μ - E`, and `φ = Γ_w F` of
`(w - 𝒜₁)φ = F` have continuous `C²` representatives on `(0, ∞)` with the Neumann condition at
`0`, solving `νu'' = axu' + (z - μ + E)u - g` and `φ'' = axφ' + wφ - F` (`fuel_sol_classical`,
`therm_sol_classical`). The free even solutions `H_d = e^{ax²/(2d)}M` (with `M` the even series
solution of `dM'' + axM' = λM`) are explicit (`freeH`), and on a cold interval where the source
vanishes and `0 ≤ E ≤ ε`, the cold Robin condition of `cold_robin` holds with the *free*
logarithmic derivative (`fuel_cold_robin`, `therm_cold_robin`).
-/
import ThermoBlowup.CoupledRank
import ThermoBlowup.FuelClassical
import ThermoBlowup.RedCone
import ThermoBlowup.RedIdeal

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup

section FreeH

/-- The free even solution `H = e^{ax²/(2d)}M` of `dH'' - axH' = (λ + a)H`, `M = serSol d a 0 λ`. -/
noncomputable def freeH (d a : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (a * x ^ 2 / (2 * d)) : ℂ) * serSol d a 0 lam x

/-- Its derivative `H' = e^{ax²/(2d)}(M' + (ax/d)M)`. -/
noncomputable def freeH1 (d a : ℝ) (lam : ℂ) (x : ℝ) : ℂ :=
  (Real.exp (a * x ^ 2 / (2 * d)) : ℂ) *
    (serSol1 d a 0 lam x + ((a * x / d : ℝ) : ℂ) * serSol d a 0 lam x)

lemma hasDerivAt_gaussExp (d a x : ℝ) (hd : 0 < d) :
    HasDerivAt (fun t => (Real.exp (a * t ^ 2 / (2 * d)) : ℂ))
      ((Real.exp (a * x ^ 2 / (2 * d)) * (a * x / d) : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2 / (2 * d)) (a * x / d) x := by
    have := ((hasDerivAt_pow 2 x).const_mul a).div_const (2 * d)
    convert this using 1
    field_simp
    ring
  exact h1.exp.ofReal_comp

lemma freeH_hasDerivAt {d : ℝ} (hd : 0 < d) (a : ℝ) (lam : ℂ) (x : ℝ) :
    HasDerivAt (freeH d a lam) (freeH1 d a lam x) x := by
  have := (hasDerivAt_gaussExp d a x hd).mul (serSol_hasDerivAt hd a (p := 0) (by norm_num) lam x)
  refine this.congr_deriv ?_
  unfold freeH1
  push_cast
  ring

lemma freeH1_hasDerivAt {d : ℝ} (hd : 0 < d) (a : ℝ) (lam : ℂ) (x : ℝ) :
    HasDerivAt (freeH1 d a lam)
      ((d : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * freeH1 d a lam x + (lam + a + ((0 : ℝ) : ℂ)) *
        freeH d a lam x)) x := by
  have hlin : HasDerivAt (fun t => ((a * t / d : ℝ) : ℂ)) ((a / d : ℝ) : ℂ) x := by
    have : HasDerivAt (fun t : ℝ => a * t / d) (a / d) x := by
      simpa using ((hasDerivAt_id x).const_mul a).div_const d
    exact this.ofReal_comp
  have hM := serSol_hasDerivAt hd a (p := 0) (by norm_num) lam x
  have hM1 := serSol1_hasDerivAt hd a (p := 0) (by norm_num) lam x
  have := (hasDerivAt_gaussExp d a x hd).mul (hM1.add (hlin.mul hM))
  refine this.congr_deriv ?_
  have hode := serSol_ode hd a (p := 0) (by norm_num) lam x
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have h2 : serSol2 d a 0 lam x = (lam * serSol d a 0 lam x - ((a * x : ℝ) : ℂ) * serSol1 d a 0 lam x) / d := by
    rw [← hode]; field_simp; ring
  unfold freeH freeH1
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [h2]
  push_cast
  field_simp
  ring

lemma freeH_zero (d a : ℝ) (lam : ℂ) : freeH d a lam 0 = 1 := by
  simp [freeH, serSol_even_zero]

lemma freeH1_zero (d a : ℝ) (lam : ℂ) : freeH1 d a lam 0 = 0 := by
  simp [freeH1, serSol1_even_zero]

lemma continuous_freeH {d : ℝ} (hd : 0 < d) (a : ℝ) (lam : ℂ) : Continuous (freeH d a lam) :=
  continuous_iff_continuousAt.mpr fun x => (freeH_hasDerivAt hd a lam x).continuousAt

lemma continuous_freeH1 {d : ℝ} (hd : 0 < d) (a : ℝ) (lam : ℂ) : Continuous (freeH1 d a lam) :=
  continuous_iff_continuousAt.mpr fun x => (freeH1_hasDerivAt hd a lam x).continuousAt

/-- `H'/H = M'/M + ax/d`. -/
lemma freeH1_div_freeH {d a : ℝ} (hd : 0 < d) {lam : ℂ} {x : ℝ} (hM : serSol d a 0 lam x ≠ 0) :
    freeH1 d a lam x / freeH d a lam x =
      serSol1 d a 0 lam x / serSol d a 0 lam x + ((a * x / d : ℝ) : ℂ) := by
  unfold freeH freeH1
  have he : (Real.exp (a * x ^ 2 / (2 * d)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  field_simp

end FreeH

section Classical

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The fuel resolvent solution is classical**: if `zu - Tu = G` with `G = g` a.e., `g`
continuous on `[0, ∞)`, then the representative solves `νu'' = axu' + (z - μ + E)u - g`. -/
theorem fuel_sol_classical (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (u : ouDomain ha)
    {z : ℂ} {G : 𝓗} {g : ℝ → ℂ} (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha u) ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ouRepD ha u x +
      (z - μ + E x) * ouRep ha (u : 𝓗) x - g x)) x := by
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hTu : commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u = z • (u : 𝓗) - G := by
    rw [← hu]; simp [commonLin]
  set f : ℝ → ℂ := fun t => z * ouRep ha (u : 𝓗) t - g t with hf
  have hfc : ContinuousOn f (Ici 0) := (continuousOn_const.mul hrep.1).sub hg
  have hae : (commonOp ha hν1 hν2 Vm.f Vm.meas Vm.K0 Vm.bound u : ℝ → ℂ) =ᵐ[ouMeasure a] f := by
    rw [hTu]
    filter_upwards [Lp.coeFn_sub (z • (u : 𝓗)) G, Lp.coeFn_smul z (u : 𝓗), hrep.2.1, hGg]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have := commonOp_classical_ae ha hν1 hν2 Vm.meas Vm.K0 Vm.bound hVc u hfc hae hx
  refine this.congr_deriv ?_
  simp only [hf, hVm]
  push_cast
  ring

/-- **The thermal resolvent solution is classical**: if `wφ - 𝒜₁φ = F` with `F = f` a.e., `f`
continuous, then `φ'' = axφ' + wφ - f`. -/
theorem therm_sol_classical (ha : 0 < a) (u : ouDomain ha) {w : ℂ} {F : 𝓗} {f : ℝ → ℂ}
    (hu : w • (u : 𝓗) - ouGenLin ha u = F) (hf : ContinuousOn f (Ici 0))
    (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha u) (((a * x : ℝ) : ℂ) * ouRepD ha u x +
      (w * ouRep ha (u : 𝓗) x - f x)) x := by
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have hAu : ouGen ha u = w • (u : 𝓗) - F := by
    rw [← hu]; simp [ouGenLin]
  set g : ℝ → ℂ := fun t => w * ouRep ha (u : 𝓗) t - f t with hgdef
  have hgc : ContinuousOn g (Ici 0) := (continuousOn_const.mul hrep.1).sub hf
  have hae : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g := by
    rw [hAu]
    filter_upwards [Lp.coeFn_sub (w • (u : 𝓗)) F, Lp.coeFn_smul w (u : 𝓗), hrep.2.1, hFf]
      with t h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  exact ouGen_classical ha u hgc hae hx

/-- The free fuel solution in the form of `cold_robin` (`λ = z - μ`, `M = serSol ν a 0 (z-a-μ)`). -/
lemma freeH_cold_form {ν a : ℝ} (hν : 0 < ν) (lam : ℂ) (x : ℝ) :
    HasDerivAt (freeH1 ν a (lam - a))
      ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * freeH1 ν a (lam - a) x +
        (lam + ((0 : ℝ) : ℂ)) * freeH ν a (lam - a) x)) x := by
  have := freeH1_hasDerivAt hν a (lam - a) x
  refine this.congr_deriv ?_
  push_cast
  ring

/-- **The cold Robin condition for the fuel resolvent solution**: if the source vanishes on
`[0, x_c]`, `0 ≤ E ≤ ε` there and `Re(z - μ) > 0`, then the free solution `H_ν` has no zero at
`x_c` and `|u'(x_c) - (H_ν'/H_ν)(x_c)u(x_c)| ≤ ν⁻¹x_c e^{ax_c²/(2ν)}ε|u(x_c)|`. -/
theorem fuel_cold_robin (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {Vm : Mult} {μ : ℝ}
    {E : ℝ → ℝ} (hVm : ∀ x, Vm.f x = μ - E x) (hVc : Continuous Vm.f) (hEc : Continuous E)
    (u : ouDomain ha) {z : ℂ} {G : 𝓗} {g : ℝ → ℂ}
    (hu : z • (u : 𝓗) - commonLin ha hν1 hν2 Vm u = G)
    (hg : ContinuousOn g (Ici 0)) (hGg : (G : ℝ → ℂ) =ᵐ[ouMeasure a] g)
    {xc ε : ℝ} (hxc : 0 ≤ xc) (hg0 : ∀ x ∈ Icc 0 xc, g x = 0)
    (hE0 : ∀ x ∈ Icc 0 xc, 0 ≤ E x) (hEε : ∀ x ∈ Icc 0 xc, E x ≤ ε) (hre : 0 < (z - μ).re) :
    freeH ν a (z - μ - a) xc ≠ 0 ∧
      ‖ouRepD ha u xc - freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc *
        ouRep ha (u : 𝓗) xc‖ ≤
        ν⁻¹ * xc * Real.exp (a * xc ^ 2 / (2 * ν)) * ε * ‖ouRep ha (u : 𝓗) xc‖ := by
  have hν : 0 < ν := by linarith
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  refine cold_robin (y := ouRep ha (u : 𝓗)) (y₁ := ouRepD ha u) (E := E) (lam := z - μ) hν ha.le
    hxc hre (fun x hx => hdom.2.2.1 x hx.1) ?_ (hrep.1.mono Icc_subset_Ici_self)
    (hdom.1.mono Icc_subset_Ici_self) hEc.continuousOn hE0 hEε hdom.2.1
    (fun x _ => freeH_hasDerivAt hν a _ x) (fun x _ => freeH_cold_form hν (z - μ) x)
    (continuous_freeH hν a _).continuousOn (continuous_freeH1 hν a _).continuousOn
    (freeH1_zero _ _ _) (by rw [freeH_zero]; exact one_ne_zero)
  intro x hx
  have h := fuel_sol_classical ha hν1 hν2 hVm hVc u hu hg hGg hx.1
  rw [hg0 x (Ioo_subset_Icc_self hx), sub_zero] at h
  refine h.congr_deriv ?_
  ring

/-- **The cold Robin condition for the thermal solution** (exact: no potential). -/
theorem therm_cold_robin (ha : 0 < a) (u : ouDomain ha) {w : ℂ} {F : 𝓗} {f : ℝ → ℂ}
    (hu : w • (u : 𝓗) - ouGenLin ha u = F) (hf : ContinuousOn f (Ici 0))
    (hFf : (F : ℝ → ℂ) =ᵐ[ouMeasure a] f) {xc : ℝ} (hxc : 0 ≤ xc)
    (hf0 : ∀ x ∈ Icc 0 xc, f x = 0) (hre : 0 < w.re) :
    freeH 1 a (w - a) xc ≠ 0 ∧
      ouRepD ha u xc = freeH1 1 a (w - a) xc / freeH 1 a (w - a) xc * ouRep ha (u : 𝓗) xc := by
  have hdom := ouRep_domain ha u
  have hform := mem_formDomain_of_ouDomain ha u
  have hrep := ouRep_spec ha hform
  have h := cold_robin (y := ouRep ha (u : 𝓗)) (y₁ := ouRepD ha u) (E := fun _ => (0 : ℝ))
    (lam := w) (ε := 0) one_pos ha.le hxc hre (fun x hx => hdom.2.2.1 x hx.1) ?_
    (hrep.1.mono Icc_subset_Ici_self) (hdom.1.mono Icc_subset_Ici_self) continuousOn_const
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) hdom.2.1
    (fun x _ => freeH_hasDerivAt one_pos a _ x) (fun x _ => freeH_cold_form one_pos w x)
    (continuous_freeH one_pos a _).continuousOn (continuous_freeH1 one_pos a _).continuousOn
    (freeH1_zero _ _ _) (by rw [freeH_zero]; exact one_ne_zero)
  · refine ⟨h.1, ?_⟩
    have h2 := h.2
    simp only [mul_zero, zero_mul] at h2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h2)
  · intro x hx
    have h := therm_sol_classical ha u hu hf hFf hx.1
    rw [hf0 x (Ioo_subset_Icc_self hx), sub_zero] at h
    refine h.congr_deriv ?_
    push_cast
    ring

end Classical

end ThermoBlowup
