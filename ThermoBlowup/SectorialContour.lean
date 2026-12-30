/-
# Sectorial contours, ray-homotopy invariance, and scalar Cauchy integrals

Geometry of the closed sector `sector ω θ = {z : z ≠ ω ∧ |arg (z - ω)| ≤ θ}` for
`π / 2 < θ < π`, the two-ray contour integral
`sectorContourInt v α f = ∫₀^∞ (-α + i) • f(v + u(-α + i)) du - ∫₀^∞ (-α - i) • f(v + u(-α - i)) du`,
Banach-valued homotopy invariance across admissible rays, and the scalar Bromwich/Cauchy
integrals `(2πi)⁻¹ ∫_Γ e^{tz} (z - w)⁻¹ dz`.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Sectorial

/-! ## 1. Sector geometry and ray parametrizations -/

/-- The closed sector `{z : ℂ | z ≠ ω ∧ |arg (z - ω)| ≤ θ}` of half-angle `θ` at vertex `ω`. -/
def sector (ω θ : ℝ) : Set ℂ :=
  {z : ℂ | z ≠ (ω : ℂ) ∧ |Complex.arg (z - (ω : ℂ))| ≤ θ}

/-- Positive cotangent slope `-cos θ / sin θ` of the boundary of `sector ω θ` for
`π / 2 < θ < π`. -/
noncomputable def sectorSlope (θ : ℝ) : ℝ :=
  -Real.cos θ / Real.sin θ

/-- Upper ray direction `-α + i`. -/
noncomputable def rayUp (α : ℝ) : ℂ :=
  (-α : ℂ) + I

/-- Lower ray direction `-α - i`. -/
noncomputable def rayDn (α : ℝ) : ℂ :=
  (-α : ℂ) - I

@[simp] lemma rayUp_re (α : ℝ) : (rayUp α).re = -α := by simp [rayUp]
@[simp] lemma rayUp_im (α : ℝ) : (rayUp α).im = 1 := by simp [rayUp]
@[simp] lemma rayDn_re (α : ℝ) : (rayDn α).re = -α := by simp [rayDn]
@[simp] lemma rayDn_im (α : ℝ) : (rayDn α).im = -1 := by simp [rayDn]

lemma rayUp_ne_zero (α : ℝ) : rayUp α ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp [rayUp] at this

lemma rayDn_ne_zero (α : ℝ) : rayDn α ≠ 0 := by
  intro h; have := congrArg Complex.im h; simp [rayDn] at this

lemma norm_rayUp (α : ℝ) : ‖rayUp α‖ = Real.sqrt (α ^ 2 + 1) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [rayUp, sq]

lemma norm_rayDn (α : ℝ) : ‖rayDn α‖ = Real.sqrt (α ^ 2 + 1) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [rayDn, sq]

lemma sectorSlope_pos {θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) : 0 < sectorSlope θ := by
  unfold sectorSlope
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h2
  have hcos : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith [Real.pi_pos])
  exact div_pos (neg_pos.mpr hcos) hsin

/-- For `π / 2 < θ < π`, `sector ω θ` is characterized linearly by
`z ≠ ω` and `-(sectorSlope θ) * |z.im| ≤ z.re - ω`. -/
lemma mem_sector_iff {ω θ : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) {z : ℂ} :
    z ∈ sector ω θ ↔ z ≠ (ω : ℂ) ∧ -(sectorSlope θ) * |z.im| ≤ z.re - ω := by
  unfold sector sectorSlope
  constructor
  · rintro ⟨hne, harg⟩
    refine ⟨hne, ?_⟩
    set w : ℂ := z - (ω : ℂ) with hw
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h2
    have hφ0 : 0 ≤ |w.arg| := abs_nonneg _
    have hφπ : |w.arg| ≤ π := Complex.abs_arg_le_pi w
    have hsin_sub : 0 ≤ Real.sin (θ - |w.arg|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr harg) (by linarith)
    have hcos_eq : Real.cos |w.arg| = w.re / ‖w‖ := by
      rw [Real.cos_abs, Complex.cos_arg hw_ne]
    have hsin_eq : Real.sin |w.arg| = |w.im| / ‖w‖ := by
      have h1' : |Real.sin w.arg| = Real.sin |w.arg| := by
        rcases le_or_gt 0 w.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (Complex.arg_le_pi w))]
        · rw [abs_of_neg h, Real.sin_neg, abs_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt h (Complex.neg_pi_lt_arg w))]
      rw [← h1', Complex.sin_arg, abs_div, abs_of_pos hnorm]
    rw [Real.sin_sub, hcos_eq, hsin_eq] at hsin_sub
    have hmul : 0 ≤ Real.sin θ * w.re - Real.cos θ * |w.im| := by
      have h' := mul_nonneg hsin_sub hnorm.le
      have heq : (Real.sin θ * (w.re / ‖w‖) - Real.cos θ * (|w.im| / ‖w‖)) * ‖w‖ =
          Real.sin θ * w.re - Real.cos θ * |w.im| := by
        field_simp [hnorm.ne']
      linarith
    have hwre : w.re = z.re - ω := by simp [hw]
    have hwim : w.im = z.im := by simp [hw]
    rw [hwre, hwim] at hmul
    rw [neg_div, neg_neg, div_mul_eq_mul_div, div_le_iff₀ hsinθ]
    linarith
  · rintro ⟨hne, hlin⟩
    refine ⟨hne, ?_⟩
    set w : ℂ := z - (ω : ℂ) with hw
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hne
    have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) h2
    have hcos_eq : Real.cos |w.arg| = w.re / ‖w‖ := by
      rw [Real.cos_abs, Complex.cos_arg hw_ne]
    have hsin_eq : Real.sin |w.arg| = |w.im| / ‖w‖ := by
      have h1' : |Real.sin w.arg| = Real.sin |w.arg| := by
        rcases le_or_gt 0 w.arg with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (Complex.arg_le_pi w))]
        · rw [abs_of_neg h, Real.sin_neg, abs_of_neg
            (Real.sin_neg_of_neg_of_neg_pi_lt h (Complex.neg_pi_lt_arg w))]
      rw [← h1', Complex.sin_arg, abs_div, abs_of_pos hnorm]
    have hwre : w.re = z.re - ω := by simp [hw]
    have hwim : w.im = z.im := by simp [hw]
    rw [neg_div, neg_neg, div_mul_eq_mul_div, div_le_iff₀ hsinθ] at hlin
    have hsin_sub : 0 ≤ Real.sin (θ - |w.arg|) := by
      rw [Real.sin_sub, hcos_eq, hsin_eq]
      have : Real.sin θ * (w.re / ‖w‖) - Real.cos θ * (|w.im| / ‖w‖) =
          (Real.sin θ * w.re - Real.cos θ * |w.im|) / ‖w‖ := by ring
      rw [this, hwre, hwim]
      exact div_nonneg (by linarith) hnorm.le
    by_contra hlt
    push Not at hlt
    have hneg : Real.sin (θ - |w.arg|) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith)
        (by linarith [Complex.abs_arg_le_pi w, Real.pi_pos])
    linarith

lemma rayPoint_mem_sector {ω θ a α u : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) (ha : ω < a)
    (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) (σ : ℝ) (hσ : |σ| = 1) :
    ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) ∈ sector ω θ := by
  rw [mem_sector_iff h1 h2]
  have hre : ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)).re = a - α * u := by
    simp; ring
  have him : ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)).im = σ * u := by
    simp; ring
  have habsim : |((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)).im| = u := by
    rw [him, abs_mul, hσ, one_mul, abs_of_nonneg hu]
  refine ⟨?_, ?_⟩
  · intro heq
    have hre0 := congrArg Complex.re heq
    have him0 := congrArg Complex.im heq
    rw [hre, Complex.ofReal_re] at hre0
    rw [him, Complex.ofReal_im] at him0
    have hu0 : u = 0 := by
      have := congrArg abs him0
      rw [abs_mul, hσ, one_mul, abs_of_nonneg hu, abs_zero] at this
      exact this
    rw [hu0, mul_zero, sub_zero] at hre0
    linarith
  · rw [hre, habsim]
    have : -(sectorSlope θ) * u ≤ -α * u := by nlinarith
    linarith

lemma rayUp_mem_sector {ω θ a α u : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) (ha : ω < a)
    (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) :
    ((a : ℂ) + (u : ℂ) * rayUp α) ∈ sector ω θ := by
  simpa [rayUp] using rayPoint_mem_sector h1 h2 ha hα hu 1 (by simp)

lemma rayDn_mem_sector {ω θ a α u : ℝ} (h1 : π / 2 < θ) (h2 : θ < π) (ha : ω < a)
    (hα : α ≤ sectorSlope θ) (hu : 0 ≤ u) :
    ((a : ℂ) + (u : ℂ) * rayDn α) ∈ sector ω θ := by
  have h := rayPoint_mem_sector h1 h2 ha hα hu (-1) (by simp)
  simpa [rayDn, sub_eq_add_neg] using h

/-- Uniform lower bound on the distance from a ray point to the vertex `ω`:
`(a - ω) + u ≤ (2 + α) * ‖a + u(-α ± i) - ω‖` and `a - ω ≤ (1 + α) * ‖...‖`. -/
lemma rayPoint_norm_sub_ge {ω a α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) (σ : ℝ) (hσ : |σ| = 1) :
    (a - ω) + u ≤ (2 + α) * ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := by
  set z : ℂ := ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)
  have hre : z.re = a - ω - α * u := by simp [z]; ring
  have him : |z.im| = u := by
    have : z.im = σ * u := by simp [z]; ring
    rw [this, abs_mul, hσ, one_mul, abs_of_nonneg hu]
  have h1 : a - ω - α * u ≤ ‖z‖ := by
    rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have h2 : u ≤ ‖z‖ := by
    rw [← him]; exact Complex.abs_im_le_norm z
  nlinarith

lemma rayPoint_norm_sub_ge_shift {ω a α u : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) (σ : ℝ) (hσ : |σ| = 1) :
    a - ω ≤ (1 + α) * ‖((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)‖ := by
  set z : ℂ := ((a : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - (ω : ℂ)
  have hre : z.re = a - ω - α * u := by simp [z]; ring
  have him : |z.im| = u := by
    have : z.im = σ * u := by simp [z]; ring
    rw [this, abs_mul, hσ, one_mul, abs_of_nonneg hu]
  have h1 : a - ω - α * u ≤ ‖z‖ := by
    rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have h2 : u ≤ ‖z‖ := by
    rw [← him]; exact Complex.abs_im_le_norm z
  nlinarith

/-- Uniform separation between two parallel sector contours with vertices `a₁ < a₂` and common
slope `α ≥ 0`. -/
lemma rayPoint_sep {a₁ a₂ α u v : ℝ} (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (σ₁ σ₂ : ℝ) (hσ₁ : |σ₁| = 1) (hσ₂ : |σ₂| = 1) :
    a₂ - a₁ ≤ (1 + α) * ‖((a₂ : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ₂ : ℂ) * I)) -
      ((a₁ : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ₁ : ℂ) * I))‖ := by
  set z : ℂ := ((a₂ : ℂ) + (v : ℂ) * ((-α : ℂ) + (σ₂ : ℂ) * I)) -
    ((a₁ : ℂ) + (u : ℂ) * ((-α : ℂ) + (σ₁ : ℂ) * I))
  have hre : z.re = (a₂ - a₁) - α * (v - u) := by simp [z]; ring
  have him : z.im = σ₂ * v - σ₁ * u := by simp [z]; ring
  have h1 : (a₂ - a₁) - α * (v - u) ≤ ‖z‖ := by
    rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm z)
  have h2 : v - u ≤ ‖z‖ := by
    have htri : |v| - |u| ≤ |σ₂ * v - σ₁ * u| := by
      have : |σ₂ * v| = |v| := by rw [abs_mul, hσ₂, one_mul]
      have : |σ₁ * u| = |u| := by rw [abs_mul, hσ₁, one_mul]
      linarith [abs_sub_abs_le_abs_sub (σ₂ * v) (σ₁ * u)]
    rw [abs_of_nonneg hv, abs_of_nonneg hu, ← him] at htri
    exact htri.trans (Complex.abs_im_le_norm z)
  nlinarith

/-! ## 2. The two-ray contour integral and basic linearity -/

section ContourDef

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The contour integral along the two-ray path `Γ(v, α)` oriented from `-∞` to `+∞` in the
imaginary direction (vertex `v : ℂ`, slope `α : ℝ`):
`∫₀^∞ (-α + i) • f(v + u(-α + i)) du - ∫₀^∞ (-α - i) • f(v + u(-α - i)) du`. -/
noncomputable def sectorContourInt (v : ℂ) (α : ℝ) (f : ℂ → F) : F :=
  (∫ u in Ioi (0 : ℝ), rayUp α • f (v + (u : ℂ) * rayUp α)) -
    (∫ u in Ioi (0 : ℝ), rayDn α • f (v + (u : ℂ) * rayDn α))

lemma sectorContourInt_zero (v : ℂ) (α : ℝ) :
    sectorContourInt v α (fun _ => (0 : F)) = 0 := by
  simp [sectorContourInt]

lemma sectorContourInt_smul (v : ℂ) (α : ℝ) (c : ℂ) (f : ℂ → F) :
    sectorContourInt v α (fun z => c • f z) = c • sectorContourInt v α f := by
  unfold sectorContourInt
  have h1 : (fun u : ℝ => rayUp α • (c • f (v + (u : ℂ) * rayUp α))) =
      fun u : ℝ => c • (rayUp α • f (v + (u : ℂ) * rayUp α)) := by
    funext u; rw [smul_comm]
  have h2 : (fun u : ℝ => rayDn α • (c • f (v + (u : ℂ) * rayDn α))) =
      fun u : ℝ => c • (rayDn α • f (v + (u : ℂ) * rayDn α)) := by
    funext u; rw [smul_comm]
  rw [h1, h2, MeasureTheory.integral_smul c, MeasureTheory.integral_smul c, smul_sub]

lemma sectorContourInt_add {v : ℂ} {α : ℝ} {f g : ℂ → F}
    (hfU : IntegrableOn (fun u : ℝ => rayUp α • f (v + (u : ℂ) * rayUp α)) (Ioi 0))
    (hfD : IntegrableOn (fun u : ℝ => rayDn α • f (v + (u : ℂ) * rayDn α)) (Ioi 0))
    (hgU : IntegrableOn (fun u : ℝ => rayUp α • g (v + (u : ℂ) * rayUp α)) (Ioi 0))
    (hgD : IntegrableOn (fun u : ℝ => rayDn α • g (v + (u : ℂ) * rayDn α)) (Ioi 0)) :
    sectorContourInt v α (fun z => f z + g z) =
      sectorContourInt v α f + sectorContourInt v α g := by
  unfold sectorContourInt
  simp only [smul_add]
  rw [integral_add hfU hgU, integral_add hfD hgD]
  abel

lemma sectorContourInt_sub {v : ℂ} {α : ℝ} {f g : ℂ → F}
    (hfU : IntegrableOn (fun u : ℝ => rayUp α • f (v + (u : ℂ) * rayUp α)) (Ioi 0))
    (hfD : IntegrableOn (fun u : ℝ => rayDn α • f (v + (u : ℂ) * rayDn α)) (Ioi 0))
    (hgU : IntegrableOn (fun u : ℝ => rayUp α • g (v + (u : ℂ) * rayUp α)) (Ioi 0))
    (hgD : IntegrableOn (fun u : ℝ => rayDn α • g (v + (u : ℂ) * rayDn α)) (Ioi 0)) :
    sectorContourInt v α (fun z => f z - g z) =
      sectorContourInt v α f - sectorContourInt v α g := by
  unfold sectorContourInt
  simp only [smul_sub]
  rw [integral_sub hfU hgU, integral_sub hfD hgD]
  abel

lemma sectorContourInt_clm_comp [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G)
    {v : ℂ} {α : ℝ} {f : ℂ → F}
    (hfU : IntegrableOn (fun u : ℝ => rayUp α • f (v + (u : ℂ) * rayUp α)) (Ioi 0))
    (hfD : IntegrableOn (fun u : ℝ => rayDn α • f (v + (u : ℂ) * rayDn α)) (Ioi 0)) :
    L (sectorContourInt v α f) = sectorContourInt v α (fun z => L (f z)) := by
  unfold sectorContourInt
  rw [map_sub, ← L.integral_comp_comm hfU, ← L.integral_comp_comm hfD]
  simp only [map_smul]

end ContourDef

/-! ## 3. Banach-valued ray homotopy theorem -/

section Homotopy

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Chain rule for composing a `ℂ`-differentiable map `f : ℂ → F` with a real curve `g : ℝ → ℂ`. -/
private lemma hasDerivAt_comp_real_complex {f : ℂ → F} {f' : F} {g : ℝ → ℂ} {g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ => f (g t)) (g' • f') x := by
  have h1 : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) f').restrictScalars ℝ) (g x) :=
    hf.hasFDerivAt.restrictScalars ℝ
  have h2 := h1.comp x hg.hasFDerivAt
  simpa [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
    using h2.hasDerivAt

/-- Affine homotopy point `((1-s)v₀ + s v₁) + u ((1-s)d₀ + s d₁)`. -/
private def rayHomotopyPt (v₀ v₁ d₀ d₁ : ℂ) (s u : ℝ) : ℂ :=
  ((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
    (u : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁)

/-- Mixed-partial integrand `∂_s (d(s) • f(H(s, u))) = ∂_u (v'(u) • f(H(s, u)))` for `ray_homotopy_finite`. -/
private def rayHomotopyKernel (v₀ v₁ d₀ d₁ : ℂ) (f f' : ℂ → F) (p : ℝ × ℝ) : F :=
  (d₁ - d₀) • f (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2) +
    ((((1 - p.1 : ℝ) : ℂ) * d₀ + (p.1 : ℂ) * d₁) *
      ((v₁ - v₀) + (p.2 : ℂ) * (d₁ - d₀))) • f' (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2)

omit [CompleteSpace F] in
private lemma rayHomotopyKernel_continuousOn {v₀ v₁ d₀ d₁ : ℂ} {R : ℝ} {f f' : ℂ → F}
    (hf'c : ContinuousOn (fun p : ℝ × ℝ => f' (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R))
    (hfc : ContinuousOn (fun p : ℝ × ℝ => f (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R)) :
    ContinuousOn (rayHomotopyKernel v₀ v₁ d₀ d₁ f f') (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R) := by
  have hdc : Continuous (fun p : ℝ × ℝ => ((1 - p.1 : ℝ) : ℂ) * d₀ + (p.1 : ℂ) * d₁) :=
    ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  have hv'c : Continuous (fun p : ℝ × ℝ => (v₁ - v₀) + (p.2 : ℂ) * (d₁ - d₀)) :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (hfc.const_smul (d₁ - d₀)).add ((hdc.mul hv'c).continuousOn.smul hf'c)

private lemma rayHomotopy_int_s {v₀ v₁ d₀ d₁ : ℂ} {R : ℝ} (hR : 0 ≤ R) {f f' : ℂ → F}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) R,
      HasDerivAt f (f' (rayHomotopyPt v₀ v₁ d₀ d₁ s u)) (rayHomotopyPt v₀ v₁ d₀ d₁ s u))
    (hfc : ContinuousOn (fun p : ℝ × ℝ => f (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R))
    (hKc : ContinuousOn (rayHomotopyKernel v₀ v₁ d₀ d₁ f f')
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R)) :
    (∫ u in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
      (∫ u in (0 : ℝ)..R, d₁ • f (v₁ + (u : ℂ) * d₁)) -
        (∫ u in (0 : ℝ)..R, d₀ • f (v₀ + (u : ℂ) * d₀)) := by
  let d : ℝ → ℂ := fun s => ((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁
  have hds : ∀ s : ℝ, HasDerivAt d (d₁ - d₀) s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) s := by
      simpa using ((hasDerivAt_id' s).const_sub 1).ofReal_comp
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id' s).ofReal_comp
    exact ((h1.mul_const d₀).add (h2.mul_const d₁)).congr_deriv (by ring)
  have hinner : ∀ u ∈ Icc (0 : ℝ) R,
      (∫ s in (0 : ℝ)..1, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
        d₁ • f (v₁ + (u : ℂ) * d₁) - d₀ • f (v₀ + (u : ℂ) * d₀) := by
    intro u hu
    have hHs : ∀ s : ℝ, HasDerivAt (fun t => rayHomotopyPt v₀ v₁ d₀ d₁ t u)
        ((v₁ - v₀) + (u : ℂ) * (d₁ - d₀)) s := fun s => by
      have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) s := by
        simpa using ((hasDerivAt_id' s).const_sub 1).ofReal_comp
      have h2 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := (hasDerivAt_id' s).ofReal_comp
      exact (((h1.mul_const v₀).add (h2.mul_const v₁)).add ((hds s).const_mul (u : ℂ))).congr_deriv
        (by ring)
    have hds_all : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => d t • f (rayHomotopyPt v₀ v₁ d₀ d₁ t u))
          (rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hf_s : HasDerivAt (fun t : ℝ => f (rayHomotopyPt v₀ v₁ d₀ d₁ t u))
          (((v₁ - v₀) + (u : ℂ) * (d₁ - d₀)) • f' (rayHomotopyPt v₀ v₁ d₀ d₁ s u)) s :=
        hasDerivAt_comp_real_complex (g := fun t => rayHomotopyPt v₀ v₁ d₀ d₁ t u)
          (hderiv s hs u hu) (hHs s)
      refine ((hds s).smul hf_s).congr_deriv ?_
      dsimp only [rayHomotopyKernel, d]
      rw [smul_smul, add_comm, mul_comm]
    have hmap : Continuous (fun s : ℝ => (s, u)) := continuous_id.prodMk continuous_const
    have hint : IntervalIntegrable (fun s => rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) volume 0 1 :=
      (hKc.comp hmap.continuousOn fun s hs => ⟨hs, hu⟩).intervalIntegrable_of_Icc zero_le_one
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hds_all hint
    have h1 : d 1 • f (rayHomotopyPt v₀ v₁ d₀ d₁ 1 u) = d₁ • f (v₁ + (u : ℂ) * d₁) := by
      simp [d, rayHomotopyPt]
    have h0 : d 0 • f (rayHomotopyPt v₀ v₁ d₀ d₁ 0 u) = d₀ • f (v₀ + (u : ℂ) * d₀) := by
      simp [d, rayHomotopyPt]
    rw [hftc, h1, h0]
  have hcongr : (∫ u in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
      ∫ u in (0 : ℝ)..R, (d₁ • f (v₁ + (u : ℂ) * d₁) - d₀ • f (v₀ + (u : ℂ) * d₀)) :=
    intervalIntegral.integral_congr fun u hu => hinner u (by rwa [uIcc_of_le hR] at hu)
  rw [hcongr, intervalIntegral.integral_sub]
  · have hmap1 : Continuous (fun u : ℝ => ((1 : ℝ), u)) := continuous_const.prodMk continuous_id
    have hc1 : ContinuousOn (fun u : ℝ => f (v₁ + (u : ℂ) * d₁)) (Icc (0 : ℝ) R) :=
      (hfc.comp hmap1.continuousOn fun u hu => ⟨⟨zero_le_one, le_rfl⟩, hu⟩).congr fun u _ => by
        simp [rayHomotopyPt]
    exact (hc1.const_smul d₁).intervalIntegrable_of_Icc hR
  · have hmap0 : Continuous (fun u : ℝ => ((0 : ℝ), u)) := continuous_const.prodMk continuous_id
    have hc0 : ContinuousOn (fun u : ℝ => f (v₀ + (u : ℂ) * d₀)) (Icc (0 : ℝ) R) :=
      (hfc.comp hmap0.continuousOn fun u hu => ⟨⟨le_rfl, zero_le_one⟩, hu⟩).congr fun u _ => by
        simp [rayHomotopyPt]
    exact (hc0.const_smul d₀).intervalIntegrable_of_Icc hR

private lemma rayHomotopy_int_u {v₀ v₁ d₀ d₁ : ℂ} {R : ℝ} (hR : 0 ≤ R) {f f' : ℂ → F}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) R,
      HasDerivAt f (f' (rayHomotopyPt v₀ v₁ d₀ d₁ s u)) (rayHomotopyPt v₀ v₁ d₀ d₁ s u))
    (hfc : ContinuousOn (fun p : ℝ × ℝ => f (rayHomotopyPt v₀ v₁ d₀ d₁ p.1 p.2))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R))
    (hKc : ContinuousOn (rayHomotopyKernel v₀ v₁ d₀ d₁ f f')
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R)) :
    (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) • f (rayHomotopyPt v₀ v₁ d₀ d₁ s R)) -
        (∫ s in (0 : ℝ)..1, (v₁ - v₀) • f (rayHomotopyPt v₀ v₁ d₀ d₁ s 0)) := by
  let v' : ℝ → ℂ := fun u => (v₁ - v₀) + (u : ℂ) * (d₁ - d₀)
  have hinner : ∀ s ∈ Icc (0 : ℝ) 1,
      (∫ u in (0 : ℝ)..R, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
        v' R • f (rayHomotopyPt v₀ v₁ d₀ d₁ s R) -
          v' 0 • f (rayHomotopyPt v₀ v₁ d₀ d₁ s 0) := by
    intro s hs
    have hdu_all : ∀ u ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun t => v' t • f (rayHomotopyPt v₀ v₁ d₀ d₁ s t))
          (rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) u := by
      intro u hu
      rw [uIcc_of_le hR] at hu
      have hv'_u : HasDerivAt v' (d₁ - d₀) u := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := (hasDerivAt_id' u).ofReal_comp
        exact ((h1.mul_const (d₁ - d₀)).const_add (v₁ - v₀)).congr_deriv (by ring)
      have hHu : HasDerivAt (fun t => rayHomotopyPt v₀ v₁ d₀ d₁ s t)
          (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁) u := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) u := (hasDerivAt_id' u).ofReal_comp
        exact ((h1.mul_const (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁)).const_add
          (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁)).congr_deriv (by ring)
      have hf_u : HasDerivAt (fun t : ℝ => f (rayHomotopyPt v₀ v₁ d₀ d₁ s t))
          ((((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁) • f' (rayHomotopyPt v₀ v₁ d₀ d₁ s u)) u :=
        hasDerivAt_comp_real_complex (g := fun t => rayHomotopyPt v₀ v₁ d₀ d₁ s t)
          (hderiv s hs u hu) hHu
      refine (hv'_u.smul hf_u).congr_deriv ?_
      dsimp only [rayHomotopyKernel, v']
      rw [smul_smul, add_comm, mul_comm]
    have hmap : Continuous (fun u : ℝ => (s, u)) := continuous_const.prodMk continuous_id
    have hint : IntervalIntegrable (fun u => rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) volume 0 R :=
      (hKc.comp hmap.continuousOn fun u hu => ⟨hs, hu⟩).intervalIntegrable_of_Icc hR
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hdu_all hint
  have hcongr : (∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
      ∫ s in (0 : ℝ)..1,
        (v' R • f (rayHomotopyPt v₀ v₁ d₀ d₁ s R) -
          v' 0 • f (rayHomotopyPt v₀ v₁ d₀ d₁ s 0)) :=
    intervalIntegral.integral_congr fun s hs => hinner s (by rwa [uIcc_of_le zero_le_one] at hs)
  rw [hcongr, intervalIntegral.integral_sub]
  · simp only [v', Complex.ofReal_zero, zero_mul, add_zero]
  · have hmapR : Continuous (fun s : ℝ => (s, R)) := continuous_id.prodMk continuous_const
    exact ((hfc.comp hmapR.continuousOn fun s hs => ⟨hs, ⟨hR, le_rfl⟩⟩).const_smul
      (v' R)).intervalIntegrable_of_Icc zero_le_one
  · have hmap0 : Continuous (fun s : ℝ => (s, (0 : ℝ))) := continuous_id.prodMk continuous_const
    exact ((hfc.comp hmap0.continuousOn fun s hs => ⟨hs, ⟨le_rfl, hR⟩⟩).const_smul
      (v' 0)).intervalIntegrable_of_Icc zero_le_one

/-- Finite-length ray homotopy identity via Fubini and FTC on `[0, 1] × [0, R]`.
No Jordan-curve or polygon machinery is needed: for any complex-differentiable `f` with
continuous derivative `f'` on the affine homotopy strip `H(s, u) = v(s) + u d(s)`, the difference
of the two ray integrals equals the difference of the `u = R` and `u = 0` transverse integrals. -/
lemma ray_homotopy_finite {v₀ v₁ d₀ d₁ : ℂ} {R : ℝ} (hR : 0 ≤ R) {f f' : ℂ → F}
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) R,
      HasDerivAt f (f' (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
        (u : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁)))
        (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
          (u : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁)))
    (hf'c : ContinuousOn (fun p : ℝ × ℝ =>
      f' (((1 - p.1 : ℝ) : ℂ) * v₀ + (p.1 : ℂ) * v₁ +
        (p.2 : ℂ) * (((1 - p.1 : ℝ) : ℂ) * d₀ + (p.1 : ℂ) * d₁)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R))
    (hfc : ContinuousOn (fun p : ℝ × ℝ =>
      f (((1 - p.1 : ℝ) : ℂ) * v₀ + (p.1 : ℂ) * v₁ +
        (p.2 : ℂ) * (((1 - p.1 : ℝ) : ℂ) * d₀ + (p.1 : ℂ) * d₁)))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) R)) :
    (∫ u in (0 : ℝ)..R, d₁ • f (v₁ + (u : ℂ) * d₁)) -
      (∫ u in (0 : ℝ)..R, d₀ • f (v₀ + (u : ℂ) * d₀)) =
    (∫ s in (0 : ℝ)..1,
      ((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) •
        f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
          (R : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁))) -
      (∫ s in (0 : ℝ)..1,
        (v₁ - v₀) • f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁)) := by
  have hKc := rayHomotopyKernel_continuousOn (v₀ := v₀) (v₁ := v₁) (d₀ := d₀) (d₁ := d₁) hf'c hfc
  have hInt1 := rayHomotopy_int_s hR hderiv hfc hKc
  have hInt2 := rayHomotopy_int_u hR hderiv hfc hKc
  have hswap : (∫ u in (0 : ℝ)..R, ∫ s in (0 : ℝ)..1, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) =
      ∫ s in (0 : ℝ)..1, ∫ u in (0 : ℝ)..R, rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u) := by
    simp only [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le zero_le_one]
    have hKint : Integrable (rayHomotopyKernel v₀ v₁ d₀ d₁ f f')
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) R))) := by
      rw [Measure.prod_restrict]
      refine (hKc.integrableOn_compact
        ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := R)))).mono_set ?_
      exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (MeasureTheory.integral_integral_swap
      (f := fun s u => rayHomotopyKernel v₀ v₁ d₀ d₁ f f' (s, u)) hKint).symm
  have hres : (∫ u in (0 : ℝ)..R, d₁ • f (v₁ + (u : ℂ) * d₁)) -
      (∫ u in (0 : ℝ)..R, d₀ • f (v₀ + (u : ℂ) * d₀)) =
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) • f (rayHomotopyPt v₀ v₁ d₀ d₁ s R)) -
        (∫ s in (0 : ℝ)..1, (v₁ - v₀) • f (rayHomotopyPt v₀ v₁ d₀ d₁ s 0)) := by
    rw [← hInt1, hswap, hInt2]
  simpa [rayHomotopyPt] using hres

/-- **Path independence for two-ray sector contours**: if `f` is holomorphic on an open set `U`
containing the straight-line homotopy between `Γ(v₀, α₀)` and `Γ(v₁, α₁)`, both endpoint ray
integrals converge, and the transverse end caps at `u = R` vanish uniformly as `R → +∞`, then
`sectorContourInt v₀ α₀ f = sectorContourInt v₁ α₁ f`. -/
theorem sectorContourInt_homotopy_eq {v₀ v₁ : ℂ} {α₀ α₁ : ℝ} {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → F} (hf : DifferentiableOn ℂ f U)
    (hUp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      ((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
        (u : ℂ) * (((1 - s : ℝ) : ℂ) * rayUp α₀ + (s : ℂ) * rayUp α₁) ∈ U)
    (hDn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
      ((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
        (u : ℂ) * (((1 - s : ℝ) : ℂ) * rayDn α₀ + (s : ℂ) * rayDn α₁) ∈ U)
    (hI₀U : IntegrableOn (fun u : ℝ => rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀)) (Ioi 0))
    (hI₀D : IntegrableOn (fun u : ℝ => rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀)) (Ioi 0))
    (hI₁U : IntegrableOn (fun u : ℝ => rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) (Ioi 0))
    (hI₁D : IntegrableOn (fun u : ℝ => rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁)) (Ioi 0))
    {M : ℝ → ℝ} (hM : Tendsto M atTop (𝓝 0))
    (hTailU : ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((v₁ - v₀) + (R : ℂ) * (rayUp α₁ - rayUp α₀)) •
        f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
          (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayUp α₀ + (s : ℂ) * rayUp α₁))‖ ≤ M R)
    (hTailD : ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖((v₁ - v₀) + (R : ℂ) * (rayDn α₁ - rayDn α₀)) •
        f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
          (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayDn α₀ + (s : ℂ) * rayDn α₁))‖ ≤ M R) :
    sectorContourInt v₀ α₀ f = sectorContourInt v₁ α₁ f := by
  have hfc : ContinuousOn f U := hf.continuousOn
  have hf'c : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  -- Finite-R identity: the `u = 0` boundary integrals cancel identically
  have hfin : ∀ R : ℝ, 0 ≤ R →
      ((∫ u in (0 : ℝ)..R, rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) -
        (∫ u in (0 : ℝ)..R, rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁))) -
      ((∫ u in (0 : ℝ)..R, rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀)) -
        (∫ u in (0 : ℝ)..R, rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀))) =
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (rayUp α₁ - rayUp α₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayUp α₀ + (s : ℂ) * rayUp α₁))) -
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (rayDn α₁ - rayDn α₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayDn α₀ + (s : ℂ) * rayDn α₁))) := by
    intro R hR
    have hcontH : ∀ d₀ d₁ : ℂ, Continuous (fun p : ℝ × ℝ =>
        ((1 - p.1 : ℝ) : ℂ) * v₀ + (p.1 : ℂ) * v₁ +
          (p.2 : ℂ) * (((1 - p.1 : ℝ) : ℂ) * d₀ + (p.1 : ℂ) * d₁)) := fun d₀ d₁ => by fun_prop
    have hU_eq := ray_homotopy_finite hR
      (v₀ := v₀) (v₁ := v₁) (d₀ := rayUp α₀) (d₁ := rayUp α₁) (f := f) (f' := deriv f)
      (fun s hs u hu => (hf.differentiableAt (hU.mem_nhds (hUp s hs u hu.1))).hasDerivAt)
      (hf'c.comp (hcontH _ _).continuousOn fun p hp => hUp p.1 hp.1 p.2 hp.2.1)
      (hfc.comp (hcontH _ _).continuousOn fun p hp => hUp p.1 hp.1 p.2 hp.2.1)
    have hD_eq := ray_homotopy_finite hR
      (v₀ := v₀) (v₁ := v₁) (d₀ := rayDn α₀) (d₁ := rayDn α₁) (f := f) (f' := deriv f)
      (fun s hs u hu => (hf.differentiableAt (hU.mem_nhds (hDn s hs u hu.1))).hasDerivAt)
      (hf'c.comp (hcontH _ _).continuousOn fun p hp => hDn p.1 hp.1 p.2 hp.2.1)
      (hfc.comp (hcontH _ _).continuousOn fun p hp => hDn p.1 hp.1 p.2 hp.2.1)
    have hsub := congrArg₂ (· - ·) hU_eq hD_eq
    have hL : ((∫ u in (0 : ℝ)..R, rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) -
          (∫ u in (0 : ℝ)..R, rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁))) -
        ((∫ u in (0 : ℝ)..R, rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀)) -
          (∫ u in (0 : ℝ)..R, rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀))) =
        ((∫ u in (0 : ℝ)..R, rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) -
          (∫ u in (0 : ℝ)..R, rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀))) -
        ((∫ u in (0 : ℝ)..R, rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁)) -
          (∫ u in (0 : ℝ)..R, rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀))) := by abel
    rw [hL, hsub]
    abel
  -- LHS tends to `sectorContourInt v₁ α₁ f - sectorContourInt v₀ α₀ f`
  have hLHS : Tendsto (fun R : ℝ =>
      ((∫ u in (0 : ℝ)..R, rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) -
        (∫ u in (0 : ℝ)..R, rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁))) -
      ((∫ u in (0 : ℝ)..R, rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀)) -
        (∫ u in (0 : ℝ)..R, rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀))))
      atTop (𝓝 (sectorContourInt v₁ α₁ f - sectorContourInt v₀ α₀ f)) := by
    unfold sectorContourInt
    exact ((intervalIntegral_tendsto_integral_Ioi 0 hI₁U tendsto_id).sub
      (intervalIntegral_tendsto_integral_Ioi 0 hI₁D tendsto_id)).sub
      ((intervalIntegral_tendsto_integral_Ioi 0 hI₀U tendsto_id).sub
        (intervalIntegral_tendsto_integral_Ioi 0 hI₀D tendsto_id))
  -- RHS tends to `0 - 0 = 0`
  have hTailInt : ∀ (d₀ d₁ : ℂ)
      (hT : ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁))‖ ≤ M R),
      Tendsto (fun R : ℝ => ∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁))) atTop (𝓝 0) := by
    intro d₀ d₁ hT
    refine squeeze_zero_norm' ?_ hM
    filter_upwards [hT] with R hR
    calc ‖∫ s in (0 : ℝ)..1,
            ((v₁ - v₀) + (R : ℂ) * (d₁ - d₀)) •
              f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
                (R : ℂ) * (((1 - s : ℝ) : ℂ) * d₀ + (s : ℂ) * d₁))‖
        ≤ M R * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun s hs =>
            hR s (by rw [uIoc_of_le zero_le_one] at hs; exact Ioc_subset_Icc_self hs)
      _ = M R := by norm_num
  have hRHS : Tendsto (fun R : ℝ =>
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (rayUp α₁ - rayUp α₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayUp α₀ + (s : ℂ) * rayUp α₁))) -
      (∫ s in (0 : ℝ)..1,
        ((v₁ - v₀) + (R : ℂ) * (rayDn α₁ - rayDn α₀)) •
          f (((1 - s : ℝ) : ℂ) * v₀ + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * rayDn α₀ + (s : ℂ) * rayDn α₁))))
      atTop (𝓝 0) := by
    simpa using (hTailInt _ _ hTailU).sub (hTailInt _ _ hTailD)
  have hRHS' : Tendsto (fun R : ℝ =>
      ((∫ u in (0 : ℝ)..R, rayUp α₁ • f (v₁ + (u : ℂ) * rayUp α₁)) -
        (∫ u in (0 : ℝ)..R, rayDn α₁ • f (v₁ + (u : ℂ) * rayDn α₁))) -
      ((∫ u in (0 : ℝ)..R, rayUp α₀ • f (v₀ + (u : ℂ) * rayUp α₀)) -
        (∫ u in (0 : ℝ)..R, rayDn α₀ • f (v₀ + (u : ℂ) * rayDn α₀)))) atTop (𝓝 0) := by
    refine hRHS.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hfin R hR).symm
  have heq0 : sectorContourInt v₁ α₁ f - sectorContourInt v₀ α₀ f = 0 :=
    tendsto_nhds_unique hLHS hRHS'
  exact (sub_eq_zero.mp heq0).symm

end Homotopy

/-! ## 4. Elementary scalar contour integrals -/

/-- `∫_Γ e^{tz} dz = 0` for `t > 0`, `α > 0`, and any vertex `v : ℂ`. -/
lemma sectorContourInt_exp_zero {v : ℂ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    sectorContourInt v α (fun z => Complex.exp ((t : ℂ) * z)) = 0 := by
  have hray : ∀ d : ℂ, d.re = -α → d ≠ 0 →
      (∫ u in Ioi (0 : ℝ), d • Complex.exp ((t : ℂ) * (v + (u : ℂ) * d))) =
        -Complex.exp ((t : ℂ) * v) / (t : ℂ) := by
    intro d hdre hdne
    have ha : ((t : ℂ) * d).re < 0 := by
      simp [Complex.mul_re, hdre]; nlinarith
    have heq : (fun u : ℝ => d • Complex.exp ((t : ℂ) * (v + (u : ℂ) * d))) =
        fun u : ℝ => (d * Complex.exp ((t : ℂ) * v)) * Complex.exp (((t : ℂ) * d) * (u : ℂ)) := by
      funext u
      rw [smul_eq_mul, mul_add, Complex.exp_add]
      ring_nf
    rw [heq, integral_const_mul, integral_exp_mul_complex_Ioi ha 0]
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [htne, hdne]
  unfold sectorContourInt
  rw [hray (rayUp α) (rayUp_re α) (rayUp_ne_zero α),
    hray (rayDn α) (rayDn_re α) (rayDn_ne_zero α), sub_self]

/-- Helper: integrability of `u ↦ d * (v + u d - w)⁻¹ * exp (t * (v + u d))` on `Ioi 0` when
the ray avoids `w`. -/
lemma integrableOn_ray_exp_div {v w d : ℂ} {t : ℝ} (ht : 0 < t) (hdre : d.re < 0)
    (hne : ∀ u : ℝ, 0 ≤ u → v + (u : ℂ) * d ≠ w) :
    IntegrableOn (fun u : ℝ => d • ((v + (u : ℂ) * d - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * d))))
      (Ioi 0) := by
  -- Find a positive lower bound `δ` for `‖v + u d - w‖` on `[0, ∞)`
  have hlim : Tendsto (fun u : ℝ => ‖v + (u : ℂ) * d - w‖) atTop atTop := by
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (fun h => by simp [h] at hdre)
    have hlin : Tendsto (fun u : ℝ => u * ‖d‖ - ‖v - w‖) atTop atTop :=
      (tendsto_id.atTop_mul_const hd_pos).atTop_add tendsto_const_nhds
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    have h1 : ‖(u : ℂ) * d‖ - ‖v - w‖ ≤ ‖(u : ℂ) * d + (v - w)‖ := by
      have := norm_sub_norm_le ((u : ℂ) * d) (w - v)
      rw [norm_sub_rev w v] at this
      have heq : (u : ℂ) * d - (w - v) = (u : ℂ) * d + (v - w) := by ring
      rwa [heq] at this
    have h2 : (u : ℂ) * d + (v - w) = v + (u : ℂ) * d - w := by ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at h1
    exact h1
  obtain ⟨R, hR⟩ := (tendsto_atTop.mp hlim 1).exists_forall_of_atTop
  set R' := max R 0
  have hcomp_min : ∃ δ > 0, ∀ u ∈ Icc (0 : ℝ) R', δ ≤ ‖v + (u : ℂ) * d - w‖ := by
    have hc : ContinuousOn (fun u : ℝ => ‖v + (u : ℂ) * d - w‖) (Icc 0 R') := by fun_prop
    obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, le_max_right R 0⟩ hc
    refine ⟨‖v + (u₀ : ℂ) * d - w‖, norm_pos_iff.mpr (sub_ne_zero.mpr (hne u₀ hu₀.1)),
      fun u hu => hmin hu⟩
  obtain ⟨δ, hδ, hδ_le⟩ := hcomp_min
  set δ₀ := min δ 1
  have hδ₀ : 0 < δ₀ := lt_min hδ one_pos
  have hlow : ∀ u : ℝ, 0 ≤ u → δ₀ ≤ ‖v + (u : ℂ) * d - w‖ := by
    intro u hu
    by_cases hle : u ≤ R'
    · exact (min_le_left _ _).trans (hδ_le u ⟨hu, hle⟩)
    · exact (min_le_right _ _).trans (hR u ((le_max_left R 0).trans (le_of_not_ge hle)))
  have hcont : ContinuousOn (fun u : ℝ =>
      d • ((v + (u : ℂ) * d - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * d)))) (Ioi 0) := by
    have hlin : Continuous (fun u : ℝ => v + (u : ℂ) * d) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine ContinuousOn.const_smul ?_ d
    refine ContinuousOn.mul ?_ ((Complex.continuous_exp.comp (continuous_const.mul hlin)).continuousOn)
    exact (hlin.sub continuous_const).continuousOn.inv₀ fun u hu => sub_ne_zero.mpr (hne u hu.out.le)
  have hdom : IntegrableOn (fun u : ℝ => (‖d‖ * δ₀⁻¹ * Real.exp (t * v.re)) *
      Real.exp ((t * d.re) * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [smul_eq_mul, norm_mul, norm_mul, norm_inv, Complex.norm_exp]
  have hre : ((t : ℂ) * (v + (u : ℂ) * d)).re = t * v.re + (t * d.re) * u := by
    simp [Complex.mul_re]; ring
  rw [hre, Real.exp_add]
  have hinv : ‖v + (u : ℂ) * d - w‖⁻¹ ≤ δ₀⁻¹ :=
    inv_anti₀ hδ₀ (hlow u hu.out.le)
  calc ‖d‖ * (‖v + (u : ℂ) * d - w‖⁻¹ * (Real.exp (t * v.re) * Real.exp (t * d.re * u)))
      ≤ ‖d‖ * (δ₀⁻¹ * (Real.exp (t * v.re) * Real.exp (t * d.re * u))) := by gcongr
    _ = ‖d‖ * δ₀⁻¹ * Real.exp (t * v.re) * Real.exp (t * d.re * u) := by ring

/-- **Scalar Cauchy integral (pole to the right of `Γ`)**: if `w` lies strictly to the right of
`Γ(v, α)` (`v.re - α * |w.im - v.im| < w.re`), then `∫_Γ e^{tz}/(z - w) dz = 0` for `t > 0`. -/
lemma sectorContourInt_exp_div_right {v w : ℂ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hw : v.re - α * |w.im - v.im| < w.re) :
    sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) = 0 := by
  -- Helper: any vertex `v'` with `v'.re ≤ v.re` and `v'.im = v.im` avoids `w` on both rays
  have havoid : ∀ (x : ℝ) (σ : ℝ), x ≤ v.re → |σ| = 1 → ∀ u : ℝ, 0 ≤ u →
      ((x : ℂ) + (v.im : ℂ) * I) + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) ≠ w := by
    intro x σ hx hσ u hu heq
    have hre := congrArg Complex.re heq
    have him := congrArg Complex.im heq
    simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      neg_re, mul_one, add_zero, add_im, mul_im, neg_im, neg_zero, zero_add] at hre him
    have habs : |w.im - v.im| = u := by
      have : w.im - v.im = u * σ := by linarith
      rw [this, abs_mul, abs_of_nonneg hu, hσ, mul_one]
    nlinarith
  have hv_eq : v = (v.re : ℂ) + (v.im : ℂ) * I := (Complex.re_add_im v).symm
  -- Shift vertex leftwards to `x + v.im * I` for arbitrarily negative `x ≤ min v.re (w.re - 1)`
  have hshift : ∀ x : ℝ, x ≤ v.re →
      sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) =
        sectorContourInt ((x : ℂ) + (v.im : ℂ) * I) α
          (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) := by
    intro x hx
    set v₁ : ℂ := (x : ℂ) + (v.im : ℂ) * I
    have hU : IsOpen ({w}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) {w}ᶜ := by
      intro z hz
      have hne : z - w ≠ 0 := sub_ne_zero.mpr hz
      exact (((differentiableAt_id.sub (differentiableAt_const w)).inv hne).mul
        ((differentiableAt_id.const_mul (t : ℂ)).cexp)).differentiableWithinAt
    have hconv : ∀ (s : ℝ) (σ : ℝ), s ∈ Icc (0 : ℝ) 1 → |σ| = 1 → ∀ u : ℝ, 0 ≤ u →
        ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ +
          (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) ∈ ({w}ᶜ : Set ℂ) := by
      intro s σ hs hσ u hu
      have hxs : (1 - s) * v.re + s * x ≤ v.re := by nlinarith [hs.1, hs.2]
      have hpt : ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ =
          (((1 - s) * v.re + s * x : ℝ) : ℂ) + (v.im : ℂ) * I := by
        apply Complex.ext
        · simp [v₁]
        · simp [v₁]; ring
      rw [hpt]
      exact havoid _ σ hxs hσ u hu
    have hI₀U : IntegrableOn (fun u : ℝ => rayUp α •
        ((v + (u : ℂ) * rayUp α - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * rayUp α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        rw [hv_eq]; simpa [rayUp] using havoid v.re 1 le_rfl (by simp) u hu
    have hI₀D : IntegrableOn (fun u : ℝ => rayDn α •
        ((v + (u : ℂ) * rayDn α - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * rayDn α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        rw [hv_eq]; simpa [rayDn, sub_eq_add_neg] using havoid v.re (-1) le_rfl (by simp) u hu
    have hI₁U : IntegrableOn (fun u : ℝ => rayUp α •
        ((v₁ + (u : ℂ) * rayUp α - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * rayUp α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayUp] using havoid x 1 hx (by simp) u hu
    have hI₁D : IntegrableOn (fun u : ℝ => rayDn α •
        ((v₁ + (u : ℂ) * rayDn α - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * rayDn α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayDn, sub_eq_add_neg] using havoid x (-1) hx (by simp) u hu
    -- Tail bound: for large `R`, `‖z - w‖ ≥ R - |v.im - w.im| ≥ 1`, and `‖exp(tz)‖ ≤ exp(t(v.re - α R))`
    let M : ℝ → ℝ := fun R => ‖v₁ - v‖ * Real.exp (t * (v.re - α * R))
    have hM : Tendsto M atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => t * (v.re - α * R)) atTop atBot := by
        have : (fun R : ℝ => t * (v.re - α * R)) = fun R => t * v.re + (-(t * α)) * R := by
          funext R; ring
        rw [this]
        exact tendsto_atBot_add_const_left _ (t * v.re)
          (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
      simpa [M] using (Real.tendsto_exp_atBot.comp h1).const_mul ‖v₁ - v‖
    have hTail : ∀ (σ : ℝ), |σ| = 1 → ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖((v₁ - v) + (R : ℂ) * (((-α : ℂ) + (σ : ℂ) * I) - ((-α : ℂ) + (σ : ℂ) * I))) •
          ((((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
              (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - w)⁻¹ *
            Complex.exp ((t : ℂ) * (((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ +
              (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
                (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))))‖ ≤ M R := by
      intro σ hσ
      filter_upwards [eventually_ge_atTop (|v.im - w.im| + 1)] with R hR s hs
      have hR0 : 0 ≤ R := le_trans (by positivity) hR
      have hdir : ((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) = (-α : ℂ) + (σ : ℂ) * I := by
        push_cast; ring
      rw [sub_self, mul_zero, add_zero, hdir, smul_eq_mul, norm_mul, norm_mul, norm_inv,
        Complex.norm_exp]
      set z : ℂ := ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ + (R : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)
      have hz_im : (z - w).im = v.im - w.im + R * σ := by simp [z, v₁]; ring
      have hz_norm : 1 ≤ ‖z - w‖ := by
        have h1 : |R * σ| - |v.im - w.im| ≤ |v.im - w.im + R * σ| := by
          have := abs_sub_abs_le_abs_sub (R * σ) (w.im - v.im)
          rw [abs_sub_comm w.im v.im] at this
          have heq : R * σ - (w.im - v.im) = v.im - w.im + R * σ := by ring
          rwa [heq] at this
        rw [abs_mul, abs_of_nonneg hR0, hσ, mul_one, ← hz_im] at h1
        exact le_trans (by linarith) (h1.trans (Complex.abs_im_le_norm (z - w)))
      have hz_re : ((t : ℂ) * z).re ≤ t * (v.re - α * R) := by
        have hre : z.re = (1 - s) * v.re + s * x - α * R := by simp [z, v₁]; ring
        have : ((t : ℂ) * z).re = t * z.re := by simp [Complex.mul_re]
        rw [this, hre]
        refine mul_le_mul_of_nonneg_left ?_ ht.le
        nlinarith [hs.1, hs.2, hx]
      have hinv : ‖z - w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz_norm
      have hexp : Real.exp ((t : ℂ) * z).re ≤ Real.exp (t * (v.re - α * R)) :=
        Real.exp_le_exp.mpr hz_re
      calc ‖v₁ - v‖ * (‖z - w‖⁻¹ * Real.exp ((t : ℂ) * z).re)
          ≤ ‖v₁ - v‖ * (1 * Real.exp (t * (v.re - α * R))) := by gcongr
        _ = M R := by simp [M]
    refine sectorContourInt_homotopy_eq hU hdiff ?_ ?_ hI₀U hI₀D hI₁U hI₁D hM ?_ ?_
    · intro s hs u hu
      have hdir : ((1 - s : ℝ) : ℂ) * rayUp α + (s : ℂ) * rayUp α = (-α : ℂ) + (1 : ℝ) * I := by
        simp only [rayUp]; push_cast; ring
      rw [hdir]; exact hconv s 1 hs (by simp) u hu
    · intro s hs u hu
      have hdir : ((1 - s : ℝ) : ℂ) * rayDn α + (s : ℂ) * rayDn α = (-α : ℂ) + (-1 : ℝ) * I := by
        simp only [rayDn]; push_cast; ring
      rw [hdir]; exact hconv s (-1) hs (by simp) u hu
    · simpa [rayUp] using hTail 1 (by simp)
    · simpa [rayDn, sub_eq_add_neg] using hTail (-1) (by simp)
  -- Bound the shifted integral by `C * exp(t * x)` as `x → -∞`
  have hnorm_bound : ∀ x : ℝ, x ≤ min v.re (w.re - 1) →
      ‖sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z))‖ ≤
        (2 * Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) := by
    intro x hx
    have hx1 : x ≤ v.re := hx.trans (min_le_left _ _)
    have hx2 : x ≤ w.re - 1 := hx.trans (min_le_right _ _)
    rw [hshift x hx1]
    set v₁ : ℂ := (x : ℂ) + (v.im : ℂ) * I
    have hray_le : ∀ d : ℂ, d.re = -α → ‖d‖ = Real.sqrt (α ^ 2 + 1) →
        ‖∫ u in Ioi (0 : ℝ), d • ((v₁ + (u : ℂ) * d - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))‖ ≤
          (Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) := by
      intro d hdre hdnorm
      have hpt : ∀ u ∈ Ioi (0 : ℝ),
          ‖d • ((v₁ + (u : ℂ) * d - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))‖ ≤
            (Real.sqrt (α ^ 2 + 1) * Real.exp (t * x)) * Real.exp (-(t * α) * u) := by
        intro u hu
        rw [smul_eq_mul, norm_mul, norm_mul, norm_inv, Complex.norm_exp, hdnorm]
        have hzre : (v₁ + (u : ℂ) * d - w).re = x - α * u - w.re := by
          simp [v₁, hdre]; ring
        have h1 : 1 ≤ ‖v₁ + (u : ℂ) * d - w‖ := by
          have : 1 ≤ |(v₁ + (u : ℂ) * d - w).re| := by
            rw [hzre, abs_of_neg (by nlinarith [hu.out])]; nlinarith [hu.out]
          exact this.trans (Complex.abs_re_le_norm _)
        have h2 : ((t : ℂ) * (v₁ + (u : ℂ) * d)).re = t * x + -(t * α) * u := by
          simp [Complex.mul_re, v₁, hdre]; ring
        rw [h2, Real.exp_add]
        have hinv : ‖v₁ + (u : ℂ) * d - w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        calc Real.sqrt (α ^ 2 + 1) * (‖v₁ + (u : ℂ) * d - w‖⁻¹ *
              (Real.exp (t * x) * Real.exp (-(t * α) * u)))
            ≤ Real.sqrt (α ^ 2 + 1) * (1 * (Real.exp (t * x) * Real.exp (-(t * α) * u))) := by
              gcongr
          _ = Real.sqrt (α ^ 2 + 1) * Real.exp (t * x) * Real.exp (-(t * α) * u) := by ring
      have hint_dom : IntegrableOn (fun u : ℝ =>
          (Real.sqrt (α ^ 2 + 1) * Real.exp (t * x)) * Real.exp (-(t * α) * u)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by nlinarith) 0).const_mul _
      calc ‖∫ u in Ioi (0 : ℝ), d • ((v₁ + (u : ℂ) * d - w)⁻¹ *
              Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))‖
          ≤ ∫ u in Ioi (0 : ℝ), ‖d • ((v₁ + (u : ℂ) * d - w)⁻¹ *
              Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi (0 : ℝ),
              (Real.sqrt (α ^ 2 + 1) * Real.exp (t * x)) * Real.exp (-(t * α) * u) := by
            refine setIntegral_mono_on ?_ hint_dom measurableSet_Ioi hpt
            exact (integrableOn_ray_exp_div ht (by linarith) fun u hu heq => by
              have hre := congrArg Complex.re heq
              simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
                v₁, hdre] at hre
              nlinarith).norm
        _ = (Real.sqrt (α ^ 2 + 1) * Real.exp (t * x)) * ∫ u in Ioi (0 : ℝ), Real.exp (-(t * α) * u) :=
            integral_const_mul _ _
        _ = (Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) := by
            rw [integral_exp_mul_Ioi (by nlinarith) 0]
            simp only [mul_zero, Real.exp_zero]
            field_simp [ht.ne', hα.ne']
    unfold sectorContourInt
    calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ (Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) +
          (Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) :=
        add_le_add (hray_le (rayUp α) (rayUp_re α) (norm_rayUp α))
          (hray_le (rayDn α) (rayDn_re α) (norm_rayDn α))
      _ = (2 * Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x) := by ring
  -- Take `x → -∞`
  have hlim0 : Tendsto (fun x : ℝ => (2 * Real.sqrt (α ^ 2 + 1) / (t * α)) * Real.exp (t * x))
      atBot (𝓝 0) := by
    have htx : Tendsto (fun x : ℝ => t * x) atBot atBot :=
      Tendsto.const_mul_atBot ht tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp htx).const_mul (2 * Real.sqrt (α ^ 2 + 1) / (t * α))
  have hle0 : ‖sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z))‖ ≤ 0 :=
    ge_of_tendsto hlim0 (by
      filter_upwards [eventually_le_atBot (min v.re (w.re - 1))] with x hx
      exact hnorm_bound x hx)
  exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))

/-! ### Bromwich inversion constant `∫_{Γ(1, α)} e^z / z dz = 2πi` -/

/-- Exact rectangular boundary integral of `1 / z` around `[-R, 1] × [-R, R]` equals `2πi`
for every `R ≥ 1` (computed by explicit `log + i arctan` antiderivatives on the 4 edges). -/
private lemma integral_boundary_rect_inv {R : ℝ} (hR : 1 ≤ R) :
    (∫ x : ℝ in (-R)..1, ((x : ℂ) + (-R : ℝ) * I)⁻¹) -
      (∫ x : ℝ in (-R)..1, ((x : ℂ) + (R : ℝ) * I)⁻¹) +
      I * (∫ y : ℝ in (-R)..R, ((1 : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, ((-R : ℝ) + (y : ℂ) * I)⁻¹) = 2 * π * I := by
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  -- Helper: `∫_{a}^{b} (x + c * I)⁻¹ dx` for `c ≠ 0`
  have horiz : ∀ (c : ℝ), c ≠ 0 →
      (∫ x : ℝ in (-R)..1, ((x : ℂ) + (c : ℂ) * I)⁻¹) =
        (((1 / 2 : ℝ) * Real.log (1 ^ 2 + c ^ 2) - (1 / 2 : ℝ) * Real.log ((-R) ^ 2 + c ^ 2)) : ℝ) -
          I * ((Real.arctan (1 / c) - Real.arctan ((-R) / c)) : ℝ) := by
    intro c hc
    let F : ℝ → ℂ := fun x =>
      (((1 / 2 : ℝ) * Real.log (x ^ 2 + c ^ 2) : ℝ) : ℂ) - I * ((Real.arctan (x / c) : ℝ) : ℂ)
    have hderiv : ∀ x ∈ uIcc (-R) 1, HasDerivAt F (((x : ℂ) + (c : ℂ) * I)⁻¹) x := by
      intro x _
      have hden : 0 < x ^ 2 + c ^ 2 := by positivity
      have hlog : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Real.log (x ^ 2 + c ^ 2))
          (x / (x ^ 2 + c ^ 2)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (c ^ 2)
        have h2 := (h1.log hden.ne').const_mul (1 / 2 : ℝ)
        refine h2.congr_deriv ?_; field_simp [hden.ne']
      have hatan : HasDerivAt (fun x : ℝ => Real.arctan (x / c)) (c / (x ^ 2 + c ^ 2)) x := by
        have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) x := by
          simpa using (hasDerivAt_id' x).div_const c
        have h2 := (Real.hasDerivAt_arctan (x / c)).comp x h1
        refine h2.congr_deriv ?_; field_simp [hc, hden.ne']; ring
      have hF := hlog.ofReal_comp.sub (hatan.ofReal_comp.const_mul I)
      refine hF.congr_deriv ?_
      have hne : (x : ℂ) + (c : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [hc] at this
      apply mul_left_cancel₀ hne
      rw [mul_inv_cancel₀ hne]
      have hdenC : ((x : ℂ) ^ 2 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden.ne'
      push_cast
      rw [mul_div_assoc', ← sub_div, ← mul_div_assoc, div_eq_iff hdenC]
      linear_combination -((c : ℂ) ^ 2) * Complex.I_sq
    have hint : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (c : ℂ) * I)⁻¹) volume (-R) 1 := by
      apply ContinuousOn.intervalIntegrable
      have hlin : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      exact hlin.continuousOn.inv₀
        fun x _ h => by have := congrArg Complex.im h; simp [hc] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [F]; push_cast; ring
  -- Helper: `I * ∫_{-R}^{R} (a + y * I)⁻¹ dy` for `a ≠ 0`
  have vert : ∀ (a : ℝ), a ≠ 0 →
      I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) =
        I * ((2 * Real.arctan (R / a) : ℝ) : ℂ) := by
    intro a ha
    rw [← intervalIntegral.integral_const_mul]
    let G : ℝ → ℂ := fun y =>
      (((1 / 2 : ℝ) * Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ) + I * ((Real.arctan (y / a) : ℝ) : ℂ)
    have hderiv : ∀ y ∈ uIcc (-R) R, HasDerivAt G (I * ((a : ℂ) + (y : ℂ) * I)⁻¹) y := by
      intro y _
      have hden : 0 < a ^ 2 + y ^ 2 := by positivity
      have hlog : HasDerivAt (fun y : ℝ => (1 / 2 : ℝ) * Real.log (a ^ 2 + y ^ 2))
          (y / (a ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (a ^ 2)
        have h2 := (h1.log hden.ne').const_mul (1 / 2 : ℝ)
        refine h2.congr_deriv ?_; field_simp [hden.ne']
      have hatan : HasDerivAt (fun y : ℝ => Real.arctan (y / a)) (a / (a ^ 2 + y ^ 2)) y := by
        have h1 : HasDerivAt (fun y : ℝ => y / a) (1 / a) y := by
          simpa using (hasDerivAt_id' y).div_const a
        have h2 := (Real.hasDerivAt_arctan (y / a)).comp y h1
        refine h2.congr_deriv ?_; field_simp [ha, hden.ne']
      have hG := hlog.ofReal_comp.add (hatan.ofReal_comp.const_mul I)
      refine hG.congr_deriv ?_
      have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [ha] at this
      apply mul_left_cancel₀ hne
      rw [mul_left_comm, mul_inv_cancel₀ hne, mul_one]
      have hdenC : ((a : ℂ) ^ 2 + (y : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hden.ne'
      push_cast
      rw [mul_div_assoc', ← add_div, ← mul_div_assoc, div_eq_iff hdenC]
      linear_combination (a : ℂ) * (y : ℂ) * Complex.I_sq
    have hint : IntervalIntegrable (fun y : ℝ => I * ((a : ℂ) + (y : ℂ) * I)⁻¹) volume (-R) R := by
      apply ContinuousOn.intervalIntegrable
      have hlin : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      refine continuousOn_const.mul ?_
      exact hlin.continuousOn.inv₀
        fun y _ h => by have := congrArg Complex.re h; simp [ha] at this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [G]
    have heven : a ^ 2 + (-R) ^ 2 = a ^ 2 + R ^ 2 := by ring
    have hodd : Real.arctan (-R / a) = -Real.arctan (R / a) := by
      rw [neg_div, Real.arctan_neg]
    rw [heven, hodd]
    push_cast; ring
  have hB := horiz (-R) (neg_ne_zero.mpr hRpos.ne')
  have hT := horiz R hRpos.ne'
  have hRi := vert 1 one_ne_zero
  simp only [Complex.ofReal_one] at hRi
  have hLe := vert (-R) (neg_ne_zero.mpr hRpos.ne')
  have hsq : (-R) ^ 2 = R ^ 2 := by ring
  have ha1 : Real.arctan (1 / -R) = -Real.arctan (1 / R) := by rw [div_neg, Real.arctan_neg]
  have ha2 : Real.arctan (-R / -R) = π / 4 := by
    rw [div_self (neg_ne_zero.mpr hRpos.ne'), Real.arctan_one]
  have ha3 : Real.arctan (-R / R) = -(π / 4) := by
    rw [neg_div, div_self hRpos.ne', Real.arctan_neg, Real.arctan_one]
  have ha4 : Real.arctan (R / -R) = -(π / 4) := by
    rw [div_neg, div_self hRpos.ne', Real.arctan_neg, Real.arctan_one]
  have ha5 : Real.arctan (R / 1) + Real.arctan (1 / R) = π / 2 := by
    rw [div_one, one_div, Real.arctan_inv_of_pos hRpos]; ring
  rw [hB, hT, hRi, hLe]
  simp only [hsq, ha1, ha2, ha3, ha4]
  have h5C : (Real.arctan (R / 1) : ℂ) + (Real.arctan (1 / R) : ℂ) = (π : ℂ) / 2 := by
    exact_mod_cast ha5
  push_cast
  linear_combination (2 * I) * h5C

/-- Exact rectangular boundary integral of `1 / z^2` around `[-R, 1] × [-R, R]` equals `0`
for every `R ≥ 1` (exact antiderivative `-1 / z`). -/
private lemma integral_boundary_rect_inv_sq {R : ℝ} (hR : 1 ≤ R) :
    (∫ x : ℝ in (-R)..1, (((x : ℂ) + (-R : ℝ) * I) ^ 2)⁻¹) -
      (∫ x : ℝ in (-R)..1, (((x : ℂ) + (R : ℝ) * I) ^ 2)⁻¹) +
      I * (∫ y : ℝ in (-R)..R, (((1 : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) -
      I * (∫ y : ℝ in (-R)..R, (((-R : ℝ) + (y : ℂ) * I) ^ 2)⁻¹) = 0 := by
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
  have horiz : ∀ (c : ℝ), c ≠ 0 →
      (∫ x : ℝ in (-R)..1, (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) =
        -((1 : ℂ) + (c : ℂ) * I)⁻¹ - (-((-R : ℝ) + (c : ℂ) * I)⁻¹) := by
    intro c hc
    have hderiv : ∀ x ∈ uIcc (-R) 1,
        HasDerivAt (fun x : ℝ => -((x : ℂ) + (c : ℂ) * I)⁻¹) (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹ x := by
      intro x _
      have hne : (x : ℂ) + (c : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp [hc] at this
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) + (c : ℂ) * I) (1 : ℂ) x := by
        simpa using (hasDerivAt_id' x).ofReal_comp.add_const ((c : ℂ) * I)
      have h2 := (h1.inv hne).neg
      refine h2.congr_deriv ?_; ring
    have hint : IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) volume (-R) 1 := by
      apply ContinuousOn.intervalIntegrable
      have hlin : Continuous (fun x : ℝ => ((x : ℂ) + (c : ℂ) * I) ^ 2) :=
        (Complex.continuous_ofReal.add continuous_const).pow 2
      exact hlin.continuousOn.inv₀
        fun x _ => pow_ne_zero 2 fun h => by have := congrArg Complex.im h; simp [hc] at this
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have vert : ∀ (a : ℝ), a ≠ 0 →
      I * (∫ y : ℝ in (-R)..R, (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) =
        -((a : ℂ) + (R : ℂ) * I)⁻¹ - (-((a : ℂ) + (-R : ℝ) * I)⁻¹) := by
    intro a ha
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ y ∈ uIcc (-R) R,
        HasDerivAt (fun y : ℝ => -((a : ℂ) + (y : ℂ) * I)⁻¹)
          (I * (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) y := by
      intro y _
      have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp [ha] at this
      have h1 : HasDerivAt (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) I y := by
        simpa using ((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (a : ℂ)
      have h2 := (h1.inv hne).neg
      refine h2.congr_deriv ?_; ring
    have hint : IntervalIntegrable
        (fun y : ℝ => I * (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) volume (-R) R := by
      apply ContinuousOn.intervalIntegrable
      have hlin : Continuous (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I) ^ 2) :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).pow 2
      refine continuousOn_const.mul ?_
      exact hlin.continuousOn.inv₀
        fun y _ => pow_ne_zero 2 fun h => by have := congrArg Complex.re h; simp [ha] at this
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hB := horiz (-R) (neg_ne_zero.mpr hRpos.ne')
  have hT := horiz R hRpos.ne'
  have hRi := vert 1 one_ne_zero
  simp only [Complex.ofReal_one] at hRi
  have hLe := vert (-R) (neg_ne_zero.mpr hRpos.ne')
  rw [hB, hT, hRi, hLe]
  push_cast; ring

/-- The Bromwich vertical-line integral: `I * ∫ y : ℝ, exp (1 + y * I) / (1 + y * I)^2 = 2πi`. -/
private lemma bromwich_vertical_integral :
    I * (∫ y : ℝ, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) =
      2 * π * I := by
  -- Define `h(z) = ∫₀^1 (1 - t) e^{tz} dt`, which is continuous everywhere and equals `(e^z - 1 - z) / z^2` for `z ≠ 0`
  let h : ℂ → ℂ := fun z => ∫ t in (0 : ℝ)..1, ((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z)
  have hh_eq : ∀ z : ℂ, z ^ 2 * h z = Complex.exp z - 1 - z := by
    intro z
    dsimp only [h]
    rw [← intervalIntegral.integral_const_mul]
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z) +
          ((1 - t : ℝ) : ℂ) * z * Complex.exp ((t : ℂ) * z))
          (z ^ 2 * (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z))) t := by
      intro t _
      have he : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * z))
          (z * Complex.exp ((t : ℂ) * z)) t := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * z) z t := by
          simpa using (hasDerivAt_id' t).ofReal_comp.mul_const z
        simpa [mul_comm] using h1.cexp
      have hl : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ) * z) (-z) t := by
        have h1 : HasDerivAt (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (-1 : ℂ) t := by
          simpa using ((hasDerivAt_id' t).const_sub 1).ofReal_comp
        simpa using h1.mul_const z
      have hsum := he.add (hl.mul he)
      refine hsum.congr_deriv ?_; ring
    have hint : IntervalIntegrable
        (fun t : ℝ => z ^ 2 * (((1 - t : ℝ) : ℂ) * Complex.exp ((t : ℂ) * z))) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp; ring
  have hh_div : ∀ z : ℂ, z ≠ 0 → h z = (Complex.exp z - 1 - z) / z ^ 2 := by
    intro z hz
    rw [eq_div_iff (pow_ne_zero 2 hz), mul_comm]
    exact hh_eq z
  have hh_cont : Continuous h := by
    have hc : Continuous (fun p : ℂ × ℝ => ((1 - p.2 : ℝ) : ℂ) * Complex.exp ((p.2 : ℂ) * p.1)) := by
      fun_prop
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1
  -- For every `R ≥ 1`, the boundary integral of `e^z / z^2` around `[-R, 1] × [-R, R]` equals `2πi`
  have hrect : ∀ R : ℝ, 1 ≤ R →
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I) ^ 2) -
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I) ^ 2) +
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) -
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((-R : ℝ) + (y : ℂ) * I) / ((-R : ℝ) + (y : ℂ) * I) ^ 2) =
        2 * π * I := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    -- Cauchy-Goursat for `h` on `[-R, 1] × [-R, R]`
    have hh_zero :
        (∫ x : ℝ in (-R)..1, h ((x : ℂ) + (-R : ℝ) * I)) -
        (∫ x : ℝ in (-R)..1, h ((x : ℂ) + (R : ℝ) * I)) +
        I * (∫ y : ℝ in (-R)..R, h ((1 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, h ((-R : ℝ) + (y : ℂ) * I)) = 0 := by
      have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        h ((-R : ℝ) + (-R : ℝ) * I) ((1 : ℂ) + (R : ℝ) * I) {0} (countable_singleton 0)
        hh_cont.continuousOn (by
          intro z hz
          have hz0 : z ≠ 0 := hz.2
          have hev : h =ᶠ[𝓝 z] fun w => (Complex.exp w - 1 - w) / w ^ 2 := by
            filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
            exact hh_div w hw
          have hd : DifferentiableAt ℂ (fun w => (Complex.exp w - 1 - w) / w ^ 2) z :=
            ((Complex.differentiableAt_exp.sub (differentiableAt_const 1)).sub
              differentiableAt_id).div (differentiableAt_id.pow 2) (pow_ne_zero 2 hz0)
          exact hd.congr_of_eventuallyEq hev)
      simpa [smul_eq_mul] using hCG
    -- Split `exp z / z^2 = h z + (z^2)⁻¹ + z⁻¹` on each edge
    have hsplit : ∀ z : ℂ, z ≠ 0 →
        Complex.exp z / z ^ 2 = h z + (z ^ 2)⁻¹ + z⁻¹ := by
      intro z hz
      rw [hh_div z hz]
      field_simp [hz]
      ring
    have hedge_h : ∀ (c : ℝ), c ≠ 0 →
        (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (c : ℂ) * I) / ((x : ℂ) + (c : ℂ) * I) ^ 2) =
        (∫ x : ℝ in (-R)..1, h ((x : ℂ) + (c : ℂ) * I)) +
        (∫ x : ℝ in (-R)..1, (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) +
        (∫ x : ℝ in (-R)..1, ((x : ℂ) + (c : ℂ) * I)⁻¹) := by
      intro c hc
      have hne : ∀ x : ℝ, (x : ℂ) + (c : ℂ) * I ≠ 0 := fun x heq => by
        have := congrArg Complex.im heq; simp [hc] at this
      have hlin : Continuous (fun x : ℝ => (x : ℂ) + (c : ℂ) * I) :=
        Complex.continuous_ofReal.add continuous_const
      have hc1 : IntervalIntegrable (fun x : ℝ => h ((x : ℂ) + (c : ℂ) * I)) volume (-R) 1 :=
        (hh_cont.comp hlin).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun x : ℝ => (((x : ℂ) + (c : ℂ) * I) ^ 2)⁻¹) volume (-R) 1 :=
        ((hlin.pow 2).continuousOn.inv₀ fun x _ => pow_ne_zero 2 (hne x)).intervalIntegrable
      have hc3 : IntervalIntegrable (fun x : ℝ => ((x : ℂ) + (c : ℂ) * I)⁻¹) volume (-R) 1 :=
        (hlin.continuousOn.inv₀ fun x _ => hne x).intervalIntegrable
      rw [← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_add (hc1.add hc2) hc3]
      exact intervalIntegral.integral_congr fun x _ => hsplit _ (hne x)
    have hedge_v : ∀ (a : ℝ), a ≠ 0 →
        (∫ y : ℝ in (-R)..R, Complex.exp ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I) ^ 2) =
        (∫ y : ℝ in (-R)..R, h ((a : ℂ) + (y : ℂ) * I)) +
        (∫ y : ℝ in (-R)..R, (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) +
        (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹) := by
      intro a ha
      have hne : ∀ y : ℝ, (a : ℂ) + (y : ℂ) * I ≠ 0 := fun y heq => by
        have := congrArg Complex.re heq; simp [ha] at this
      have hlin : Continuous (fun y : ℝ => (a : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc1 : IntervalIntegrable (fun y : ℝ => h ((a : ℂ) + (y : ℂ) * I)) volume (-R) R :=
        (hh_cont.comp hlin).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun y : ℝ => (((a : ℂ) + (y : ℂ) * I) ^ 2)⁻¹) volume (-R) R :=
        ((hlin.pow 2).continuousOn.inv₀ fun y _ => pow_ne_zero 2 (hne y)).intervalIntegrable
      have hc3 : IntervalIntegrable (fun y : ℝ => ((a : ℂ) + (y : ℂ) * I)⁻¹) volume (-R) R :=
        (hlin.continuousOn.inv₀ fun y _ => hne y).intervalIntegrable
      rw [← intervalIntegral.integral_add hc1 hc2, ← intervalIntegral.integral_add (hc1.add hc2) hc3]
      exact intervalIntegral.integral_congr fun y _ => hsplit _ (hne y)
    have hv1 := hedge_v 1 one_ne_zero
    simp only [Complex.ofReal_one] at hv1
    rw [hedge_h (-R) (neg_ne_zero.mpr hRpos.ne'), hedge_h R hRpos.ne',
      hv1, hedge_v (-R) (neg_ne_zero.mpr hRpos.ne')]
    have hinv1 := integral_boundary_rect_inv hR
    have hinv2 := integral_boundary_rect_inv_sq hR
    push_cast at hinv1 hinv2 hh_zero ⊢
    linear_combination hh_zero + hinv2 + hinv1
  -- Send `R → +∞`: top, bottom, and left edges vanish
  have hhoriz_zero : ∀ (σ : ℝ), |σ| = 1 →
      Tendsto (fun R : ℝ =>
        ∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) /
          ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) ^ 2) atTop (𝓝 0) := by
    intro σ hσ
    have hlim : Tendsto (fun R : ℝ => Real.exp 1 / R ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa using tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    have hle : -R ≤ 1 := by linarith
    have hpt : ∀ x ∈ Ioc (-R) 1,
        ‖Complex.exp ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) /
          ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) ^ 2‖ ≤ Real.exp x / R ^ 2 := by
      intro x _
      rw [norm_div, Complex.norm_exp, norm_pow]
      have hre : ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I).re = x := by simp
      have him : R ≤ ‖(x : ℂ) + ((σ * R : ℝ) : ℂ) * I‖ := by
        have h1 : |((x : ℂ) + ((σ * R : ℝ) : ℂ) * I).im| = R := by
          simp [abs_mul, hσ, abs_of_pos hRpos]
        calc R = |((x : ℂ) + ((σ * R : ℝ) : ℂ) * I).im| := h1.symm
          _ ≤ ‖(x : ℂ) + ((σ * R : ℝ) : ℂ) * I‖ := Complex.abs_im_le_norm _
      rw [hre]
      gcongr
    calc ‖∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) /
            ((x : ℂ) + ((σ * R : ℝ) : ℂ) * I) ^ 2‖
        ≤ ∫ x : ℝ in (-R)..1, Real.exp x / R ^ 2 := by
          refine intervalIntegral.norm_integral_le_of_norm_le hle ?_
            ((Real.continuous_exp.div_const _).intervalIntegrable _ _)
          exact Eventually.of_forall hpt
      _ = (Real.exp 1 - Real.exp (-R)) / R ^ 2 := by
          rw [intervalIntegral.integral_div, integral_exp]
      _ ≤ Real.exp 1 / R ^ 2 := by
          gcongr; linarith [Real.exp_pos (-R)]
  have hleft_zero : Tendsto (fun R : ℝ =>
      I * ∫ y : ℝ in (-R)..R, Complex.exp ((-R : ℝ) + (y : ℂ) * I) /
        ((-R : ℝ) + (y : ℂ) * I) ^ 2) atTop (𝓝 0) := by
    have hlim : Tendsto (fun R : ℝ => 2 * Real.exp (-R) / R) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => Real.exp (-R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have h2 : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      simpa [div_eq_mul_inv] using (h1.const_mul 2).mul h2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Complex.exp ((-R : ℝ) + (y : ℂ) * I) /
            ((-R : ℝ) + (y : ℂ) * I) ^ 2‖
        ≤ (Real.exp (-R) / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y _ => ?_
          rw [norm_div, Complex.norm_exp, norm_pow]
          have hre : ((-R : ℝ) + (y : ℂ) * I).re = -R := by simp
          have hlo : R ≤ ‖(-R : ℝ) + (y : ℂ) * I‖ := by
            have h1 : |((-R : ℝ) + (y : ℂ) * I).re| = R := by simp [abs_of_pos hRpos]
            calc R = |((-R : ℝ) + (y : ℂ) * I).re| := h1.symm
              _ ≤ ‖(-R : ℝ) + (y : ℂ) * I‖ := Complex.abs_re_le_norm _
          rw [hre]; gcongr
      _ = 2 * Real.exp (-R) / R := by
          have : |R - (-R)| = 2 * R := by rw [sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith)]
          rw [this]; field_simp [hRpos.ne']
  -- Right edge tends to `I * ∫ y : ℝ, exp(1 + yI) / (1 + yI)^2`
  have hright_int : Integrable (fun y : ℝ =>
      Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) := by
    have hdom : Integrable (fun y : ℝ => Real.exp 1 * (1 + y ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul _
    refine hdom.mono' ?_ ?_
    · have hlin : Continuous (fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc : Continuous (fun y : ℝ =>
          Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) := by
        refine (Complex.continuous_exp.comp hlin).div (hlin.pow 2) fun y => ?_
        apply pow_ne_zero 2
        intro h; have := congrArg Complex.re h; simp at this
      exact hc.aestronglyMeasurable
    · refine Eventually.of_forall fun y => ?_
      rw [norm_div, Complex.norm_exp, norm_pow]
      have hre : ((1 : ℂ) + (y : ℂ) * I).re = 1 := by simp
      have hsq : ‖(1 : ℂ) + (y : ℂ) * I‖ ^ 2 = 1 + y ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
      rw [hre, hsq, div_eq_mul_inv]
  have hright_lim : Tendsto (fun R : ℝ =>
      I * ∫ y : ℝ in (-R)..R, Complex.exp ((1 : ℂ) + (y : ℂ) * I) /
        ((1 : ℂ) + (y : ℂ) * I) ^ 2) atTop
      (𝓝 (I * ∫ y : ℝ, Complex.exp ((1 : ℂ) + (y : ℂ) * I) /
        ((1 : ℂ) + (y : ℂ) * I) ^ 2)) :=
    (intervalIntegral_tendsto_integral hright_int tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have hsum_lim : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I) ^ 2) -
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I) ^ 2) +
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) -
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((-R : ℝ) + (y : ℂ) * I) / ((-R : ℝ) + (y : ℂ) * I) ^ 2))
      atTop (𝓝 (I * ∫ y : ℝ, Complex.exp ((1 : ℂ) + (y : ℂ) * I) /
        ((1 : ℂ) + (y : ℂ) * I) ^ 2)) := by
    have hB := hhoriz_zero (-1) (by simp)
    have hT := hhoriz_zero 1 (by simp)
    simp only [neg_one_mul, one_mul] at hB hT
    simpa using ((hB.sub hT).add hright_lim).sub hleft_zero
  have hconst_lim : Tendsto (fun R : ℝ =>
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (-R : ℝ) * I) / ((x : ℂ) + (-R : ℝ) * I) ^ 2) -
      (∫ x : ℝ in (-R)..1, Complex.exp ((x : ℂ) + (R : ℝ) * I) / ((x : ℂ) + (R : ℝ) * I) ^ 2) +
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2) -
      I * (∫ y : ℝ in (-R)..R, Complex.exp ((-R : ℝ) + (y : ℂ) * I) / ((-R : ℝ) + (y : ℂ) * I) ^ 2))
      atTop (𝓝 (2 * π * I)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      exact (hrect R hR).symm)
  exact tendsto_nhds_unique hsum_lim hconst_lim

/-- Unit Bromwich evaluation: `∫_{Γ(1, α)} e^z / z dz = 2πi` for every `α > 0`. -/
private lemma sectorContourInt_exp_div_unit {α : ℝ} (hα : 0 < α) :
    sectorContourInt 1 α (fun z => z⁻¹ * Complex.exp z) = 2 * π * I := by
  -- Step 1: Integration by parts gives `∫_{Γ(1, β)} z⁻¹ e^z dz = ∫_{Γ(1, β)} (z^2)⁻¹ e^z dz` for `β > 0`
  have hibp : ∀ β : ℝ, 0 < β →
      sectorContourInt 1 β (fun z => z⁻¹ * Complex.exp z) =
        sectorContourInt 1 β (fun z => (z ^ 2)⁻¹ * Complex.exp z) := by
    intro β hβ
    have hray : ∀ d : ℂ, d.re = -β → |d.im| = 1 →
        (∫ u in Ioi (0 : ℝ), d • (((1 : ℂ) + (u : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) -
        (∫ u in Ioi (0 : ℝ), d • ((((1 : ℂ) + (u : ℂ) * d) ^ 2)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) =
          -Complex.exp 1 := by
      intro d hdre hdim
      have hne : ∀ u : ℝ, 0 ≤ u → (1 : ℂ) + (u : ℂ) * d ≠ 0 := by
        intro u hu heq
        have him := congrArg Complex.im heq
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add,
          zero_im] at him
        have hu0 : u = 0 := by
          have := congrArg abs him; rw [abs_mul, hdim, mul_one, abs_of_nonneg hu, abs_zero] at this
          exact this
        rw [hu0] at heq; simp at heq
      have hI1 : IntegrableOn (fun u : ℝ =>
          d • (((1 : ℂ) + (u : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) (Ioi 0) := by
        simpa using integrableOn_ray_exp_div (v := 1) (w := 0) (d := d) (t := 1)
          one_pos (by linarith) fun u hu => hne u hu
      have hI2 : IntegrableOn (fun u : ℝ =>
          d • ((((1 : ℂ) + (u : ℂ) * d) ^ 2)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) (Ioi 0) := by
        have hdom : IntegrableOn (fun u : ℝ =>
            (‖d‖ * (1 + β) ^ 2 * Real.exp 1) * Real.exp (-β * u)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _
        refine hdom.mono' ?_ ?_
        · have hlin : Continuous (fun u : ℝ => (1 : ℂ) + (u : ℂ) * d) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          have hc : ContinuousOn (fun u : ℝ =>
              d • ((((1 : ℂ) + (u : ℂ) * d) ^ 2)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) (Ioi 0) :=
            ContinuousOn.const_smul
              (((hlin.pow 2).continuousOn.inv₀ fun u hu => pow_ne_zero 2 (hne u hu.out.le)).mul
                (Complex.continuous_exp.comp hlin).continuousOn) d
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_exp]
          have hre : ((1 : ℂ) + (u : ℂ) * d).re = 1 - β * u := by simp [hdre]; ring
          have hlo : 1 ≤ (1 + β) * ‖(1 : ℂ) + (u : ℂ) * d‖ := by
            have h1 : 1 - β * u ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
              rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
            have h2 : u ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
              have him : |((1 : ℂ) + (u : ℂ) * d).im| = u := by
                simp [abs_mul, abs_of_nonneg hu.out.le, hdim]
              calc u = |((1 : ℂ) + (u : ℂ) * d).im| := him.symm
                _ ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := Complex.abs_im_le_norm _
            nlinarith
          have hlo' : (1 + β)⁻¹ ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
            rw [inv_le_iff_one_le_mul₀' (by linarith)]; exact hlo
          have hinv : (‖(1 : ℂ) + (u : ℂ) * d‖ ^ 2)⁻¹ ≤ (1 + β) ^ 2 := by
            rw [← inv_pow]
            have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + β)) hlo'
            rw [inv_inv] at this
            exact pow_le_pow_left₀ (by positivity) this 2
          rw [hre, sub_eq_add_neg, Real.exp_add, ← neg_mul]
          calc ‖d‖ * ((‖(1 : ℂ) + (u : ℂ) * d‖ ^ 2)⁻¹ * (Real.exp 1 * Real.exp (-β * u)))
              ≤ ‖d‖ * ((1 + β) ^ 2 * (Real.exp 1 * Real.exp (-β * u))) := by gcongr
            _ = ‖d‖ * (1 + β) ^ 2 * Real.exp 1 * Real.exp (-β * u) := by ring
      rw [← integral_sub hI1 hI2]
      have hderiv : ∀ u ∈ Ici (0 : ℝ),
          HasDerivAt (fun u : ℝ => ((1 : ℂ) + (u : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))
            (d • (((1 : ℂ) + (u : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d)) -
              d • ((((1 : ℂ) + (u : ℂ) * d) ^ 2)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d))) u := by
        intro u hu
        have hlin : HasDerivAt (fun u : ℝ => (1 : ℂ) + (u : ℂ) * d) d u := by
          simpa using ((hasDerivAt_id' u).ofReal_comp.mul_const d).const_add 1
        have hprod := (hlin.inv (hne u hu)).mul hlin.cexp
        refine hprod.congr_deriv ?_
        simp only [smul_eq_mul, Pi.inv_apply]; ring
      have htop : Tendsto (fun u : ℝ =>
          ((1 : ℂ) + (u : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (u : ℂ) * d)) atTop (𝓝 0) := by
        have hlim : Tendsto (fun u : ℝ => (1 + β) * Real.exp (1 - β * u)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun u : ℝ => 1 - β * u) atTop atBot := by
            have : (fun u : ℝ => 1 - β * u) = fun u => 1 + (-β) * u := by funext u; ring
            rw [this]
            exact tendsto_atBot_add_const_left _ 1
              (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
          simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (1 + β)
        refine squeeze_zero_norm' ?_ hlim
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
        rw [norm_mul, norm_inv, Complex.norm_exp]
        have hre : ((1 : ℂ) + (u : ℂ) * d).re = 1 - β * u := by simp [hdre]; ring
        have hlo : (1 + β)⁻¹ ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
          rw [inv_le_iff_one_le_mul₀' (by linarith)]
          have h1 : 1 - β * u ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
            rw [← hre]; exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
          have h2 : u ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := by
            have him : |((1 : ℂ) + (u : ℂ) * d).im| = u := by simp [abs_mul, abs_of_nonneg hu, hdim]
            calc u = |((1 : ℂ) + (u : ℂ) * d).im| := him.symm
              _ ≤ ‖(1 : ℂ) + (u : ℂ) * d‖ := Complex.abs_im_le_norm _
          nlinarith
        have hinv : ‖(1 : ℂ) + (u : ℂ) * d‖⁻¹ ≤ 1 + β := by
          have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < 1 + β)) hlo
          rwa [inv_inv] at this
        rw [hre]; gcongr
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hI1.sub hI2) htop]
      simp
    have hU := hray (rayUp β) (rayUp_re β) (by simp [rayUp])
    have hD := hray (rayDn β) (rayDn_re β) (by simp [rayDn])
    unfold sectorContourInt
    linear_combination hU - hD
  -- Step 2: `β ↦ sectorContourInt 1 β (fun z => z⁻¹ * exp z)` is constant for `β > 0`
  have hconst : ∀ β : ℝ, 0 < β →
      sectorContourInt 1 β (fun z => z⁻¹ * Complex.exp z) =
        sectorContourInt 1 α (fun z => z⁻¹ * Complex.exp z) := by
    intro β hβ
    have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ (fun z => z⁻¹ * Complex.exp z) {0}ᶜ := fun z hz =>
      ((differentiableAt_id.inv (Set.mem_compl_singleton_iff.mp hz)).mul
        Complex.differentiableAt_exp).differentiableWithinAt
    have hmem : ∀ (σ : ℝ), |σ| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
        ((1 - s : ℝ) : ℂ) * 1 + (s : ℂ) * 1 +
          (u : ℂ) * (((1 - s : ℝ) : ℂ) * ((-β : ℂ) + (σ : ℂ) * I) +
            (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) ∈ ({0}ᶜ : Set ℂ) := by
      intro σ hσ s hs u hu heq
      have him := congrArg Complex.im heq
      simp only [add_im, mul_im, ofReal_re, ofReal_im, mul_zero, add_zero,
        zero_mul, neg_im, neg_zero, I_re, I_im, mul_one, zero_add, zero_im] at him
      have him' : u * σ = 0 := by linarith
      have hu0 : u = 0 := by
        have := congrArg abs him'
        rw [abs_mul, abs_of_nonneg hu, hσ, mul_one, abs_zero] at this
        exact this
      rw [hu0] at heq
      have hre := congrArg Complex.re heq
      simp at hre
    have hmin : 0 < min β α := lt_min hβ hα
    let M : ℝ → ℝ := fun R => (R * |α - β|) * Real.exp (1 - min β α * R)
    have hM : Tendsto M atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => (R * |α - β|) * Real.exp (-(min β α) * R)) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have hcomp := (hpow.comp (Tendsto.const_mul_atTop hmin tendsto_id)).const_mul
          (|α - β| / min β α)
        simp only [mul_zero] at hcomp
        refine hcomp.congr fun R => ?_
        simp only [Function.comp_apply, pow_one, id_eq]
        rw [show -(min β α * R) = -(min β α) * R by ring]
        field_simp [hmin.ne']
      have h2 := h1.const_mul (Real.exp 1)
      simp only [mul_zero] at h2
      refine h2.congr fun R => ?_
      dsimp only [M]
      rw [show 1 - min β α * R = 1 + (-(min β α) * R) by ring, Real.exp_add]; ring
    have hTail : ∀ (σ : ℝ), |σ| = 1 → ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖((1 - 1 : ℂ) + (R : ℂ) * (((-α : ℂ) + (σ : ℂ) * I) - ((-β : ℂ) + (σ : ℂ) * I))) •
          ((((1 - s : ℝ) : ℂ) * 1 + (s : ℂ) * 1 +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-β : ℂ) + (σ : ℂ) * I) +
              (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))⁻¹ *
            Complex.exp (((1 - s : ℝ) : ℂ) * 1 + (s : ℂ) * 1 +
              (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-β : ℂ) + (σ : ℂ) * I) +
                (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))))‖ ≤ M R := by
      intro σ hσ
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR s hs
      have hRpos : 0 < R := lt_of_lt_of_le one_pos hR
      rw [sub_self, zero_add, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_inv,
        Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hRpos]
      have hdiff_d : ((-α : ℂ) + (σ : ℂ) * I) - ((-β : ℂ) + (σ : ℂ) * I) = ((β - α : ℝ) : ℂ) := by
        push_cast; ring
      rw [hdiff_d, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      set z : ℂ := ((1 - s : ℝ) : ℂ) * 1 + (s : ℂ) * 1 +
        (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-β : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I))
      have hz_im : |z.im| = R := by
        have hzim : z.im = R * σ := by
          simp only [z, add_im, mul_im, ofReal_re, ofReal_im, neg_im, neg_zero,
            I_re, I_im, mul_zero, zero_mul, add_zero, zero_add, mul_one]
          ring
        rw [hzim, abs_mul, abs_of_pos hRpos, hσ, mul_one]
      have hz_norm : 1 ≤ ‖z‖ := hR.trans (hz_im ▸ Complex.abs_im_le_norm z)
      have hz_re : z.re ≤ 1 - min β α * R := by
        have : z.re = 1 - ((1 - s) * β + s * α) * R := by simp [z]; ring
        rw [this]
        have hcomb : min β α ≤ (1 - s) * β + s * α := by
          have := min_le_left β α; have := min_le_right β α; nlinarith [hs.1, hs.2]
        nlinarith
      have hinv : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz_norm
      have hexp : Real.exp z.re ≤ Real.exp (1 - min β α * R) := Real.exp_le_exp.mpr hz_re
      calc R * |α - β| * (‖z‖⁻¹ * Real.exp z.re)
          ≤ R * |α - β| * (1 * Real.exp (1 - min β α * R)) := by gcongr
        _ = M R := by simp [M]
    refine sectorContourInt_homotopy_eq hU hdiff ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
    · intro s hs u hu; simpa [rayUp] using hmem 1 (by simp) s hs u hu
    · intro s hs u hu; simpa [rayDn, sub_eq_add_neg] using hmem (-1) (by simp) s hs u hu
    · simpa using integrableOn_ray_exp_div (v := 1) (w := 0) (d := rayUp β) (t := 1)
        one_pos (by simp [hβ]) fun u hu heq => by
          have := congrArg Complex.im heq; simp [rayUp] at this; rw [this] at heq; simp at heq
    · simpa using integrableOn_ray_exp_div (v := 1) (w := 0) (d := rayDn β) (t := 1)
        one_pos (by simp [hβ]) fun u hu heq => by
          have := congrArg Complex.im heq; simp [rayDn] at this; rw [this] at heq; simp at heq
    · simpa using integrableOn_ray_exp_div (v := 1) (w := 0) (d := rayUp α) (t := 1)
        one_pos (by simp [hα]) fun u hu heq => by
          have := congrArg Complex.im heq; simp [rayUp] at this; rw [this] at heq; simp at heq
    · simpa using integrableOn_ray_exp_div (v := 1) (w := 0) (d := rayDn α) (t := 1)
        one_pos (by simp [hα]) fun u hu heq => by
          have := congrArg Complex.im heq; simp [rayDn] at this; rw [this] at heq; simp at heq
    · simpa [rayUp] using hTail 1 (by simp)
    · simpa [rayDn, sub_eq_add_neg] using hTail (-1) (by simp)
  -- Step 3: Send `β → 0⁺` in `sectorContourInt 1 β (fun z => (z^2)⁻¹ * exp z)` by dominated convergence
  have hlim_ray : ∀ (σ : ℝ), |σ| = 1 →
      Tendsto (fun β : ℝ =>
        ∫ u in Ioi (0 : ℝ), (((-β : ℂ) + (σ : ℂ) * I) •
          ((((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) ^ 2)⁻¹ *
            Complex.exp ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)))))
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u in Ioi (0 : ℝ), ((σ : ℂ) * I) *
          ((((1 : ℂ) + (u : ℂ) * ((σ : ℂ) * I)) ^ 2)⁻¹ *
            Complex.exp ((1 : ℂ) + (u : ℂ) * ((σ : ℂ) * I))))) := by
    intro σ hσ
    let bound : ℝ → ℝ := fun u => 6 * Real.exp 1 * (1 + u ^ 2)⁻¹
    have hbound_int : IntegrableOn bound (Ioi 0) :=
      (integrable_inv_one_add_sq.const_mul (6 * Real.exp 1)).integrableOn
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with β hβ
      have hne : ∀ u ∈ Ioi (0 : ℝ), (1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I) ≠ 0 := by
        intro u hu heq
        have him := congrArg Complex.im heq
        simp only [add_im, one_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_add,
          neg_im, neg_zero, I_re, I_im, mul_one, zero_im] at him
        have := congrArg abs him
        rw [abs_mul, abs_of_pos hu.out, hσ, mul_one, abs_zero] at this
        linarith [hu.out]
      have hlin : Continuous (fun u : ℝ => (1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hc : ContinuousOn (fun u : ℝ => ((-β : ℂ) + (σ : ℂ) * I) •
          ((((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) ^ 2)⁻¹ *
            Complex.exp ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)))) (Ioi 0) :=
        ContinuousOn.const_smul
          (((hlin.pow 2).continuousOn.inv₀ fun u hu => pow_ne_zero 2 (hne u hu)).mul
            (Complex.continuous_exp.comp hlin).continuousOn) ((-β : ℂ) + (σ : ℂ) * I)
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with β hβ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu.out
      rw [smul_eq_mul, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_exp]
      have hd_le : ‖(-β : ℂ) + (σ : ℂ) * I‖ ≤ 2 := by
        calc ‖(-β : ℂ) + (σ : ℂ) * I‖ ≤ ‖(-β : ℂ)‖ + ‖(σ : ℂ) * I‖ := norm_add_le _ _
          _ = β + 1 := by simp [abs_of_pos hβ.1, hσ]
          _ ≤ 2 := by linarith [hβ.2]
      have hre : ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)).re = 1 - β * u := by simp; ring
      have him : ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)).im = u * σ := by simp
      have hsq_ge : (1 + u ^ 2) / 3 ≤ ‖(1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hσ2 : σ ^ 2 = 1 := by rw [← sq_abs, hσ]; norm_num
        have h1 : (1 - β * u) ^ 2 + (u * σ) ^ 2 = 1 - 2 * β * u + (β ^ 2 + 1) * u ^ 2 := by
          linear_combination u ^ 2 * hσ2
        have h2 : 0 ≤ (1 - 3 / 2 * u) ^ 2 := sq_nonneg _
        have h3 : β * u ≤ (1 / 2) * u := by nlinarith [hβ.2]
        nlinarith [sq_nonneg β]
      have hinv : (‖(1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)‖ ^ 2)⁻¹ ≤ 3 * (1 + u ^ 2)⁻¹ := by
        have hpos : 0 < (1 + u ^ 2) / 3 := by positivity
        have := inv_anti₀ hpos hsq_ge
        simpa [div_eq_mul_inv, mul_comm] using this
      have hexp : Real.exp ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)).re ≤ Real.exp 1 := by
        rw [hre]; exact Real.exp_le_exp.mpr (by nlinarith [hβ.1])
      calc ‖(-β : ℂ) + (σ : ℂ) * I‖ *
            ((‖(1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)‖ ^ 2)⁻¹ *
              Real.exp ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)).re)
          ≤ 2 * (3 * (1 + u ^ 2)⁻¹ * Real.exp 1) := by gcongr
        _ = bound u := by simp [bound]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      have hne : ((1 : ℂ) + (u : ℂ) * ((σ : ℂ) * I)) ^ 2 ≠ 0 := by
        apply pow_ne_zero 2
        intro h; have := congrArg Complex.re h; simp at this
      have hc : ContinuousAt (fun β : ℝ =>
          ((-β : ℂ) + (σ : ℂ) * I) •
            ((((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) ^ 2)⁻¹ *
              Complex.exp ((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)))) 0 := by
        have hdir : Continuous (fun β : ℝ => ((-β : ℂ) + (σ : ℂ) * I)) :=
          Complex.continuous_ofReal.neg.add continuous_const
        have hlin : Continuous (fun β : ℝ => (1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) :=
          continuous_const.add (continuous_const.mul hdir)
        have h2 : ContinuousAt (fun β : ℝ =>
            (((1 : ℂ) + (u : ℂ) * ((-β : ℂ) + (σ : ℂ) * I)) ^ 2)⁻¹) 0 :=
          (hlin.pow 2).continuousAt.inv₀ (by simpa using hne)
        exact hdir.continuousAt.smul (h2.mul (Complex.continuous_exp.comp hlin).continuousAt)
      simpa [smul_eq_mul] using hc.continuousWithinAt.tendsto
  have hlim_sub : Tendsto (fun β : ℝ => sectorContourInt 1 β (fun z => (z ^ 2)⁻¹ * Complex.exp z))
      (𝓝[>] (0 : ℝ))
      (𝓝 (I * ∫ y : ℝ, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2)) := by
    have hU := hlim_ray 1 (by simp)
    have hD := hlim_ray (-1) (by simp)
    have hsub := hU.sub hD
    have htarget :
        (∫ u in Ioi (0 : ℝ), ((1 : ℂ) * I) *
          ((((1 : ℂ) + (u : ℂ) * ((1 : ℂ) * I)) ^ 2)⁻¹ *
            Complex.exp ((1 : ℂ) + (u : ℂ) * ((1 : ℂ) * I)))) -
        (∫ u in Ioi (0 : ℝ), ((-1 : ℂ) * I) *
          ((((1 : ℂ) + (u : ℂ) * ((-1 : ℂ) * I)) ^ 2)⁻¹ *
            Complex.exp ((1 : ℂ) + (u : ℂ) * ((-1 : ℂ) * I)))) =
        I * ∫ y : ℝ, Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2 := by
      let g : ℝ → ℂ := fun y => Complex.exp ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) ^ 2
      have hg_int : Integrable g := by
        have hdom : Integrable (fun y : ℝ => Real.exp 1 * (1 + y ^ 2)⁻¹) :=
          integrable_inv_one_add_sq.const_mul _
        refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
        · have hlin : Continuous (fun y : ℝ => (1 : ℂ) + (y : ℂ) * I) :=
            continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
          exact ((Complex.continuous_exp.comp hlin).div (hlin.pow 2) fun y =>
            pow_ne_zero 2 fun h => by have := congrArg Complex.re h; simp at this).aestronglyMeasurable
        · dsimp only [g]
          rw [norm_div, Complex.norm_exp, norm_pow]
          have hre : ((1 : ℂ) + (y : ℂ) * I).re = 1 := by simp
          have hsq : ‖(1 : ℂ) + (y : ℂ) * I‖ ^ 2 = 1 + y ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
          rw [hre, hsq, div_eq_mul_inv]
      have h1 : (∫ u in Ioi (0 : ℝ), ((1 : ℂ) * I) *
            ((((1 : ℂ) + (u : ℂ) * ((1 : ℂ) * I)) ^ 2)⁻¹ *
              Complex.exp ((1 : ℂ) + (u : ℂ) * ((1 : ℂ) * I)))) =
          I * ∫ u in Ioi (0 : ℝ), g u := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp only [g]; rw [one_mul, div_eq_inv_mul]
      have h2 : (∫ u in Ioi (0 : ℝ), ((-1 : ℂ) * I) *
            ((((1 : ℂ) + (u : ℂ) * ((-1 : ℂ) * I)) ^ 2)⁻¹ *
              Complex.exp ((1 : ℂ) + (u : ℂ) * ((-1 : ℂ) * I)))) =
          -(I * ∫ u in Iic (0 : ℝ), g u) := by
        have hneg : (∫ u in Ioi (0 : ℝ), g (-u)) = ∫ u in Iic (0 : ℝ), g u := by
          simp [integral_comp_neg_Ioi]
        rw [← hneg, ← neg_mul, ← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        dsimp only [g]
        have harg : (1 : ℂ) + (u : ℂ) * ((-1 : ℂ) * I) = (1 : ℂ) + ((-u : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, div_eq_inv_mul]; ring
      rw [h1, h2, sub_neg_eq_add, ← mul_add, add_comm]
      have hsplit_R : (∫ y in Iic (0 : ℝ), g y) + (∫ y in Ioi (0 : ℝ), g y) = ∫ y : ℝ, g y := by
        rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
          hg_int.integrableOn hg_int.integrableOn, Iic_union_Ioi, setIntegral_univ]
      rw [hsplit_R]
    simp only [Complex.ofReal_one, Complex.ofReal_neg] at hsub
    rw [htarget] at hsub
    refine hsub.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β _
    simp [sectorContourInt, rayUp, rayDn, sub_eq_add_neg]
  have hconst_lim : Tendsto (fun β : ℝ => sectorContourInt 1 β (fun z => (z ^ 2)⁻¹ * Complex.exp z))
      (𝓝[>] (0 : ℝ)) (𝓝 (sectorContourInt 1 α (fun z => z⁻¹ * Complex.exp z))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β hβ
    rw [← hibp β hβ, hconst β hβ]
  rw [tendsto_nhds_unique hconst_lim hlim_sub, bromwich_vertical_integral]

/-- **Scalar Cauchy integral (pole to the left of `Γ`)**: if `w` lies strictly to the left of
`Γ(v, α)` (`w.re < v.re - α * |w.im - v.im|`), then
`∫_Γ e^{tz}/(z - w) dz = 2πi e^{tw}` for `t > 0`. -/
lemma sectorContourInt_exp_div_left {v w : ℂ} {α t : ℝ} (hα : 0 < α) (ht : 0 < t)
    (hw : w.re < v.re - α * |w.im - v.im|) :
    sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) =
      2 * π * I * Complex.exp ((t : ℂ) * w) := by
  set v₁ : ℂ := w + ((t⁻¹ : ℝ) : ℂ)
  -- Step 1: Homotopy from `v` to `v₁ = w + 1/t` at fixed slope `α`
  have hhom : sectorContourInt v α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) =
      sectorContourInt v₁ α (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) := by
    have hU : IsOpen ({w}ᶜ : Set ℂ) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℂ (fun z => (z - w)⁻¹ * Complex.exp ((t : ℂ) * z)) {w}ᶜ := by
      intro z hz
      exact (((differentiableAt_id.sub (differentiableAt_const w)).inv (sub_ne_zero.mpr hz)).mul
        ((differentiableAt_id.const_mul (t : ℂ)).cexp)).differentiableWithinAt
    have havoid : ∀ (σ : ℝ), |σ| = 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ u : ℝ, 0 ≤ u →
        ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ + (u : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) ≠ w := by
      intro σ hσ s hs u hu heq
      have hre := congrArg Complex.re heq
      have him := congrArg Complex.im heq
      simp only [add_re, mul_re, ofReal_re, ofReal_im, neg_re, I_re, I_im, mul_zero, sub_zero,
        add_zero, mul_one, v₁, add_im, mul_im, neg_im, neg_zero, zero_add] at hre him
      have habs : u = (1 - s) * |w.im - v.im| := by
        have h1 : u * σ = (1 - s) * (w.im - v.im) := by linarith
        have := congrArg abs h1
        rw [abs_mul, abs_of_nonneg hu, hσ, mul_one, abs_mul, abs_of_nonneg (by linarith [hs.2])]
          at this
        exact this
      have hre' : (1 - s) * (v.re - w.re) + s * t⁻¹ - α * u = 0 := by linarith
      rw [habs] at hre'
      have htinv : 0 < t⁻¹ := inv_pos.mpr ht
      have hgap : 0 < v.re - w.re - α * |w.im - v.im| := by linarith
      have hpos : 0 < (1 - s) * (v.re - w.re - α * |w.im - v.im|) + s * t⁻¹ := by
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp [hgap]
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hs.2]) hgap.le) (mul_pos hs0 htinv)
      linarith
    have hI₀U : IntegrableOn (fun u : ℝ => rayUp α •
        ((v + (u : ℂ) * rayUp α - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * rayUp α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayUp] using havoid 1 (by simp) 0 ⟨le_rfl, zero_le_one⟩ u hu
    have hI₀D : IntegrableOn (fun u : ℝ => rayDn α •
        ((v + (u : ℂ) * rayDn α - w)⁻¹ * Complex.exp ((t : ℂ) * (v + (u : ℂ) * rayDn α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayDn, sub_eq_add_neg] using havoid (-1) (by simp) 0 ⟨le_rfl, zero_le_one⟩ u hu
    have hI₁U : IntegrableOn (fun u : ℝ => rayUp α •
        ((v₁ + (u : ℂ) * rayUp α - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * rayUp α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayUp] using havoid 1 (by simp) 1 ⟨zero_le_one, le_rfl⟩ u hu
    have hI₁D : IntegrableOn (fun u : ℝ => rayDn α •
        ((v₁ + (u : ℂ) * rayDn α - w)⁻¹ * Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * rayDn α)))) (Ioi 0) :=
      integrableOn_ray_exp_div ht (by simp [hα]) fun u hu => by
        simpa [rayDn, sub_eq_add_neg] using havoid (-1) (by simp) 1 ⟨zero_le_one, le_rfl⟩ u hu
    let M : ℝ → ℝ := fun R => ‖v₁ - v‖ * Real.exp (t * (max v.re v₁.re - α * R))
    have hM : Tendsto M atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => t * (max v.re v₁.re - α * R)) atTop atBot := by
        have : (fun R : ℝ => t * (max v.re v₁.re - α * R)) =
            fun R => t * max v.re v₁.re + (-(t * α)) * R := by funext R; ring
        rw [this]
        exact tendsto_atBot_add_const_left _ _
          (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
      simpa [M] using (Real.tendsto_exp_atBot.comp h1).const_mul ‖v₁ - v‖
    have hTail : ∀ (σ : ℝ), |σ| = 1 → ∀ᶠ (R : ℝ) in atTop, ∀ s ∈ Icc (0 : ℝ) 1,
        ‖((v₁ - v) + (R : ℂ) * (((-α : ℂ) + (σ : ℂ) * I) - ((-α : ℂ) + (σ : ℂ) * I))) •
          ((((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ +
            (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
              (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)) - w)⁻¹ *
            Complex.exp ((t : ℂ) * (((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ +
              (R : ℂ) * (((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
                (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)))))‖ ≤ M R := by
      intro σ hσ
      filter_upwards [eventually_ge_atTop (|v.im - w.im| + 1)] with R hR s hs
      have hR0 : 0 ≤ R := le_trans (by positivity) hR
      have hdir : ((1 - s : ℝ) : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) +
          (s : ℂ) * ((-α : ℂ) + (σ : ℂ) * I) = (-α : ℂ) + (σ : ℂ) * I := by push_cast; ring
      rw [sub_self, mul_zero, add_zero, hdir, smul_eq_mul, norm_mul, norm_mul, norm_inv,
        Complex.norm_exp]
      set z : ℂ := ((1 - s : ℝ) : ℂ) * v + (s : ℂ) * v₁ + (R : ℂ) * ((-α : ℂ) + (σ : ℂ) * I)
      have hz_im : (z - w).im = (1 - s) * (v.im - w.im) + R * σ := by simp [z, v₁]; ring
      have hz_norm : 1 ≤ ‖z - w‖ := by
        have h1 : |R * σ| - |(1 - s) * (v.im - w.im)| ≤ |(1 - s) * (v.im - w.im) + R * σ| := by
          have := abs_sub_abs_le_abs_sub (R * σ) ((1 - s) * (w.im - v.im))
          have habs : |(1 - s) * (w.im - v.im)| = |(1 - s) * (v.im - w.im)| := by
            rw [abs_mul, abs_mul, abs_sub_comm w.im v.im]
          rw [habs] at this
          have heq : R * σ - (1 - s) * (w.im - v.im) = (1 - s) * (v.im - w.im) + R * σ := by ring
          rwa [heq] at this
        rw [abs_mul, abs_of_nonneg hR0, hσ, mul_one, abs_mul,
          abs_of_nonneg (by linarith [hs.2]), ← hz_im] at h1
        have h2 : (1 - s) * |v.im - w.im| ≤ |v.im - w.im| := by nlinarith [hs.1, abs_nonneg (v.im - w.im)]
        exact le_trans (by linarith) (h1.trans (Complex.abs_im_le_norm (z - w)))
      have hz_re : ((t : ℂ) * z).re ≤ t * (max v.re v₁.re - α * R) := by
        have hre : z.re = (1 - s) * v.re + s * v₁.re - α * R := by simp [z]; ring
        have : ((t : ℂ) * z).re = t * z.re := by simp [Complex.mul_re]
        rw [this, hre]
        have hcomb : (1 - s) * v.re + s * v₁.re ≤ max v.re v₁.re := by
          have := le_max_left v.re v₁.re; have := le_max_right v.re v₁.re; nlinarith [hs.1, hs.2]
        nlinarith
      have hinv : ‖z - w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz_norm
      have hexp : Real.exp ((t : ℂ) * z).re ≤ Real.exp (t * (max v.re v₁.re - α * R)) :=
        Real.exp_le_exp.mpr hz_re
      calc ‖v₁ - v‖ * (‖z - w‖⁻¹ * Real.exp ((t : ℂ) * z).re)
          ≤ ‖v₁ - v‖ * (1 * Real.exp (t * (max v.re v₁.re - α * R))) := by gcongr
        _ = M R := by simp [M]
    refine sectorContourInt_homotopy_eq hU hdiff ?_ ?_ hI₀U hI₀D hI₁U hI₁D hM ?_ ?_
    · intro s hs u hu
      have hdir : ((1 - s : ℝ) : ℂ) * rayUp α + (s : ℂ) * rayUp α = (-α : ℂ) + (1 : ℝ) * I := by
        simp only [rayUp]; push_cast; ring
      rw [hdir]; exact havoid 1 (by simp) s hs u hu
    · intro s hs u hu
      have hdir : ((1 - s : ℝ) : ℂ) * rayDn α + (s : ℂ) * rayDn α = (-α : ℂ) + (-1 : ℝ) * I := by
        simp only [rayDn]; push_cast; ring
      rw [hdir]; exact havoid (-1) (by simp) s hs u hu
    · simpa [rayUp] using hTail 1 (by simp)
    · simpa [rayDn, sub_eq_add_neg] using hTail (-1) (by simp)
  -- Step 2: Change of variable `x = t * u` reduces `v₁ = w + 1/t` to `sectorContourInt 1 α`
  rw [hhom]
  have hscale : ∀ d : ℂ,
      (∫ u in Ioi (0 : ℝ), d • ((v₁ + (u : ℂ) * d - w)⁻¹ *
        Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))) =
      Complex.exp ((t : ℂ) * w) *
        (∫ x in Ioi (0 : ℝ), d • (((1 : ℂ) + (x : ℂ) * d)⁻¹ *
          Complex.exp ((1 : ℂ) + (x : ℂ) * d))) := by
    intro d
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    have hch := integral_comp_mul_left_Ioi
      (fun x : ℝ => d • (((1 : ℂ) + (x : ℂ) * d)⁻¹ * Complex.exp ((1 : ℂ) + (x : ℂ) * d))) 0 ht
    simp only [mul_zero] at hch
    have hpt : (fun u : ℝ => d • ((v₁ + (u : ℂ) * d - w)⁻¹ *
          Complex.exp ((t : ℂ) * (v₁ + (u : ℂ) * d)))) =
        fun u => (Complex.exp ((t : ℂ) * w) * (t : ℂ)) *
          (d • (((1 : ℂ) + ((t * u : ℝ) : ℂ) * d)⁻¹ *
            Complex.exp ((1 : ℂ) + ((t * u : ℝ) : ℂ) * d))) := by
      funext u
      have h1 : v₁ + (u : ℂ) * d - w = (t : ℂ)⁻¹ * ((1 : ℂ) + ((t * u : ℝ) : ℂ) * d) := by
        dsimp only [v₁]; push_cast; field_simp [htne]; ring
      have h2 : (t : ℂ) * (v₁ + (u : ℂ) * d) = (t : ℂ) * w + ((1 : ℂ) + ((t * u : ℝ) : ℂ) * d) := by
        dsimp only [v₁]; push_cast; field_simp [htne]; ring
      rw [h1, h2, mul_inv, inv_inv, Complex.exp_add]
      simp only [smul_eq_mul]; ring
    rw [hpt, integral_const_mul, hch, Complex.real_smul, ← mul_assoc]
    have hcoeff : Complex.exp ((t : ℂ) * w) * (t : ℂ) * ((t⁻¹ : ℝ) : ℂ) =
        Complex.exp ((t : ℂ) * w) := by
      push_cast; rw [mul_assoc, mul_inv_cancel₀ htne, mul_one]
    rw [hcoeff]
  unfold sectorContourInt
  rw [hscale (rayUp α), hscale (rayDn α), ← mul_sub]
  change Complex.exp ((t : ℂ) * w) * sectorContourInt 1 α (fun z => z⁻¹ * Complex.exp z) = _
  rw [sectorContourInt_exp_div_unit hα, mul_comm]

end ThermoBlowup.Sectorial
