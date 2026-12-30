/-
# Hermite completeness: polynomials are dense in Gaussian `L²`

The spectral analysis of the Ornstein–Uhlenbeck operators of the paper (Sections `fuelv4`,
`framev4`, `uc8:laplace`, ...) expands in the Hermite basis, which needs *completeness*: a function
`g` with `∫ g²e^{-cx²} < ∞` orthogonal to every polynomial vanishes almost everywhere
(`gauss_poly_complete`). The proof: `h = ge^{-cx²}` has all exponential moments
(`∫|h|e^{k|x|} < ∞`, by `ab ≤ (a² + b²)/2`), so its Fourier transform is the termwise integral of
the exponential series, `∫ e^{itx}h = Σ (it)ⁿ/n! ∫ xⁿh = 0`; the finite measures `h⁺dx`, `h⁻dx`
then have the same characteristic function, hence coincide (`Measure.ext_of_charFun`), so `h = 0`.

On the half-line with Neumann symmetry the even polynomials suffice
(`gauss_even_poly_complete`): the even extension is orthogonal to the odd monomials by symmetry.
-/
import ThermoBlowup.GaussPoincare
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

open Real MeasureTheory Set Filter Topology
open Complex (I)

namespace ThermoBlowup

/-- `e^{-cx²}e^{2k|x|} ≤ e^{2k²/c}e^{-(c/2)x²}`. -/
lemma gauss_lin_le {c k x : ℝ} (hc : 0 < c) :
    Real.exp (-(c * x ^ 2)) * Real.exp (2 * k * |x|) ≤
      Real.exp (2 * k ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ (c * |x| - 2 * k) ^ 2 / (2 * c) := by positivity
  have hx2 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h2 : (c * |x| - 2 * k) ^ 2 / (2 * c) =
      c * x ^ 2 / 2 - 2 * k * |x| + 2 * k ^ 2 / c := by
    rw [div_eq_iff (by positivity)]
    have e : (c * |x| - 2 * k) ^ 2 = c ^ 2 * |x| ^ 2 - 4 * c * k * |x| + 4 * k ^ 2 := by ring
    rw [e, hx2]; field_simp; ring
  nlinarith [h1, h2]

/-- **Exponential moments**: if `∫ g²e^{-cx²} < ∞` then `|g|e^{-cx²}e^{k|x|}` is integrable. -/
lemma gauss_exp_moment {c k : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hgm : AEStronglyMeasurable g volume)
    (hg2 : Integrable (fun x => g x ^ 2 * Real.exp (-(c * x ^ 2)))) :
    Integrable (fun x => |g x| * Real.exp (-(c * x ^ 2)) * Real.exp (k * |x|)) := by
  have hG : Integrable (fun x : ℝ => Real.exp (-(c / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  refine Integrable.mono' ((hg2.div_const 2).add (hG.const_mul (Real.exp (2 * k ^ 2 / c) / 2)))
    ?_ (ae_of_all _ fun x => ?_)
  · exact (hgm.norm.mul (by fun_prop : Continuous fun x : ℝ => Real.exp (-(c * x ^ 2))).aestronglyMeasurable).mul
      (by fun_prop : Continuous fun x : ℝ => Real.exp (k * |x|)).aestronglyMeasurable
  · set u := |g x| * Real.exp (-(c / 2) * x ^ 2) with hu
    set v := Real.exp (-(c / 2) * x ^ 2) * Real.exp (k * |x|) with hv
    have e1 : Real.exp (-(c * x ^ 2)) = Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2) := by
      rw [← Real.exp_add]; ring_nf
    have huv : |g x| * Real.exp (-(c * x ^ 2)) * Real.exp (k * |x|) = u * v := by
      rw [hu, hv, e1]; ring
    have hu2 : u ^ 2 = g x ^ 2 * Real.exp (-(c * x ^ 2)) := by
      rw [hu, e1, mul_pow, sq_abs]; ring
    have hv2 : v ^ 2 ≤ Real.exp (2 * k ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2) := by
      have h := gauss_lin_le (k := k) (x := x) hc
      have hA : Real.exp (-(c / 2) * x ^ 2) ^ 2 = Real.exp (-(c * x ^ 2)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hB : Real.exp (k * |x|) ^ 2 = Real.exp (2 * k * |x|) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e2 : v ^ 2 = Real.exp (-(c * x ^ 2)) * Real.exp (2 * k * |x|) := by
        rw [hv, mul_pow, hA, hB]
      rw [e2]; exact h
    have hamgm : u * v ≤ (u ^ 2 + v ^ 2) / 2 := by nlinarith [sq_nonneg (u - v)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), huv]
    have hgx : 0 ≤ g x ^ 2 * Real.exp (-(c * x ^ 2)) := by positivity
    calc u * v ≤ (u ^ 2 + v ^ 2) / 2 := hamgm
      _ ≤ (g x ^ 2 * Real.exp (-(c * x ^ 2)) +
            Real.exp (2 * k ^ 2 / c) * Real.exp (-(c / 2) * x ^ 2)) / 2 := by
          rw [hu2]; linarith
      _ = g x ^ 2 * Real.exp (-(c * x ^ 2)) / 2 +
            Real.exp (2 * k ^ 2 / c) / 2 * Real.exp (-(c / 2) * x ^ 2) := by ring

set_option maxHeartbeats 4000000 in
/-- **Hermite completeness (polynomial density in Gaussian `L²`)**: a measurable `g` with
`∫ g²e^{-cx²} < ∞` and `∫ g xⁿ e^{-cx²} = 0` for every `n` vanishes almost everywhere. -/
theorem gauss_poly_complete {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg2 : Integrable (fun x => g x ^ 2 * Real.exp (-(c * x ^ 2))))
    (horth : ∀ n : ℕ, ∫ x, g x * x ^ n * Real.exp (-(c * x ^ 2)) = 0) :
    g =ᵐ[volume] 0 := by
  set h : ℝ → ℝ := fun x => g x * Real.exp (-(c * x ^ 2)) with hh
  have hhm : Measurable h := hgm.mul (by fun_prop)
  have hmom : ∀ k : ℝ, Integrable (fun x => |h x| * Real.exp (k * |x|)) := by
    intro k
    refine (gauss_exp_moment (k := k) hc hgm.aestronglyMeasurable hg2).congr
      (ae_of_all _ fun x => ?_)
    simp only [hh, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hI : Integrable h := by
    refine (hmom 0).mono' hhm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]
  -- the Fourier transform of `h` vanishes
  have hF : ∀ t : ℝ, ∫ x, Complex.exp (↑t * ↑x * I) * (h x : ℂ) = 0 := by
    intro t
    set F : ℕ → ℝ → ℂ := fun n x => (↑t * ↑x * I) ^ n / (n.factorial : ℂ) * (h x : ℂ) with hFdef
    have hsum : ∀ x, HasSum (fun n => F n x) (Complex.exp (↑t * ↑x * I) * (h x : ℂ)) := by
      intro x
      have h1 := NormedSpace.expSeries_div_hasSum_exp (↑t * ↑x * I : ℂ)
      rw [← Complex.exp_eq_exp_ℂ] at h1
      exact h1.mul_right _
    have hbound : ∀ n x, ‖F n x‖ ≤ (1 / 2) ^ n * (|h x| * Real.exp ((2 * |t|) * |x|)) := by
      intro n x
      have hn : ‖F n x‖ = (|t| * |x|) ^ n / n.factorial * |h x| := by
        simp [hFdef, norm_pow, Complex.norm_I]
      rw [hn]
      have h1 := Real.pow_div_factorial_le_exp (2 * (|t| * |x|)) (by positivity) n
      have e : (|t| * |x|) ^ n / n.factorial =
          (1 / 2) ^ n * ((2 * (|t| * |x|)) ^ n / n.factorial) := by
        have hm : (2 * (|t| * |x|)) ^ n = 2 ^ n * (|t| * |x|) ^ n := mul_pow 2 _ n
        have h2 : (1 / 2 : ℝ) ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
        rw [hm, ← mul_div_assoc, ← mul_assoc, h2, one_mul]
      rw [e]
      have h2 : Real.exp (2 * (|t| * |x|)) = Real.exp (2 * |t| * |x|) := by ring_nf
      rw [h2] at h1
      have h3 : 0 ≤ |h x| := abs_nonneg _
      have h4 : (0 : ℝ) ≤ (1 / 2) ^ n := by positivity
      calc (1 / 2) ^ n * ((2 * (|t| * |x|)) ^ n / n.factorial) * |h x| ≤
            (1 / 2) ^ n * Real.exp (2 * |t| * |x|) * |h x| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h4) h3
        _ = (1 / 2) ^ n * (|h x| * Real.exp (2 * |t| * |x|)) := by ring
    have hFm : ∀ n, AEStronglyMeasurable (F n) volume := fun n =>
      (by fun_prop : Continuous fun x : ℝ => (↑t * ↑x * I) ^ n / (n.factorial : ℂ)).aestronglyMeasurable.mul
        (Complex.measurable_ofReal.comp hhm).aestronglyMeasurable
    have hFi : ∀ n, Integrable (F n) := fun n =>
      ((hmom (2 * |t|)).const_mul ((1 / 2) ^ n)).mono' (hFm n) (ae_of_all _ (hbound n))
    have hFs : Summable fun n => ∫ x, ‖F n x‖ := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
        (fun n => ?_) (summable_geometric_two.mul_right (∫ x, |h x| * Real.exp ((2 * |t|) * |x|)))
      calc ∫ x, ‖F n x‖ ≤ ∫ x, (1 / 2) ^ n * (|h x| * Real.exp ((2 * |t|) * |x|)) :=
            integral_mono (hFi n).norm ((hmom (2 * |t|)).const_mul _) (hbound n)
        _ = (1 / 2) ^ n * ∫ x, |h x| * Real.exp ((2 * |t|) * |x|) := integral_const_mul _ _
    have h1 := integral_tsum_of_summable_integral_norm hFi hFs
    have h2 : ∫ x, ∑' n, F n x = ∫ x, Complex.exp (↑t * ↑x * I) * (h x : ℂ) := by
      congr 1; ext x; exact (hsum x).tsum_eq
    have h3 : ∀ n, ∫ x, F n x = 0 := by
      intro n
      have e : ∀ x, F n x = ((↑t * I) ^ n / (n.factorial : ℂ)) * ((x ^ n * h x : ℝ) : ℂ) := by
        intro x; simp only [hFdef]; push_cast; ring
      simp_rw [e]
      rw [integral_const_mul, integral_complex_ofReal]
      have h4 : ∫ x, x ^ n * h x = 0 := by
        rw [← horth n]; congr 1; ext x; simp only [hh]; ring
      rw [h4]; simp
    rw [← h2, ← h1]
    simp [h3]
  -- the positive and negative parts have the same characteristic function
  set μp := volume.withDensity (fun x => ENNReal.ofReal (h x)) with hμp
  set μm := volume.withDensity (fun x => ENNReal.ofReal (-h x)) with hμm
  haveI : IsFiniteMeasure μp := isFiniteMeasure_withDensity_ofReal hI.2
  haveI : IsFiniteMeasure μm := isFiniteMeasure_withDensity_ofReal hI.neg.2
  have hmp : Measurable fun x => ENNReal.ofReal (h x) := hhm.ennreal_ofReal
  have hmn : Measurable fun x => ENNReal.ofReal (-h x) := hhm.neg.ennreal_ofReal
  have hcf : charFun μp = charFun μm := by
    funext t
    rw [charFun_apply_real, charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul hmp
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top),
      integral_withDensity_eq_integral_toReal_smul hmn
        (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal']
    have hiP : Integrable (fun x => max (h x) 0 • Complex.exp (↑t * ↑x * I)) := by
      refine hI.norm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (hhm.max measurable_const).aestronglyMeasurable.smul
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * I)).aestronglyMeasurable
      · rw [norm_smul, show (↑t * ↑x * I : ℂ) = ↑(t * x) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
        simp only [mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    have hiM : Integrable (fun x => max (-h x) 0 • Complex.exp (↑t * ↑x * I)) := by
      refine hI.norm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (hhm.neg.max measurable_const).aestronglyMeasurable.smul
          (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑t * ↑x * I)).aestronglyMeasurable
      · rw [norm_smul, show (↑t * ↑x * I : ℂ) = ↑(t * x) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
        simp only [mul_one, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _)
    rw [← sub_eq_zero, ← integral_sub hiP hiM]
    have e : ∀ x, max (h x) 0 • Complex.exp (↑t * ↑x * I) - max (-h x) 0 • Complex.exp (↑t * ↑x * I) =
        Complex.exp (↑t * ↑x * I) * (h x : ℂ) := by
      intro x
      rw [← sub_smul, max_zero_sub_max_neg_zero_eq_self, Complex.real_smul, mul_comm]
    simp_rw [e]
    exact hF t
  have hμ : μp = μm := Measure.ext_of_charFun hcf
  have hae := (withDensity_eq_iff hmp.aemeasurable hmn.aemeasurable
    hI.lintegral_lt_top.ne).mp hμ
  filter_upwards [hae] with x hx
  have hx0 : h x = 0 := by
    rcases lt_trichotomy (h x) 0 with hneg | hzero | hpos
    · have h1 : ENNReal.ofReal (h x) = 0 := ENNReal.ofReal_eq_zero.mpr hneg.le
      have h2 : 0 < ENNReal.ofReal (-h x) := ENNReal.ofReal_pos.mpr (by linarith)
      rw [← hx, h1] at h2
      exact absurd h2 (lt_irrefl 0)
    · exact hzero
    · have h1 : ENNReal.ofReal (-h x) = 0 := ENNReal.ofReal_eq_zero.mpr (by linarith)
      have h2 : 0 < ENNReal.ofReal (h x) := ENNReal.ofReal_pos.mpr hpos
      rw [hx, h1] at h2
      exact absurd h2 (lt_irrefl 0)
  have he := Real.exp_pos (-(c * x ^ 2))
  simp only [hh] at hx0
  simpa using (mul_eq_zero.mp hx0).resolve_right he.ne'

/-- An even function `f(|x|)` integrable on `(0, ∞)` is integrable on `ℝ`. -/
lemma integrable_comp_abs_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn (fun x => f |x|) (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have int_Iic : IntegrableOn (fun x ↦ f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hf
  have h := int_Iic.union hf
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- **Hermite completeness on the Neumann half-line**: a measurable `g` with
`∫_0^∞ g²e^{-cx²} < ∞` and `∫_0^∞ g x^{2n} e^{-cx²} = 0` for every `n` vanishes almost everywhere
on `(0, ∞)`: its even extension is orthogonal to the odd monomials by symmetry and to the even
ones by `∫ F(|x|) = 2∫_0^∞ F`. -/
theorem gauss_even_poly_complete {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg2 : IntegrableOn (fun x => g x ^ 2 * Real.exp (-(c * x ^ 2))) (Ioi 0))
    (horth : ∀ n : ℕ, ∫ x in Ioi 0, g x * x ^ (2 * n) * Real.exp (-(c * x ^ 2)) = 0) :
    ∀ᵐ x ∂(volume.restrict (Ioi 0)), g x = 0 := by
  set G : ℝ → ℝ := fun x => g |x| with hG
  have hGm : Measurable G := hgm.comp continuous_abs.measurable
  have habs2 : ∀ x : ℝ, |x| ^ 2 = x ^ 2 := fun x => sq_abs x
  have hG2 : Integrable (fun x => G x ^ 2 * Real.exp (-(c * x ^ 2))) := by
    obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => g y ^ 2 * Real.exp (-(c * y ^ 2)) := ⟨_, rfl⟩
    have h1 : IntegrableOn (fun x => F |x|) (Ioi 0) := by
      refine hg2.congr_fun (fun x hx => ?_) measurableSet_Ioi
      simp only [hF, abs_of_pos (mem_Ioi.mp hx)]
    have h2 := integrable_comp_abs_of_Ioi h1
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [hF, hG, habs2]
  have horthG : ∀ n : ℕ, ∫ x, G x * x ^ n * Real.exp (-(c * x ^ 2)) = 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- even moments: `∫ F(|x|) = 2∫_0^∞ F`
      obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => g y * y ^ (2 * m) * Real.exp (-(c * y ^ 2)) :=
        ⟨_, rfl⟩
      have e : ∀ x : ℝ, G x * x ^ n * Real.exp (-(c * x ^ 2)) = F |x| := by
        intro x
        simp only [hF, hG, hm, ← two_mul, pow_mul, habs2]
      have h1 : ∫ x in Ioi 0, F x = 0 := by rw [hF]; exact horth m
      calc ∫ x, G x * x ^ n * Real.exp (-(c * x ^ 2)) = ∫ x, F |x| := by
            congr 1; ext x; exact e x
        _ = 2 * ∫ x in Ioi 0, F x := integral_comp_abs
        _ = 0 := by rw [h1, mul_zero]
    · -- odd moments vanish by symmetry
      set φ : ℝ → ℝ := fun x => G x * x ^ n * Real.exp (-(c * x ^ 2)) with hφ
      have hodd : ∀ x, φ (-x) = -φ x := by
        intro x
        simp only [hφ, hG, abs_neg, hm, neg_sq, Odd.neg_pow ⟨m, rfl⟩]
        ring
      have h1 := integral_neg_eq_self φ volume
      simp_rw [hodd, integral_neg] at h1
      show ∫ x, φ x = 0
      linarith
  have hGz := gauss_poly_complete hc hGm hG2 horthG
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [hGz] with x hx hx0
  simpa [hG, abs_of_pos (mem_Ioi.mp hx0)] using hx

end ThermoBlowup
