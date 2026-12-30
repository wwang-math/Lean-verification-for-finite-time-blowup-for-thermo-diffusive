/-
Copyright (c) 2026. All rights reserved.

# The threshold operator on `L²(ℝ)` (Lemma `thresholdv4:lemma`, operator form)

The kernel `S₀(x,y) = √V(x)R₀(x,y)√V(y)` of `ThresholdOperator.lean` is continuous and square
integrable, so it defines a compact operator `S₀` on the complex space `L²(ℝ)`
(`kerOp_compact_of_continuous`). With `e = √3√V|ϑ'|`, `u = √V`, `v = ϑ√V` in `L²`:
`S₀e = e`, `⟨e, S₀y⟩ = ⟨e, y⟩` (the kernel is symmetric), the eigenvalue one is simple, and
hence `B₀ = Q(I - S₀)Q + P` is invertible (Fredholm alternative); `⟨e,e⟩ = 1` and
`⟨e,u⟩⟨v,e⟩ = 3/2`. These are the threshold data of Theorem `lowv4:theorem`.
-/
import ThermoBlowup.KernelOp
import ThermoBlowup.LowSchur

open MeasureTheory Set Filter Topology Complex
open scoped InnerProductSpace ENNReal

namespace ThermoBlowup

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

/-- The threshold kernel as a complex kernel. -/
noncomputable def S0C : ℝ × ℝ → ℂ := fun p => ((S0 p.1 p.2 : ℝ) : ℂ)

lemma S0C_continuous : Continuous S0C := Complex.continuous_ofReal.comp continuous_S0

lemma S0C_memLp : MemLp S0C 2 (volume.prod volume) := by
  rw [memLp_two_iff_integrable_sq_norm S0C_continuous.aestronglyMeasurable]
  convert S0_hilbertSchmidt using 1
  funext p
  simp only [S0C, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **The threshold operator** `S₀` on `L²(ℝ)`. -/
noncomputable def thresholdOp : L2R →L[ℂ] L2R :=
  kerOp (μ := volume) S0C S0C_continuous.measurable (lintegral_sq_lt_top_of_memLp S0C_memLp)

/-- `S₀` is compact. -/
theorem thresholdOp_compact : IsCompactOperator thresholdOp :=
  kerOp_compact_of_continuous continuous_S0 S0C_memLp

lemma thresholdOp_apply_ae (g : L2R) :
    thresholdOp g =ᵐ[volume] fun x => ∫ y, S0C (x, y) * g y :=
  kerOp_apply_ae _ _ _ g

/-- A real square-integrable function as an element of `L²(ℝ)`. -/
lemma memLp_ofReal_of_sq {f : ℝ → ℝ} (hf : Continuous f) (h2 : Integrable fun x => f x ^ 2) :
    MemLp (fun x => (f x : ℂ)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (f := fun x => (f x : ℂ))
    (Complex.continuous_ofReal.comp hf).aestronglyMeasurable]
  convert h2 using 1
  funext x
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma continuous_uVec : Continuous uVec := by
  unfold uVec; exact continuous_thV.sqrt

lemma continuous_vVec : Continuous vVec := by
  unfold vVec; exact continuous_innerTheta.mul continuous_thV.sqrt

lemma innerTheta_le_rho (x : ℝ) : innerTheta x ≤ 1 + max (-x) 0 := by
  rcases le_total x 0 with hx | hx
  · have := innerTheta_le_one_add_abs x
    rw [abs_of_nonpos hx] at this
    rw [max_eq_left (by linarith)]
    exact this
  · have := innerTheta_strictAnti.antitone hx
    rw [innerTheta_zero] at this
    rw [max_eq_right (by linarith)]
    linarith

lemma integrable_vVec_sq : Integrable fun x => vVec x ^ 2 := by
  refine integrable_thV_rho.mono' ((continuous_vVec.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : vVec x ^ 2 = innerTheta x ^ 2 * thV x := by
    unfold vVec; rw [mul_pow, Real.sq_sqrt (thV_pos x).le]
  rw [h1]
  have h2 := innerTheta_le_rho x
  have h3 := innerTheta_pos x
  have h4 := thV_pos x
  have h5 : innerTheta x ^ 2 ≤ (1 + max (-x) 0) ^ 2 := pow_le_pow_left₀ h3.le h2 2
  nlinarith

/-- The threshold vector `e = √3√V|ϑ'|`. -/
noncomputable def eL : L2R := (memLp_ofReal_of_sq continuous_eVec eVec_normalized.1).toLp _

/-- `u = √V`. -/
noncomputable def uL : L2R := (memLp_ofReal_of_sq continuous_uVec uVec_normalized.1).toLp _

/-- `v = ϑ√V`. -/
noncomputable def vL : L2R := (memLp_ofReal_of_sq continuous_vVec integrable_vVec_sq).toLp _

lemma eL_ae : eL =ᵐ[volume] fun x => (eVec x : ℂ) := MemLp.coeFn_toLp _
lemma uL_ae : uL =ᵐ[volume] fun x => (uVec x : ℂ) := MemLp.coeFn_toLp _
lemma vL_ae : vL =ᵐ[volume] fun x => (vVec x : ℂ) := MemLp.coeFn_toLp _

/-- The `L²` inner product of two real square-integrable representatives. -/
lemma inner_ofReal_ae {f g : L2R} {a b : ℝ → ℝ} (hf : f =ᵐ[volume] fun x => (a x : ℂ))
    (hg : g =ᵐ[volume] fun x => (b x : ℂ)) (hab : Integrable fun x => a x * b x) :
    ⟪f, g⟫_ℂ = ((∫ x, a x * b x : ℝ) : ℂ) := by
  rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x h1 h2
  rw [h1, h2, RCLike.inner_apply]
  simp only [Complex.conj_ofReal]
  push_cast
  ring

/-- `⟨e, e⟩ = 1`. -/
theorem eL_inner_self : ⟪eL, eL⟫_ℂ = 1 := by
  rw [inner_ofReal_ae eL_ae eL_ae (by simpa [sq] using eVec_normalized.1)]
  have := eVec_normalized.2
  rw [show (fun x => eVec x * eVec x) = fun x => eVec x ^ 2 by funext x; ring, this]
  simp

/-- `⟨e, u⟩⟨v, e⟩ = 3/2`. -/
theorem eL_uL_vL : ⟪eL, uL⟫_ℂ * ⟪vL, eL⟫_ℂ = 3 / 2 := by
  rw [inner_ofReal_ae eL_ae uL_ae inner_eVec_uVec.1, inner_ofReal_ae vL_ae eL_ae inner_vVec_eVec.1,
    inner_eVec_uVec.2, inner_vVec_eVec.2]
  push_cast
  rw [div_mul_eq_mul_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  push_cast
  ring

/-- **`S₀e = e`** (the Green formula `R₀(V|ϑ'|) = |ϑ'|`). -/
theorem thresholdOp_eL : thresholdOp eL = eL := by
  apply Lp.ext
  filter_upwards [thresholdOp_apply_ae eL, eL_ae] with x h1 h2
  rw [h1, h2]
  have h3 : ∫ y, S0C (x, y) * eL y = ∫ y, ((S0 x y * eVec y : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [eL_ae] with y hy
    rw [hy]
    simp [S0C]
  rw [h3, integral_complex_ofReal, (S0_eVec x).2]


/-- `‖e‖_{L¹}`-type bound: `∫|y|e < ∞` for `y ∈ L²`. -/
lemma lintegral_eVec_mul_lt_top (y : L2R) :
    ∫⁻ t, ENNReal.ofReal (eVec t) * ‖y t‖ₑ < ∞ := by
  have he2 : MemLp (fun x => (eVec x : ℂ)) 2 volume :=
    memLp_ofReal_of_sq continuous_eVec eVec_normalized.1
  have h1 : ∀ t, ENNReal.ofReal (eVec t) = ‖(eVec t : ℂ)‖ₑ := by
    intro t
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eVec_pos t)]
  have h3 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    (Complex.continuous_ofReal.comp continuous_eVec).measurable.eNorm.aemeasurable
    (Lp.aestronglyMeasurable y).aemeasurable.eNorm
  have h4 : ∫⁻ t, ENNReal.ofReal (eVec t) * ‖y t‖ₑ =
      ∫⁻ t, ((fun t => ‖(eVec t : ℂ)‖ₑ) * fun t => ‖y t‖ₑ) t := by
    congr 1; funext t; rw [Pi.mul_apply, h1]
  rw [h4]
  refine lt_of_le_of_lt h3 (ENNReal.mul_lt_top ?_ ?_)
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top_of_memLp he2).ne
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (lintegral_sq_lt_top_of_memLp (Lp.memLp y)).ne

/-- The integrand `e(x)S₀(x,t)y(t)` is integrable on `ℝ²`. -/
lemma threshold_swap_integrable (y : L2R) :
    Integrable (fun p : ℝ × ℝ => ((eVec p.1 : ℝ) : ℂ) * (S0C p * y p.2)) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ((eVec p.1 : ℝ) : ℂ) * (S0C p * y p.2))
      (volume.prod volume) :=
    ((Complex.continuous_ofReal.comp continuous_eVec).comp continuous_fst).aestronglyMeasurable.mul
      (S0C_continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y).comp_snd)
  refine ⟨hm, ?_⟩
  show ∫⁻ p, ‖((eVec p.1 : ℝ) : ℂ) * (S0C p * y p.2)‖ₑ ∂(volume.prod volume) < ∞
  have e1 : ∀ p : ℝ × ℝ, ‖((eVec p.1 : ℝ) : ℂ) * (S0C p * y p.2)‖ₑ =
      ENNReal.ofReal (S0 p.2 p.1 * eVec p.1) * ‖y p.2‖ₑ := by
    intro p
    rw [enorm_mul, enorm_mul, ← mul_assoc, S0_symm p.2 p.1]
    congr 1
    rw [S0C, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (eVec_pos _), abs_of_pos (S0_pos _ _),
      ← ENNReal.ofReal_mul (eVec_pos _).le, mul_comm]
  rw [lintegral_congr e1]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (S0 p.2 p.1 * eVec p.1) * ‖y p.2‖ₑ)
      (volume.prod volume) := by
    refine AEMeasurable.mul ?_ (Lp.aestronglyMeasurable y).aemeasurable.eNorm.comp_snd
    refine (Measurable.ennreal_ofReal ?_).aemeasurable
    exact ((continuous_S0.comp continuous_swap).mul
      (continuous_eVec.comp continuous_fst)).measurable
  rw [lintegral_prod_symm _ hmeas]
  have e2 : ∀ t, ∫⁻ x, ENNReal.ofReal (S0 t x * eVec x) * ‖y t‖ₑ = ENNReal.ofReal (eVec t) * ‖y t‖ₑ := by
    intro t
    have hmx : Measurable fun x => ENNReal.ofReal (S0 t x * eVec x) :=
      Measurable.ennreal_ofReal ((continuous_S0.comp
        (continuous_const.prodMk continuous_id)).mul continuous_eVec).measurable
    rw [lintegral_mul_const _ hmx, S0_lintegral_eig]
  simp_rw [e2]
  exact lintegral_eVec_mul_lt_top y

/-- **`⟨e, S₀y⟩ = ⟨e, y⟩`**: the symmetric kernel transposes onto `S₀e = e`. -/
theorem inner_eL_thresholdOp (y : L2R) : ⟪eL, thresholdOp y⟫_ℂ = ⟪eL, y⟫_ℂ := by
  have hI := threshold_swap_integrable y
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have h1 : ∫ x, ⟪eL x, thresholdOp y x⟫_ℂ =
      ∫ x, ∫ t, ((eVec x : ℝ) : ℂ) * (S0C (x, t) * y t) := by
    apply integral_congr_ae
    filter_upwards [eL_ae, thresholdOp_apply_ae y] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, mul_comm, ← integral_const_mul]
  have h2 : ∫ x, ⟪eL x, y x⟫_ℂ = ∫ t, ((eVec t : ℝ) : ℂ) * y t := by
    apply integral_congr_ae
    filter_upwards [eL_ae] with x h1
    rw [h1, RCLike.inner_apply, Complex.conj_ofReal, mul_comm]
  rw [h1, h2]
  have hswap := integral_integral_swap (f := fun x t => ((eVec x : ℝ) : ℂ) * (S0C (x, t) * y t)) hI
  rw [hswap]
  congr 1
  funext t
  have h3 : (fun x => ((eVec x : ℝ) : ℂ) * (S0C (x, t) * y t)) =
      fun x => (((S0 t x * eVec x : ℝ) : ℂ)) * y t := by
    funext x
    simp only [S0C, S0_symm x t]
    push_cast
    ring
  rw [h3, integral_mul_const, integral_complex_ofReal, (S0_eVec t).2]


/-- **The eigenvalue one of `S₀` is simple**: `S₀h = h` forces `h ∈ ℂe` (the real and imaginary
parts are real eigenfunctions of the real kernel, `S0_eigen_simple`). -/
theorem thresholdOp_fixed {h : L2R} (hh : thresholdOp h = h) : ∃ c : ℂ, h = c • eL := by
  set hm := Lp.aestronglyMeasurable h with hmdef
  set ht : ℝ → ℂ := hm.mk with htdef
  have htm : Measurable ht := hm.stronglyMeasurable_mk.measurable
  have hae : (h : ℝ → ℂ) =ᵐ[volume] ht := hm.ae_eq_mk
  have htL : MemLp ht 2 volume := (Lp.memLp h).ae_eq hae
  -- the eigen-equation for the representative
  have heq : ∀ᵐ x ∂volume, ht x = ∫ y, S0C (x, y) * ht y := by
    have h1 := thresholdOp_apply_ae h
    rw [hh] at h1
    filter_upwards [h1, hae] with x hx1 hx2
    rw [← hx2, hx1]
    apply integral_congr_ae
    filter_upwards [hae] with y hy
    rw [hy]
  have hint := kernel_integrable_ae (μ := volume) S0C_continuous.measurable
    (lintegral_sq_lt_top_of_memLp S0C_memLp) htL
  set g₁ : ℝ → ℝ := fun x => (ht x).re with hg₁
  set g₂ : ℝ → ℝ := fun x => (ht x).im with hg₂
  have hg₁m : Measurable g₁ := Complex.measurable_re.comp htm
  have hg₂m : Measurable g₂ := Complex.measurable_im.comp htm
  have hg₁2 : Integrable fun x => g₁ x ^ 2 :=
    (memLp_two_iff_integrable_sq hg₁m.aestronglyMeasurable).mp htL.re
  have hg₂2 : Integrable fun x => g₂ x ^ 2 :=
    (memLp_two_iff_integrable_sq hg₂m.aestronglyMeasurable).mp htL.im
  have heq₁ : ∀ᵐ x ∂volume, ∫ y, S0 x y * g₁ y = 1 * g₁ x := by
    filter_upwards [heq, hint] with x hx hix
    show ∫ y, S0 x y * (ht y).re = 1 * (ht x).re
    have hre := integral_re hix
    simp only [RCLike.re_to_complex] at hre
    rw [one_mul, hx, ← hre]
    congr 1
    funext y
    simp [S0C]
  have heq₂ : ∀ᵐ x ∂volume, ∫ y, S0 x y * g₂ y = 1 * g₂ x := by
    filter_upwards [heq, hint] with x hx hix
    show ∫ y, S0 x y * (ht y).im = 1 * (ht x).im
    have him := integral_im hix
    simp only [RCLike.im_to_complex] at him
    rw [one_mul, hx, ← him]
    congr 1
    funext y
    simp [S0C]
  obtain ⟨⟨c₁, hc₁⟩, -⟩ := S0_eigen_simple hg₁m hg₁2 (Or.inl rfl) heq₁
  obtain ⟨⟨c₂, hc₂⟩, -⟩ := S0_eigen_simple hg₂m hg₂2 (Or.inl rfl) heq₂
  refine ⟨(c₁ : ℂ) + c₂ * I, ?_⟩
  apply Lp.ext
  filter_upwards [hae, hc₁, hc₂, Lp.coeFn_smul ((c₁ : ℂ) + c₂ * I) eL, eL_ae]
    with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.smul_apply, h5, smul_eq_mul]
  apply Complex.ext
  · have := h2; simp only [hg₁] at this
    simp [this]
  · have := h3; simp only [hg₂] at this
    simp [this]

/-- **The threshold block `B₀ = Q(I - S₀)Q + P` is invertible** (Fredholm alternative for the
compact `QS₀Q`, with `S₀h = h ⟹ h ∈ ℂe`). -/
theorem threshold_B0_isUnit :
    IsUnit ((1 - projE eL) * (1 - thresholdOp) * (1 - projE eL) + projE eL) := by
  set P := projE eL with hPdef
  set Q : L2R →L[ℂ] L2R := 1 - P with hQdef
  set S := thresholdOp with hSdef
  have hPP : P * P = P := projE_idem eL_inner_self
  have hPQ : P * Q = 0 := by rw [hQdef, mul_sub, mul_one, hPP, sub_self]
  set K : L2R →L[ℂ] L2R := Q * S * Q with hKdef
  have hQQ : Q * Q = Q := by
    rw [hQdef, sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  clear_value K Q P S
  have hB : Q * (1 - S) * Q + P = 1 - K := by
    rw [mul_sub, mul_one, sub_mul, hQQ, ← hKdef, hQdef]
    abel
  rw [hB]
  have hKc : IsCompactOperator K := by
    rw [hKdef, hSdef]
    exact (thresholdOp_compact.comp_clm Q).clm_comp Q
  have hinner_Q : ∀ y, ⟪eL, Q y⟫_ℂ = 0 := by
    intro y
    rw [hQdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPdef, projE_apply,
      inner_sub_right, inner_smul_right, eL_inner_self, mul_one, sub_self]
  have hfix : ∀ x, K x = x → x = 0 := by
    intro x hx
    have hPK : P * K = 0 := by
      rw [hKdef, ← mul_assoc, ← mul_assoc, hPQ, zero_mul, zero_mul]
    have hPx : P x = 0 := by
      rw [← hx, ← ContinuousLinearMap.mul_apply, hPK, ContinuousLinearMap.zero_apply]
    have hQx : Q x = x := by
      rw [hQdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPx, sub_zero]
    have hx' : Q (S x) = x := by
      have := hx
      rw [hKdef, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, hQx] at this
      exact this
    have hex : ⟪eL, x⟫_ℂ = 0 := by rw [← hQx]; exact hinner_Q x
    have hPSx : P (S x) = 0 := by
      rw [hPdef, projE_apply, hSdef, inner_eL_thresholdOp, hex, zero_smul]
    have hSx : S x = x := by
      have : Q (S x) = S x := by
        rw [hQdef, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hPSx, sub_zero]
      rw [← this, hx']
    rw [hSdef] at hSx
    obtain ⟨c, hc⟩ := thresholdOp_fixed hSx
    have hc0 : c = 0 := by
      have := hex
      rw [hc, inner_smul_right, eL_inner_self, mul_one] at this
      exact this
    rw [hc, hc0, zero_smul]
  rcases IsCompactOperator.hasEigenvalue_or_mem_resolventSet hKc one_ne_zero with hev | hres
  · exfalso
    obtain ⟨x, hx⟩ := hev.exists_hasEigenvector
    have hKx : K x = x := by
      have := hx.apply_eq_smul
      rwa [one_smul] at this
    exact hx.2 (hfix x hKx)
  · rw [spectrum.mem_resolventSet_iff] at hres
    convert hres using 2
    simp

end ThermoBlowup
