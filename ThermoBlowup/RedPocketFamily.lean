/-
Copyright (c) 2026. All rights reserved.

# The pocket reduction for the constructed family (`pocketv4:reduction`)

On the pocket annulus `𝒜₀ = {N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)}` (`b = z/(2a)`, `ℰ_a = G(a/2)`) the
reduction estimate `‖US_zU⁻¹ - S₀ - c_out(z)u⟨v, ·⟩‖ ≤ a⁻³` holds for the constructed family.
The block estimate uses the pole-split thermal bounds (`red_opnorm_pocket`), the endpoint estimates
`pocketv4:endpoints` near `x = 1` (`pocket_endpoints`), the Lipschitz replacement of the cut by `1`
(`pocket_reduction_lipschitz`) and the thermal branch of the recessive solution
(`pocket_thermal_branch_at`); the tails use a higher power of the profile mass outside the window
(`family_tail_mass_pow`), which absorbs the polynomial-in-`P` size of the global kernels near
`z = 0`.
-/
import ThermoBlowup.RedPocketTherm
import ThermoBlowup.RedFamilyCor
import ThermoBlowup.PocketReduction
import ThermoBlowup.PocketWinding

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

section TailPow

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **The profile mass outside the window, any power**: with the profile tail mass at most
`P^{-(k+1)}`, the mass of `ν⁻¹e^wf` outside `[x(-Z₁), x(Z₁)]` is at most `P^{-k}`. -/
theorem family_tail_mass_pow {β ν : ℝ} {k : ℕ} {y : V5} (Fa : AsmFacts K K' β ν y) {Ps Z₁ KN : ℝ}
    (hPs : 0 < Ps) (hKZ : KN * Real.log Ps ≤ Z₁) (hKN0 : 0 < KN * Real.log Ps)
    (hc0 : innerC0 - Ps < -(KN * Real.log Ps))
    (htail : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
      (∫ η in Ioi (KN * Real.log Ps), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤
        Ps ^ (-((k : ℝ) + 1)))
    {F : ℝ → ℝ} (hF : ∀ x, 0 < x → F x = asmR K K' β ν y x) :
    IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0 ∩ tailSet Ps innerC0 Z₁) ∧
      ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z₁, ν⁻¹ * F x ≤ 1 / Ps ^ k := by
  have hν0 : 0 < ν := by linarith [Fa.hν.1]
  set L := KN * Real.log Ps with hLdef
  have hRi := Fa.integrableOn_R_Ioi
  have hFi : IntegrableOn (fun x => ν⁻¹ * F x) (Ioi 0) :=
    IntegrableOn.congr_fun (Integrable.const_mul hRi ν⁻¹) (fun x hx => by rw [hF x hx])
      measurableSet_Ioi
  have hS : MeasurableSet (Ioi (0 : ℝ) ∩ tailSet Ps innerC0 Z₁) :=
    measurableSet_Ioi.inter (measurableSet_tailSet _ _ _)
  refine ⟨hFi.mono_set inter_subset_left, ?_⟩
  set x₁ := xof Ps innerC0 (-L) with hx₁
  set x₂ := xof Ps innerC0 L with hx₂
  have hx₁0 : 0 < x₁ := by
    rw [hx₁]; unfold xof
    have : -1 < (-L - innerC0) / Ps := by rw [lt_div_iff₀ hPs]; linarith
    linarith
  have hx₁₂ : x₁ < x₂ := by
    rw [hx₁, hx₂]; unfold xof
    have := div_lt_div_of_pos_right (show -L - innerC0 < L - innerC0 by linarith) hPs
    linarith
  -- the larger tail set
  have hsub : Ioi 0 ∩ tailSet Ps innerC0 Z₁ ⊆ Ioi 0 ∩ tailSet Ps innerC0 L := by
    rintro x ⟨h0, h | h⟩
    · refine ⟨h0, Or.inl (le_trans (mem_Iic.mp h) ?_)⟩
      unfold xof
      have := div_le_div_of_nonneg_right (show -Z₁ - innerC0 ≤ -L - innerC0 by linarith) hPs.le
      linarith
    · refine ⟨h0, Or.inr (le_trans ?_ (mem_Ici.mp h))⟩
      unfold xof
      have := div_le_div_of_nonneg_right (show L - innerC0 ≤ Z₁ - innerC0 by linarith) hPs.le
      linarith
  have hS' : Ioi 0 ∩ tailSet Ps innerC0 L = Ioc 0 x₁ ∪ Ici x₂ := by
    ext x
    simp only [tailSet, mem_inter_iff, mem_Ioi, mem_union, mem_Iic, mem_Ici, mem_Ioc]
    constructor
    · rintro ⟨h0, h | h⟩
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr h
    · rintro (⟨h0, h⟩ | h)
      · exact ⟨h0, Or.inl h⟩
      · exact ⟨by linarith, Or.inr h⟩
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi 0 ∩ tailSet Ps innerC0 L)), 0 ≤ ν⁻¹ * F x := by
    refine (ae_restrict_iff' (measurableSet_Ioi.inter (measurableSet_tailSet _ _ _))).mpr
      (ae_of_all _ fun x hx => ?_)
    rw [hF x hx.1]
    exact mul_nonneg (inv_nonneg.mpr hν0.le) (Fa.R_nonneg (le_of_lt hx.1))
  have h1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z₁, ν⁻¹ * F x ≤
      ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x :=
    setIntegral_mono_set (hFi.mono_set inter_subset_left) hnn (Eventually.of_forall hsub)
  refine h1.trans ?_
  -- the change of variables
  have h2 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x =
      ν⁻¹ * ((∫ x in (0 : ℝ)..x₁, asmR K K' β ν y x) + ∫ x in Ioi x₂, asmR K K' β ν y x) := by
    have e1 : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * F x =
        ∫ x in Ioi 0 ∩ tailSet Ps innerC0 L, ν⁻¹ * asmR K K' β ν y x :=
      setIntegral_congr_fun (measurableSet_Ioi.inter (measurableSet_tailSet _ _ _))
        fun x hx => by rw [hF x hx.1]
    rw [e1, integral_const_mul, hS']
    congr 1
    have hd : Disjoint (Ioc 0 x₁) (Ici x₂) := by
      rw [Set.disjoint_left]
      intro x hx hx'
      have := hx.2; have := mem_Ici.mp hx'; linarith
    rw [setIntegral_union hd measurableSet_Ici (hRi.mono_set Ioc_subset_Ioi_self)
      (hRi.mono_set (fun x hx => lt_of_lt_of_le (hx₁0.trans hx₁₂) (mem_Ici.mp hx))),
      intervalIntegral.integral_of_le hx₁0.le, integral_Ici_eq_integral_Ioi]
  rw [h2]
  have hcv1 := integral_interval_affine (fun η => momQ K K' β ν y Ps η * momF K K' β ν y Ps η) hPs
    innerC0 0 x₁
  have e0 : innerC0 + Ps * (0 - 1) = innerC0 - Ps := by ring
  have ex1 : innerC0 + Ps * (x₁ - 1) = -L := by
    rw [hx₁]; unfold xof; field_simp; ring
  rw [e0, ex1] at hcv1
  simp only [momQF_affine hPs] at hcv1
  rw [intervalIntegral.integral_const_mul] at hcv1
  have hcv2 := integral_Ioi_affine (fun η => momQ K K' β ν y Ps η * momF K K' β ν y Ps η) hPs
    innerC0 x₂
  have ex2 : innerC0 + Ps * (x₂ - 1) = L := by
    rw [hx₂]; unfold xof; field_simp; ring
  rw [ex2] at hcv2
  simp only [momQF_affine hPs] at hcv2
  rw [integral_const_mul] at hcv2
  have hI1 : ∫ x in (0 : ℝ)..x₁, asmR K K' β ν y x = ν * Ps *
      ∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
    rw [hcv1]; field_simp
  have hI2 : ∫ x in Ioi x₂, asmR K K' β ν y x = ν * Ps *
      ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η := by
    rw [hcv2]; field_simp
  rw [hI1, hI2]
  rw [Real.rpow_neg hPs.le, show ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, inv_eq_one_div] at htail
  have e3 : ν⁻¹ * (ν * Ps * (∫ η in (innerC0 - Ps)..(-L),
      momQ K K' β ν y Ps η * momF K K' β ν y Ps η) + ν * Ps *
      ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) =
      Ps * ((∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
        ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) := by
    field_simp
  rw [e3]
  calc Ps * ((∫ η in (innerC0 - Ps)..(-L), momQ K K' β ν y Ps η * momF K K' β ν y Ps η) +
        ∫ η in Ioi L, momQ K K' β ν y Ps η * momF K K' β ν y Ps η) ≤ Ps * (1 / Ps ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left htail hPs.le
    _ = 1 / Ps ^ k := by rw [pow_succ]; field_simp

end TailPow

section PocketOuter

/-- **The outer data in the pocket**: for fixed `1/2 ≤ ν < 1` and `N₀ ≥ 4` there is `A` such
that for `a ≥ A`, `0 ≤ μ`, `μℰ_a ≤ 4` and `N₀ ≤ |b|ℰ_a ≤ a²/(1 - ν)` (`ℰ_a = G(a/2)`): the even
series solutions do not vanish near `x = 1` and `|V_ν| ≤ 8` there; a recessive solution `g₋` of
the thermal equation with `λ = 2ab - a` has `|g₋'/g₋ + ax| ≤ 8` on `[1/2, ∞)` and realizes
`recU1`; near `x = 1` the denominator `V₁ - U` does not vanish and the cut coefficient is
Lipschitz, `|ĉ(x) - c_out| ≤ 2400000a|x - 1|`; and `|c_out| ≤ 100`. -/
theorem pocket_outer {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {N₀ : ℝ} (hN₀ : 4 ≤ N₀) :
    ∃ A : ℝ, 10000 ≤ A ∧ ∀ a, A ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ * kumG (a / 2) ≤ 4 → ∀ b : ℂ,
      N₀ ≤ ‖b‖ * kumG (a / 2) → ‖b‖ * kumG (a / 2) ≤ a ^ 2 / (1 - ν) →
      ‖b‖ ≤ 1 / 8064 ∧
      (∀ x, |x - 1| ≤ 1 / a ^ 2 → serSol ν a 0 (2 * a * b - a - μ) x ≠ 0 ∧
        serSol 1 a 0 (2 * a * b - a) x ≠ 0 ∧ ‖evenV ν a (2 * a * b - a - μ) x‖ ≤ 8) ∧
      ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧
        (∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (2 * a * b - a) * gm x) ∧
        (∀ x, gm x ≠ 0) ∧ recU1 a (2 * a * b - a) = gm1 1 / gm 1 ∧
        (∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ 8) ∧
        (∀ x, |x - 1| ≤ 1 / a ^ 2 →
          evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 ∧
          ‖chatC a ν μ (2 * a * b) gm gm1 x - cOut a ν μ (2 * a * b)‖ ≤ 2400000 * a * |x - 1|) ∧
        ‖cOut a ν μ (2 * a * b)‖ ≤ 100 := by
  obtain ⟨A₁, hA₁⟩ := pocket_endpoints hν1 hν2 hN₀
  obtain ⟨A₂, hA₂⟩ := pocket_reduction_lipschitz hν1 hν2 hN₀
  refine ⟨max (max A₁ A₂) 10000, le_max_right _ _, fun a ha μ hμ0 hμE b hb1 hb2 => ?_⟩
  have haA₁ : A₁ ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha
  have haA₂ : A₂ ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha
  have ha1 : 10000 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hE := hA₁ a haA₁ μ hμ0 hμE b hb1 hb2
  have hL := hA₂ a haA₂ μ hμ0 hμE b hb1 hb2
  have hb : ‖b‖ ≤ 1 / 8064 := (hE 1 (by rw [sub_self, abs_zero]; positivity)).1
  -- the recessive solution
  have hlam : 32 * ‖2 * (a : ℂ) * b - a‖ ≤ (a / 2) ^ 2 := by
    have h1 : ‖2 * (a : ℂ) * b - a‖ ≤ 2 * a := by
      calc ‖2 * (a : ℂ) * b - a‖ ≤ ‖2 * (a : ℂ) * b‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
        _ = 2 * a * ‖b‖ + a := by
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
            norm_num
        _ ≤ 2 * a := by nlinarith
    nlinarith
  obtain ⟨gm, gm1, gm2, hm, hm1, hode, hgnz, hrecl⟩ := recUlow_eq_fixed (by linarith) hlam
  have hrec : recU1 a (2 * a * b - a) = gm1 1 / gm 1 := by
    rw [recU1_eq_recUlow]; exact hrecl 1 (by norm_num)
  refine ⟨hb, fun x hx => ?_, gm, gm1, gm2, hm, hm1, fun x hx => ?_, hgnz, hrec, fun x hx => ?_,
    fun x hx => ?_, ?_⟩
  · obtain ⟨-, h2, h3, -, -, h6, -⟩ := hE x hx
    exact ⟨h3, h2, h6.trans (by norm_num)⟩
  · have := hode x hx
    rw [Complex.ofReal_one, one_mul] at this
    exact this
  · -- the thermal branch
    have hbr := pocket_thermal_branch_at (a := a) (by linarith) hx (b := b) (by linarith)
    rw [hrecl x hx] at hbr
    have hx0 : 0 < x := by linarith
    have h2b : ‖2 * b / (x : ℂ)‖ ≤ 4 * ‖b‖ := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]
      norm_num
      rw [div_le_iff₀ hx0]; nlinarith [norm_nonneg b]
    have h3 : 1248 * ‖b‖ / (a * x ^ 3) ≤ 1248 * ‖b‖ * 8 / a := by
      rw [div_le_div_iff₀ (by positivity) ha0]
      have hx3 : 1 / 8 ≤ x ^ 3 := by
        have : (1 / 2 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
        linarith
      have := norm_nonneg b
      nlinarith [mul_nonneg (mul_nonneg this ha0.le) (show (0 : ℝ) ≤ 8 * x ^ 3 - 1 by linarith)]
    have e : gm1 x / gm x + ((a * x : ℝ) : ℂ) =
        (gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x := by ring
    rw [e]
    calc ‖(gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x) - 2 * b / x‖
        ≤ ‖gm1 x / gm x + ((a * x : ℝ) : ℂ) + 2 * b / x‖ + ‖2 * b / (x : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1248 * ‖b‖ * 8 / a + 4 * ‖b‖ := add_le_add (hbr.trans h3) h2b
      _ ≤ 8 := by
          have : 1248 * ‖b‖ * 8 / a ≤ 1248 * ‖b‖ * 8 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos (by linarith)
          nlinarith [norm_nonneg b]
  · have hx12 : 1 / 2 ≤ x := by
      have := abs_le.mp hx
      have h1 : 1 / a ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith [this.1]
    obtain ⟨-, -, -, -, -, -, -, h8, -⟩ := hE x hx
    rw [hrecl x hx12] at h8
    have hU : evenV 1 a (2 * a * b - a) x - gm1 x / gm x ≠ 0 := by
      intro h0
      have : ‖evenV 1 a (2 * a * b - a) x - gm1 x / gm x‖ = 0 := by rw [h0, norm_zero]
      unfold evenV at this
      linarith
    refine ⟨hU, ?_⟩
    have hq : chatC a ν μ (2 * a * b) gm gm1 x = pocketQ a ν μ b x := by
      unfold chatC pocketQ evenV
      rw [hrecl x hx12]
    rw [hq]
    exact hL x hx
  · -- `|c_out| ≤ 100` from the endpoint estimates at `x = 1`
    obtain ⟨-, -, -, -, h5, h6, -, h8, -⟩ := hE 1 (by rw [sub_self, abs_zero]; positivity)
    rw [← pocketQ_one]
    unfold pocketQ
    rw [norm_div]
    have hD : 0 < ‖serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1 -
        recUlow 1 a 1 (2 * a * b - a)‖ := lt_of_lt_of_le (by positivity) h8
    rw [div_le_iff₀ hD]
    have hN : ‖serSol1 ν a 0 (2 * a * b - a - μ) 1 / serSol ν a 0 (2 * a * b - a - μ) 1 -
        serSol1 1 a 0 (2 * a * b - a) 1 / serSol 1 a 0 (2 * a * b - a) 1‖ ≤
        6 + 16 * (1 + a / N₀) := (norm_sub_le _ _).trans (add_le_add h6 h5)
    have hN0 : 0 < N₀ := by linarith
    have haN : a / N₀ ≤ a / 4 := div_le_div_of_nonneg_left ha0.le (by norm_num) hN₀
    nlinarith

end PocketOuter

section PocketShift

variable {K K' : ℝ → ℝ → ℝ}

/-- **The shift of the constructed family is exponentially small at the scale `ν`**:
`μ_K(a, z) ≤ 12a^{3/2}e^{-a/(2ν)}` for `|z - c₀| ≤ 1` and large `a` (the `ν`-dependent form of
`μ = a√(2a/(πν))e^{-a/(2ν)}(1 + O(a⁻¹))` in `pocketv4:parameters`). -/
theorem muK_le_nu (hF : ColdFamily K K') :
    ∃ A ≥ (100 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ a : ℝ, A ≤ a → ∀ z, |z - c₀| ≤ 1 →
      muK K ν c₀ a z ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) := by
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.mp (hF.cold_asymptotics.and (eventually_ge_atTop 9))
  refine ⟨max 100 (4 * b₁ ^ 2), le_max_left _ _, fun ν hν c₀ a ha z hz => ?_⟩
  have ha100 : 100 ≤ a := le_trans (le_max_left _ _) ha
  have hab₁ : 4 * b₁ ^ 2 ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPa := sq_le_Pstar (by linarith : (48 : ℝ) ≤ a)
  have hP0 : 0 < Pstar a := lt_of_lt_of_le (by positivity) hPa
  have hb0 : 0 < Real.sqrt (a / ν) := Real.sqrt_pos.mpr (div_pos ha0 hν0)
  have hb2 : Real.sqrt (a / ν) ^ 2 = a / ν := Real.sq_sqrt (div_pos ha0 hν0).le
  have hP2 : 2 ≤ Pstar a := by nlinarith
  obtain ⟨hξ1, hξ2⟩ := xi_bounds hP2 hz
  have hζP : |(z - c₀) / Pstar a| ≤ 1 / a ^ 2 := by
    rw [abs_div, abs_of_pos hP0]
    calc |z - c₀| / Pstar a ≤ 1 / Pstar a := div_le_div_of_nonneg_right hz hP0.le
      _ ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity) hPa
  have hζ' := abs_le.mp hζP
  set ξ := 1 + (z - c₀) / Pstar a with hξ
  have hsa : Real.sqrt (a / ν) ≤ 2 * Real.sqrt a := by
    rw [show 2 * Real.sqrt a = Real.sqrt (4 * a) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    apply Real.sqrt_le_sqrt
    rw [div_le_iff₀ hν0]
    have := mul_le_mul_of_nonneg_left hν.1 ha0.le
    linarith
  have hbz3 : ξ * Real.sqrt (a / ν) ≤ 3 * Real.sqrt a := by
    have : ξ * Real.sqrt (a / ν) ≤ (3 / 2) * (2 * Real.sqrt a) :=
      mul_le_mul hξ2 hsa hb0.le (by norm_num)
    linarith
  -- `b_z² ≥ a/ν - 1`
  have hbz2 : a / ν - 1 ≤ (ξ * Real.sqrt (a / ν)) ^ 2 := by
    rw [mul_pow, hb2]
    have h2 : 1 - 2 / a ^ 2 ≤ ξ ^ 2 := by
      have e : ξ ^ 2 = 1 + 2 * ((z - c₀) / Pstar a) + ((z - c₀) / Pstar a) ^ 2 := by
        rw [hξ]; ring
      have := sq_nonneg ((z - c₀) / Pstar a)
      have e2 : 2 / a ^ 2 = 2 * (1 / a ^ 2) := by ring
      linarith [hζ'.1]
    have h3 : (1 - 2 / a ^ 2) * (a / ν) ≤ ξ ^ 2 * (a / ν) :=
      mul_le_mul_of_nonneg_right h2 (div_pos ha0 hν0).le
    have h4 : (1 - 2 / a ^ 2) * (a / ν) = a / ν - 2 / (a * ν) := by field_simp
    have h5 : 2 / (a * ν) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := mul_le_mul_of_nonneg_left hν.1 ha0.le
      linarith
    linarith
  -- `b_z ≥ b₁`
  have hbzb₁ : b₁ ≤ ξ * Real.sqrt (a / ν) := by
    have hsa' : Real.sqrt a ≤ Real.sqrt (a / ν) := by
      apply Real.sqrt_le_sqrt
      rw [le_div_iff₀ hν0]
      have := mul_le_mul_of_nonneg_left hν.2 ha0.le
      linarith
    have h2b : 2 * b₁ ≤ Real.sqrt a := by
      rcases le_or_gt b₁ 0 with h | h
      · have := Real.sqrt_nonneg a; linarith
      · have : (2 * b₁) ^ 2 ≤ Real.sqrt a ^ 2 := by
          rw [Real.sq_sqrt ha0.le]; nlinarith
        exact (abs_le_of_sq_le_sq' this (Real.sqrt_nonneg a)).2
    calc b₁ ≤ (1 / 2) * Real.sqrt (a / ν) := by linarith
      _ ≤ ξ * Real.sqrt (a / ν) := mul_le_mul_of_nonneg_right hξ1 hb0.le
  obtain ⟨⟨hσx, -, -⟩, hb9⟩ := hb₁ _ hbzb₁
  have hσ2 := sigma_le_alg hb9 (Real.exp_pos _) hσx
  have hE : Real.exp (-(ξ * Real.sqrt (a / ν)) ^ 2 / 2) ≤ 2 * Real.exp (-(a / (2 * ν))) := by
    have h1 : Real.exp (-(ξ * Real.sqrt (a / ν)) ^ 2 / 2) ≤ Real.exp (-(a / ν - 1) / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(a / ν - 1) / 2) = Real.exp (1 / 2) * Real.exp (-(a / (2 * ν))) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h3 := exp_half_lt_two
    have h4 := Real.exp_pos (-(a / (2 * ν)))
    have := mul_le_mul_of_nonneg_right h3.le h4.le
    linarith
  have hμ : muK K ν c₀ a z = a * ColdFamily.sigmaOf K (ξ * Real.sqrt (a / ν)) := rfl
  rw [hμ]
  have hσle : ColdFamily.sigmaOf K (ξ * Real.sqrt (a / ν)) ≤ 12 * Real.sqrt a * Real.exp (-(a / (2 * ν))) := by
    calc ColdFamily.sigmaOf K (ξ * Real.sqrt (a / ν)) ≤
          2 * (ξ * Real.sqrt (a / ν)) * Real.exp (-(ξ * Real.sqrt (a / ν)) ^ 2 / 2) := hσ2
      _ ≤ 2 * (3 * Real.sqrt a) * (2 * Real.exp (-(a / (2 * ν)))) := by
          gcongr
      _ = 12 * Real.sqrt a * Real.exp (-(a / (2 * ν))) := by ring
  calc a * ColdFamily.sigmaOf K (ξ * Real.sqrt (a / ν)) ≤
        a * (12 * Real.sqrt a * Real.exp (-(a / (2 * ν)))) :=
        mul_le_mul_of_nonneg_left hσle ha0.le
    _ = 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) := by ring

end PocketShift

section PocketErrors

lemma blockErrG_le_blockErr {a P c₀ Z δ M Qinf ch εE L₁ Cc : ℝ} (hCc : 1 ≤ Cc)
    (hD0 : 0 ≤ fuelD a P c₀ Z δ M Qinf ch εE) (hZ : 0 ≤ Z) (hP : 0 < P) (ha : 2 ≤ a)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hεE : 0 ≤ εE) :
    blockErrG a P c₀ Z δ M Qinf ch εE L₁ Cc ≤
      Cc * blockErr a P c₀ Z δ M Qinf ch εE +
        L₁ * (6 * (1 + Z) * Real.sqrt Crho + fuelD a P c₀ Z δ M Qinf ch εE) * 3 := by
  have hCr := Crho_nonneg
  have hCv := Cvv_nonneg
  have hCp := Cplus_pos
  have ha1 : 0 < a - 3 / 2 := by linarith
  set D := fuelD a P c₀ Z δ M Qinf ch εE with hDd
  simp only [blockErrG, blockErr, ← hDd]
  have h1 : 0 ≤ 2 * Real.sqrt (2 * Z) * D + 9 * (9 * a * Z / (2 * P) + δ) * Crho := by positivity
  have h2 : 0 ≤ 200 * M ^ 2 * (Z + |c₀|) / P * (6 * (1 + Z) * Real.sqrt Crho + D) * 3 := by
    positivity
  have h3 : 0 ≤ (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
      (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ) := by positivity
  have h4 : 0 ≤ 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (6 * (1 + Z) * Real.sqrt Crho + D) :=
    by positivity
  have h5 : 0 ≤ M * εE * P ^ 3 := by positivity
  have h6 : 0 ≤ 41 * M * a ^ 2 * (39 * Z * (6 * (1 + Z) * Real.sqrt Crho + D) / Real.sqrt P +
      48 / (a - 3 / 2) * Real.sqrt P * (2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) *
        Real.sqrt (2 * Z) + D)) := by positivity
  nlinarith

/-- The pocket tail error: with `K_s ≤ 7aP`, `K_n ≤ 2P`, `C_f ≤ C_{f,0}P⁴`, `K_E ≤ P²`,
`K_f ≤ P`, `ρ ≤ 20P`, `√T ≤ P⁻¹⁰` and `e^{-Z₁/48} ≤ 2/P²`, the tail error is `O(a + C_{f,0})/P²`. -/
lemma tailErrG_pocket_le {a Ks Kn ρi KE Kf Cf T Z₁ P Cf0 : ℝ} (hP : 1 ≤ P) (ha : 0 ≤ a)
    (hKs0 : 0 ≤ Ks) (hKs : Ks ≤ 7 * a * P) (hKn0 : 0 ≤ Kn) (hKn : Kn ≤ 2 * P)
    (hKE0 : 0 ≤ KE) (hKE : KE ≤ P ^ 2) (hKf0 : 0 ≤ Kf) (hKf : Kf ≤ P)
    (hCf0 : 0 ≤ Cf) (hCf : Cf ≤ Cf0 * P ^ 4) (hρ0 : 0 ≤ ρi) (hρ : ρi ≤ 20 * P)
    (hT : Real.sqrt T ≤ 1 / P ^ 10) (he : Real.exp (-(Z₁ / 48)) ≤ 2 / P ^ 2) :
    tailErrG a Ks Kn ρi KE Kf Cf T Z₁ 100 ≤
      (280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1))) / P ^ 2 := by
  have hP0 : 0 < P := by linarith
  have hCf00 : 0 ≤ Cf0 := by
    by_contra h; push_neg at h
    have : Cf0 * P ^ 4 < 0 := mul_neg_of_neg_of_pos h (by positivity)
    linarith
  unfold tailErrG
  have hsT := Real.sqrt_nonneg T
  have hP3 : 1 ≤ P ^ 3 := one_le_pow₀ hP
  have k1 : Ks * (1 + KE * Kf) ≤ 14 * a * P ^ 4 := by
    have hKK : KE * Kf ≤ P ^ 3 := by
      calc KE * Kf ≤ P ^ 2 * P := mul_le_mul hKE hKf hKf0 (by positivity)
        _ = P ^ 3 := by ring
    calc Ks * (1 + KE * Kf) ≤ (7 * a * P) * (1 + P ^ 3) :=
          mul_le_mul hKs (by linarith) (by positivity) (by positivity)
      _ ≤ (7 * a * P) * (2 * P ^ 3) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 14 * a * P ^ 4 := by ring
  have k2 : Cf * KE * Kn ≤ 2 * Cf0 * P ^ 7 := by
    calc Cf * KE * Kn ≤ (Cf0 * P ^ 4) * P ^ 2 * (2 * P) := by gcongr
      _ = 2 * Cf0 * P ^ 7 := by ring
  have hP4 : P ^ 4 ≤ P ^ 7 := pow_le_pow_right₀ hP (by norm_num)
  have k3 : (Ks * (1 + KE * Kf) + Cf * KE * Kn) * ρi * Real.sqrt T ≤
      (14 * a + 2 * Cf0) * P ^ 7 * (20 * P) * (1 / P ^ 10) := by
    have : Ks * (1 + KE * Kf) + Cf * KE * Kn ≤ (14 * a + 2 * Cf0) * P ^ 7 := by nlinarith
    gcongr
  have e : (14 * a + 2 * Cf0) * P ^ 7 * (20 * P) * (1 / P ^ 10) = (280 * a + 40 * Cf0) / P ^ 2 := by
    field_simp; ring
  rw [e] at k3
  have hX : 0 ≤ 3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1) := by positivity
  have k4 : (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) * (42 * Real.exp (-(Z₁ / 48))) ≤
      (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) * (42 * (2 / P ^ 2)) := by gcongr
  have e2 : (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) * (42 * (2 / P ^ 2)) =
      84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) / P ^ 2 := by ring
  rw [e2] at k4
  have e3 : (280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1))) / P ^ 2 =
      (280 * a + 40 * Cf0) / P ^ 2 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) / P ^ 2 := by
    ring
  rw [e3]
  linarith

end PocketErrors

section PocketErrorsEventually

set_option maxHeartbeats 4000000 in
/-- **The pocket reduction error is eventually below `a⁻³`**: with `M = 8`, the window
`Z = K_Z log P`, `δ = 3Ca⁶/P`, `ε_E = P⁻¹³`, the Lipschitz cut error `L₁ = 2400000a(Z + |c₀|)/P`,
`|c_out| ≤ 100`, the pocket point constants `K_s ≤ 7aP`, `K_n ≤ 2P`, the fuel adjoint constant
`C_f ≤ C_{f,0}P⁴` and the tail mass `P⁻²⁰`, the total error is at most `a⁻³` for `log P` large. -/
theorem pocket_error_eventually (c₀ C Cf0 KZ : ℝ) (hKZ : 96 ≤ KZ) (hC : 0 ≤ C) (hCf0 : 0 ≤ Cf0) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ a P ν ρi Ks Kn Cf : ℝ, 0 < P → L₀ ≤ Real.log P → 64 ≤ a →
      a ≤ 3 * Real.log P → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      0 ≤ Ks → Ks ≤ 7 * a * P → 0 ≤ Kn → Kn ≤ 2 * P → 0 ≤ Cf → Cf ≤ Cf0 * P ^ 4 →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 4 * (KZ * Real.log P) ≤ P ∧
        8 * (8 + a) * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P ∧
        Real.exp (-((12 * 8 + 30) * Real.log P)) ≤
          1 / P ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2)) ∧
      blockErrG a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)
          (2400000 * a * ((KZ * Real.log P + |c₀|) / P)) 100 +
        2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (KZ * Real.log P - 1) 100 ≤
        1 / a ^ 3 := by
  obtain ⟨L₀', hL₀'1, hwin⟩ := reduction_error_eventually 8 c₀ C 0 KZ (by norm_num) hKZ hC le_rfl
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = KZ + 8 + |c₀| + C + Cf0 + Crho + Cvv + Cplus + 4 := ⟨_, rfl⟩
  have hCrho := Crho_nonneg
  have hCvv := Cvv_nonneg
  have hCplus := Cplus_pos
  have hCb4 : 4 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 18 (c := 1000000000000 * Cb ^ 18) (by positivity)
  refine ⟨max L₀' (max L₁ (max 13 (|c₀| + 1))), le_trans hL₀'1 (le_max_left _ _),
    fun a P ν ρi Ks Kn Cf hP0 hL ha ha3 hν hρ0 hρ hKs0 hKs hKn0 hKn hCfp hCf => ?_⟩
  have hLL₀' : L₀' ≤ Real.log P := le_trans (le_max_left _ _) hL
  obtain ⟨hw, -⟩ := hwin a P ν ρi hP0 hLL₀' ha ha3 hν hρ0 hρ
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
  set L := Real.log P with hLdef
  have hL13 : 13 ≤ L := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL1 : 1 ≤ L := by linarith
  have hLL₁ : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL0 : 0 ≤ L := by linarith
  have hPexp : P = Real.exp L := (Real.exp_log hP0).symm
  have hP1 : 1 ≤ P := by rw [hPexp]; exact Real.one_le_exp hL0
  have hP2 : 2 ≤ P := by
    rw [hPexp]
    have := Real.add_one_le_exp L
    linarith
  have hsP : Real.sqrt P = Real.exp (L / 2) := by
    rw [hPexp, show L = L / 2 + L / 2 by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    ring_nf
  set Λ := Cb * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
  have hbig : 1000000000000 * Λ ^ 18 ≤ Real.sqrt P := by
    rw [hsP, hΛdef, mul_pow, ← mul_assoc]; exact hL₁ L hLL₁
  have ha0 : 0 < a := by linarith
  have haΛ : a ≤ Λ := by rw [hΛdef]; nlinarith
  set Z := KZ * L with hZdef
  have hZ1 : 96 ≤ Z := by rw [hZdef]; nlinarith
  have hZΛ : Z ≤ Λ := by
    rw [hZdef, hΛdef]
    have : KZ ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hMΛ : (8 : ℝ) ≤ Λ := by
    rw [hΛdef]
    have : (8 : ℝ) ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hcΛ : |c₀| ≤ Λ := by
    rw [hΛdef]
    have : |c₀| ≤ Cb := by rw [hCb]; linarith
    nlinarith [abs_nonneg c₀]
  have hCΛ : C ≤ Λ := by
    rw [hΛdef]
    have : C ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCf0Λ : Cf0 ≤ Λ := by
    rw [hΛdef]
    have : Cf0 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCrΛ : Real.sqrt Crho ≤ Λ := by
    have := sqrt_le_one_add hCrho
    have : 1 + Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCrΛ' : Crho ≤ Λ := by
    have : Crho ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCpΛ : Real.sqrt Cplus ≤ Λ := by
    have := sqrt_le_one_add hCplus.le
    have : 1 + Cplus ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hCvΛ : Real.sqrt Cvv ≤ Λ := by
    have := sqrt_le_one_add hCvv
    have : 1 + Cvv ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
    nlinarith
  have hΛk : ∀ {k : ℕ}, k ≤ 18 → 1000000000000 * Λ ^ k ≤ Real.sqrt P := fun hk =>
    le_trans (by gcongr) hbig
  have hδ0 : 0 ≤ 3 * C * a ^ 6 / P := by positivity
  have hδ : 3 * C * a ^ 6 / P ≤ 3 * Λ ^ 7 / P := by
    refine div_le_div_of_nonneg_right ?_ hP0.le
    calc 3 * C * a ^ 6 = 3 * (C * a ^ 6) := by ring
      _ ≤ 3 * (Λ * Λ ^ 6) := by gcongr
      _ = 3 * Λ ^ 7 := by ring
  have he2 : Real.exp (-(Z / 2)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he23 : Real.exp (-(2 * Z / 3)) ≤ 1 / P ^ 4 :=
    exp_neg_le_one_div_pow hP0 hL0 4 (by rw [hZdef]; push_cast; nlinarith)
  have he3 : Real.exp (-(Z / 3)) ≤ 1 / P ^ 2 :=
    exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
  have he48 : Real.exp (-((Z - 1) / 48)) ≤ 2 / P ^ 2 := by
    have e : -((Z - 1) / 48) = 1 / 48 + -(Z / 48) := by ring
    rw [e, Real.exp_add]
    have h1 : Real.exp (1 / 48) ≤ 2 := by
      have := Real.log_two_gt_d9
      calc Real.exp (1 / 48) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 := Real.exp_log (by norm_num)
    have h2 : Real.exp (-(Z / 48)) ≤ 1 / P ^ 2 :=
      exp_neg_le_one_div_pow hP0 hL0 2 (by rw [hZdef]; push_cast; nlinarith)
    calc Real.exp (1 / 48) * Real.exp (-(Z / 48)) ≤ 2 * (1 / P ^ 2) := by gcongr
      _ = 2 / P ^ 2 := by ring
  have hea : Real.exp a ≤ P ^ 3 := by
    rw [hPexp, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  have hP9 : 2 ≤ P ^ 9 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
  have hεa : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 / P := by
    calc 2 * Real.exp a * (1 / P ^ 13) ≤ 2 * P ^ 3 * (1 / P ^ 13) := by gcongr
      _ = 2 / P ^ 9 * (1 / P) := by field_simp
      _ ≤ 1 * (1 / P) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hP9
      _ = 1 / P := one_mul _
  have hεa1 : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 :=
    hεa.trans (by rw [div_le_one hP0]; exact hP1)
  have hεP : 1 / P ^ 13 ≤ 1 / P ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
  have hT : Real.sqrt (1 / P ^ 20) ≤ 1 / P ^ 10 := by
    rw [show (1 : ℝ) / P ^ 20 = (1 / P ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- the block error
  have hB := blockErr_le (c₀ := c₀) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by norm_num) hMΛ hcΛ hCrΛ
    hCrΛ' hCpΛ hCvΛ hδ0 hδ (by positivity) hεa hεP he2 he23 he3
  have hD := fuelD_le (c₀ := c₀) (M := 8) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by norm_num) hMΛ hcΛ
    hCrΛ hCpΛ hδ0 hδ (by positivity) hεa1 he2 he23 he3
  have hD0 : 0 ≤ fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) := by
    unfold fuelD; have := Crho_nonneg; have := Cplus_pos; positivity
  have hG := blockErrG_le_blockErr (a := a) (P := P) (c₀ := c₀) (Z := Z)
    (δ := 3 * C * a ^ 6 / P) (M := 8) (Qinf := 1 / 2) (ch := 1 / 9) (εE := 1 / P ^ 13)
    (L₁ := 2400000 * a * ((Z + |c₀|) / P)) (Cc := 100) (by norm_num) hD0 (by linarith) hP0
    (by linarith) hδ0 (by norm_num) (by positivity)
  have hW : 6 * (1 + Z) * Real.sqrt Crho ≤ 12 * Λ ^ 2 := by
    have : 1 + Z ≤ 2 * Λ := by linarith
    nlinarith [Real.sqrt_nonneg Crho]
  have hD' : fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) ≤ 40000 * Λ ^ 11 := by
    refine hD.trans ?_
    rw [div_le_iff₀ hP0]
    have := pow_pos hΛ0 11
    nlinarith
  have hΛ2 : Λ ^ 2 ≤ Λ ^ 11 := pow_le_pow_right₀ hΛ1 (by norm_num)
  have hWD : 6 * (1 + Z) * Real.sqrt Crho +
      fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) ≤ 40012 * Λ ^ 11 := by
    linarith
  have hL1b : 2400000 * a * ((Z + |c₀|) / P) ≤ 4800000 * Λ ^ 2 / P := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hP0]
    have h1 : Z + |c₀| ≤ 2 * Λ := by linarith
    have h2 : a * (Z + |c₀|) ≤ Λ * (2 * Λ) := mul_le_mul haΛ h1 (by positivity) hΛ0.le
    nlinarith
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hsP1 : Real.sqrt P ≤ P := sqrt_le_self_of_one_le hP1
  have hrk : 2400000 * a * ((Z + |c₀|) / P) * (6 * (1 + Z) * Real.sqrt Crho +
      fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)) * 3 ≤
      600000000000 * (Λ ^ 15 / Real.sqrt P) := by
    have hWD0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho +
        fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) := by positivity
    have hL0' : 0 ≤ 2400000 * a * ((Z + |c₀|) / P) := by positivity
    calc 2400000 * a * ((Z + |c₀|) / P) * (6 * (1 + Z) * Real.sqrt Crho +
          fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)) * 3
        ≤ 4800000 * Λ ^ 2 / P * (40012 * Λ ^ 11) * 3 := by gcongr
      _ = 576172800000 * Λ ^ 13 / P := by ring
      _ ≤ 600000000000 * (Λ ^ 15 / Real.sqrt P) := by
          rw [div_le_iff₀ hP0, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hsP0]
          have h13 : Λ ^ 13 ≤ Λ ^ 15 := pow_le_pow_right₀ hΛ1 (by norm_num)
          have := pow_pos hΛ0 13
          nlinarith [mul_le_mul_of_nonneg_left hsP1 (by positivity : (0 : ℝ) ≤ Λ ^ 15)]
  -- the tail error
  have hKE0 : 0 ≤ ν * P ^ 2 * (1 / 2) := by have := hν.1; positivity
  have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 := by
    have := hν.2; have := sq_nonneg P; nlinarith
  have hTl := tailErrG_pocket_le (a := a) (Ks := Ks) (Kn := Kn) (ρi := ρi) (Kf := P)
    (Z₁ := Z - 1) (Cf := Cf) (T := 1 / P ^ 20) (Cf0 := Cf0) hP1 ha0.le hKs0 hKs hKn0 hKn hKE0 hKE
    hP0.le le_rfl hCfp hCf hρ0 hρ hT he48
  have hTl' : tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (Z - 1) 100 ≤
      20000 * (Λ ^ 15 / Real.sqrt P) := by
    refine hTl.trans ?_
    have hnum : 280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) ≤
        20000 * Λ := by linarith
    have hΛ15 : Λ ≤ Λ ^ 15 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 15 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hP2' : Real.sqrt P ≤ P ^ 2 := hsP1.trans (le_self_pow₀ hP1 (by norm_num))
    calc (280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1))) / P ^ 2
        ≤ 20000 * Λ / P ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 20000 * Λ ^ 15 / Real.sqrt P :=
          div_le_div₀ (by positivity) (by linarith) hsP0 hP2'
      _ = 20000 * (Λ ^ 15 / Real.sqrt P) := by ring
  have hsum : blockErrG a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)
        (2400000 * a * ((Z + |c₀|) / P)) 100 +
      2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (Z - 1) 100 ≤
      1000000000000 * (Λ ^ 15 / Real.sqrt P) := by
    have hX : 0 ≤ Λ ^ 15 / Real.sqrt P := by positivity
    linarith
  refine hsum.trans ?_
  have h1 : 1000000000000 * (Λ ^ 15 / Real.sqrt P) ≤ 1 / Λ ^ 3 := by
    rw [mul_div_assoc', div_le_div_iff₀ hsP0 (by positivity)]
    have e : 1000000000000 * Λ ^ 15 * Λ ^ 3 = 1000000000000 * Λ ^ 18 := by ring
    rw [e, one_mul]; exact hbig
  refine h1.trans ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha0.le haΛ 3)

end PocketErrorsEventually


end ThermoBlowup
