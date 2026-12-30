/-
Copyright (c) 2026. All rights reserved.

# Pocket reduction with the exact `N(a)/P` block error (core operator & error estimates)

Upgrades the pocket reduction (`RedPocketTherm.lean`, `RedPocketFamily.lean`) from the `O(1/√P)`
block error `blockErrG` to the exact `O(N(a)/P)` block error `blockErrP` (`RedBlockP.lean`), using
the local thermal kernel residue split (`thermal_local_kernel`, `residue_arith`,
`therm_local_arith`) to obtain the `L¹` thermal point bound on `x ≥ x_c` for `a²/P ≤ |z| ≤ a/2`.
-/
import ThermoBlowup.RedOpNormP
import ThermoBlowup.RedPocketTherm
import ThermoBlowup.RedFamilyP
import ThermoBlowup.PocketKernels

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.Left

local notation "L2R" => Lp ℂ 2 (volume : Measure ℝ)

section PocketHotL1

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The pocket thermal point bound against the `L¹` norm of a strip-supported source**:
for `wφ - 𝒜₁φ = F` with `Re w ≥ -a/8`, `a²/P ≤ |w| ≤ a/2`, `P ≤ 8√a e^{a/2}`,
`a(Z + |c₀|) ≤ P`, and `F` vanishing on `t ≤ x_c = x(-Z) > 0`, every `x ≥ x_c` satisfies
`√m(x)|φ(x)| ≤ (83/√a) ∫_0^∞ √m(t)|F(t)| dt`. -/
theorem therm_point_L1_pocket (ha : 0 < a) (ha1 : 1 ≤ a) (φ : ouDomain ha)
    {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ} {P c₀ Z : ℝ}
    (hP : 0 < P) (hPup : P ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hwin : a * (Z + |c₀|) ≤ P) (hZ : 0 ≤ Z) (hxc : 0 < xof P c₀ (-Z))
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hlo : ∀ t, t ≤ xof P c₀ (-Z) → Fr t = 0)
    (hw : -(a / 8) ≤ w.re) (hw0 : w ≠ 0) (hws : ‖w‖ ≤ a / 2) (hwlow : a ^ 2 / P ≤ ‖w‖)
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {x : ℝ} (hx : xof P c₀ (-Z) ≤ x) :
    ‖conjRep ha (φ : 𝓗) x‖ ≤
      83 / Real.sqrt a * ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ := by
  obtain ⟨z, rfl⟩ : ∃ z : ℂ, w = conj z := ⟨conj w, (Complex.conj_conj w).symm⟩
  have hz : -(a / 8) ≤ z.re := by rwa [Complex.conj_re] at hw
  have hz0 : z ≠ 0 := fun h => hw0 (by rw [h, map_zero])
  have hzn : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  rw [hzn] at hws hwlow
  have hφeq : (φ : 𝓗) = ContinuousLinearMap.adjoint (freeResolvent ha hz hz0) F := by
    rw [adjoint_freeResolvent ha hz hz0, ← hφ]
    exact (resolvent_left_inverse ha _ _ φ).symm
  have hx0 : 0 ≤ x := le_trans hxc.le hx
  obtain ⟨j, hjf, hjg, hjb⟩ := thermal_local_kernel ha hz hz0 hws hx0
  rw [hφeq, hjg F, inner_eq_integral_conjRep ha hjf F]
  set K : ℝ := 83 / Real.sqrt a with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hKb : ∀ t, xof P c₀ (-Z) ≤ t → ‖conjRep ha j t‖ ≤ K := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hxc.le ht
    obtain ⟨A, B, C, D, E, hA0, hB0, hC0, hD0, hE0, hA, hB, hC, hD, hE, hle⟩ := hjb t ht0
    have htri : ‖conjRep ha j t‖ ≤
        ‖conjRep ha j t - z⁻¹ * ((resWeight a t * resWeight a x : ℝ) : ℂ)‖ +
          ‖z⁻¹ * ((resWeight a t * resWeight a x : ℝ) : ℂ)‖ := by
      have := norm_add_le (conjRep ha j t - z⁻¹ * ((resWeight a t * resWeight a x : ℝ) : ℂ))
        (z⁻¹ * ((resWeight a t * resWeight a x : ℝ) : ℂ))
      simpa using this
    have hres_eq : ‖z⁻¹ * ((resWeight a t * resWeight a x : ℝ) : ℂ)‖ =
        ‖z‖⁻¹ * (resWeight a t * resWeight a x) := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (resWeight_nonneg ha t) (resWeight_nonneg ha x))]
    have hres_b : ‖z‖⁻¹ * (resWeight a t * resWeight a x) ≤ 24 / a := by
      have := residue_arith ha1 hP hPup hwin hZ one_pos (by simpa using hwlow) ht hx
      simpa using this
    have hW0 : 0 ≤ resWeight a t * resWeight a x :=
      mul_nonneg (resWeight_nonneg ha t) (resWeight_nonneg ha x)
    have hWle : resWeight a t * resWeight a x ≤ Real.sqrt a := by
      have htW := resWeight_le ha t
      have hxW := resWeight_le ha x
      have hh := hermC_zero_inv_sq_le ha1
      calc resWeight a t * resWeight a x ≤ (hermC a 0)⁻¹ * (hermC a 0)⁻¹ :=
            mul_le_mul htW hxW (resWeight_nonneg ha x) (inv_nonneg.mpr (hermC_pos ha 0).le)
        _ = (hermC a 0)⁻¹ ^ 2 := by ring
        _ ≤ Real.sqrt a := hh
    have harith := therm_local_arith ha1 hA0 hB0 hC0 hD0 hE0 hA hB hC hD hE hW0 hWle hle
      (by norm_num : (0 : ℝ) ≤ 24) hres_b
    rw [hres_eq] at htri
    refine htri.trans (harith.trans (le_of_eq ?_))
    rw [hK]; norm_num
  have hae : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), (F : ℝ → ℂ) t = Fr t :=
    ae_restrict_Ioi_of_ouMeasure (a := a) hFF
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hint.const_mul K) ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht _
  rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ht]
  by_cases htc : t ≤ xof P c₀ (-Z)
  · rw [hlo t htc, norm_zero, mul_zero, mul_zero, mul_zero]
  · push Not at htc
    exact mul_le_mul_of_nonneg_right (hKb t htc.le) (by positivity)

/-- **The thermal derivative bound from the flux on `Ioi x`**: as `therm_deriv_L1`, requiring
`√m|φ| ≤ K` only on `t ≥ x` (since the flux integrates over `Ioi x`). -/
theorem therm_deriv_L1_ge (ha : 0 < a) (φ : ouDomain ha) {w : ℂ} {F : 𝓗} {Fr : ℝ → ℂ}
    (hφ : w • (φ : 𝓗) - ouGenLin ha φ = F) (hFF : (F : ℝ → ℂ) =ᵐ[ouMeasure a] Fr)
    (hFc : ContinuousOn Fr (Ioi 0))
    (hint : IntegrableOn (fun t => Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖) (Ioi 0))
    {K L : ℝ} {x : ℝ} (hx : 0 < x)
    (hK : ∀ t, x ≤ t → Real.exp (-(a * t ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) t‖ ≤ K)
    (hL : ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ ≤ L) :
    Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 2 * ‖w‖ / (a * x) * K + L := by
  have hflux := therm_flux ha φ hφ hFF hx.le
  set e : ℝ → ℝ := fun t => Real.exp (-(a * t ^ 2) / 4) with hed
  have he0 : ∀ t, 0 < e t := fun t => Real.exp_pos _
  have hK0 : 0 ≤ K := (mul_nonneg (he0 x).le (norm_nonneg _)).trans (hK x le_rfl)
  have hsub : Ioi x ⊆ Ioi 0 := Ioi_subset_Ioi hx.le
  have heint : IntegrableOn e (Ioi x) := by
    have := (integrable_exp_neg_mul_sq (b := a / 4) (by positivity)).integrableOn (s := Ioi x)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [hed]; ring_nf
  have he1 : ∀ t, e t ≤ 1 := fun t => Real.exp_le_one_iff.mpr (by
    have := sq_nonneg t; have : 0 ≤ a * t ^ 2 := by positivity
    linarith)
  have hg2 : IntegrableOn (fun t => e t * (e t * ‖Fr t‖)) (Ioi x) := by
    refine Integrable.mono' (hint.mono_set hsub) ?_ ?_
    · exact ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        ((Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
          (continuous_norm.comp_continuousOn (hFc.mono hsub)))).aestronglyMeasurable
          measurableSet_Ioi
    · refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have := he1 t
      have h0 : 0 ≤ e t * ‖Fr t‖ := by positivity
      nlinarith
  have hdom : IntegrableOn (fun t => ‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) (Ioi x) :=
    (heint.const_mul _).add hg2
  have hnorm : ‖∫ t in Ioi x, (ouW a t : ℂ) * (w * ouRep ha (φ : 𝓗) t - Fr t)‖ ≤
      ∫ t in Ioi x, (‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) := by
    refine norm_integral_le_of_norm_le hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hm : ouW a t = e t * e t := (expq_mul_self t).symm
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a t), hm]
    have h1 := norm_sub_le (w * ouRep ha (φ : 𝓗) t) (Fr t)
    rw [norm_mul] at h1
    have h2 := hK t (le_of_lt ht)
    have h3 : e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖) ≤ ‖w‖ * K * e t := by
      have : e t * (‖w‖ * (e t * ‖ouRep ha (φ : 𝓗) t‖)) ≤ e t * (‖w‖ * K) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) (he0 t).le
      nlinarith
    have hee : 0 ≤ e t * e t := by positivity
    calc e t * e t * ‖w * ouRep ha (φ : 𝓗) t - Fr t‖ ≤
        e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖ + ‖Fr t‖) := mul_le_mul_of_nonneg_left h1 hee
      _ = e t * e t * (‖w‖ * ‖ouRep ha (φ : 𝓗) t‖) + e t * (e t * ‖Fr t‖) := by ring
      _ ≤ ‖w‖ * K * e t + e t * (e t * ‖Fr t‖) := by linarith
  have hmills : ∫ t in Ioi x, e t ≤ e x / (a / 2 * x) := by
    have h := mills_ratio (c := a / 4) (by positivity) hx
    have e1 : ∫ t in Ioi x, e t = ∫ t in Ioi x, Real.exp (-(a / 4) * t ^ 2) := by
      congr 1; funext t; simp only [hed]; ring_nf
    have e2 : Real.exp (-(a / 4) * x ^ 2) / (2 * (a / 4) * x) = e x / (a / 2 * x) := by
      simp only [hed]; ring_nf
    rw [e1, ← e2]; exact h
  have hsec : ∫ t in Ioi x, e t * (e t * ‖Fr t‖) ≤ e x * L := by
    have h1 : ∫ t in Ioi x, e t * (e t * ‖Fr t‖) ≤ ∫ t in Ioi x, e x * (e t * ‖Fr t‖) := by
      refine setIntegral_mono_on hg2 ((hint.mono_set hsub).const_mul _) measurableSet_Ioi
        fun t ht => ?_
      have hext : e t ≤ e x := by
        simp only [hed]
        apply Real.exp_le_exp.mpr
        have : x ^ 2 ≤ t ^ 2 := by nlinarith [mem_Ioi.mp ht]
        have : a * x ^ 2 ≤ a * t ^ 2 := mul_le_mul_of_nonneg_left this ha.le
        linarith
      exact mul_le_mul_of_nonneg_right hext (by positivity)
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi x, e t * ‖Fr t‖ ≤ ∫ t in Ioi 0, e t * ‖Fr t‖ :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ => by
        positivity) (Eventually.of_forall hsub)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans hL) (he0 x).le
    linarith
  have htot : ∫ t in Ioi x, (‖w‖ * K * e t + e t * (e t * ‖Fr t‖)) ≤
      e x * (2 * ‖w‖ / (a * x) * K + L) := by
    rw [integral_add (heint.const_mul _) hg2, integral_const_mul]
    have h1 : ‖w‖ * K * ∫ t in Ioi x, e t ≤ ‖w‖ * K * (e x / (a / 2 * x)) :=
      mul_le_mul_of_nonneg_left hmills (by positivity)
    have e1 : ‖w‖ * K * (e x / (a / 2 * x)) = e x * (2 * ‖w‖ / (a * x) * K) := by
      field_simp
    nlinarith
  have hlhs : ‖(ouW a x : ℂ) * ouRepD ha φ x‖ = e x * (e x * ‖ouRepD ha φ x‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (ouW_pos a x),
      ← expq_mul_self]; ring
  rw [hflux, norm_neg] at hlhs
  have hfin : e x * (e x * ‖ouRepD ha φ x‖) ≤ e x * (2 * ‖w‖ / (a * x) * K + L) := by
    rw [← hlhs]; exact hnorm.trans htot
  exact le_of_mul_le_mul_left hfin (he0 x)

variable {ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The pocket hot remainder with the `L¹` thermal estimate**: gives the exact hot term of
`blockErrP` using `therm_point_L1_pocket` and `therm_deriv_L1_ge` (requiring only `a²/P ≤ |z| ≤ a/2`
and `2 ≤ M` instead of `a ≤ M|z|`). -/
theorem pocket_hot_term_P (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (ha : 0 < a)
    (hM2 : 2 ≤ M) (hPup : P ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hwin : a * (Z + |c₀|) ≤ P) (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (hzlow : a ^ 2 / P ≤ ‖z‖)
    (φ : ouDomain ha) {Fv : 𝓗} {Fr : ℝ → ℂ}
    (hφF : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv)
    (hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr) (hFrc : Continuous Fr)
    (hFrlo : ∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0)
    (hFrZ : ∀ x, xof P c₀ Z ≤ x → Fr x = 0)
    {Fn Hn WD RD : ℝ} (_hFn0 : 0 ≤ Fn) (hHn0 : 0 ≤ Hn) (hWD : 0 ≤ WD) (hRD : 0 ≤ RD)
    (hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn)
    {ur : ℝ → ℂ} (huc : ContinuousOn ur (Ici (xof P c₀ (-Z))))
    (hmono : ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖)
    (hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ ≤ WD * Hn)
    (hfWZ : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ ≤ RD * Hn) :
    ‖∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * (ur x *
        ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
          ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))))‖ ≤
      105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * WD / P +
        28 / (a - 3 / 2) * RD) * Fn * Hn := by
  have ha64 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hM1 := B.hM
  have hxc0 := B.xc_pos
  have hxc12 := B.xc_ge
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := le_trans B.xc_le B.xZ_ge
  obtain ⟨hFint, hL1⟩ := l1_window_le Fv hFF hFrc hxc0 hxcZ (fun x _ hxn => by
    rcases not_and_or.mp hxn with h | h
    · exact hFrlo x (lt_of_not_ge h).le
    · exact hFrZ x (lt_of_not_ge h).le)
  rw [B.xZ_sub_xc] at hL1
  set L1 := ∫ t in Ioi 0, Real.exp (-(a * t ^ 2) / 4) * ‖Fr t‖ with hL1d
  have hL10 : 0 ≤ L1 := setIntegral_nonneg measurableSet_Ioi (fun t _ => by positivity)
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hws' : ‖conj z‖ ≤ a / 2 := by rw [Complex.norm_conj]; exact hzs
  have hwlow' : a ^ 2 / P ≤ ‖conj z‖ := by rw [Complex.norm_conj]; exact hzlow
  have hwM' : ‖conj z‖ ≤ M * a := by rw [Complex.norm_conj]; exact B.hz
  set Kp := 29 * M ^ 2 / Real.sqrt a with hKpd
  have hKp0 : 0 ≤ Kp := by positivity
  have h83 : 83 / Real.sqrt a ≤ Kp := by
    rw [hKpd]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg a)
    nlinarith
  have hpt : ∀ x, xof P c₀ (-Z) ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤
      Kp * L1 := fun x hx => by
    have hn : ‖conjRep ha (φ : 𝓗) x‖ =
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ := by
      unfold conjRep
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [← hn]
    exact (therm_point_L1_pocket ha ha1 φ hP0 hPup hwin hZ0 hxc0 hφF hFF hFrlo hw8 hw0 hws'
      hwlow' hFint hx).trans (mul_le_mul_of_nonneg_right h83 hL10)
  have hder : ∀ x, xof P c₀ (-Z) ≤ x → Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤
      (4 * M * Kp + 1) * L1 := by
    intro x hx
    have hx12 : 1 / 2 ≤ x := le_trans hxc12 hx
    have hx0 : 0 < x := by linarith
    have h := therm_deriv_L1_ge ha φ hφF hFF hFrc.continuousOn hFint (K := Kp * L1) (L := L1)
      hx0 (fun t ht => hpt t (le_trans hx ht)) le_rfl
    refine h.trans ?_
    have h2 : 2 * ‖conj z‖ / (a * x) ≤ 4 * M := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx12 (by positivity : (0 : ℝ) ≤ 4 * M * a)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hKp0 hL10)]
  set NF := ((4 * M + 1) * Kp + 1) * L1 with hNFd
  have hNF0 : 0 ≤ NF := by positivity
  have hφ1 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * NF := fun x hx => by
    refine (hpt x hx).trans ?_
    rw [hNFd]; nlinarith [mul_nonneg hKp0 hL10]
  have hφ2 : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRepD ha φ x‖ ≤ 9 * NF := fun x hx => by
    refine (hder x hx).trans ?_
    rw [hNFd]
    nlinarith [mul_nonneg hKp0 hL10, mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ M) hKp0) hL10]
  have hhot0 := hot_term_NF B ha φ hNF0 hφ1 hφ2 hHn0 hWD hRD huc hmono hfW hfWZ
  have hsa : 8 ≤ Real.sqrt a := by
    have := Real.sqrt_le_sqrt (show (8 : ℝ) ^ 2 ≤ a by norm_num; exact ha64)
    rwa [Real.sqrt_sq (by norm_num)] at this
  have hKp : Kp ≤ 29 * M ^ 2 / 8 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hsa
  have hcoef : (4 * M + 1) * Kp + 1 ≤ 21 * M ^ 3 := by
    have h1 : (4 * M + 1) * Kp ≤ (4 * M + 1) * (29 * M ^ 2 / 8) :=
      mul_le_mul_of_nonneg_left hKp (by linarith)
    have hM23 : M ^ 2 ≤ M ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
    have hM3 : 1 ≤ M ^ 3 := one_le_pow₀ hM1
    have e : (4 * M + 1) * (29 * M ^ 2 / 8) = 29 / 2 * M ^ 3 + 29 / 8 * M ^ 2 := by ring
    linarith
  have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
  have hL1' : L1 ≤ Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) := by
    refine hL1.trans ?_
    rw [Real.sqrt_div' _ hP0.le]
    exact mul_le_mul_of_nonneg_left hNF (by positivity)
  have hNFb : NF ≤ 105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
    have e : Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) =
        5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by
      rw [show Real.sqrt (2 * Z) / Real.sqrt P * (5 / 4 * P * Fn) =
          5 / 4 * Real.sqrt (2 * Z) * Fn * (P / Real.sqrt P) by ring, Real.div_sqrt]
      ring
    rw [e] at hL1'
    calc NF = ((4 * M + 1) * Kp + 1) * L1 := rfl
      _ ≤ (21 * M ^ 3) * (5 / 4 * Real.sqrt (2 * Z) * Real.sqrt P * Fn) :=
          mul_le_mul hcoef hL1' hL10 (by positivity)
      _ = 105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn := by ring
  have ha32 : 0 < a - 3 / 2 := by linarith
  have hT0 : 0 ≤ 91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
      28 / (a - 3 / 2) * RD * Hn / Real.sqrt P := by positivity
  refine hhot0.trans ?_
  calc 4 * a ^ 2 * NF * (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
        28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) ≤
      4 * a ^ 2 * (105 / 4 * M ^ 3 * Real.sqrt (2 * Z) * Real.sqrt P * Fn) *
        (91 / 6 * Z * WD * Hn / (P * Real.sqrt P) +
          28 / (a - 3 / 2) * RD * Hn / Real.sqrt P) := by gcongr
    _ = 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * WD / P +
        28 / (a - 3 / 2) * RD) * Fn * Hn := by field_simp

end PocketHotL1

section PocketBlockP

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 4000000 in
/-- **The pocket block estimate with the `N(a)/P` error `blockErrP`**: as `red_block_core_P`,
replacing `a ≤ M|z|` by the pocket range `a²/P ≤ |z| ≤ a/2`, `2 ≤ M`, `P ≤ 8√a e^{a/2}`,
`a(Z + |c₀|) ≤ P`. -/
theorem red_block_core_pocket_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hM2 : 2 ≤ M) (hPup : P ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hwin : a * (Z + |c₀|) ≤ P)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (hzlow : a ^ 2 / P ≤ ‖z‖)
    (hTS : ∀ (φ : ouDomain ha) (Fv : 𝓗) (Fr : ℝ → ℂ), conj z • (φ : 𝓗) - ouGenLin ha φ = Fv →
      (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr → Continuous Fr → (∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0) →
      (∀ x, xof P c₀ Z ≤ x → Fr x = 0) → ∀ x, xof P c₀ (-Z) ≤ x →
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖))
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (_hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖⟪toL2 hf hfs, conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have ha64 := B.ha
  have hεE := B.hεE
  have hM1 := B.hM
  set μ := Pr.μ with hμd
  set Sr := Pr.Sr hν with hSrd
  set U := gaugeU (a := a) (c₀ := c₀) hP0 with hUd
  set fL := toL2 hf hfs with hfLd
  set hL := toL2 hh hhs with hhLd
  set Fv := Sr.op (U.symm fL) with hFvd
  set Gv := Sr.op (U.symm hL) with hGvd
  set xc := xof P c₀ (-Z) with hxcd
  set xZ := xof P c₀ Z with hxZd
  set Fr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F f with hFrd
  set Gr : ℝ → ℂ := gaugeSrc a ν P c₀ Pr.F h with hGrd
  have hZP' : c₀ - P / 2 < -Z := by linarith [B.hZP, B.hc₀, le_abs_self c₀]
  have hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr := sr_gauge_ae (a := a) hP0 Sr hf hfs hZP'
  have hGG : (Gv : ℝ → ℂ) =ᵐ[ouMeasure a] Gr := sr_gauge_ae (a := a) hP0 Sr hh hhs hZP'
  have hxc12 : 1 / 2 ≤ xc := B.xc_ge
  have hxc0 : 0 < xc := B.xc_pos
  have hxc1 : xc ≤ 1 := B.xc_le
  have hfv : ∀ t, t ∉ Ioo (-Z) Z → f t = 0 := fun t ht => vanish_closed hf hfs ht
  have hhv : ∀ t, t ∉ Ioo (-Z) Z → h t = 0 := fun t ht => vanish_closed hh hhs ht
  have hFrlo : ∀ x, x ≤ xc → Fr x = 0 := fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx)
  have hFr0 : ∀ x ∈ Icc 0 xc, Fr x = 0 := fun x hx => hFrlo x hx.2
  have hGr0 : ∀ x ∈ Icc 0 xc, Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inl hx.2)
  have hFrZ : ∀ x, xZ ≤ x → Fr x = 0 := fun x hx => gaugeSrc_zero_out B hfv (Or.inr hx)
  have hGrZ : ∀ x, xZ ≤ x → Gr x = 0 := fun x hx => gaugeSrc_zero_out B hhv (Or.inr hx)
  have hFrc : Continuous Fr := continuous_gaugeSrc B.hFc hf
  have hGrc : Continuous Gr := continuous_gaugeSrc B.hFc hh
  -- the transfer and the zone identity
  have htr := inner_conjU_schur U Sr Pr.ME (Γ z) (Φ z) fL hL
  have hVE : ∀ x, Pr.Vm.f x = μ - Pr.ME.f x := fun x => rfl
  have hVm' : ∀ x, Pr.Vm.f x = μ - Pr.E x := fun x => rfl
  have hVc : Continuous Pr.Vm.f := continuous_const.sub B.hEc
  have hzone := zone_identity ha hν1 hν2.le hVE hVc B.hEc HΓ HΦ hzΓ hzΓ' hzΦ (G := Gv) (F := Fv)
    hGrc.continuousOn hGG hFrc.continuousOn hFF hxc0 hGr0 hFr0
  -- the domain elements
  set u : ouDomain ha := ⟨Φ z Gv, HΦ.mem z hzΦ Gv⟩ with hud
  set φ : ouDomain ha := ⟨Γ (conj z) Fv, HΓ.mem _ hzΓ' Fv⟩ with hφd
  have huG : z • (u : 𝓗) - commonLin ha hν1 hν2.le Pr.Vm u = Gv := HΦ.right z hzΦ Gv
  have hφF : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv := HΓ.right _ hzΓ' Fv
  set ur : ℝ → ℂ := ouRep ha (Φ z Gv) with hurd
  set ud : ℝ → ℂ := ouRepD ha (Φ z Gv) with hudd
  set φr : ℝ → ℂ := ouRep ha (Γ (conj z) Fv) with hφrd
  set φd : ℝ → ℂ := ouRepD ha (Γ (conj z) Fv) with hφdd
  have hrepu := ouRep_spec ha (mem_formDomain_of_ouDomain ha u)
  have hdomu := ouRep_domain ha u
  have hurc : ContinuousOn ur (Ici 0) := hrepu.1
  have hurae : ((Φ z Gv : 𝓗) : ℝ → ℂ) =ᵐ[ouMeasure a] ur := hrepu.2.1
  have hurd' : ∀ x, 0 < x → HasDerivAt ur (ud x) x := hdomu.2.2.1
  have hsq := domain_sq_facts ha u hxc0.le
  have hu2 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi xc) := hsq.1
  have hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi xc) := hsq.2.1
  have hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi xc) := hsq.2.2
  -- the fuel equation and the cold Robin condition
  have hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + Pr.E x) * ur x - Gr x)) x :=
    fun x hx => fuel_sol_classical ha hν1 hν2.le hVm' hVc u huG hGrc.continuousOn hGG hx
  have hVx := B.hV xc ⟨le_rfl, hxc1⟩
  have hser : serSol ν a 0 (z - μ - a) xc ≠ 0 := by
    rw [sub_right_comm z (μ : ℂ) (a : ℂ)]; exact hVx.1
  set Hν := freeH1 ν a (z - μ - a) xc / freeH ν a (z - μ - a) xc with hHνd
  have hHν : Hν = evenV ν a (z - a - μ) xc + ((a * xc / ν : ℝ) : ℂ) := by
    rw [hHνd, freeH1_div_freeH hν hser, sub_right_comm z (μ : ℂ) (a : ℂ)]; rfl
  have hHc : 2 * Real.exp a * εE + a * xc / (2 * ν) ≤ Hν.re := by
    rw [hHν, Complex.add_re, Complex.ofReal_re]
    have h1 : -M ≤ (evenV ν a (z - a - μ) xc).re := by
      have := Complex.abs_re_le_norm (evenV ν a (z - a - μ) xc)
      have := neg_abs_le (evenV ν a (z - a - μ) xc).re
      linarith [hVx.2.2]
    have h2 : a / 4 ≤ a * xc / (2 * ν) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [B.hν2]
    have h3 : a * xc / ν = 2 * (a * xc / (2 * ν)) := by field_simp
    rw [h3]
    linarith [B.hεEa, B.haM]
  have hHcn : ‖Hν‖ ≤ M + 2 * a := by
    rw [hHν]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have : a * xc / ν ≤ 2 * a := by rw [div_le_iff₀ hν]; nlinarith
    linarith [hVx.2.2]
  have hHne : freeH ν a (z - μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hzμ : ‖z - (μ : ℂ)‖ ≤ M * a + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg B.hμ0]; linarith [B.hz, B.hμ1]
  have hR0 : 0 < 1 + M + 2 * a := by linarith
  set εc := εE * Real.exp (-((4 * M + 5) * a + 13)) / (2 * (1 + M + 2 * a) ^ 2) with hεcd
  have hεc0 : 0 ≤ εc := div_nonneg (mul_nonneg hεE (Real.exp_pos _).le) (by positivity)
  have hεce : 2 * (1 + M + 2 * a) ^ 2 * εc = εE * Real.exp (-((4 * M + 5) * a + 13)) := by
    rw [hεcd]; field_simp
  have hεE1 : εE ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith [B.hεEa, mul_le_mul_of_nonneg_right h1 hεE]
  have hεc1 : εc ≤ 1 / 4 := by
    have he1 : Real.exp (-((4 * M + 5) * a + 13)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h2 : 2 ≤ 2 * (1 + M + 2 * a) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left he1 hεE, mul_le_mul_of_nonneg_right h2 hεc0]
  have hAb := cold_defect_le (ν := ν) (εc := εc) (xc := xc) (L := M * a + 1) (h := ‖Hν‖) ha.le
    (by linarith) hν1 hxc0.le hxc1 hεE hεc0 hεc1 hεce.le le_rfl (norm_nonneg _) hHcn
  have hA : ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + (M * a + 1) + εc))) * (1 + ‖Hν‖) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ 1 / 2 := by
    refine hAb.trans ?_; rw [div_le_iff₀ hR0]; nlinarith [hεE1]
  have hrob0 := fuel_cold_robin_gen ha hν1 hν2.le hVm' hVc B.hEc u huG hGrc.continuousOn hGG
    (ε := εc) (L := M * a + 1) hxc0.le hxc1 hGr0 (fun x _ => B.hE0 x) (fun x hx => B.hcold x hx)
    hzμ hHne hA
  have hrob : ‖ud xc - Hν * ur xc‖ ≤ 2 * Real.exp a * εE * ‖ur xc‖ := by
    refine hrob0.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hR1 : 1 + ‖Hν‖ ≤ 1 + M + 2 * a := by linarith
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hAb (by norm_num)) hR1 (by positivity)
      (mul_nonneg (by norm_num) (div_nonneg hεE hR0.le))).trans ?_
    have e : 2 * (εE / (1 + M + 2 * a)) * (1 + M + 2 * a) = 2 * εE := by field_simp
    rw [e]
    have h1 : 1 ≤ Real.exp a := Real.one_le_exp (by linarith)
    nlinarith
  -- the fuel comparison
  have hfuel : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η -
      idealSol (fun t => (wB a ν P c₀ Z Pr.F t : ℂ) * h t) (-Z) Z η‖ ≤
      fuelD a P c₀ Z δ M Qinf ch εE * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) :=
    block_fuel B hh hhs hurd' hu₁ hu2 hu12 hxu2 hrob hHc hHcn
  set Fn := Real.sqrt (∫ t in (-Z)..Z, ‖f t‖ ^ 2) with hFnd
  set Hn := Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) with hHnd
  have hFn0 : 0 ≤ Fn := Real.sqrt_nonneg _
  have hHn0 : 0 ≤ Hn := Real.sqrt_nonneg _
  set D := fuelD a P c₀ Z δ M Qinf ch εE with hDd
  have hD0 : 0 ≤ D := fuelD_nonneg B
  set W := 6 * (1 + Z) * Real.sqrt Crho with hWd
  have hW0 : 0 ≤ W := by positivity
  set s := 9 * a * Z / (2 * P) + δ with hsd
  set Rz := 2 * (3 * Real.sqrt Cplus + 2) * Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) with hRzd
  have hRz0 : 0 ≤ Rz := by positivity
  -- the main term
  have hinner : ⟪Fv, Φ z Gv⟫_ℂ = ∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x) :=
    inner_eq_setIntegral Fv (Φ z Gv) hFF hurae
  have hmainb : ‖(ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t‖ ≤
      (2 * Real.sqrt (2 * Z) * D + 9 * s * Crho) * Fn * Hn :=
    block_main B hurc hf hfs hh hhs hfuel
  have hthr : ⟪fL, thresholdOp hL⟫_ℂ =
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t :=
    inner_toL2_threshold hZZ hf hfs hh hhs
  have hvh : ⟪vL, hL⟫_ℂ = ∫ t in (-Z)..Z, (vVec t : ℂ) * h t := inner_vL_toL2 hZZ hh hhs
  have huf : ⟪fL, uL⟫_ℂ = ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ) := inner_toL2_uL hZZ hf hfs
  have hFnL : ‖fL‖ = Fn := norm_toL2 hZZ hf hfs
  have hHnL : ‖hL‖ = Hn := norm_toL2 hZZ hh hhs
  -- the source norms
  have hsrc : Continuous fun x => Real.sqrt (ν⁻¹ * Pr.F x) := (continuous_const.mul B.hFc).sqrt
  have hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := f) hFF
      (fun x hx => src_arg_out B hfs hx) hf hsrc (fun η hη => B.sr_le hη)
  have hNG : ‖Gv‖ ≤ 5 / 4 * P * Hn :=
    gauge_src_norm hP0 hZ0 hxc0 (sr := fun x => Real.sqrt (ν⁻¹ * Pr.F x)) (f := h) hGG
      (fun x hx => src_arg_out B hhs hx) hh hsrc (fun η hη => B.sr_le hη)
  -- the recessive thermal solution and the thermal rank data
  obtain ⟨hY, hY₁, hYnz, hYY, -, hY2, hY12⟩ := recY_facts (z := z) ha (by linarith : (0 : ℝ) ≤ M)
    hm hm1 hgode hgnz hgU hxc12
  have htrd := thermal_rank_data ha φ hφF hFrc.continuousOn hFF hxc0 hFr0 (X₀ := xZ)
    (fun x hx => hFrZ x hx.le) hxc1 hVx.2.1
    (Y := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * gm x)
    (Y₁ := fun x => (Real.exp (a * x ^ 2 / 2) : ℂ) * (gm1 x + ((a * x : ℝ) : ℂ) * gm x))
    (fun x _ => hY x) (fun x hx => hY₁ x (le_trans hxc12 hx)) hY2 hY12
  obtain ⟨-, hφdc, hIYe⟩ := htrd
  set Yc : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * gm xc with hYcd
  set Y₁c : ℂ := (Real.exp (a * xc ^ 2 / 2) : ℂ) * (gm1 xc + ((a * xc : ℝ) : ℂ) * gm xc) with hY₁cd
  set IY : ℂ := ∫ x in Ioi xc, (ouW a x : ℂ) * ((Real.exp (a * x ^ 2 / 2) : ℂ) * gm x *
    conj (Fr x)) with hIYd
  set AfI : ℂ := ∫ η in (-Z)..Z, (rG ν P c₀ Pr.F η : ℂ) * (gY a gm (xof P c₀ η) * conj (f η))
    with hAfId
  have hφdc' : conj (φd xc) = freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc * conj (φr xc) := hφdc
  have hIY : IY = (ouW a xc : ℂ) * (Yc * conj (φd xc) - conj (φr xc) * Y₁c) := hIYe
  have hIYcov : IY = (Real.sqrt P : ℂ) * AfI := B.IY_cov hf hfs gm
  have hY₁c : Y₁c = Yc * (gm1 xc / gm xc + ((a * xc : ℝ) : ℂ)) := hYY xc
  have hYc : Yc ≠ 0 := hYnz xc
  have hρ : freeH1 1 a (z - a) xc / freeH 1 a (z - a) xc =
      evenV 1 a (z - a) xc + ((a * xc : ℝ) : ℂ) := by
    rw [freeH1_div_freeH one_pos hVx.2.1, div_one]; rfl
  have hH : (ν : ℂ) * Hν = (ν : ℂ) * evenV ν a (z - a - μ) xc + ((a * xc : ℝ) : ℂ) := by
    have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
    rw [hHν]; push_cast; field_simp
  have hrank := rank_algebra (ν' := (ν : ℂ)) (m := (ouW a xc : ℂ)) (φc := conj (φr xc))
    (φdc := conj (φd xc)) (uc := ur xc) (udc := ud xc) (Hν := Hν)
    (Vν := evenV ν a (z - a - μ) xc) (V₁ := evenV 1 a (z - a) xc) (U := gm1 xc / gm xc)
    (Yc := Yc) (Y₁c := Y₁c) (IY := IY) (du := ud xc - Hν * ur xc) (axc := ((a * xc : ℝ) : ℂ))
    hφdc' (by ring) hρ hH hY₁c hIY hYc hVU
  have hRW : (ν : ℂ) * ur xc * (IY / Yc) =
      ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * ur xc *
        (AfI / gY a gm xc) := rank_W (hgnz xc) hIYcov
  have hWl : fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) =
      ((ν * Real.sqrt P * Real.exp (-(a * xc ^ 2) / 4) : ℝ) : ℂ) * ur xc := B.fW_left ur
  set ĉ := chatC a ν μ z gm gm1 xc with hĉd
  set Wl := fW a ν P c₀ (Kn a ν P c₀ Z) ur (-Z) with hWld
  set Af := AfI / gY a gm xc with hAfd
  set κt := (ν : ℂ) * ((ouW a xc : ℂ) * conj (φr xc) * (ud xc - Hν * ur xc)) with hκtd
  have hT : (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc =
      ĉ * Wl * Af + κt := by
    rw [hrank, hκtd]
    have e1 : (ν : ℂ) * ur xc * ((evenV ν a (z - a - μ) xc - evenV 1 a (z - a) xc) /
        (evenV 1 a (z - a) xc - gm1 xc / gm xc)) * (IY / Yc) =
        ĉ * ((ν : ℂ) * ur xc * (IY / Yc)) := by rw [hĉd]; unfold chatC; ring
    rw [e1, hRW, hWl]
    ring
  have hcast : (((1 - ν) * a * xc : ℝ) : ℂ) = (1 - (ν : ℂ)) * ((a * xc : ℝ) : ℂ) := by
    push_cast; ring
  -- the decomposition
  set Vh := ∫ t in (-Z)..Z, (vVec t : ℂ) * h t with hVhd
  set Uf := ∫ t in (-Z)..Z, conj (f t) * (uVec t : ℂ) with hUfd
  set Cd := ∫ x in (0 : ℝ)..xc, (ouW a x : ℂ) * (conj (φr x) * ((Pr.ME.f x : ℂ) * ur x)) with hCdd
  set Ht := ∫ x in Ioi xc, (ouW a x : ℂ) * (ur x *
      ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) -
          (a : ℂ) * (x : ℂ) * conj (φr x)))) with hHtd
  set Mn := (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) -
      ∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t with hMnd
  set Rk := ĉ * Wl * Af - cOut a ν μ z * (Vh * Uf) with hRkd
  rw [htr, hzone, hinner, hthr, hvh, huf, hFnL, hHnL]
  have hdecomp : (ν : ℂ) * (∫ x in Ioi 0, (ouW a x : ℂ) * (conj (Fr x) * ur x)) +
      (ν : ℂ) * ((ouW a xc : ℂ) * (conj (φr xc) * ud xc - ur xc * conj (φd xc))) -
      (((1 - ν) * a * xc : ℝ) : ℂ) * (ouW a xc : ℂ) * conj (φr xc) * ur xc - Cd + Ht -
      (∫ η in (-Z)..Z, conj (f η) * ∫ t in (-Z)..Z, S0C (η, t) * h t) -
      cOut a ν μ z * (Vh * Uf) = Mn + Rk + κt - Cd + Ht := by
    rw [hMnd, hRkd]
    linear_combination hT - ((ouW a xc : ℂ) * conj (φr xc) * ur xc) * hcast
  rw [hdecomp]
  refine (norm_five _ _ _ _ _).trans ?_
  -- the rank-one bound
  have hCc : 0 ≤ Cc := (norm_nonneg _).trans hc1
  obtain ⟨hWall, hWV, hWZ⟩ := B.fW_ends (u := ur) hh hhs hfuel
  have hWl' : ‖Wl‖ ≤ (W + D) * Hn := hWall (-Z) ⟨le_rfl, hZZ⟩
  have hVh : ‖Vh‖ ≤ Real.sqrt Cvv * Hn := norm_vh_le hZ0 hh
  obtain ⟨hA, hAU⟩ := B.Af_bounds hm hgnz hgU hf
  have hA' : ‖Af‖ ≤ 3 * Fn := by linarith
  have hAU' : ‖Af - Uf‖ ≤ (6 * (M + a) * Z / P + δ) * Fn := hAU
  have hrkb : ‖Rk‖ ≤ (L₁ * (W + D) * 3 +
      Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) * Fn * Hn :=
    rank_bound_G hĉ hc1 hCc hWl' hWV hVh hA' hAU' hFn0 hHn0 (Real.sqrt_nonneg _)
  -- the cold Robin defect
  have hMpos : 0 < M := by linarith
  have hφc : Real.exp (-(a * xc ^ 2) / 4) * ‖φr xc‖ ≤ 3 * (M * ‖Fv‖) :=
    hTS φ Fv Fr hφF hFF hFrc hFrlo hFrZ xc le_rfl
  have hNFM : M * ‖Fv‖ ≤ 5 / 4 * P * (M * Fn) := by
    have := mul_le_mul_of_nonneg_left hNF hMpos.le; linarith
  have hκb : ‖κt‖ ≤ 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (W + D) * Fn * Hn := by
    have := block_kappa_bound hν hP0 hφc hNFM hrob (by positivity) hWl hWl' (by positivity)
    linarith
  -- the cold integral
  have hun : ‖(u : 𝓗)‖ ≤ P * ‖Gv‖ :=
    ((Φ z).le_opNorm Gv).trans (mul_le_mul_of_nonneg_right hΦP (norm_nonneg _))
  have hcoldb : ‖Cd‖ ≤ M * εE * P ^ 3 * Fn * Hn :=
    cold_term_bound B ha φ u hφF hz0 hEz hun hFn0 hHn0 hNF hNG
  -- the hot remainder (pocket L¹ estimate)
  have hmono := fuel_far_gauge B hurd' hu₁ hGrZ hu2 hu12 hxu2
  have hhotb : ‖Ht‖ ≤ 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (W + D) / P +
      28 / (a - 3 / 2) * (Rz + D)) * Fn * Hn :=
    pocket_hot_term_P B ha hM2 hPup hwin hz0 hzs hzlow φ hφF hFF hFrc hFrlo hFrZ
      hFn0 hHn0 (by positivity) (by positivity) hNF (hurc.mono (Ici_subset_Ici.mpr hxc0.le))
      hmono (fun η hη => hWall η hη) hWZ
  refine (add_le_add (add_le_add (add_le_add (add_le_add hmainb hrkb) hκb) hcoldb) hhotb).trans
    (le_of_eq ?_)
  simp only [blockErrP]
  ring

set_option maxHeartbeats 4000000 in
/-- **The operator-norm reduction estimate in the pocket with the `N(a)/P` block error**:
core form with general tail constants `K_s`, `K_n`. -/
theorem red_opnorm_core_pocket_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hM2 : 2 ≤ M) (hPup : P ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hwin : a * (Z + |c₀|) ≤ P)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (hzlow : a ^ 2 / P ≤ ‖z‖)
    (hTS : ∀ (φ : ouDomain ha) (Fv : 𝓗) (Fr : ℝ → ℂ), conj z • (φ : 𝓗) - ouGenLin ha φ = Fv →
      (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr → Continuous Fr → (∀ x, x ≤ xof P c₀ (-Z) → Fr x = 0) →
      (∀ x, xof P c₀ Z ≤ x → Fr x = 0) → ∀ x, xof P c₀ (-Z) ≤ x →
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖))
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {Ks Kn : ℝ} (hKs : 0 ≤ Ks) (hKn : 0 ≤ Kn)
    (hsup : ∀ (Y : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ z Y) x‖ ≤ Ks * ‖Y‖)
    (hsupc : ∀ (A : 𝓗) (x : ℝ), 0 ≤ x → ‖conjRep ha (Γ (conj z) A) x‖ ≤ Ks * ‖A‖)
    (hnc : ∀ A : 𝓗, ‖Γ (conj z) A‖ ≤ Kn * ‖A‖)
    {Z₁ ρi T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc +
        2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * Qinf) P Cf T Z₁ Cc := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hCc : 0 ≤ Cc := (norm_nonneg _).trans hc1
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans hĉ
  have hρ0 : 0 ≤ ρi := (Real.sqrt_nonneg _).trans (hρ 1 one_pos)
  have hE0 : 0 ≤ blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc := blockErrP_nonneg B hL₁ hCc
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 42 * Real.exp (-(Z₁ / 48)) := ⟨_, rfl⟩
  obtain ⟨KE, hKEd⟩ : ∃ KE : ℝ, KE = ν * P ^ 2 * Qinf := ⟨_, rfl⟩
  have hKE0 : 0 ≤ KE := by rw [hKEd]; have := B.hQinf; positivity
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = Ks * (1 + KE * P) + Cf * KE * Kn := ⟨_, rfl⟩
  have hEK : ∀ x, 0 < x → |Pr.ME.f x| ≤ KE := fun x _ => by
    show |Pr.E x| ≤ _
    rw [abs_of_nonneg (B.hE0 x), hKEd]; exact B.hEb x
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
  have htail : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc =
      Kt * ρi * Real.sqrt T + (3 * Real.sqrt Crho + Cc * (Real.sqrt Cvv + 1)) * τ := by
    rw [hτ, hKt]; rfl
  have hsT := Real.sqrt_nonneg T
  have hT0 : 0 ≤ tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc := by
    rw [htail]; have := Crho_nonneg; positivity
  rw [← hKEd]
  have hxZ12 : 1 / 2 ≤ xof P c₀ (-Z₁) := le_trans B.xc_ge (B.xof_mono (by linarith))
  have hSrρ : ∀ x, 0 < x → |(Pr.Sr hν).f x| ≤ ρi := fun x hx => by
    show |Real.sqrt (ν⁻¹ * Pr.F x)| ≤ ρi
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hρ x hx
  have hSr0 : ∀ x, 0 ≤ (Pr.Sr hν).f x := fun x => Real.sqrt_nonneg _
  have hSq : ∀ x, (Pr.Sr hν).f x ^ 2 = ν⁻¹ * Pr.F x := fun x => by
    show Real.sqrt (ν⁻¹ * Pr.F x) ^ 2 = _
    rw [Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν.le) (Pr.hF0 x))]
  have hTi' : IntegrableOn (fun x => (Pr.Sr hν).f x ^ 2) (Ioi 0 ∩ tailSet P c₀ Z₁) := by
    simp only [hSq]; exact hTi
  have hT' : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, (Pr.Sr hν).f x ^ 2 ≤ T := by
    simp only [hSq]; exact hT
  refine opNorm_le_of_Cc (R₀ := Z) (by positivity) fun R hR f h hf hfs hh hhs => ?_
  have hR0 : 0 ≤ R := le_trans hZ0 hR
  have hRR : -R ≤ R := by linarith
  have hZ₁R : Z₁ ≤ R := by linarith
  have hχc : Continuous (cutχ Z₁) := continuous_cutχ Z₁
  have hχ1 : ∀ t, ‖((cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cutχ_nonneg _ _)]
    exact cutχ_le_one _ _
  have hχ2 : ∀ t, ‖((1 - cutχ Z₁ t : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [cutχ_le_one Z₁ t])]
    linarith [cutχ_nonneg Z₁ t]
  have hout : ∀ t, t ∉ Icc (-Z) Z → Z₁ + 1 ≤ |t| := fun t ht => by
    by_contra hlt; push Not at hlt; apply ht
    constructor <;> linarith [neg_abs_le t, le_abs_self t]
  set f₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * f t with hf₁d
  set f₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * f t with hf₂d
  set h₁ : ℝ → ℂ := fun t => ((cutχ Z₁ t : ℝ) : ℂ) * h t with hh₁d
  set h₂ : ℝ → ℂ := fun t => ((1 - cutχ Z₁ t : ℝ) : ℂ) * h t with hh₂d
  have hf₁c : Continuous f₁ := (Complex.continuous_ofReal.comp hχc).mul hf
  have hf₂c : Continuous f₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hf
  have hh₁c : Continuous h₁ := (Complex.continuous_ofReal.comp hχc).mul hh
  have hh₂c : Continuous h₂ := (Complex.continuous_ofReal.comp (continuous_const.sub hχc)).mul hh
  have hf₁s : ∀ t, t ∉ Icc (-R) R → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [hfs t ht, mul_zero]
  have hf₂s : ∀ t, t ∉ Icc (-R) R → f₂ t = 0 := fun t ht => by
    simp only [hf₂d]; rw [hfs t ht, mul_zero]
  have hh₁s : ∀ t, t ∉ Icc (-R) R → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [hhs t ht, mul_zero]
  have hh₂s : ∀ t, t ∉ Icc (-R) R → h₂ t = 0 := fun t ht => by
    simp only [hh₂d]; rw [hhs t ht, mul_zero]
  have hf₁Z : ∀ t, t ∉ Icc (-Z) Z → f₁ t = 0 := fun t ht => by
    simp only [hf₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hh₁Z : ∀ t, t ∉ Icc (-Z) Z → h₁ t = 0 := fun t ht => by
    simp only [hh₁d]; rw [cutχ_eq_zero (hout t ht), Complex.ofReal_zero, zero_mul]
  have hf₂0 : ∀ t ∈ Icc (-Z₁) Z₁, f₂ t = 0 := fun t ht => by
    simp only [hf₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hh₂0 : ∀ t ∈ Icc (-Z₁) Z₁, h₂ t = 0 := fun t ht => by
    simp only [hh₂d]
    rw [cutχ_eq_one (abs_le.mpr ⟨ht.1, ht.2⟩), sub_self, Complex.ofReal_zero, zero_mul]
  have hF : toL2 hf hfs = toL2 hf₁c hf₁s + toL2 hf₂c hf₂s :=
    toL2_split hf hfs hf₁c hf₁s hf₂c hf₂s fun t => by simp only [hf₁d, hf₂d]; push_cast; ring
  have hH : toL2 hh hhs = toL2 hh₁c hh₁s + toL2 hh₂c hh₂s :=
    toL2_split hh hhs hh₁c hh₁s hh₂c hh₂s fun t => by simp only [hh₁d, hh₂d]; push_cast; ring
  have hnF₁ : ‖toL2 hf₁c hf₁s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₁c hf₁s hf hfs fun t => by
    simp only [hf₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnF₂ : ‖toL2 hf₂c hf₂s‖ ≤ ‖toL2 hf hfs‖ := norm_toL2_le_of hRR hf₂c hf₂s hf hfs fun t => by
    simp only [hf₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  have hnH₁ : ‖toL2 hh₁c hh₁s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₁c hh₁s hh hhs fun t => by
    simp only [hh₁d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)
  have hnH₂ : ‖toL2 hh₂c hh₂s‖ ≤ ‖toL2 hh hhs‖ := norm_toL2_le_of hRR hh₂c hh₂s hh hhs fun t => by
    simp only [hh₂d]; rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ2 t)
  -- the block
  have hB1 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ := by
    rw [inner_T_expand]
    exact red_block_core_pocket_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hM2 hPup hwin hz0 hzs
      hzlow hTS hEz hm hm1 hgode hgnz hgU hrec hVU hĉ hc1 hf₁c hf₁Z hh₁c hh₁Z
  -- the left tail
  have hB2 : ‖⟪toL2 hf₂c hf₂s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₂c hf₂s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ‖ ≤
        Ks * (1 + KE * P) * (ρi * ‖toL2 hh hhs‖) * Real.sqrt T * ‖toL2 hf₂c hf₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_left_tail_core ha hKs hsup
        (fun Y => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ Y⟩) hΦP hKE0 hEK hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' hf₂c hf₂s hf₂0 _).trans ?_
      have h2 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hh hhs)
      have hc : 0 ≤ Ks * (1 + KE * P) := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc) hsT) (norm_nonneg _)
    have hS : ‖⟪toL2 hf₂c hf₂s, thresholdOp (toL2 hh hhs)⟫_ℂ‖ ≤
        3 * (τ * ‖toL2 hf₂c hf₂s‖) * (Real.sqrt Crho * ‖toL2 hh hhs‖) := by
      refine (S0_pair_le hR0 hf₂c hf₂s hh hhs).trans ?_
      have h1 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hf₂c hf₂0
      have h2 := integral_gW_norm_le' hR0 hh
      rw [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at h1
      rw [← norm_toL2 hRR hh hhs] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf₂c hf₂s, uL⟫_ℂ)‖ ≤
        Cc * ((Real.sqrt Cvv * ‖toL2 hh hhs‖) * (τ * ‖toL2 hf₂c hf₂s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) (by positivity) hCc
      · rw [inner_vL_toL2 hRR hh hhs]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh).trans ?_
        have := integral_vVec_norm_le hR0 hh
        rwa [← norm_toL2 hRR hh hhs] at this
      · rw [inner_toL2_uL hRR hf₂c hf₂s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_uVec (fun t => Real.sqrt_nonneg _) uVec_le_gW
          hf₂c hf₂0
        rwa [← norm_toL2 hRR hf₂c hf₂s, ← hτ] at this
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₂c hf₂s)
    have hn2 := norm_nonneg (toL2 hh hhs)
    have hx : 0 ≤ τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    have hx2 : 0 ≤ Cf * KE * Kn * ρi * Real.sqrt T *
        (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    have hx3 : 0 ≤ Cc * τ * (‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖) := by positivity
    nlinarith
  -- the right tail
  have hB3 : ‖⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ := by
    rw [inner_T_expand]
    have hA : ‖⟪toL2 hf₁c hf₁s, conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        (Ks + Cf * KE * Kn) * (ρi * ‖toL2 hf₁c hf₁s‖) * Real.sqrt T *
          ‖toL2 hh₂c hh₂s‖ := by
      rw [inner_conjU_schur]
      refine (schur_right_tail_core ha HΓ hzΓ hzΓ' hKs hKn hsupc hnc hKE0 hEK hCf0 hΦadj hP0
        (Pr.Sr hν) hSr0 hxZ12 hTi' hT' _ hh₂c hh₂s hh₂0).trans ?_
      have h1 := gauge_norm_le (a := a) (c₀ := c₀) hP0 (Pr.Sr hν) hρ0 hSrρ (toL2 hf₁c hf₁s)
      have hc : 0 ≤ Ks + Cf * KE * Kn := by positivity
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc) hsT) (norm_nonneg _)
    have hS : ‖⟪toL2 hf₁c hf₁s, thresholdOp (toL2 hh₂c hh₂s)⟫_ℂ‖ ≤
        3 * (Real.sqrt Crho * ‖toL2 hf₁c hf₁s‖) * (τ * ‖toL2 hh₂c hh₂s‖) := by
      refine (S0_pair_le hR0 hf₁c hf₁s hh₂c hh₂s).trans ?_
      have h1 := integral_gW_norm_le' hR0 hf₁c
      have h2 := pair_tail_le hZ₁ hZ₁R continuous_gW gW_nonneg (fun t => le_rfl) hh₂c hh₂0
      rw [← norm_toL2 hRR hf₁c hf₁s] at h1
      rw [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at h2
      exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2
        (intervalIntegral.integral_nonneg hRR fun t _ => mul_nonneg (gW_nonneg t) (norm_nonneg _))
        (by positivity)
    have hRk : ‖cOut a ν Pr.μ z * (⟪vL, toL2 hh₂c hh₂s⟫_ℂ * ⟪toL2 hf₁c hf₁s, uL⟫_ℂ)‖ ≤
        Cc * ((τ * ‖toL2 hh₂c hh₂s‖) * (1 * ‖toL2 hf₁c hf₁s‖)) := by
      rw [norm_mul, norm_mul]
      refine mul_le_mul hc1 (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) (by positivity) hCc
      · rw [inner_vL_toL2 hRR hh₂c hh₂s]
        refine (norm_int_real_mul_le hRR continuous_vVec vVec_nonneg hh₂c).trans ?_
        have := pair_tail_le hZ₁ hZ₁R continuous_vVec vVec_nonneg vVec_le_gW hh₂c hh₂0
        rwa [← norm_toL2 hRR hh₂c hh₂s, ← hτ] at this
      · rw [inner_toL2_uL hRR hf₁c hf₁s]
        refine (norm_int_conj_mul_le hRR continuous_uVec (fun t => Real.sqrt_nonneg _) hf₁c).trans ?_
        have := integral_uVec_norm_le hR0 hf₁c
        rw [← norm_toL2 hRR hf₁c hf₁s] at this
        linarith
    refine (norm_sub_sub_le_of hA hS hRk).trans ?_
    rw [htail, hKt]
    have hn1 := norm_nonneg (toL2 hf₁c hf₁s)
    have hn2 := norm_nonneg (toL2 hh₂c hh₂s)
    have hx : 0 ≤ τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    have hcv : 0 ≤ Cc * Real.sqrt Cvv * τ * (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by
      positivity
    have hx2 : 0 ≤ Ks * (KE * P) * ρi * Real.sqrt T *
        (‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖) := by positivity
    nlinarith
  -- assembly
  rw [hF, inner_add_left]
  have hsplit2 : ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
      (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
        cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh hhs)⟫_ℂ =
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₁c hh₁s)⟫_ℂ +
      ⟪toL2 hf₁c hf₁s, (conjU (gaugeU (a := a) (c₀ := c₀) hP0).symm
        (schurOp (Pr.Sr hν) Pr.ME (Γ z) (Φ z)) - thresholdOp -
          cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL) (toL2 hh₂c hh₂s)⟫_ℂ := by
    rw [hH, map_add, inner_add_right]
  rw [hsplit2]
  have e1 : blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₁c hh₁s‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hE0) hnH₁ (norm_nonneg _) (by positivity)
  have e2 : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₁c hf₁s‖ * ‖toL2 hh₂c hh₂s‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hnF₁ hT0) hnH₂ (norm_nonneg _) (by positivity)
  have e3 : tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf₂c hf₂s‖ * ‖toL2 hh hhs‖ ≤
      tailErrG a Ks Kn ρi KE P Cf T Z₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF₂ hT0) (norm_nonneg _)
  refine (norm_add_add_le_of (hB1.trans e1) (hB3.trans e2) (hB2.trans e3)).trans (le_of_eq ?_)
  rw [← hF]; ring

set_option maxHeartbeats 4000000 in
/-- **The operator-norm reduction estimate in the pocket with `blockErrP`**: plugs in the
pocket thermal point constants `K_s = 6 + 1/(h₀|z|)` and `K_n = 2/|z|`. -/
theorem red_opnorm_pocket_P (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hM2 : 2 ≤ M) (hPup : P ≤ 8 * Real.sqrt a * Real.exp (a / 2))
    (hwin : a * (Z + |c₀|) ≤ P)
    (hz0 : z ≠ 0) (hzs : ‖z‖ ≤ a / 2) (hzlow : a ^ 2 / P ≤ ‖z‖)
    (hKp : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
      Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) ≤ (3 * M - 6) * ‖z‖)
    (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), Pr.E x ≤ ‖z‖ * (M / a) * εE)
    {L₁ Cc : ℝ}
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    (hVU : evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0)
    (hĉ : ‖chatC a ν Pr.μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν Pr.μ z‖ ≤ L₁)
    (hc1 : ‖cOut a ν Pr.μ z‖ ≤ Cc)
    {Z₁ ρi T Cf : ℝ} (hZ₁ : 0 ≤ Z₁) (hZ₁Z : Z₁ + 1 ≤ Z)
    (hρ : ∀ x, 0 < x → Real.sqrt (ν⁻¹ * Pr.F x) ≤ ρi)
    (hTi : IntegrableOn (fun x => ν⁻¹ * Pr.F x) (Ioi 0 ∩ tailSet P c₀ Z₁))
    (hT : ∫ x in Ioi 0 ∩ tailSet P c₀ Z₁, ν⁻¹ * Pr.F x ≤ T) (hCf0 : 0 ≤ Cf)
    (hΦadj : ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
      ∀ y, 0 ≤ y → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y‖ ≤ Cf * ‖g‖) :
    ‖conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) -
        thresholdOp - cOut a ν Pr.μ z • (innerSL ℂ vL).smulRight uL‖ ≤
      blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc +
        2 * tailErrG a (6 + 1 / (hermC a 0 * ‖z‖)) (2 / ‖z‖) ρi (ν * P ^ 2 * Qinf) P Cf T Z₁ Cc := by
  have ha64 := B.ha
  have ha1 : 1 ≤ a := by linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hw8 : -(a / 8) ≤ z.re := by linarith [B.hzre]
  have hw8' : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0' : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hzs' : ‖conj z‖ ≤ a / 2 := by rw [Complex.norm_conj]; exact hzs
  have hh0 := hermC_pos ha 0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hxc0 := B.xc_pos
  refine red_opnorm_core_pocket_P Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hM2 hPup hwin hz0 hzs
    hzlow ?_ hEz hm hm1 hgode hgnz hgU hrec hVU hĉ hc1 (by positivity) (by positivity) ?_ ?_ ?_
    hZ₁ hZ₁Z hρ hTi hT hCf0 hΦadj
  · intro φ Fv Fr hφF hFF hFrc hlo hhi x hx
    refine (pocket_strip_point ha ha1 hP0 hZ0 hxc0 φ hφF hw8' hw0' hzs' hFF hFrc hlo hhi hx).trans ?_
    rw [Complex.norm_conj]
    have : (hermC a 0)⁻¹ ^ 2 * Real.sqrt (2 * Z / P) *
        Real.exp (-(a * xof P c₀ (-Z) ^ 2) / 2) / ‖z‖ ≤ 3 * M - 6 := by
      rw [div_le_iff₀ hzn]; exact hKp
    nlinarith [norm_nonneg Fv]
  · intro Y x hx
    exact pocket_global_point ha ha1 ⟨Γ z Y, HΓ.mem z hzΓ Y⟩ (HΓ.right z hzΓ Y) hw8 hz0 hzs hx
  · intro A x hx
    have h := pocket_global_point ha ha1 ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ (HΓ.right _ hzΓ' A) hw8'
      hw0' hzs' hx
    rwa [Complex.norm_conj] at h
  · intro A
    set ψ : ouDomain ha := ⟨Γ (conj z) A, HΓ.mem _ hzΓ' A⟩ with hψd
    have hψF : conj z • (ψ : 𝓗) - ouGenLin ha ψ = A := HΓ.right _ hzΓ' A
    have hψn0 := therm_norm_gen ha ψ hψF hw8' hw0'
    rw [Complex.norm_conj] at hψn0
    show ‖(ψ : 𝓗)‖ ≤ 2 / ‖z‖ * ‖A‖
    rw [div_mul_eq_mul_div, le_div_iff₀ hzn]
    linarith

end PocketBlockP

section PocketErrorsP

/-- Comparing `blockErrP` with general `(L₁, Cc)` (`Cc ≥ 1`) against the standard `(200M²(Z+|c₀|)/P, 1)`. -/
lemma blockErrP_le_scaled {a P c₀ Z δ M Qinf ch εE L₁ Cc : ℝ} (hCc : 1 ≤ Cc)
    (hD0 : 0 ≤ fuelD a P c₀ Z δ M Qinf ch εE) (hZ : 0 ≤ Z) (hP : 0 < P) (ha : 2 ≤ a)
    (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hεE : 0 ≤ εE) :
    blockErrP a P c₀ Z δ M Qinf ch εE L₁ Cc ≤
      Cc * blockErrP a P c₀ Z δ M Qinf ch εE (200 * M ^ 2 * (Z + |c₀|) / P) 1 +
        L₁ * (6 * (1 + Z) * Real.sqrt Crho + fuelD a P c₀ Z δ M Qinf ch εE) * 3 := by
  have hCr := Crho_nonneg
  have hCv := Cvv_nonneg
  have hCp := Cplus_pos
  have ha1 : 0 < a - 3 / 2 := by linarith
  set D := fuelD a P c₀ Z δ M Qinf ch εE with hDd
  simp only [blockErrP, ← hDd]
  have h1 : 0 ≤ 2 * Real.sqrt (2 * Z) * D + 9 * (9 * a * Z / (2 * P) + δ) * Crho := by positivity
  have h2 : 0 ≤ 200 * M ^ 2 * (Z + |c₀|) / P * (6 * (1 + Z) * Real.sqrt Crho + D) * 3 := by
    positivity
  have h3 : 0 ≤ (D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv +
      (9 * a * Z / (2 * P) + δ) * Real.sqrt Cvv) * 3 +
      Real.sqrt Cvv * (6 * (M + a) * Z / P + δ) := by positivity
  have h4 : 0 ≤ 5 * M * Real.sqrt P * (2 * Real.exp a * εE) * (6 * (1 + Z) * Real.sqrt Crho + D) :=
    by positivity
  have h5 : 0 ≤ M * εE * P ^ 3 := by positivity
  have h6 : 0 ≤ 105 * M ^ 3 * a ^ 2 * Real.sqrt (2 * Z) * (91 / 6 * Z * (6 * (1 + Z) *
      Real.sqrt Crho + D) / P + 28 / (a - 3 / 2) * (2 * (3 * Real.sqrt Cplus + 2) *
        Real.exp (-(Z / 3)) * Real.sqrt (2 * Z) + D)) := by positivity
  nlinarith

set_option maxHeartbeats 4000000 in
/-- **The pocket reduction error is eventually `≤ CN · a¹⁸ / P` (and `≤ 1 / a³`)**:
upgrades `pocket_error_eventually` (`RedPocketFamily.lean`) from `blockErrG` and `1/a³` to
`blockErrP` and `CN · a¹⁸ / P`. -/
theorem pocket_error_eventually_P (c₀ C Cf0 KZ : ℝ) (hKZ : 96 ≤ KZ) (hC : 0 ≤ C) (hCf0 : 0 ≤ Cf0) :
    ∃ L₀ CN : ℝ, 1 ≤ L₀ ∧ 0 < CN ∧ ∀ a P ν ρi Ks Kn Cf : ℝ, 0 < P → L₀ ≤ Real.log P → 64 ≤ a →
      a ≤ 3 * Real.log P → Real.log P ≤ a → ν ∈ Icc (1 / 2 : ℝ) 1 → 0 ≤ ρi → ρi ≤ 20 * P →
      0 ≤ Ks → Ks ≤ 7 * a * P → 0 ≤ Kn → Kn ≤ 2 * P → 0 ≤ Cf → Cf ≤ Cf0 * P ^ 4 →
      (21 ≤ KZ * Real.log P ∧ |c₀| + 1 ≤ KZ * Real.log P ∧ 4 * (KZ * Real.log P) ≤ P ∧
        8 * (8 + a) * (KZ * Real.log P) ≤ P ∧ 18 * a * (KZ * Real.log P) ≤ P ∧
        3 * C * a ^ 6 / P ≤ 1 / 4 ∧ 2 * Real.exp a * (1 / P ^ 13) ≤ 1 ∧
        KZ * Real.log P + 1 ≤ P ∧ 1 ≤ P ∧
        Real.exp (-((12 * 8 + 30) * Real.log P)) ≤
          1 / P ^ 13 * Real.exp (-((4 * 8 + 5) * a + 13)) / (2 * (1 + 8 + 2 * a) ^ 2)) ∧
      blockErrP a P c₀ (KZ * Real.log P) (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)
          (2400000 * a * ((KZ * Real.log P + |c₀|) / P)) 100 +
        2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (KZ * Real.log P - 1) 100 ≤
        CN * a ^ 18 / P ∧ CN * a ^ 18 / P ≤ 1 / a ^ 3 := by
  obtain ⟨L₀', hL₀'1, hwin⟩ := reduction_error_eventually 8 c₀ C 0 KZ (by norm_num) hKZ hC le_rfl
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = KZ + 8 + |c₀| + C + Cf0 + Crho + Cvv + Cplus + 4 := ⟨_, rfl⟩
  have hCrho := Crho_nonneg
  have hCvv := Cvv_nonneg
  have hCplus := Cplus_pos
  have hCb4 : 4 ≤ Cb := by rw [hCb]; have := abs_nonneg c₀; linarith
  have hCb0 : 0 < Cb := by linarith
  obtain ⟨CN, hCN⟩ : ∃ CN : ℝ, CN = 700000000000 * Cb ^ 18 := ⟨_, rfl⟩
  have hCN0 : 0 < CN := by rw [hCN]; positivity
  obtain ⟨L₂, hL₂⟩ := eventually_pow_le_exp_half 21 (c := CN * 3 ^ 21) (by positivity)
  refine ⟨max L₀' (max L₂ (max 13 (|c₀| + 1))), CN,
    le_trans hL₀'1 (le_max_left _ _), hCN0,
    fun a P ν ρi Ks Kn Cf hP0 hL ha ha3 hLa hν hρ0 hρ hKs0 hKs hKn0 hKn hCfp hCf => ?_⟩
  have hLL₀' : L₀' ≤ Real.log P := le_trans (le_max_left _ _) hL
  obtain ⟨hw, -⟩ := hwin a P ν ρi hP0 hLL₀' ha ha3 hν hρ0 hρ
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩, ?_⟩
  set L := Real.log P with hLdef
  have hL13 : 13 ≤ L := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL1 : 1 ≤ L := by linarith
  have hLL₂ : L₂ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL0 : 0 ≤ L := by linarith
  have hPexp : P = Real.exp L := (Real.exp_log hP0).symm
  have hP1 : 1 ≤ P := by rw [hPexp]; exact Real.one_le_exp hL0
  have hP2 : 2 ≤ P := by rw [hPexp]; linarith [Real.add_one_le_exp L]
  set Λ := Cb * L with hΛdef
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have hΛ0 : 0 < Λ := by linarith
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
  have hP8 : 2 ≤ P ^ 8 := by
    calc (2 : ℝ) ≤ P := hP2
      _ = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by norm_num)
  have hεa : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 / P ^ 2 := by
    calc 2 * Real.exp a * (1 / P ^ 13) ≤ 2 * P ^ 3 * (1 / P ^ 13) := by gcongr
      _ = 2 / P ^ 8 * (1 / P ^ 2) := by field_simp
      _ ≤ 1 * (1 / P ^ 2) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hP8
      _ = 1 / P ^ 2 := one_mul _
  have hεa1 : 2 * Real.exp a * (1 / P ^ 13) ≤ 1 :=
    hεa.trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ hP1)
  have hεP : 1 / P ^ 13 ≤ 1 / P ^ 4 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hP1 (by norm_num))
  have hT : Real.sqrt (1 / P ^ 20) ≤ 1 / P ^ 10 := by
    rw [show (1 : ℝ) / P ^ 20 = (1 / P ^ 10) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  -- block error
  have hB := blockErrP_le (c₀ := c₀) (M := 8) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by norm_num) hMΛ
    hcΛ hCrΛ hCrΛ' hCpΛ hCvΛ hδ0 hδ (by positivity) hεa hεP he2 he23 he3
  have hD := fuelD_le (c₀ := c₀) (M := 8) hΛ1 hP1 ha haΛ (by linarith) hZΛ (by norm_num) hMΛ hcΛ
    hCrΛ hCpΛ hδ0 hδ (by positivity) hεa1 he2 he23 he3
  have hD0 : 0 ≤ fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) := by
    unfold fuelD; have := Crho_nonneg; have := Cplus_pos; positivity
  have hG := blockErrP_le_scaled (a := a) (P := P) (c₀ := c₀) (Z := Z)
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
  have hrk : 2400000 * a * ((Z + |c₀|) / P) * (6 * (1 + Z) * Real.sqrt Crho +
      fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)) * 3 ≤
      600000000000 * (Λ ^ 18 / P) := by
    have hWD0 : 0 ≤ 6 * (1 + Z) * Real.sqrt Crho +
        fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13) := by positivity
    have hL0' : 0 ≤ 2400000 * a * ((Z + |c₀|) / P) := by positivity
    have h13 : Λ ^ 13 ≤ Λ ^ 18 := pow_le_pow_right₀ hΛ1 (by norm_num)
    calc 2400000 * a * ((Z + |c₀|) / P) * (6 * (1 + Z) * Real.sqrt Crho +
          fuelD a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)) * 3
        ≤ 4800000 * Λ ^ 2 / P * (40012 * Λ ^ 11) * 3 := by gcongr
      _ = 576172800000 * (Λ ^ 13 / P) := by ring
      _ ≤ 600000000000 * (Λ ^ 18 / P) := by
          have : Λ ^ 13 / P ≤ Λ ^ 18 / P := div_le_div_of_nonneg_right h13 hP0.le
          have : 0 ≤ Λ ^ 18 / P := by positivity
          linarith
  -- tail error
  have hKE0 : 0 ≤ ν * P ^ 2 * (1 / 2) := by have := hν.1; positivity
  have hKE : ν * P ^ 2 * (1 / 2) ≤ P ^ 2 := by
    have := hν.2; have := sq_nonneg P; nlinarith
  have hTl := tailErrG_pocket_le (a := a) (Ks := Ks) (Kn := Kn) (ρi := ρi) (Kf := P)
    (Z₁ := Z - 1) (Cf := Cf) (T := 1 / P ^ 20) (Cf0 := Cf0) hP1 ha0.le hKs0 hKs hKn0 hKn hKE0 hKE
    hP0.le le_rfl hCfp hCf hρ0 hρ hT he48
  have hTl' : tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (Z - 1) 100 ≤
      20000 * (Λ ^ 18 / P) := by
    refine hTl.trans ?_
    have hnum : 280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1)) ≤
        20000 * Λ := by linarith
    have hΛ18 : Λ ≤ Λ ^ 18 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 18 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hP12 : P ≤ P ^ 2 := by
      calc P = P ^ 1 := (pow_one P).symm
        _ ≤ P ^ 2 := pow_le_pow_right₀ hP1 (by norm_num)
    calc (280 * a + 40 * Cf0 + 84 * (3 * Real.sqrt Crho + 100 * (Real.sqrt Cvv + 1))) / P ^ 2
        ≤ 20000 * Λ / P ^ 2 := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 20000 * Λ ^ 18 / P := div_le_div₀ (by positivity) (by linarith) hP0 hP12
      _ = 20000 * (Λ ^ 18 / P) := by ring
  have hsum : blockErrP a P c₀ Z (3 * C * a ^ 6 / P) 8 (1 / 2) (1 / 9) (1 / P ^ 13)
        (2400000 * a * ((Z + |c₀|) / P)) 100 +
      2 * tailErrG a Ks Kn ρi (ν * P ^ 2 * (1 / 2)) P Cf (1 / P ^ 20) (Z - 1) 100 ≤
      700000000000 * (Λ ^ 18 / P) := by
    have hX : 0 ≤ Λ ^ 18 / P := by positivity
    linarith
  have hΛa : Λ ^ 18 ≤ Cb ^ 18 * a ^ 18 := by
    rw [hΛdef, mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL0 hLa 18) (by positivity)
  refine ⟨hsum.trans ?_, ?_⟩
  · rw [hCN]
    calc 700000000000 * (Λ ^ 18 / P) ≤ 700000000000 * (Cb ^ 18 * a ^ 18 / P) := by gcongr
      _ = 700000000000 * Cb ^ 18 * a ^ 18 / P := by ring
  · have h1 : CN * a ^ 21 ≤ CN * 3 ^ 21 * L ^ 21 := by
      have : a ^ 21 ≤ (3 * L) ^ 21 := pow_le_pow_left₀ ha0.le ha3 21
      rw [mul_pow] at this
      have := mul_le_mul_of_nonneg_left this hCN0.le
      linarith
    have h2 := hL₂ L hLL₂
    have h3 : Real.exp (L / 2) ≤ P := by rw [hPexp]; exact Real.exp_le_exp.mpr (by linarith)
    have h4 : CN * a ^ 21 ≤ P := by linarith
    rw [div_le_div_iff₀ hP0 (by positivity)]
    calc CN * a ^ 18 * a ^ 3 = CN * a ^ 21 := by ring
      _ ≤ P := h4
      _ = 1 * P := (one_mul P).symm

end PocketErrorsP

end ThermoBlowup.Left
