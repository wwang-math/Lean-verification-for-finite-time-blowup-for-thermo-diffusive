/-
Copyright (c) 2026. All rights reserved.

# The block estimate of the low-annulus reduction: assembly

`red_block`: for continuous `f, h` supported in `J = [-Z, Z]`,
`|⟨f, Š_z h⟩ - ⟨f, S₀h⟩ - c_out(z)⟨v, h⟩⟨f, u⟩| ≤ ε_B‖f‖‖h‖`. The zone identity splits the
transferred pairing into the main term (`block_main`), the rank-one term (`rank_algebra`,
`rank_bound`), the cold Robin defect (`block_kappa_bound`), the cold integral
(`cold_term_bound`) and the hot remainder (`hot_term_bound`).
-/
import ThermoBlowup.RedBlockRank
import ThermoBlowup.RedHotGen
import ThermoBlowup.RedThermAnnulus

open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate InnerProductSpace

namespace ThermoBlowup

section FinalLemmas

variable {a ν μ P c₀ Z δ M Qinf ch εE : ℝ} {z : ℂ} {E F : ℝ → ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The transferred source vanishes off `(x_c, x_Z)`. -/
lemma gaugeSrc_zero_out (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) {g : ℝ → ℂ}
    (hgv : ∀ t, t ∉ Ioo (-Z) Z → g t = 0) {x : ℝ}
    (hx : x ≤ xof P c₀ (-Z) ∨ xof P c₀ Z ≤ x) : gaugeSrc a ν P c₀ F g x = 0 := by
  have hP := B.hP0
  unfold gaugeSrc
  rw [hgv _ ?_, mul_zero, mul_zero]
  intro hm
  rcases hx with hx | hx
  · unfold xof at hx
    have : x - 1 ≤ (-Z - c₀) / P := by linarith
    rw [le_div_iff₀ hP] at this
    linarith [hm.1]
  · unfold xof at hx
    have : (Z - c₀) / P ≤ x - 1 := by linarith
    rw [div_le_iff₀ hP] at this
    linarith [hm.2]

/-- The argument of the transferred source leaves `J` off `[x_c, x_Z]`. -/
lemma src_arg_out (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) {g : ℝ → ℂ}
    (hgs : ∀ t, t ∉ Icc (-Z) Z → g t = 0) {x : ℝ}
    (hx : x ∉ Icc (xof P c₀ (-Z)) (xof P c₀ Z)) : g (c₀ + P * (x - 1)) = 0 := by
  have hP := B.hP0
  apply hgs
  intro hm
  apply hx
  constructor
  · unfold xof
    have : (-Z - c₀) / P ≤ x - 1 := by rw [div_le_iff₀ hP]; linarith [hm.1]
    linarith
  · unfold xof
    have : x - 1 ≤ (Z - c₀) / P := by rw [le_div_iff₀ hP]; linarith [hm.2]
    linarith

lemma fuelD_nonneg (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) :
    0 ≤ fuelD a P c₀ Z δ M Qinf ch εE := by
  have := B.hZ0; have := B.hP0; have := B.ha0; have := B.hεE; have := B.hM; have := B.hQinf
  unfold fuelD
  positivity

/-- **The gauged far field of `u`** beyond the sources (`far_norm_gauge`):
`e^{-x²/8}|u(x)| ≤ e^{-x_Z²/8}|u(x_Z)|` for `x ≥ x_Z`. -/
lemma fuel_far_gauge (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) {ur ud g : ℝ → ℂ}
    (hu : ∀ x, 0 < x → HasDerivAt ur (ud x) x)
    (hu₁ : ∀ x, 0 < x → HasDerivAt ud ((ν : ℂ)⁻¹ * (((a * x : ℝ) : ℂ) * ud x +
      (z - μ + E x) * ur x - g x)) x)
    (hgZ : ∀ x, xof P c₀ Z ≤ x → g x = 0)
    (hu2 : IntegrableOn (fun x => ouW a x * ‖ur x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hu12 : IntegrableOn (fun x => ouW a x * ‖ud x‖ ^ 2) (Ioi (xof P c₀ (-Z))))
    (hxu2 : IntegrableOn (fun x => ouW a x * ‖(x : ℂ) * ur x‖ ^ 2) (Ioi (xof P c₀ (-Z)))) :
    ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖ := by
  have hxZ1 := B.xZ_ge
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by linarith [B.xc_le]
  have hsub : Ioi (xof P c₀ Z) ⊆ Ioi (xof P c₀ (-Z)) := Ioi_subset_Ioi hxcZ
  set C := M * a + 1 + ν * P ^ 2 * Qinf with hC
  have hcb : ∀ x, ‖z - μ + (E x : ℂ)‖ ≤ C := by
    intro x
    have h1 : ‖z - μ + (E x : ℂ)‖ ≤ ‖z‖ + ‖(μ : ℂ)‖ + ‖(E x : ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _ |>.trans_eq (by ring))
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg B.hμ0, abs_of_nonneg (B.hE0 x)] at h1
    linarith [B.hz, B.hμ1, B.hEb x]
  have hcc : Continuous fun x => z - μ + (E x : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.comp B.hEc)
  have h := far_norm_gauge (a := a) (y := ur) (y₁ := ud) (c := fun x => z - μ + (E x : ℂ))
    (ν := ν) (X := xof P c₀ Z) (γ := a / 16 + 1) (Cc := C) B.hν1 B.hν2 (by linarith [B.ha]) hxZ1
    (fun x hx => hu x (by linarith [mem_Ici.mp hx]))
    (fun x hx => by
      have := hu₁ x (by linarith [mem_Ici.mp hx])
      rw [hgZ x hx, sub_zero] at this
      exact this)
    (fun x _ => by
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      linarith [B.hzre, B.hμ1, B.hE0 x])
    (by linarith [B.ha]) (fun x _ => hcb x) hcc.continuousOn (hu2.mono_set hsub)
    (hu12.mono_set hsub) (hxu2.mono_set hsub)
  intro x hx
  exact h x (mem_Ici.mpr hx)

/-- The pointwise bound of the hot kernel: `e^{-ax²/4}|k(x)| ≤ 4a²N_F(1 + x²)` for
`|z| ≤ Ma`, `8M ≤ a`. -/
lemma kt_bound (ha : 64 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) (hM : 1 ≤ M) (haM : 8 * M ≤ a) (hz : ‖z‖ ≤ M * a) {φr φd : ℝ → ℂ} {NF x : ℝ}
    (hx : 1 / 2 ≤ x)
    (h1 : Real.exp (-(a * x ^ 2) / 4) * ‖φr x‖ ≤ 3 * NF)
    (h2 : Real.exp (-(a * x ^ 2) / 4) * ‖φd x‖ ≤ 9 * NF) :
    Real.exp (-(a * x ^ 2) / 4) * ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
      ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖ ≤
      4 * a ^ 2 * NF * (1 + x ^ 2) := by
  set e := Real.exp (-(a * x ^ 2) / 4)
  have he : 0 < e := Real.exp_pos _
  have ha0 : 0 < a := by linarith
  have hx0 : 0 < x := by linarith
  have hNF : 0 ≤ NF := by have := mul_nonneg he.le (norm_nonneg (φr x)); linarith
  have h1ν : 0 ≤ 1 - ν := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hc1 : ‖((1 - ν : ℝ) : ℂ) * (z - a) - μ‖ ≤ (M + 1) * a / 2 + 1 := by
    have hza : ‖z - (a : ℂ)‖ ≤ (M + 1) * a := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith
    calc ‖((1 - ν : ℝ) : ℂ) * (z - a) - μ‖ ≤ ‖((1 - ν : ℝ) : ℂ) * (z - a)‖ + ‖(μ : ℂ)‖ :=
          norm_sub_le _ _
      _ = (1 - ν) * ‖z - (a : ℂ)‖ + μ := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1ν, abs_of_nonneg hμ0]
      _ ≤ 1 / 2 * ((M + 1) * a) + 1 := by
          have := mul_le_mul (by linarith : 1 - ν ≤ 1 / 2) hza (norm_nonneg _) (by norm_num)
          linarith
      _ = (M + 1) * a / 2 + 1 := by ring
  have hc2 : ‖((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ)‖ = (1 - ν) * a * x := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h1ν, abs_of_pos ha0,
      abs_of_pos hx0]
  have hd : ‖conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x)‖ ≤ ‖φd x‖ + a * x * ‖φr x‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_conj, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha0, abs_of_pos hx0]
  have hcoef0 : 0 ≤ (1 - ν) * a * x := by positivity
  have hk : ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
      ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖ ≤
      ((M + 1) * a / 2 + 1) * ‖φr x‖ + (1 - ν) * a * x * (‖φd x‖ + a * x * ‖φr x‖) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg _)
    · rw [norm_mul, hc2]; exact mul_le_mul_of_nonneg_left hd hcoef0
  have hcoef : (1 - ν) * a * x ≤ a * x / 2 := by
    have : (1 - ν) * (a * x) ≤ 1 / 2 * (a * x) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  calc e * ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (φr x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (φd x) - (a : ℂ) * (x : ℂ) * conj (φr x))‖
      ≤ e * (((M + 1) * a / 2 + 1) * ‖φr x‖ + (1 - ν) * a * x * (‖φd x‖ + a * x * ‖φr x‖)) :=
        mul_le_mul_of_nonneg_left hk he.le
    _ = ((M + 1) * a / 2 + 1) * (e * ‖φr x‖) +
          (1 - ν) * a * x * (e * ‖φd x‖ + a * x * (e * ‖φr x‖)) := by
        ring
    _ ≤ ((M + 1) * a / 2 + 1) * (3 * NF) + (a * x / 2) * (9 * NF + a * x * (3 * NF)) := by
        apply add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
        exact mul_le_mul hcoef (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity)))
          (by positivity) (by positivity)
    _ ≤ 4 * a ^ 2 * NF * (1 + x ^ 2) := by
        have hMa : M * a ≤ a ^ 2 / 8 := by nlinarith
        have hpoly : ((M + 1) * a / 2 + 1) * 3 + (a * x / 2) * (9 + a * x * 3) ≤
            4 * a ^ 2 * (1 + x ^ 2) := by
          nlinarith [sq_nonneg (a * x - 9 / 4), mul_nonneg (by linarith : (0 : ℝ) ≤ a - 64) ha0.le]
        have := mul_le_mul_of_nonneg_right hpoly hNF
        linarith

/-- **The hot remainder** of the block. -/
theorem hot_term_bound (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (ha : 0 < a)
    (φ : ouDomain ha) {Fv : 𝓗} {Fr : ℝ → ℂ} (hφ : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv)
    (hz0 : z ≠ 0)
    (hTS : ∀ x, xof P c₀ (-Z) ≤ x →
      Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖))
    (hFF : (Fv : ℝ → ℂ) =ᵐ[ouMeasure a] Fr) (hFrc : ContinuousOn Fr (Ioi 0))
    {Fn Hn WD RD : ℝ} (hFn : 0 ≤ Fn) (hHn : 0 ≤ Hn) (hWD : 0 ≤ WD) (hRD : 0 ≤ RD)
    (hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn) {ur : ℝ → ℂ} (huc : ContinuousOn ur (Ici (xof P c₀ (-Z))))
    (hmono : ∀ x, xof P c₀ Z ≤ x → Real.exp (-(x ^ 2 / 8)) * ‖ur x‖ ≤
      Real.exp (-(xof P c₀ Z ^ 2 / 8)) * ‖ur (xof P c₀ Z)‖)
    (hfW : ∀ η ∈ Icc (-Z) Z, ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur η‖ ≤ WD * Hn)
    (hfWZ : ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ ≤ RD * Hn) :
    ‖∫ x in Ioi (xof P c₀ (-Z)), (ouW a x : ℂ) * (ur x *
        ((((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
          ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
            (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))))‖ ≤
      41 * M * a ^ 2 * (39 * Z * WD / Real.sqrt P + 48 / (a - 3 / 2) * Real.sqrt P * RD) * Fn *
        Hn := by
  have hP := B.hP0
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have hMpos : 0 < M := by linarith [B.hM]
  have hsP := Real.sqrt_pos.mpr hP
  have ha64 := B.ha
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have hxc0 := B.xc_pos; have hxc12 := B.xc_ge; have hxZ1 := B.xZ_ge; have hxZ32 := B.xZ_le
  have hxcZ : xof P c₀ (-Z) ≤ xof P c₀ Z := by linarith [B.xc_le]
  have hrep := ouRep_spec ha (mem_formDomain_of_ouDomain ha φ)
  have hdom := ouRep_domain ha φ
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hφn := therm_norm_gen ha φ hφ hw8 hw0
  have hNF0 : 0 ≤ ‖Fv‖ := norm_nonneg _
  have hktc : ContinuousOn (fun x : ℝ => (((1 - ν : ℝ) : ℂ) * (z - a) - μ) *
      conj (ouRep ha (φ : 𝓗) x) - ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) *
        (conj (ouRepD ha φ x) - (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x)))
      (Ici (xof P c₀ (-Z))) := by
    have h1 : ContinuousOn (ouRep ha (φ : 𝓗)) (Ici (xof P c₀ (-Z))) :=
      hrep.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have h2 : ContinuousOn (ouRepD ha φ) (Ici (xof P c₀ (-Z))) :=
      hdom.1.mono (Ici_subset_Ici.mpr hxc0.le)
    have hc1 := Complex.continuous_conj.comp_continuousOn h1
    have hc2 := Complex.continuous_conj.comp_continuousOn h2
    have hx : ContinuousOn (fun x : ℝ => (x : ℂ)) (Ici (xof P c₀ (-Z))) :=
      Complex.continuous_ofReal.continuousOn
    exact (continuousOn_const.mul hc1).sub ((continuousOn_const.mul hx).mul
      (hc2.sub ((continuousOn_const.mul hx).mul hc1)))
  have hk : ∀ x, xof P c₀ (-Z) ≤ x → Real.exp (-(a * x ^ 2) / 4) *
      ‖(((1 - ν : ℝ) : ℂ) * (z - a) - μ) * conj (ouRep ha (φ : 𝓗) x) -
        ((1 - ν : ℝ) : ℂ) * (a : ℂ) * (x : ℂ) * (conj (ouRepD ha φ x) -
          (a : ℂ) * (x : ℂ) * conj (ouRep ha (φ : 𝓗) x))‖ ≤
            (4 * a ^ 2 * (M * ‖Fv‖)) * (1 + x ^ 2) := by
    intro x hx
    have hx12 : 1 / 2 ≤ x := by linarith
    have h1 := hTS x hx
    have h2 := therm_sup_deriv_gen ha (by linarith) φ hφ hFF hFrc (by linarith) hx12
    exact kt_bound ha64 B.hν1 B.hν2.le B.hμ0 B.hμ1 B.hM B.haM B.hz hx12 h1
      (h2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr B.hM) hNF0]))
  have hhot := block_hot_gen (a := a) (by linarith) hxc0 hxcZ hxZ1 huc hktc hk hmono
  rw [show a - 1 / 2 - 1 = a - 3 / 2 by ring] at hhot
  refine hhot.trans ?_
  set Kk := 4 * a ^ 2 * (M * ‖Fv‖) with hKkd
  have hKk : Kk ≤ 5 * M * a ^ 2 * P * Fn := by
    have := mul_le_mul_of_nonneg_left hNF (by positivity : (0 : ℝ) ≤ 4 * a ^ 2 * M)
    linarith
  have hKk0 : 0 ≤ Kk := by positivity
  -- the bounded part
  have hb : ∀ x ∈ Icc (xof P c₀ (-Z)) (xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ ≤
      7 / 3 * (WD * Hn) / Real.sqrt P := by
    intro x hx
    obtain ⟨hη, hxη⟩ := B.eta_mem hx
    have h1 := B.u_by_fW ur hη
    rw [hxη] at h1
    refine h1.trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hfW _ hη) (by norm_num)) hsP.le
  set I := ∫ x in (xof P c₀ (-Z))..(xof P c₀ Z), Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖ with hId
  have hI0 : 0 ≤ I := intervalIntegral.integral_nonneg hxcZ fun x _ => by positivity
  have hIb : I ≤ (2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P) := by
    have hc : ContinuousOn (fun x => Real.exp (-(a * x ^ 2) / 4) * ‖ur x‖)
        (Icc (xof P c₀ (-Z)) (xof P c₀ Z)) :=
      (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul
        (continuous_norm.comp_continuousOn (huc.mono Icc_subset_Ici_self))
    have := intervalIntegral.integral_mono_on (μ := volume) hxcZ (hc.intervalIntegrable_of_Icc hxcZ)
      (continuousOn_const.intervalIntegrable_of_Icc hxcZ) hb
    rw [intervalIntegral.integral_const, smul_eq_mul, B.xZ_sub_xc] at this
    exact this
  -- the far part
  set Q := ‖ur (xof P c₀ Z)‖ * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) with hQd
  have hQ0 : 0 ≤ Q := by positivity
  have hQb : Q ≤ 7 * (RD * Hn) / Real.sqrt P := by
    have h1 := B.u_by_fW ur (η := Z) ⟨hZZ, le_rfl⟩
    have e : Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2) =
        Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ 3 := by
      have : 3 * xof P c₀ Z ^ 2 / 8 ≤ 1 := by nlinarith
      calc Real.exp (3 * xof P c₀ Z ^ 2 / 8) ≤ Real.exp 1 := Real.exp_le_exp.mpr this
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    rw [hQd, e]
    calc ‖ur (xof P c₀ Z)‖ * (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) *
          Real.exp (3 * xof P c₀ Z ^ 2 / 8))
        = (Real.exp (-(a * xof P c₀ Z ^ 2) / 4) * ‖ur (xof P c₀ Z)‖) *
            Real.exp (3 * xof P c₀ Z ^ 2 / 8) := by ring
      _ ≤ (7 / 3 * ‖fW a ν P c₀ (Kn a ν P c₀ Z) ur Z‖ / Real.sqrt P) * 3 :=
          mul_le_mul h1 h3 (Real.exp_pos _).le (by positivity)
      _ ≤ (7 / 3 * (RD * Hn) / Real.sqrt P) * 3 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hfWZ (by norm_num)) hsP.le) (by norm_num)
      _ = 7 * (RD * Hn) / Real.sqrt P := by ring
  have ha1 : 0 < a - 3 / 2 := by linarith
  have hfrac : 4 / ((a - 3 / 2) * xof P c₀ Z) ≤ 4 / (a - 3 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) ha1 (by nlinarith)
  have hxZsq : 1 + xof P c₀ Z ^ 2 ≤ 13 / 4 := by nlinarith
  have hfrac0 : 0 ≤ 4 / ((a - 3 / 2) * xof P c₀ Z) := by positivity
  have hP0' : P ≠ 0 := hP.ne'
  have hsP0 : Real.sqrt P ≠ 0 := hsP.ne'
  have ha10 : a - 3 / 2 ≠ 0 := ha1.ne'
  calc Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * ‖ur (xof P c₀ Z)‖ *
        (4 / ((a - 3 / 2) * xof P c₀ Z) * Real.exp (-((a - 3 / 2) / 4) * xof P c₀ Z ^ 2))
      = Kk * (1 + xof P c₀ Z ^ 2) * I + Kk * (4 / ((a - 3 / 2) * xof P c₀ Z)) * Q := by
        rw [hQd]; ring
    _ ≤ (5 * M * a ^ 2 * P * Fn) * (13 / 4) *
            ((2 * Z / P) * (7 / 3 * (WD * Hn) / Real.sqrt P)) +
          (5 * M * a ^ 2 * P * Fn) * (4 / (a - 3 / 2)) * (7 * (RD * Hn) / Real.sqrt P) := by
        apply add_le_add
        · exact mul_le_mul (mul_le_mul hKk hxZsq (by positivity) (by positivity)) hIb hI0
            (by positivity)
        · exact mul_le_mul (mul_le_mul hKk hfrac hfrac0 (by positivity)) hQb hQ0 (by positivity)
    _ = 455 / 6 * (M * (a ^ 2 * Z * WD * Fn * Hn / Real.sqrt P)) +
          140 * (M * (a ^ 2 / (a - 3 / 2) * (P / Real.sqrt P) * RD * Fn * Hn)) := by
        field_simp
        ring
    _ = 455 / 6 * (M * (a ^ 2 * Z * WD * Fn * Hn / Real.sqrt P)) +
          140 * (M * (a ^ 2 / (a - 3 / 2) * Real.sqrt P * RD * Fn * Hn)) := by rw [Real.div_sqrt]
    _ ≤ _ := by
        have h1 : 0 ≤ M * (a ^ 2 * Z * WD * Fn * Hn / Real.sqrt P) := by positivity
        have h2 : 0 ≤ M * (a ^ 2 / (a - 3 / 2) * Real.sqrt P * RD * Fn * Hn) := by positivity
        have e : 41 * M * a ^ 2 * (39 * Z * WD / Real.sqrt P + 48 / (a - 3 / 2) * Real.sqrt P *
            RD) * Fn * Hn = 1599 * (M * (a ^ 2 * Z * WD * Fn * Hn / Real.sqrt P)) +
              1968 * (M * (a ^ 2 / (a - 3 / 2) * Real.sqrt P * RD * Fn * Hn)) := by ring
        rw [e]
        linarith

/-- **The cold integral** of the block (with the fuel bound `‖u‖ ≤ P‖G‖`). -/
theorem cold_term_bound (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (ha : 0 < a)
    (φ u : ouDomain ha) {Fv Gv : 𝓗} (hφ : conj z • (φ : 𝓗) - ouGenLin ha φ = Fv)
    (hz0 : z ≠ 0) (hEz : ∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ ‖z‖ * (M / a) * εE)
    (hun : ‖(u : 𝓗)‖ ≤ P * ‖Gv‖)
    {Fn Hn : ℝ} (hFn : 0 ≤ Fn) (hHn : 0 ≤ Hn) (hNF : ‖Fv‖ ≤ 5 / 4 * P * Fn)
    (hNG : ‖Gv‖ ≤ 5 / 4 * P * Hn) :
    ‖∫ x in (0 : ℝ)..xof P c₀ (-Z), (ouW a x : ℂ) * (conj (ouRep ha (φ : 𝓗) x) *
        ((E x : ℂ) * ouRep ha (u : 𝓗) x))‖ ≤ M * εE * P ^ 3 * Fn * Hn := by
  have hP := B.hP0
  have hεE := B.hεE
  have ha64 := B.ha
  have hM0 : 0 ≤ M := by linarith [B.hM]
  have hMpos : 0 < M := by linarith [B.hM]
  have h1 := block_cold ha B.xc_pos B.hEc B.hE0 hEz φ u
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hw0 : conj z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hφn := therm_norm_gen ha φ hφ hw8 hw0
  rw [Complex.norm_conj] at hφn
  have hφb : ‖z‖ * (M / a) * εE * ‖(φ : 𝓗)‖ ≤ εE * (2 * M / a * (5 / 4 * P * Fn)) := by
    have hMa : 0 ≤ M / a := by positivity
    calc ‖z‖ * (M / a) * εE * ‖(φ : 𝓗)‖ = (M / a) * εE * (‖z‖ * ‖(φ : 𝓗)‖) := by ring
      _ ≤ (M / a) * εE * (2 * (5 / 4 * P * Fn)) :=
          mul_le_mul_of_nonneg_left (hφn.trans (by linarith)) (by positivity)
      _ = εE * (2 * M / a * (5 / 4 * P * Fn)) := by ring
  have hub : ‖(u : 𝓗)‖ ≤ P * (5 / 4 * P * Hn) :=
    hun.trans (mul_le_mul_of_nonneg_left hNG hP.le)
  have ha0 : 0 < a := ha
  calc _ ≤ ‖z‖ * (M / a) * εE * ‖(φ : 𝓗)‖ * ‖(u : 𝓗)‖ := h1
    _ ≤ εE * (2 * M / a * (5 / 4 * P * Fn)) * (P * (5 / 4 * P * Hn)) :=
        mul_le_mul hφb hub (norm_nonneg _) (by positivity)
    _ = 25 / (8 * a) * (M * εE * P ^ 3 * Fn * Hn) := by field_simp; ring
    _ ≤ 1 * (M * εE * P ^ 3 * Fn * Hn) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
    _ = _ := by ring

/-- **The cold Robin defect constant**: with `2R²ε_c ≤ ε_Ee^{-((4M+5)a+13)}`, `R = 1 + M + 2a`
and `L ≤ Ma + 1`, the propagator constant of `cold_robin_gen` is at most `ε_E/R`. -/
lemma cold_defect_le {a ν M εE εc xc L h : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hν1 : 1 / 2 ≤ ν)
    (hxc0 : 0 ≤ xc) (hxc1 : xc ≤ 1) (hεE : 0 ≤ εE) (hεc0 : 0 ≤ εc) (hεc1 : εc ≤ 1 / 4)
    (hεc : 2 * (1 + M + 2 * a) ^ 2 * εc ≤ εE * Real.exp (-((4 * M + 5) * a + 13)))
    (hL : L ≤ M * a + 1) (hh0 : 0 ≤ h) (hh : h ≤ M + 2 * a) :
    ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + h) *
      Real.exp (a * xc ^ 2 / (2 * ν)) ≤ εE / (1 + M + 2 * a) := by
  have hν : 0 < ν := by linarith
  have hR0 : 0 < 1 + M + 2 * a := by linarith
  have t1 : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν two_pos]; linarith
  have t2 : Real.exp (2 * (1 + 2 * (a + L + εc))) ≤ Real.exp ((4 * M + 4) * a + 7) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have t3 : Real.exp (a * xc ^ 2 / (2 * ν)) ≤ Real.exp a := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    have : xc ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have t4 : 1 + h ≤ 1 + M + 2 * a := by linarith
  have hA1 : ν⁻¹ * xc ≤ 2 := by
    calc ν⁻¹ * xc ≤ 2 * 1 := mul_le_mul t1 hxc1 hxc0 (by norm_num)
      _ = 2 := by ring
  have h5 : 2 * εc * (1 + M + 2 * a) ≤
      εE * Real.exp (-((4 * M + 5) * a + 13)) / (1 + M + 2 * a) := by
    rw [le_div_iff₀ hR0]; nlinarith [hεc]
  have h6 : Real.exp (-((4 * M + 5) * a + 13)) * (Real.exp ((4 * M + 4) * a + 7) *
      Real.exp a) ≤ 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  calc ν⁻¹ * εc * xc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + h) *
        Real.exp (a * xc ^ 2 / (2 * ν))
      = (ν⁻¹ * xc) * εc * Real.exp (2 * (1 + 2 * (a + L + εc))) * (1 + h) *
          Real.exp (a * xc ^ 2 / (2 * ν)) := by ring
    _ ≤ 2 * εc * Real.exp ((4 * M + 4) * a + 7) * (1 + M + 2 * a) * Real.exp a := by
        apply mul_le_mul _ t3 (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hεc0) (Real.exp_pos _).le) hR0.le)
        apply mul_le_mul _ t4 (by linarith)
          (mul_nonneg (mul_nonneg (by norm_num) hεc0) (Real.exp_pos _).le)
        apply mul_le_mul _ t2 (Real.exp_pos _).le (mul_nonneg (by norm_num) hεc0)
        exact mul_le_mul_of_nonneg_right hA1 hεc0
    _ = (2 * εc * (1 + M + 2 * a)) * (Real.exp ((4 * M + 4) * a + 7) * Real.exp a) := by ring
    _ ≤ (εE * Real.exp (-((4 * M + 5) * a + 13)) / (1 + M + 2 * a)) *
          (Real.exp ((4 * M + 4) * a + 7) * Real.exp a) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = εE * (Real.exp (-((4 * M + 5) * a + 13)) * (Real.exp ((4 * M + 4) * a + 7) *
          Real.exp a)) / (1 + M + 2 * a) := by ring
    _ ≤ εE * 1 / (1 + M + 2 * a) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hεE) hR0.le
    _ = εE / (1 + M + 2 * a) := by ring

/-- `‖∫_J v h‖ ≤ √C_v‖h‖`. -/
lemma norm_vh_le (hZ : 0 ≤ Z) {h : ℝ → ℂ} (hh : Continuous h) :
    ‖∫ t in (-Z)..Z, (vVec t : ℂ) * h t‖ ≤
      Real.sqrt Cvv * Real.sqrt (∫ t in (-Z)..Z, ‖h t‖ ^ 2) := by
  have hZZ : -Z ≤ Z := by linarith
  refine (norm_integral_mul_le hZZ continuous_vVec.continuousOn hh.continuousOn
    (fun t _ => vVec_nonneg t)).trans ?_
  have h1 : ∫ t in (-Z)..Z, vVec t ^ 2 ≤ Cvv := by
    rw [intervalIntegral.integral_of_le hZZ]
    exact setIntegral_le_integral integrable_vVec_sq (Eventually.of_forall fun t => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h1) (Real.sqrt_nonneg _)

/-- The five-term triangle inequality. -/
lemma norm_five (A B C D E : ℂ) :
    ‖A + B + C - D + E‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ + ‖E‖ := by
  have h1 := norm_add_le (A + B + C - D) E
  have h2 := norm_sub_le (A + B + C) D
  have h3 := norm_add_le (A + B) C
  have h4 := norm_add_le A B
  linarith

end FinalLemmas

section Block

variable {a ν P c₀ Z δ M Qinf ch εE : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

set_option maxHeartbeats 8000000 in
/-- **The block estimate with the thermal and rank-one inputs as hypotheses**: the strip point
bound of `Γ_{z̄}` on sources supported in the strip (`hTS`), the cold smallness relative to `|z|`
(`hEz`), the non-vanishing denominator at the cut (`hVU`), `|ĉ(x_c) - c_out| ≤ L₁` and
`|c_out| ≤ C_c`. -/
theorem red_block_core (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hz0 : z ≠ 0)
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
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖⟪toL2 hf hfs, conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      blockErrG a P c₀ Z δ M Qinf ch εE L₁ Cc * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  have hν := B.hν0
  have hP0 := B.hP0
  have hZ0 := B.hZ0
  have hZZ : -Z ≤ Z := by linarith
  have ha64 := B.ha
  have hεE := B.hεE
  have hM1 := B.hM
  have hν' : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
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
  have hFr0 : ∀ x ∈ Icc 0 xc, Fr x = 0 := fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx.2)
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
  -- the cold Robin condition for every `z` (`fuel_cold_robin_gen`)
  have hHne : freeH ν a (z - μ - a) xc ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hser
  have hzμ : ‖z - (μ : ℂ)‖ ≤ M * a + 1 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg B.hμ0]; linarith [B.hz, B.hμ1]
  have hR0 : 0 < 1 + M + 2 * a := by linarith
  have hR0' : 1 + M + 2 * a ≠ 0 := hR0.ne'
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
    refine hAb.trans ?_
    rw [div_le_iff₀ hR0]
    nlinarith [hεE1]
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
  have hA' : ‖Af‖ ≤ 3 * Fn := by
    have : ‖Af‖ ≤ 2 * Fn := hA
    linarith
  have hAU' : ‖Af - Uf‖ ≤ (6 * (M + a) * Z / P + δ) * Fn := hAU
  have hrkb : ‖Rk‖ ≤ (L₁ * (W + D) * 3 +
      Cc * ((D + 2 * (2 + Z) * Real.exp (-(Z / 2)) * Real.sqrt Cvv + s * Real.sqrt Cvv) * 3 +
        Real.sqrt Cvv * (6 * (M + a) * Z / P + δ))) * Fn * Hn :=
    rank_bound_G hĉ hc1 hCc hWl' hWV hVh hA' hAU' hFn0 hHn0 (Real.sqrt_nonneg _)
  -- the cold Robin defect
  have hMpos : 0 < M := by linarith
  have hφc : Real.exp (-(a * xc ^ 2) / 4) * ‖φr xc‖ ≤ 3 * (M * ‖Fv‖) :=
    hTS φ Fv Fr hφF hFF hFrc (fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx))
      (fun x hx => hFrZ x hx) xc le_rfl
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
  -- the hot remainder
  have hmono := fuel_far_gauge B hurd' hu₁ hGrZ hu2 hu12 hxu2
  have hhotb : ‖Ht‖ ≤ 41 * M * a ^ 2 * (39 * Z * (W + D) / Real.sqrt P +
      48 / (a - 3 / 2) * Real.sqrt P * (Rz + D)) * Fn * Hn :=
    hot_term_bound B ha φ hφF hz0 (hTS φ Fv Fr hφF hFF hFrc
      (fun x hx => gaugeSrc_zero_out B hfv (Or.inl hx)) (fun x hx => hFrZ x hx))
      hFF hFrc.continuousOn hFn0 hHn0 (by positivity) (by positivity) hNF
      (hurc.mono (Ici_subset_Ici.mpr hxc0.le)) hmono (fun η hη => hWall η hη) hWZ
  refine (add_le_add (add_le_add (add_le_add (add_le_add hmainb hrkb) hκb) hcoldb) hhotb).trans
    (le_of_eq ?_)
  simp only [blockErrG]
  ring


/-- **The annulus inputs of `red_block_core`**: on `a ≤ M|z|` with the even logarithmic
derivatives bounded by `M` on `[1/2, 1]`, the thermal point bound holds for every source, the cold
smallness is relative to `|z|`, the denominator does not vanish at the cut, `|ĉ(x_c) - c_out| ≤
200M²(Z + |c₀|)/P` and `|c_out| ≤ 1`. -/
lemma annulus_inputs {μ : ℝ} {z : ℂ} {E F : ℝ → ℝ}
    (B : BlockHyp a ν μ P c₀ Z δ M Qinf ch εE z E F) (ha : 0 < a)
    (hzM : a ≤ M * ‖z‖)
    (hVf : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - μ) x ≠ 0 ∧
      serSol 1 a 0 (z - a) x ≠ 0 ∧ ‖evenV ν a (z - a - μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1) :
    z ≠ 0 ∧
    (∀ (φ : ouDomain ha) (Fv : 𝓗), conj z • (φ : 𝓗) - ouGenLin ha φ = Fv → ∀ x, 0 ≤ x →
        Real.exp (-(a * x ^ 2) / 4) * ‖ouRep ha (φ : 𝓗) x‖ ≤ 3 * (M * ‖Fv‖)) ∧
    (∀ x ∈ Icc 0 (xof P c₀ (-Z)), E x ≤ ‖z‖ * (M / a) * εE) ∧
    evenV 1 a (z - a) (xof P c₀ (-Z)) - gm1 (xof P c₀ (-Z)) / gm (xof P c₀ (-Z)) ≠ 0 ∧
    ‖chatC a ν μ z gm gm1 (xof P c₀ (-Z)) - cOut a ν μ z‖ ≤ 200 * M ^ 2 * (Z + |c₀|) / P ∧
    ‖cOut a ν μ z‖ ≤ 1 := by
  have hM1 := B.hM
  have hMpos : 0 < M := by linarith
  have ha64 := B.ha
  have hwn : 1 / M * a ≤ ‖conj z‖ := by
    rw [Complex.norm_conj, one_div, inv_mul_le_iff₀ hMpos]; exact hzM
  have hz0 : z ≠ 0 := fun h0 => by
    rw [h0, norm_zero, mul_zero] at hzM; linarith
  have hw8 : -(a / 8) ≤ (conj z).re := by rw [Complex.conj_re]; linarith [B.hzre]
  have hxc12 := B.xc_ge
  have hxc1 := B.xc_le
  refine ⟨hz0, ?_, ?_, ?_, B.chatC_close hVf hm hm1 hgode hgnz hgU hrec, ?_⟩
  · intro φ Fv hφF x hx
    exact (therm_sup_rep_gen ha (by linarith) φ hφF hw8 (ρ := 1 / M) (one_div_pos.mpr hMpos)
      (by rw [div_le_one hMpos]; exact hM1) hwn hx).trans_eq
      (by rw [one_div, div_inv_eq_mul]; ring)
  · intro x hx
    refine (B.hcold_le x hx).trans ?_
    have h1 : 1 ≤ ‖z‖ * (M / a) := by
      rw [← mul_div_assoc, le_div_iff₀ ha]; nlinarith
    nlinarith [B.hεE]
  · have hden := chatC_den B.ha0.le B.haM hgU ⟨hxc12, hxc1⟩ (hVf _ ⟨hxc12, hxc1⟩).2.2.2
    intro h0; rw [h0, norm_zero] at hden; linarith [B.ha0]
  · rw [cOut_eq_chatC hrec]
    have hV1 := hVf 1 ⟨by norm_num, le_rfl⟩
    exact chatC_le_one B.ha0 B.haM hgU ⟨by norm_num, le_rfl⟩ hV1.2.2.1 hV1.2.2.2

set_option maxHeartbeats 4000000 in
/-- **The block estimate** (`lowv4:reduction` on `J × J`), on the annulus `a ≤ M|z|` with the even
logarithmic derivatives bounded by `M` on `[1/2, 1]`. -/
theorem red_block (Pr : CoupledProfile) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {z : ℂ} (hzΓ : z ∈ nonEig (ouGenLin ha)) (hzΓ' : conj z ∈ nonEig (ouGenLin ha))
    (hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm))
    (B : BlockHyp a ν Pr.μ P c₀ Z δ M Qinf ch εE z Pr.E Pr.F) (hΦP : ‖Φ z‖ ≤ P)
    (hzM : a ≤ M * ‖z‖)
    (hVf : ∀ x ∈ Icc (1 / 2 : ℝ) 1, serSol ν a 0 (z - a - Pr.μ) x ≠ 0 ∧
      serSol 1 a 0 (z - a) x ≠ 0 ∧ ‖evenV ν a (z - a - Pr.μ) x‖ ≤ M ∧ ‖evenV 1 a (z - a) x‖ ≤ M)
    {gm gm1 gm2 : ℝ → ℂ} (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hgode : ∀ x, 1 / 2 ≤ x → gm2 x + ((a * x : ℝ) : ℂ) * gm1 x = (z - a) * gm x)
    (hgnz : ∀ x, gm x ≠ 0) (hgU : ∀ x, 1 / 2 ≤ x → ‖gm1 x / gm x + ((a * x : ℝ) : ℂ)‖ ≤ M)
    (hrec : recU1 a (z - a) = gm1 1 / gm 1)
    {f h : ℝ → ℂ} (hf : Continuous f) (hfs : ∀ t, t ∉ Icc (-Z) Z → f t = 0)
    (hh : Continuous h) (hhs : ∀ t, t ∉ Icc (-Z) Z → h t = 0) :
    ‖⟪toL2 hf hfs, conjU (gaugeU (a := a) (c₀ := c₀) B.hP0).symm
        (schurOp (Pr.Sr B.hν0) Pr.ME (Γ z) (Φ z)) (toL2 hh hhs)⟫_ℂ -
      ⟪toL2 hf hfs, thresholdOp (toL2 hh hhs)⟫_ℂ -
      cOut a ν Pr.μ z * (⟪vL, toL2 hh hhs⟫_ℂ * ⟪toL2 hf hfs, uL⟫_ℂ)‖ ≤
      blockErr a P c₀ Z δ M Qinf ch εE * ‖toL2 hf hfs‖ * ‖toL2 hh hhs‖ := by
  obtain ⟨hz0, hTS, hEz, hVU, hĉ, hc1⟩ :=
    annulus_inputs B ha hzM hVf hm hm1 hgode hgnz hgU hrec
  rw [blockErr_eq]
  exact red_block_core Pr ha hν1 hν2 HΓ HΦ hzΓ hzΓ' hzΦ B hΦP hz0
    (fun φ Fv _ hφF _ _ _ _ x hx => hTS φ Fv hφF x (by linarith [B.xc_pos])) hEz
    hm hm1 hgode hgnz hgU hrec hVU hĉ hc1 hf hfs hh hhs

end Block

end ThermoBlowup
