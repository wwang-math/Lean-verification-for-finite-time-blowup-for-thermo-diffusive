/-
# Task J (self-assigned), part 1: the cold side of the cut decomposition

Companion of `CutIdent` (`M3`) on the cold interval `[0, b]`. Let `g_c` be the cold solution on
`[0, b]` (convention of `ColdRiccati`: `ν g'' + ax g' - E g = (z - a - μ) g`, `E = μ - V`,
`g'(0) = 0`), with no zero on `[0, b]`, and put `h = e^{βx²}g_c` (`coldH`, `β = a/(4ν)`) and
`ρ(x) = e^{(b₀ + β)x²}g_c(x) = e^{-ax²/4}H_E(x)` (`coldRho`, `H_E = e^{ax²/(2ν)}g_c`).

* `flat_prop_cold`: if `zu - Tu = g` with a source vanishing on `(-∞, b]`, the flat solution
  `ŵ = e^{-βx²}û` is proportional to `h` on `[0, b]`: `ŵ(x)h(b) = ŵ(b)h(x)`. (The Wronskian of
  `ŵ` and `h` vanishes on all of `[0, b]` by `cold_wronskian`, so `ŵ/h` is constant.)
* `cold_row_identity` (**the cold row of the cut decomposition**): for `0 ≤ x ≤ b ≤ s`,
  `Φ̂_z(x, s)ρ(b) = Φ̂_z(b, s)ρ(x)`, i.e. `Φ̂_z(x, s) = Φ̂_z(b, s)·e^{-a(x² - b²)/4}H_E(x)/H_E(b)`:
  on the cold side the kernel row is the cold solution times its trace at the cut. Proved for
  `z` in the sector `Re z ≥ -σ|z|` (`σ ≤ 1/16`), `|z| ≥ 10a` (where `Φ̂_z = D.kernel z` is
  defined and jointly continuous).
-/
import ThermoBlowup.CutIdent7

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutDecomp

open SectorGreen SectorGreen.Robin AgmonScalar CutIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-! ### The sources `e^{as²/4}1_S` -/

/-- The source `G₀ = e^{as²/4}1_S`. -/
noncomputable def srcFun (a : ℝ) (S : Set ℝ) : ℝ → ℂ :=
  S.indicator fun s => ((Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ)

lemma measurable_srcFun (a : ℝ) {S : Set ℝ} (hS : MeasurableSet S) : Measurable (srcFun a S) :=
  (by fun_prop : Measurable (fun s : ℝ => ((Real.exp (a * s ^ 2 / 4) : ℝ) : ℂ))).indicator hS

lemma memLp_srcFun (ha : 0 < a) {S : Set ℝ} (hS : MeasurableSet S) {B : ℝ} (hSB : S ⊆ Ioc 0 B) :
    MemLp (srcFun a S) 2 (ouMeasure a) := by
  have := isFiniteMeasure_ouMeasure ha
  refine MemLp.of_bound (measurable_srcFun a hS).aestronglyMeasurable (Real.exp (a * B ^ 2 / 4))
    (ae_of_all _ fun s => ?_)
  by_cases hs : s ∈ S
  · rw [srcFun, Set.indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := hSB hs
    have h2 : s ^ 2 ≤ B ^ 2 := by nlinarith [h1.1, h1.2]
    have h3 : a * s ^ 2 ≤ a * B ^ 2 := mul_le_mul_of_nonneg_left h2 ha.le
    linarith
  · rw [srcFun, Set.indicator_of_notMem hs, norm_zero]; positivity

lemma srcFun_zero {S : Set ℝ} {b : ℝ} (hSb : S ⊆ Ioi b) {t : ℝ} (ht : t ≤ b) :
    srcFun a S t = 0 :=
  Set.indicator_of_notMem (fun h => absurd (hSb h) (not_lt.mpr ht)) _

/-- `√m(y)(Φ_z(e^{a·²/4}1_S))^(y) = ∫_S Φ̂_z(y, s) ds`. -/
lemma conjRep_inv_src (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {S : Set ℝ}
    (hS : MeasurableSet S) {B : ℝ} (hSB : S ⊆ Ioc 0 B) {y : ℝ} (hy : 0 ≤ y) :
    conjRep D.ha (D.inv z ((memLp_srcFun D.ha hS hSB).toLp _)) y = ∫ s in S, D.kernel z y s := by
  rw [ScalarData.kernel_integral_repr hgood hy]
  have hSsub0 : S ⊆ Ioi 0 := fun s hs => (hSB hs).1
  have hG := (memLp_srcFun D.ha hS hSB).coeFn_toLp
  have hae : (fun s => D.kernel z y s * ((Real.exp (-(a * s ^ 2) / 4) : ℂ) *
      (((memLp_srcFun D.ha hS hSB).toLp _ : 𝓗) : ℝ → ℂ) s))
      =ᵐ[volume.restrict (Ioi 0)] S.indicator (fun s => D.kernel z y s) := by
    filter_upwards [(ouMeasure_ac a).ae_le hG] with s hs
    rw [hs]
    by_cases hsS : s ∈ S
    · rw [srcFun, Set.indicator_of_mem hsS, Set.indicator_of_mem hsS, ← Complex.ofReal_mul,
        ← Real.exp_add]
      have : -(a * s ^ 2) / 4 + a * s ^ 2 / 4 = 0 := by ring
      rw [this, Real.exp_zero, Complex.ofReal_one, mul_one]
    · rw [srcFun, Set.indicator_of_notMem hsS, Set.indicator_of_notMem hsS, mul_zero, mul_zero]
  rw [integral_congr_ae hae, setIntegral_indicator hS, inter_eq_right.mpr hSsub0]

/-! ### Proportionality to the cold solution -/

section Cold

variable (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (V : ℝ → ℝ) (hV : Measurable V)
  {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K)

include hν1 hK in
/-- **Proportionality on the cold interval**: for a source vanishing on `(-∞, b]` and a cold
solution without zeros on `[0, b]`, `ŵ(x)h(b) = ŵ(b)h(x)` for `0 ≤ x ≤ b`. -/
theorem flat_prop_cold (u : ouDomain ha) {z : ℂ} {g : 𝓗} {G₀ : ℝ → ℂ}
    (heq : z • (u : 𝓗) - commonOp ha hν1 hν2 V hV hK0 hK u = g)
    (hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] G₀) {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ t, t ≤ b → G₀ t = 0) {μ : ℝ} {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgnz : ∀ x ∈ Icc 0 b, gc x ≠ 0) {x : ℝ} (hx : x ∈ Icc 0 b) :
    flatW ha ν (u : 𝓗) x * coldH (gβ a ν) gc b = flatW ha ν (u : 𝓗) b * coldH (gβ a ν) gc x := by
  set β := gβ a ν with hβ
  have hHne : ∀ t ∈ Icc 0 b, coldH β gc t ≠ 0 := fun t ht =>
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (hgnz t ht)
  -- the Wronskian vanishes on `[0, b]`
  have hW : ∀ t ∈ Icc 0 b, flatD ha ν (u : 𝓗) t * coldH β gc t =
      coldH1 β gc gc1 t * flatW ha ν (u : 𝓗) t := fun t ht =>
    cold_wronskian ha hν1 hν2 V hV hK0 hK u heq hG ht.1 (fun s hs => hsupp s (hs.trans ht.2))
      hgc hgc1 (fun y hy => hode y ⟨hy.1, hy.2.trans ht.2⟩) hneu
  have hsub : Icc x b ⊆ Icc 0 b := Icc_subset_Icc_left hx.1
  have hHc : Continuous (coldH β gc) := by
    have := continuous_of_hasDerivAt hgc; unfold coldH; fun_prop
  have hcont : ContinuousOn (fun t => flatW ha ν (u : 𝓗) t / coldH β gc t) (Icc x b) :=
    ((continuousOn_flatW ha u).mono (hsub.trans fun t ht => ht.1)).div hHc.continuousOn
      (fun t ht => hHne t (hsub ht))
  have hder : ∀ t ∈ Ioo x b,
      HasDerivAt (fun t => flatW ha ν (u : 𝓗) t / coldH β gc t) 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hx.1 ht.1
    have htb : t ∈ Icc 0 b := ⟨ht0.le, ht.2.le⟩
    refine ((hasDerivAt_flatW (ν := ν) ha u ht0).div (hasDerivAt_coldH hgc t)
      (hHne t htb)).congr_deriv ?_
    rw [div_eq_zero_iff]; left
    linear_combination hW t htb
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2 hcont hder
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hxb : flatW ha ν (u : 𝓗) x / coldH β gc x = flatW ha ν (u : 𝓗) b / coldH β gc b := by
    linear_combination hftc
  rw [div_eq_div_iff (hHne x hx) (hHne b ⟨hb, le_rfl⟩)] at hxb
  linear_combination hxb

end Cold

/-! ### The cold row of the kernel -/

/-- `ρ(x) = e^{(b₀ + β)x²}g_c(x) = e^{-ax²/4}H_E(x)`, `H_E = e^{ax²/(2ν)}g_c`. -/
noncomputable def coldRho (a ν : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.exp ((gb₀ a ν + gβ a ν) * x ^ 2) : ℂ) * g x

lemma coldRho_eq (a ν : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    coldRho a ν g x = (Real.exp (gb₀ a ν * x ^ 2) : ℂ) * coldH (gβ a ν) g x := by
  unfold coldRho coldH
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_mul]

lemma conjRep_eq_flat (ha : 0 < a) {ν : ℝ} (hν : ν ≠ 0) (u : 𝓗) (x : ℝ) :
    conjRep ha u x = (Real.exp (gb₀ a ν * x ^ 2) : ℂ) * flatW ha ν u x := by
  rw [flatW_eq_conj ha hν, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  have : gb₀ a ν * x ^ 2 + -(gb₀ a ν * x ^ 2) = 0 := by ring
  rw [this, Real.exp_zero, Complex.ofReal_one, one_mul]

/-- **The cold row of the cut decomposition**: for `0 ≤ x ≤ b ≤ s`,
`Φ̂_z(x, s)ρ(b) = Φ̂_z(b, s)ρ(x)`. -/
theorem cold_row_identity (D : ScalarData a) {z : ℂ} (hgood : D.Good z) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 1 / 16) (hre : -(σ * ‖z‖) ≤ z.re) {b : ℝ} (hb : 0 ≤ b) {μ : ℝ}
    {gc gc1 gc2 : ℝ → ℂ} (hgc : ∀ x, HasDerivAt gc (gc1 x) x)
    (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 b, (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((μ - D.V x : ℝ) : ℂ) * gc x = (z - ((a + μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgnz : ∀ x ∈ Icc 0 b, gc x ≠ 0) {x s : ℝ} (hx : x ∈ Icc 0 b)
    (hs : b ≤ s) :
    D.kernel z x s * coldRho a D.ν gc b = D.kernel z b s * coldRho a D.ν gc x := by
  have ha := D.ha
  have hν0 : 0 < D.ν := by linarith [D.hν1]
  -- the constants of `KernelJoint`
  have hca : σ * ‖z‖ / a * a = σ * ‖z‖ := by field_simp
  have hc0 : 0 ≤ σ * ‖z‖ / a := by positivity
  have hzre : -(σ * ‖z‖ / a * a) ≤ z.re := by rw [hca]; exact hre
  have hzR : (4 * (σ * ‖z‖ / a) + 3) * a ≤ ‖z‖ := by
    have e : (4 * (σ * ‖z‖ / a) + 3) * a = 4 * (σ * ‖z‖ / a * a) + 3 * a := by ring
    rw [e, hca]
    have := hgood.2; have := norm_nonneg z
    nlinarith
  have hKx := kernel_continuousOn_snd D hgood hc0 hzre hzR hx.1
  have hKb := kernel_continuousOn_snd D hgood hc0 hzre hzR hb
  -- the identity on sets
  have hset : ∀ B : ℝ, ∀ T : Set ℝ, MeasurableSet T → T ⊆ Ioc b B →
      (∫ s' in T, D.kernel z x s') * coldRho a D.ν gc b =
        (∫ s' in T, D.kernel z b s') * coldRho a D.ν gc x := by
    intro B T hT hTB
    have hT0 : T ⊆ Ioc 0 B := fun s' hs' => ⟨lt_of_le_of_lt hb (hTB hs').1, (hTB hs').2⟩
    have hG2 := memLp_srcFun D.ha hT hT0
    set g : 𝓗 := hG2.toLp _ with hgdef
    have hG : (g : ℝ → ℂ) =ᵐ[ouMeasure a] srcFun a T := hG2.coeFn_toLp
    set u : ouDomain D.ha := ⟨D.inv z g, ScalarData.inv_mem hgood g⟩ with hudef
    have heq : z • (u : 𝓗) - commonOp D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u = g :=
      ScalarData.inv_eq hgood g
    have hprop := flat_prop_cold D.ha D.hν1 D.hν2 D.V D.hV D.hK0 D.hK u heq hG hb
      (fun t ht => srcFun_zero (fun s' hs' => (hTB hs').1) ht) hgc hgc1 hode hneu hgnz hx
    have hx' : (∫ s' in T, D.kernel z x s') =
        (Real.exp (gb₀ a D.ν * x ^ 2) : ℂ) * flatW D.ha D.ν (u : 𝓗) x := by
      rw [← conjRep_inv_src D hgood hT hT0 hx.1]
      exact conjRep_eq_flat D.ha hν0.ne' _ x
    have hb' : (∫ s' in T, D.kernel z b s') =
        (Real.exp (gb₀ a D.ν * b ^ 2) : ℂ) * flatW D.ha D.ν (u : 𝓗) b := by
      rw [← conjRep_inv_src D hgood hT hT0 hb]
      exact conjRep_eq_flat D.ha hν0.ne' _ b
    rw [hx', hb', coldRho_eq, coldRho_eq]
    linear_combination ((Real.exp (gb₀ a D.ν * x ^ 2) : ℂ) *
      (Real.exp (gb₀ a D.ν * b ^ 2) : ℂ)) * hprop
  -- from sets to points
  set B := s + 1 with hBdef
  set Ψ : ℝ → ℂ := fun s' => D.kernel z x s' * coldRho a D.ν gc b -
    D.kernel z b s' * coldRho a D.ν gc x with hΨdef
  have hsubI : Icc b B ⊆ Ici 0 := fun t ht => hb.trans ht.1
  have hc1 : ContinuousOn (fun s' => D.kernel z x s' * coldRho a D.ν gc b) (Icc b B) :=
    (hKx.mono hsubI).mul continuousOn_const
  have hc2 : ContinuousOn (fun s' => D.kernel z b s' * coldRho a D.ν gc x) (Icc b B) :=
    (hKb.mono hsubI).mul continuousOn_const
  have hΨc : ContinuousOn Ψ (Icc b B) := hc1.sub hc2
  have hΨi : IntegrableOn Ψ (Ioc b B) :=
    (hΨc.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
  have hsetΨ : ∀ T, MeasurableSet T → T ⊆ Ioc b B → ∫ s' in T, Ψ s' = 0 := by
    intro T hT hTB
    have hTI : T ⊆ Icc b B := hTB.trans Ioc_subset_Icc_self
    have hi1 := (hc1.integrableOn_Icc (μ := volume)).mono_set hTI
    have hi2 := (hc2.integrableOn_Icc (μ := volume)).mono_set hTI
    rw [hΨdef, integral_sub hi1 hi2, integral_mul_const, integral_mul_const, hset B T hT hTB,
      sub_self]
  have hae : Ψ =ᵐ[volume.restrict (Ioc b B)] 0 := by
    refine hΨi.ae_eq_zero_of_forall_setIntegral_eq_zero fun T hT _ => ?_
    rw [Measure.restrict_restrict hT]
    exact hsetΨ _ (hT.inter measurableSet_Ioc) inter_subset_right
  have hzero : EqOn Ψ 0 (Icc b B) := by
    refine Measure.eqOn_Icc_of_ae_eq volume (by linarith) ?_ hΨc continuousOn_const
    rwa [Measure.restrict_congr_set Ioc_ae_eq_Icc] at hae
  have h0 : Ψ s = 0 := hzero ⟨hs, by linarith⟩
  simp only [hΨdef] at h0
  exact sub_eq_zero.mp h0

end ThermoBlowup.CutDecomp
