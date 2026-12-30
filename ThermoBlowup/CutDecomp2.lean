/-
# Task J (self-assigned), part 2: the native bounds of the reduction and the cut transposition

* `native_corner` (proof of `sectorcoupledv4:reduction`, "`|G_z(-Z, -Z)| ≤ CZ`"):
  `|G_z(-Z, -Z)| ≤ 12 C_tr Z`;
* `native_weighted_column` (same proof, "`‖wG_z(·, t)‖_{L²(|η| ≤ Z/4)} ≤ C√(1 + (-t)₊)`"): for
  a measurable weight `w`, a measurable `A ⊆ [-Z, H]` and `-Z ≤ t ≤ H`,
  `∫_A |w(η)G_z(η, t)|² dη ≤ 36 C_tr² ℓ(t) ∫_A |w|²ℓ`, `ℓ(t) = 1 + (h - t)₊`; with
  `ell0_le`: `ℓ(t) ≤ (1 + |h|)(1 + (-t)₊)`;
* `kernel_transpose_cut` (the transposition rule of `Φ̂_z` on the cut, from `cut_identification`
  and the transposition symmetry of the native kernel): for `x, y ≥ b = x(-Z)`,
  `Φ̂_z(x, y) = e^{2b₀(x² - y²)} Φ̂_z(y, x)`;
* `cut_decomposition_hot`, `cut_decomposition_cold` (**the Robin-cut decomposition of a kernel
  row** for a source point `s ≥ b`): `νPΦ̂_z(x, s) = 𝔑_z(η(x), η(s))` for `x ≥ b`, and
  `νPΦ̂_z(x, s)ρ(b) = ρ(x)𝔑_z(-Z, η(s))` for `0 ≤ x ≤ b` (`ρ = e^{-ax²/4}H_E`, `coldRho`): the
  whole row is the native Green kernel on the cut, continued by the cold solution.
-/
import ThermoBlowup.CutDecomp

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval

namespace ThermoBlowup.CutDecomp

open SectorGreen SectorGreen.Robin AgmonScalar CutIdent

variable {a : ℝ}

/-! ### The native bounds used in the proof of `sectorcoupledv4:reduction` -/

/-- `|G_z(-Z, -Z)| ≤ 12 C_tr Z`. -/
theorem native_corner (N : Native) {Z : ℝ} (hc : N.Cut Z) :
    ‖N.green Z (-Z) (-Z)‖ ≤ 12 * N.Ctr * Z := by
  have hZH : -Z ≤ N.H := by have := hc.ZH; have := hc.Z_pos; linarith
  have h1 := Native.native_core hc le_rfl hZH le_rfl hZH
  have hl := hc.ell_le (le_refl (-Z))
  have hl1 := one_le_ell0 N.h (-Z)
  rw [Real.sqrt_mul_self (by linarith)] at h1
  have hC := N.Ctr_pos
  nlinarith

/-- `ℓ(t) = 1 + (h - t)₊ ≤ (1 + |h|)(1 + (-t)₊)`. -/
lemma ell0_le (h t : ℝ) : ell0 h t ≤ (1 + |h|) * (1 + max (-t) 0) := by
  unfold ell0
  have h1 := le_abs_self h
  have h2 := abs_nonneg h
  have h3 := le_max_left (-t) 0
  have h4 := le_max_right (-t) 0
  have h5 : max (h - t) 0 ≤ |h| + max (-t) 0 := by
    rcases le_total (h - t) 0 with h6 | h6
    · rw [max_eq_right h6]; linarith
    · rw [max_eq_left h6]; linarith
  nlinarith [mul_nonneg h2 h4]

/-- **The weighted native column**: `∫_A |w(η)G_z(η, t)|² ≤ 36 C_tr² ℓ(t) ∫_A |w|²ℓ` for
`A ⊆ [-Z, H]` and `-Z ≤ t ≤ H`. -/
theorem native_weighted_column (N : Native) {Z : ℝ} (hc : N.Cut Z) {w : ℝ → ℂ}
    (hw : Measurable w) {A : Set ℝ} (hA : MeasurableSet A) (hAZ : A ⊆ Icc (-Z) N.H)
    (hwi : IntegrableOn (fun η => ‖w η‖ ^ 2 * ell0 N.h η) A) {t : ℝ} (ht : -Z ≤ t)
    (htH : t ≤ N.H) :
    IntegrableOn (fun η => ‖w η * N.green Z η t‖ ^ 2) A ∧
      ∫ η in A, ‖w η * N.green Z η t‖ ^ 2 ≤
        36 * N.Ctr ^ 2 * ell0 N.h t * ∫ η in A, ‖w η‖ ^ 2 * ell0 N.h η := by
  have hC := N.Ctr_pos
  have hlt := one_le_ell0 N.h t
  have hpt : ∀ η ∈ A, ‖w η * N.green Z η t‖ ^ 2 ≤
      36 * N.Ctr ^ 2 * ell0 N.h t * (‖w η‖ ^ 2 * ell0 N.h η) := by
    intro η hη
    have h := Native.native_core hc (hAZ hη).1 (hAZ hη).2 ht htH
    have hl := one_le_ell0 N.h η
    have hs : √(ell0 N.h η * ell0 N.h t) ^ 2 = ell0 N.h η * ell0 N.h t :=
      Real.sq_sqrt (by positivity)
    have h2 : ‖N.green Z η t‖ ^ 2 ≤ 36 * N.Ctr ^ 2 * (ell0 N.h η * ell0 N.h t) := by
      have := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, hs] at this
      nlinarith [this]
    rw [norm_mul, mul_pow]
    have := sq_nonneg ‖w η‖
    nlinarith [h2, this]
  have hGc : ContinuousOn (fun η => N.green Z η t) A := by
    have hg := N.native_green_continuous Z
    have hcc : Continuous fun η : ℝ => ((η, t) : ℝ × ℝ) := by fun_prop
    have hmap : MapsTo (fun η : ℝ => ((η, t) : ℝ × ℝ)) A (Ici (-Z) ×ˢ Ici (-Z)) :=
      fun η hη => Set.mk_mem_prod (hAZ hη).1 ht
    have h3 := hg.comp hcc.continuousOn hmap
    simpa only [Function.comp_def] using h3
  have hmeas : AEStronglyMeasurable (fun η => ‖w η * N.green Z η t‖ ^ 2) (volume.restrict A) :=
    (hw.aestronglyMeasurable.mul (hGc.aestronglyMeasurable hA)).norm.pow 2
  have hdom : IntegrableOn (fun η => 36 * N.Ctr ^ 2 * ell0 N.h t * (‖w η‖ ^ 2 * ell0 N.h η)) A :=
    hwi.const_mul _
  have hI : IntegrableOn (fun η => ‖w η * N.green Z η t‖ ^ 2) A :=
    Integrable.mono' hdom hmeas ((ae_restrict_iff' hA).mpr (ae_of_all _ fun η hη => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt η hη))
  refine ⟨hI, ?_⟩
  rw [← integral_const_mul]
  exact setIntegral_mono_on hI hdom hA hpt

/-! ### The transposition rule of `Φ̂_z` on the cut -/

/-- **Transposition on the cut**: for `x, y ≥ x(-Z)`,
`Φ̂_z(x, y) = e^{2b₀(x² - y²)}Φ̂_z(y, x)` (the scalar operator is symmetric for the native weight
`e^{-ax²/(2ν)}`, not for the common weight `e^{-ax²/2}`). -/
theorem kernel_transpose_cut (N : Native) (D : ScalarData a) (hNa : N.a = a)
    (hNν : N.ν = D.ν) {Z : ℝ} (hc : N.Cut Z)
    (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
    (hRa : 10 * a ≤ ‖N.z‖) {gc gc1 gc2 : ℝ → ℂ}
    (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
    (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
      ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
    (hneu : gc1 0 = 0) (hgb : gc (N.xx (-Z)) ≠ 0)
    (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
      ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)
    {x y : ℝ} (hx : N.xx (-Z) ≤ x) (hy : N.xx (-Z) ≤ y) :
    D.kernel N.z x y = (Real.exp (2 * gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℂ) * D.kernel N.z y x := by
  have hηx : -Z ≤ ηOf N.P N.c₀ x := ηOf_ge hx
  have hηy : -Z ≤ ηOf N.P N.c₀ y := ηOf_ge hy
  have ex : N.xx (ηOf N.P N.c₀ x) = x := xOf_ηOf N.hP.ne' N.c₀ x
  have ey : N.xx (ηOf N.P N.c₀ y) = y := xOf_ηOf N.hP.ne' N.c₀ y
  have h1 := cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hηx hηy
  have h2 := cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ hηy hηx
  have hs := N.native_green_symm Z hηx hηy
  have hb₀ : N.b₀ = gb₀ a D.ν := by unfold Native.b₀ gb₀; rw [hNa, hNν]
  rw [Native.frak, hb₀, ex, ey, hs] at h1
  rw [Native.frak, hb₀, ex, ey] at h2
  have hE : ((Real.exp (gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℝ) : ℂ) =
      ((Real.exp (2 * gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℝ) : ℂ) *
        ((Real.exp (gb₀ a D.ν * (y ^ 2 - x ^ 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hνP : ((N.ν * N.P : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos N.ν_pos N.hP).ne'
  apply mul_left_cancel₀ hνP
  linear_combination -h1 + ((Real.exp (2 * gb₀ a D.ν * (x ^ 2 - y ^ 2)) : ℝ) : ℂ) * h2 +
    N.green Z (ηOf N.P N.c₀ y) (ηOf N.P N.c₀ x) * hE

/-! ### The Robin-cut decomposition of a kernel row -/

section Decomp

variable (N : Native) (D : ScalarData a) (hNa : N.a = a) (hNν : N.ν = D.ν) {Z : ℝ}
  (hc : N.Cut Z) (hq : ∀ η, -Z ≤ η → N.q η = (N.μ - D.V (N.xx η)) / (D.ν * N.P ^ 2))
  (hRa : 10 * a ≤ ‖N.z‖) {gc gc1 gc2 : ℝ → ℂ}
  (hgc : ∀ x, HasDerivAt gc (gc1 x) x) (hgc1 : ∀ x, HasDerivAt gc1 (gc2 x) x)
  (hode : ∀ x ∈ Icc 0 (N.xx (-Z)), (D.ν : ℂ) * gc2 x + ((a * x : ℝ) : ℂ) * gc1 x -
    ((N.μ - D.V x : ℝ) : ℂ) * gc x = (N.z - ((a + N.μ : ℝ) : ℂ)) * gc x)
  (hneu : gc1 0 = 0)
  (hθ : N.θc = (gc1 (N.xx (-Z)) / gc (N.xx (-Z)) +
    ((a * N.xx (-Z) / (2 * D.ν) : ℝ) : ℂ)) / N.P)

include hNa hNν hc hq hRa hgc hgc1 hode hneu hθ

/-- **The cut decomposition, hot part**: `νPΦ̂_z(x, s) = 𝔑_z(η(x), η(s))` for `x, s ≥ b`. -/
theorem cut_decomposition_hot (hgb : gc (N.xx (-Z)) ≠ 0) {x s : ℝ} (hx : N.xx (-Z) ≤ x)
    (hs : N.xx (-Z) ≤ s) :
    ((N.ν * N.P : ℝ) : ℂ) * D.kernel N.z x s = N.frak Z (ηOf N.P N.c₀ x) (ηOf N.P N.c₀ s) := by
  have h := cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu hgb hθ (ηOf_ge hx)
    (ηOf_ge hs)
  have ex : N.xx (ηOf N.P N.c₀ x) = x := xOf_ηOf N.hP.ne' N.c₀ x
  have es : N.xx (ηOf N.P N.c₀ s) = s := xOf_ηOf N.hP.ne' N.c₀ s
  rw [ex, es] at h
  exact h.symm

/-- **The cut decomposition, cold part**: `νPΦ̂_z(x, s)ρ(b) = ρ(x)𝔑_z(-Z, η(s))` for
`0 ≤ x ≤ b ≤ s`, given a cold solution without zeros on `[0, b]`. -/
theorem cut_decomposition_cold (hgnz : ∀ x ∈ Icc 0 (N.xx (-Z)), gc x ≠ 0) {x s : ℝ}
    (hx : x ∈ Icc 0 (N.xx (-Z))) (hs : N.xx (-Z) ≤ s) :
    ((N.ν * N.P : ℝ) : ℂ) * D.kernel N.z x s * coldRho a D.ν gc (N.xx (-Z)) =
      coldRho a D.ν gc x * N.frak Z (-Z) (ηOf N.P N.c₀ s) := by
  have hb : 0 ≤ N.xx (-Z) := le_trans (by norm_num) (cut_xx_ge hc)
  have hgood := good_of_native D hRa
  have hrow := cold_row_identity D hgood N.hσ0 N.hσ N.hre hb hgc hgc1 hode hneu hgnz hx hs
  have h := cut_identification N D hNa hNν hc hq hRa hgc hgc1 hode hneu (hgnz _ ⟨hb, le_rfl⟩)
    hθ le_rfl (ηOf_ge hs)
  have es : N.xx (ηOf N.P N.c₀ s) = s := xOf_ηOf N.hP.ne' N.c₀ s
  rw [es] at h
  rw [h, mul_assoc, hrow]
  ring

end Decomp

end ThermoBlowup.CutDecomp
