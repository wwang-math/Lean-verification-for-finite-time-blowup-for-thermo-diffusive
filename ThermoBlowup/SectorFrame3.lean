/-
# Task O (self-assigned), part 3: the feedback bound `burninterv4:feedback`

For the burning column `Y = Φ_zg` of a source `|g| ≤ s|h|`, `s² ≤ ΛE`, on the data `CutRows`, and a
reaction weight `r ≥ 0` (`√r` is the reaction multiplier), the weighted norm of the free frame
`B_zY` splits into the cold side `(0, x_c)`, the cut `[x_c, B]` (`B = x(Z)`) and the hot side
`(B, ∞)`:

* on the cut, the local frame rows `CutRows.frame_le` give `m|B_zY|² ≤ (β_J‖h‖)²`
  (`CutRows.weighted_frame_le`);
* off the cut, `r ≤ r_c`, `r ≤ r_h` and the global bounds `‖B_z‖ ≤ 7/2` (`norm_frameOp_le`) and
  `|z|‖Y‖² ≤ 256Λ‖h‖²` (`burning_energy_mass`).

`CutRows.feedback`: `∫_0^∞ r m|B_zY|² ≤ ρ_J(β_J‖h‖)² + (r_c + r_h)·(49/4)·256Λ‖h‖²/|z|`, with
`ρ_J ≥ ∫_{x_c}^B r`. This is `burninterv4:feedback`, `‖√rB_zΦ_z√E‖ ≤ N(a)` (`s = √E`, `Λ = 1`):
in the paper `∫_{x_c}^B r ≤ CP` (`∫V_β dη ≤ C`), and `r_c, r_h ≤ P^{−A}` after the choice of the
logarithmic cut.
-/
import ThermoBlowup.SectorFrame2

open Complex Metric Set MeasureTheory Filter Topology InnerProductSpace
open scoped Real ComplexConjugate ENNReal Interval Nat

namespace ThermoBlowup.SectorFrame

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar CutDecomp GreenIdent

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `B_zY` lies in the Hermite domain with `Y`. -/
lemma frameOp_mem_ouDomain (ha : 0 < a) {z : ℂ} (h : (thermalData ha).Good z) (ν μ : ℝ)
    (Y : ouDomain ha) : frameOp ha z h.ne_zero ν μ (Y : 𝓗) ∈ ouDomain ha := by
  rw [frameOp_ouDomain ha h ν μ Y]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ Y.2)
    (Submodule.smul_mem _ _ (ScalarData.inv_mem h _))) (Submodule.smul_mem _ _
      (ScalarData.inv_mem h _))

namespace CutRows

variable (C : CutRows a)

/-- The cut constant `β_J = ν'K + 2¹⁶(1 + B)²e^{a(B² − x_c²)/4}K + √(3·2¹⁶·6!(1 + B)⁶√R)·16√Λ/(cP)`. -/
noncomputable def betaJ (Λ ν' : ℝ) : ℝ :=
  ν' * C.Krow Λ + 2 ^ 16 * (1 + C.B) ^ 2 * Real.exp (a * (C.B ^ 2 - C.xc ^ 2) / 4) * C.Krow Λ +
    √(3 * 2 ^ 16 * (2 + 4)! * (1 + C.B) ^ (2 + 4) * √‖C.N.z‖) * (16 * √Λ / (C.c * C.N.P))

/-- **The weighted frame rows on the cut**: `m(x)|B_zY(x)|² ≤ (β_J‖h‖)²` for `x ∈ [x_c, B]`. -/
theorem weighted_frame_le {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hsE : ∀ y, s y ^ 2 ≤ Λ * (C.N.μ - C.D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {ν' μ' : ℝ} (hν1' : 1 / 2 ≤ ν') (hν2' : ν' ≤ 1) (hμ0' : 0 ≤ μ') (hμ1' : μ' ≤ 1)
    {x : ℝ} (hx : x ∈ Icc C.xc C.B) :
    ouW a x * ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g)) x‖ ^ 2
      ≤ (C.betaJ Λ ν' * ‖h‖) ^ 2 := by
  have ha := C.D.ha
  have hP := C.N.hP
  have hc0 := C.hc0
  have hx0 : 0 ≤ x := C.xc_pos.le.trans hx.1
  have hfl := C.frame_le hsm hs0 hΛ hsE hgs hν1' hν2' hμ0' hμ1' ⟨hx0, hx.2⟩
  set BYx := ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g)) x‖
  set K := C.Krow Λ * ‖h‖ with hKd
  have hK0 : 0 ≤ K := mul_nonneg (C.Krow_nonneg Λ) (norm_nonneg _)
  set w := Real.exp (-(a * x ^ 2 / 4)) with hwd
  have hw0 : 0 < w := Real.exp_pos _
  have hw2 : w ^ 2 = ouW a x := by
    rw [hwd, ← Real.exp_nat_mul]; unfold ouW; congr 1; push_cast; ring
  set Q := 3 * 2 ^ 16 * (2 + 4)! * (1 + x) ^ (2 + 4) * √‖C.N.z‖ with hQd
  have hQ0 : 0 ≤ Q := by positivity
  set H := √(256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2)) with hHd
  have hH : H = 16 * √Λ / (C.c * C.N.P) * ‖h‖ := by
    rw [hHd, show 256 * Λ * ‖h‖ ^ 2 / (C.c ^ 2 * C.N.P ^ 2) =
      (16 * √Λ / (C.c * C.N.P) * ‖h‖) ^ 2 by
        rw [mul_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt hΛ]; ring,
      Real.sqrt_sq (by positivity)]
  -- the three terms after multiplication by `w = √m`
  have t1 : w * (ν' * Real.exp (a * x ^ 2 / 4) * K) = ν' * K := by
    rw [show w * (ν' * Real.exp (a * x ^ 2 / 4) * K) =
      ν' * K * (w * Real.exp (a * x ^ 2 / 4)) by ring, hwd, ← Real.exp_add]
    rw [show -(a * x ^ 2 / 4) + a * x ^ 2 / 4 = 0 by ring, Real.exp_zero, mul_one]
  have t2 : w * (2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * K)) ≤
      2 ^ 16 * (1 + C.B) ^ 2 * Real.exp (a * (C.B ^ 2 - C.xc ^ 2) / 4) * K := by
    have e : w * (2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * K)) =
        2 ^ 16 * (1 + x) ^ 2 * Real.exp (a * (C.B ^ 2 - x ^ 2) / 4) * K := by
      rw [hwd, show a * (C.B ^ 2 - x ^ 2) / 4 = -(a * x ^ 2 / 4) + a * C.B ^ 2 / 4 by ring,
        Real.exp_add]
      ring
    rw [e]
    have h1 : (1 + x) ^ 2 ≤ (1 + C.B) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) 2
    have h2 : Real.exp (a * (C.B ^ 2 - x ^ 2) / 4) ≤ Real.exp (a * (C.B ^ 2 - C.xc ^ 2) / 4) := by
      apply Real.exp_le_exp.mpr
      have : C.xc ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ C.xc_pos.le hx.1 2
      have := ha.le
      nlinarith
    gcongr
  have t3 : w * (√(Q / ouW a x) * H) ≤
      √(3 * 2 ^ 16 * (2 + 4)! * (1 + C.B) ^ (2 + 4) * √‖C.N.z‖) * (16 * √Λ / (C.c * C.N.P)) *
        ‖h‖ := by
    have e : w * (√(Q / ouW a x) * H) = √Q * H := by
      rw [← hw2, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hw0.le]
      field_simp
    rw [e, hH, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.sqrt_le_sqrt
    rw [hQd]
    have : (1 + x) ^ (2 + 4) ≤ (1 + C.B) ^ (2 + 4) :=
      pow_le_pow_left₀ (by linarith) (by linarith [hx.2]) _
    gcongr
  have key : w * BYx ≤ C.betaJ Λ ν' * ‖h‖ := by
    calc w * BYx ≤ w * (ν' * Real.exp (a * x ^ 2 / 4) * K +
          2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * K) + √(Q / ouW a x) * H) :=
          mul_le_mul_of_nonneg_left hfl hw0.le
      _ = w * (ν' * Real.exp (a * x ^ 2 / 4) * K) +
          w * (2 ^ 16 * (1 + x) ^ 2 * (Real.exp (a * C.B ^ 2 / 4) * K)) +
          w * (√(Q / ouW a x) * H) := by ring
      _ ≤ ν' * K + 2 ^ 16 * (1 + C.B) ^ 2 * Real.exp (a * (C.B ^ 2 - C.xc ^ 2) / 4) * K +
          √(3 * 2 ^ 16 * (2 + 4)! * (1 + C.B) ^ (2 + 4) * √‖C.N.z‖) *
            (16 * √Λ / (C.c * C.N.P)) * ‖h‖ := by
          rw [t1]; exact add_le_add (add_le_add le_rfl t2) t3
      _ = C.betaJ Λ ν' * ‖h‖ := by rw [hKd]; unfold betaJ; ring
  calc ouW a x * BYx ^ 2 = (w * BYx) ^ 2 := by rw [mul_pow, hw2]
    _ ≤ (C.betaJ Λ ν' * ‖h‖) ^ 2 := pow_le_pow_left₀ (by positivity) key 2

/-- **The feedback bound** (`burninterv4:feedback`):
`∫_0^∞ r m|B_zY|² ≤ ρ_J(β_J‖h‖)² + (r_c + r_h)·(49/4)·256Λ‖h‖²/|z|`. -/
theorem feedback {s : ℝ → ℝ} (hsm : Measurable s) (hs0 : ∀ y, 0 ≤ s y) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hsE : ∀ y, s y ^ 2 ≤ Λ * (C.N.μ - C.D.V y)) {g h : 𝓗}
    (hgs : ∀ᵐ y ∂(volume.restrict (Ioi 0)), ‖(g : ℝ → ℂ) y‖ ≤ s y * ‖(h : ℝ → ℂ) y‖)
    {ν' μ' : ℝ} (hν1' : 1 / 2 ≤ ν') (hν2' : ν' ≤ 1) (hμ0' : 0 ≤ μ') (hμ1' : μ' ≤ 1)
    {r : ℝ → ℝ} (hrm : Measurable r) (hr0 : ∀ x, 0 ≤ r x) {rc rh ρJ : ℝ}
    (hrc : ∀ x ∈ Ioo 0 C.xc, r x ≤ rc) (hrh : ∀ x, C.B < x → r x ≤ rh)
    (hrJ : IntegrableOn r (Icc C.xc C.B)) (hρJ : ∫ x in Icc C.xc C.B, r x ≤ ρJ) :
    IntegrableOn (fun x => r x * (ouW a x *
        ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g)) x‖ ^ 2))
        (Ioi 0) ∧
      ∫ x in Ioi 0, r x * (ouW a x *
        ‖ouRep C.D.ha (frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g)) x‖ ^ 2) ≤
      ρJ * (C.betaJ Λ ν' * ‖h‖) ^ 2 + (rc + rh) * (49 / 4 * (256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖)) := by
  have ha := C.D.ha
  have hgood := C.good
  have ht : (thermalData C.D.ha).Good C.N.z := hgood
  have hR := hgood.pos
  have hxc := C.xc_pos
  have hxcB := C.xc_le_B
  have hB0 := C.B_pos
  set Y : ouDomain C.D.ha := ⟨C.D.inv C.N.z g, ScalarData.inv_mem hgood g⟩ with hYd
  set BY := frameOp C.D.ha C.N.z C.good.ne_zero ν' μ' (C.D.inv C.N.z g) with hBYd
  have hBYdom : BY ∈ ouDomain C.D.ha := frameOp_mem_ouDomain C.D.ha ht ν' μ' Y
  have hBYf := mem_formDomain_of_ouDomain C.D.ha ⟨BY, hBYdom⟩
  have hrep := ouRep_spec C.D.ha hBYf
  set BYr := ouRep C.D.ha BY with hBYr
  set G : ℝ → ℝ := fun x => ouW a x * ‖BYr x‖ ^ 2 with hGd
  have hG0 : ∀ x, 0 ≤ G x := fun x => by have := ouW_pos a x; simp only [hGd]; positivity
  have hBYL : MemLp BYr 2 (ouMeasure a) := (Lp.memLp BY).ae_eq hrep.2.1
  have hGI : IntegrableOn G (Ioi 0) := integrableOn_sq_of_memLp C.D.ha hBYL
  have hGint : ∫ x in Ioi 0, G x = ‖BY‖ ^ 2 := by
    rw [norm_sq_eq_integral_ouRep C.D.ha hBYf, integral_ouMeasure_real]
  -- the global bound `‖B_zY‖² ≤ (49/4)·256Λ‖h‖²/|z|`
  have hsE' : ∀ y, s y ^ 2 ≤ Λ * (C.D.μ - C.D.V y) := fun y => by rw [C.hμμ]; exact hsE y
  have hmass := (burning_energy_mass C.D hgood hsm hs0 hΛ hsE' hgs).2
  have hBYn : ‖BY‖ ≤ 7 / 2 * ‖C.D.inv C.N.z g‖ :=
    norm_frameOp_apply_le C.D.ha ht hν1' hν2' hμ0' (by linarith [C.hR4225]) _
  have hBY2 : ‖BY‖ ^ 2 ≤ 49 / 4 * (256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖) := by
    have h1 : ‖BY‖ ^ 2 ≤ (7 / 2 * ‖C.D.inv C.N.z g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hBYn 2
    have h2 : ‖C.D.inv C.N.z g‖ ^ 2 ≤ 256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖ := by
      rw [le_div_iff₀ hR]; linarith
    nlinarith
  -- measurability
  have hGm : AEStronglyMeasurable G (volume.restrict (Ioi 0)) :=
    ((continuous_ouW a).aestronglyMeasurable).mul
      (((hrep.1.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).norm.pow 2)
  have hFm : AEStronglyMeasurable (fun x => r x * G x) (volume.restrict (Ioi 0)) :=
    hrm.aestronglyMeasurable.mul hGm
  have hrc0 : 0 ≤ rc := (hr0 (C.xc / 2)).trans (hrc _ ⟨by linarith, by linarith⟩)
  have hrh0 : 0 ≤ rh := (hr0 (C.B + 1)).trans (hrh _ (by linarith))
  -- the three pieces
  have hsub1 : Ioo 0 C.xc ⊆ Ioi 0 := fun x hx => hx.1
  have hsub2 : Icc C.xc C.B ⊆ Ioi 0 := fun x hx => lt_of_lt_of_le hxc hx.1
  have hsub3 : Ioi C.B ⊆ Ioi 0 := Ioi_subset_Ioi hB0.le
  have hpt := fun x (hx : x ∈ Icc C.xc C.B) =>
    C.weighted_frame_le hsm hs0 hΛ hsE hgs hν1' hν2' hμ0' hμ1' hx
  set β2 := (C.betaJ Λ ν' * ‖h‖) ^ 2 with hβ2
  have I1 : IntegrableOn (fun x => r x * G x) (Ioo 0 C.xc) := by
    refine Integrable.mono' ((hGI.mono_set hsub1).const_mul rc)
      (hFm.mono_measure (Measure.restrict_mono hsub1 le_rfl))
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0 x) (hG0 x))]
    exact mul_le_mul_of_nonneg_right (hrc x hx) (hG0 x)
  have I2 : IntegrableOn (fun x => r x * G x) (Icc C.xc C.B) := by
    refine Integrable.mono' (hrJ.mul_const β2)
      (hFm.mono_measure (Measure.restrict_mono hsub2 le_rfl))
      ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0 x) (hG0 x))]
    exact mul_le_mul_of_nonneg_left (hpt x hx) (hr0 x)
  have I3 : IntegrableOn (fun x => r x * G x) (Ioi C.B) := by
    refine Integrable.mono' ((hGI.mono_set hsub3).const_mul rh)
      (hFm.mono_measure (Measure.restrict_mono hsub3 le_rfl))
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hr0 x) (hG0 x))]
    exact mul_le_mul_of_nonneg_right (hrh x hx) (hG0 x)
  have hU1 : Ioo 0 C.xc ∪ Icc C.xc C.B = Ioc 0 C.B := Ioo_union_Icc_eq_Ioc hxc hxcB
  have hU2 : Ioc 0 C.B ∪ Ioi C.B = Ioi 0 := Ioc_union_Ioi_eq_Ioi hB0.le
  have hD1 : Disjoint (Ioo 0 C.xc) (Icc C.xc C.B) :=
    Set.disjoint_left.mpr fun x h1 h2 => absurd h2.1 (not_le.mpr h1.2)
  have I12 : IntegrableOn (fun x => r x * G x) (Ioc 0 C.B) := by rw [← hU1]; exact I1.union I2
  have IF : IntegrableOn (fun x => r x * G x) (Ioi 0) := by rw [← hU2]; exact I12.union I3
  refine ⟨IF, ?_⟩
  have hsplit : ∫ x in Ioi 0, r x * G x = (∫ x in Ioo 0 C.xc, r x * G x) +
      (∫ x in Icc C.xc C.B, r x * G x) + ∫ x in Ioi C.B, r x * G x := by
    rw [← hU2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi I12 I3, ← hU1,
      setIntegral_union hD1 measurableSet_Icc I1 I2]
  -- the bounds of the pieces
  have b1 : ∫ x in Ioo 0 C.xc, r x * G x ≤ rc * ‖BY‖ ^ 2 := by
    calc ∫ x in Ioo 0 C.xc, r x * G x ≤ ∫ x in Ioo 0 C.xc, rc * G x :=
          setIntegral_mono_on I1 ((hGI.mono_set hsub1).const_mul rc) measurableSet_Ioo
            fun x hx => mul_le_mul_of_nonneg_right (hrc x hx) (hG0 x)
      _ = rc * ∫ x in Ioo 0 C.xc, G x := integral_const_mul _ _
      _ ≤ rc * ∫ x in Ioi 0, G x := by
          apply mul_le_mul_of_nonneg_left _ hrc0
          exact setIntegral_mono_set hGI (ae_of_all _ hG0) (Eventually.of_forall hsub1)
      _ = rc * ‖BY‖ ^ 2 := by rw [hGint]
  have b3 : ∫ x in Ioi C.B, r x * G x ≤ rh * ‖BY‖ ^ 2 := by
    calc ∫ x in Ioi C.B, r x * G x ≤ ∫ x in Ioi C.B, rh * G x :=
          setIntegral_mono_on I3 ((hGI.mono_set hsub3).const_mul rh) measurableSet_Ioi
            fun x hx => mul_le_mul_of_nonneg_right (hrh x hx) (hG0 x)
      _ = rh * ∫ x in Ioi C.B, G x := integral_const_mul _ _
      _ ≤ rh * ∫ x in Ioi 0, G x := by
          apply mul_le_mul_of_nonneg_left _ hrh0
          exact setIntegral_mono_set hGI (ae_of_all _ hG0) (Eventually.of_forall hsub3)
      _ = rh * ‖BY‖ ^ 2 := by rw [hGint]
  have b2 : ∫ x in Icc C.xc C.B, r x * G x ≤ ρJ * β2 := by
    calc ∫ x in Icc C.xc C.B, r x * G x ≤ ∫ x in Icc C.xc C.B, r x * β2 :=
          setIntegral_mono_on I2 (hrJ.mul_const β2) measurableSet_Icc
            fun x hx => mul_le_mul_of_nonneg_left (hpt x hx) (hr0 x)
      _ = (∫ x in Icc C.xc C.B, r x) * β2 := integral_mul_const _ _
      _ ≤ ρJ * β2 := mul_le_mul_of_nonneg_right hρJ (by positivity)
  rw [hsplit]
  have hB := hBY2
  calc (∫ x in Ioo 0 C.xc, r x * G x) + (∫ x in Icc C.xc C.B, r x * G x) +
        ∫ x in Ioi C.B, r x * G x
      ≤ rc * ‖BY‖ ^ 2 + ρJ * β2 + rh * ‖BY‖ ^ 2 := add_le_add (add_le_add b1 b2) b3
    _ ≤ rc * (49 / 4 * (256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖)) + ρJ * β2 +
          rh * (49 / 4 * (256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖)) := by
        gcongr
    _ = ρJ * β2 + (rc + rh) * (49 / 4 * (256 * Λ * ‖h‖ ^ 2 / ‖C.N.z‖)) := by ring

end CutRows

end ThermoBlowup.SectorFrame
