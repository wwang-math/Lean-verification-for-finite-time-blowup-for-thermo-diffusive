/-
Copyright (c) 2026. All rights reserved.

# The weighted energy estimates of Lemma `uc8:energy` for `C²` solutions

`WeightedEnergy.lean` proves the energy identities and `(uc8:en1)`, `(uc8:en2)` for `Y` with
`Y, Y', Y''` of polynomial growth. The paper's lemma assumes only `Y, Y'` polynomially bounded;
then `Y''` is controlled through the equation, and the estimates are statements about the norms of
`g = (λ - 𝓛)Y`. This file proves them for `C²` solutions with `Y, Y'` of polynomial growth when
the relevant norm of `g` is finite: `(uc8:en1)` when `g ∈ X²`, `(uc8:en2)` and `(uc8:Dbound)` when
`xg ∈ X²` (the integrals of `y''ym`, `y''x²ym` are integrable by the equation and Cauchy–Schwarz).
-/
import ThermoBlowup.EnergyDbound

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- `gym` is integrable when `g² ≤ G` with `Gm` integrable and `y²m` is integrable
(`|gy| ≤ (g² + y²)/2`). -/
lemma integrableOn_mul_of_sq_gw {a : ℝ} {g y G : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (mg : AEStronglyMeasurable g (volume.restrict s))
    (my : AEStronglyMeasurable y (volume.restrict s))
    (hG : IntegrableOn (fun x => G x * gw a x) s) (hy : IntegrableOn (fun x => y x ^ 2 * gw a x) s)
    (hgG : ∀ x ∈ s, g x ^ 2 ≤ G x) :
    IntegrableOn (fun x => g x * y x * gw a x) s := by
  refine Integrable.mono' ((hG.add hy).div_const 2)
    ((mg.mul my).mul (continuous_gw a).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' hs]
  refine ae_of_all _ fun x hx => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gw_pos a x)]
  have h1 : |g x| * |y x| ≤ (g x ^ 2 + y x ^ 2) / 2 := by
    have := two_mul_le_add_sq |g x| |y x|
    rw [sq_abs, sq_abs] at this
    linarith
  have h2 := hgG x hx
  have hg0 := gw_pos a x
  show |g x| * |y x| * gw a x ≤ (G x * gw a x + y x ^ 2 * gw a x) / 2
  have h3 : |g x| * |y x| * gw a x ≤ (g x ^ 2 + y x ^ 2) / 2 * gw a x :=
    mul_le_mul_of_nonneg_right h1 hg0.le
  have h4 : (g x ^ 2 + y x ^ 2) / 2 * gw a x ≤ (G x + y x ^ 2) / 2 * gw a x :=
    mul_le_mul_of_nonneg_right (by linarith) hg0.le
  linarith

/-- `gauss_ibp_halfline` with the integrability of `F'Gm` in place of the growth of `F'`. -/
theorem gauss_ibp_halfline_int {a : ℝ} (ha : 0 < a) {F F' G G' : ℝ → ℝ}
    (hF : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F (F' x) x)
    (hG : ∀ x ∈ Ici (0 : ℝ), HasDerivAt G (G' x) x)
    (hF'c : ContinuousOn F' (Ici 0)) (hG'c : ContinuousOn G' (Ici 0))
    (pF : PolyGrowth F) (iFG : IntegrableOn (fun x => F' x * G x * gw a x) (Ioi 0))
    (pG : PolyGrowth G) (pG' : PolyGrowth G')
    (h0 : F 0 * G 0 = 0) :
    ∫ x in Ioi 0, F' x * G x * gw a x = -∫ x in Ioi 0, F x * (G' x - a * x * G x) * gw a x := by
  have hFc : ContinuousOn F (Ici 0) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Ici 0) := fun x hx => (hG x hx).continuousAt.continuousWithinAt
  have hu : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun x => G x * gw a x) ((G' x - a * x * G x) * gw a x) x := by
    intro x hx
    have h := (hG x (Ioi_subset_Ici_self hx)).mul (hasDerivAt_gw a x)
    convert h using 1
    ring
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (F' x) x := fun x hx => hF x (Ioi_subset_Ici_self hx)
  have i1 : IntegrableOn ((fun x => G x * gw a x) * F') (Ioi 0) := by
    refine iFG.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have i2 : IntegrableOn ((fun x => (G' x - a * x * G x) * gw a x) * F) (Ioi 0) := by
    refine (((pG'.sub (((PolyGrowth.const a).mul PolyGrowth.id').mul pG)).mul pF).integrableOn ha
      ((hG'c.sub ((continuousOn_const.mul continuousOn_id).mul hGc)).mul hFc)).congr_fun
      (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]
    ring
  have hz : Tendsto ((fun x => G x * gw a x) * F) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt ((fun x => G x * gw a x) * F) 0 :=
      ((hG 0 (mem_Ici.mpr le_rfl)).continuousAt.mul (continuous_gw a).continuousAt).mul
        (hF 0 (mem_Ici.mpr le_rfl)).continuousAt
    have hval : ((fun x => G x * gw a x) * F) 0 = 0 := by
      simp only [Pi.mul_apply]
      calc G 0 * gw a 0 * F 0 = gw a 0 * (F 0 * G 0) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have h : Tendsto ((fun x => G x * gw a x) * F) (𝓝[>] 0)
        (𝓝 (((fun x => G x * gw a x) * F) 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hval] at h
  have hi : Tendsto ((fun x => G x * gw a x) * F) atTop (𝓝 0) := by
    refine ((pG.mul pF).tendsto_mul_gw ha).congr' (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]
    ring
  have key := integral_Ioi_mul_deriv_eq_deriv_mul hu hv i1 i2 hz hi
  have e1 : ∫ x in Ioi 0, F' x * G x * gw a x = ∫ x in Ioi 0, G x * gw a x * F' x := by
    congr 1; ext x; ring
  have e2 : ∫ x in Ioi 0, F x * (G' x - a * x * G x) * gw a x =
      ∫ x in Ioi 0, (G' x - a * x * G x) * gw a x * F x := by
    congr 1; ext x; ring
  rw [e1, e2, key]
  ring

/-- `energy_identity_one` with the integrability of `y''ym` in place of the growth of `y''`. -/
theorem energy_identity_one_int {a : ℝ} (ha : 0 < a) (d : ℝ) {y y1 y2 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (i2 : IntegrableOn (fun x => y2 x * y x * gw a x) (Ioi 0)) (hneu : y1 0 = 0) :
    ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * y x * gw a x =
      d * (∫ x in Ioi 0, y1 x ^ 2 * gw a x) +
        (1 - d) * (a / 2) * ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
    ((px.mul p1).mul p0).integrableOn ha ((cx.mul hc1).mul hc0)
  have i11 : IntegrableOn (fun x => y1 x ^ 2 * gw a x) (Ioi 0) :=
    (p1.pow 2).integrableOn ha (hc1.pow 2)
  have iyy : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) :=
    (p0.pow 2).integrableOn ha (hc0.pow 2)
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  -- `∫y''ym = -‖y'‖² + a∫xyy'm`
  have hA : ∫ x in Ioi 0, y2 x * y x * gw a x =
      -((∫ x in Ioi 0, y1 x ^ 2 * gw a x) + (-a) * ∫ x in Ioi 0, x * y1 x * y x * gw a x) := by
    have h := gauss_ibp_halfline_int ha h2 h1 hc2 hc1 p1 i2 p0 p1 (by rw [hneu, zero_mul])
    have e : ∀ x, y1 x * (y1 x - a * x * y x) * gw a x =
        1 * (y1 x ^ 2 * gw a x) + (-a) * (x * y1 x * y x * gw a x) := fun x => by ring
    simp only [e] at h
    rw [setIntegral_lin2 i11 ix, one_mul] at h
    exact h
  have hB := moment_identity_one ha h1 hc1 p0 p1
  have hL : ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * y x * gw a x =
      -d * (∫ x in Ioi 0, y2 x * y x * gw a x) + a * ∫ x in Ioi 0, x * y1 x * y x * gw a x := by
    have e : ∀ x, (-d * y2 x + a * x * y1 x) * y x * gw a x =
        -d * (y2 x * y x * gw a x) + a * (x * y1 x * y x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 i2 ix _ _
  have hR : ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x =
      a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) + (-1) * ∫ x in Ioi 0, y x ^ 2 * gw a x := by
    have e : ∀ x, y x ^ 2 * (a * x ^ 2 - 1) * gw a x =
        a * (x ^ 2 * y x ^ 2 * gw a x) + (-1) * (y x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 ixx iyy _ _
  rw [hL, hR]
  linear_combination (-d) * hA + ((1 - d) * (a / 2)) * hB

/-- `energy_identity_sq` with the integrability of `y''x²ym` in place of the growth of `y''`. -/
theorem energy_identity_sq_int {a : ℝ} (ha : 0 < a) (d : ℝ) {y y1 y2 : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (i2x : IntegrableOn (fun x => y2 x * (x ^ 2 * y x) * gw a x) (Ioi 0)) :
    ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
      d * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) - d * (∫ x in Ioi 0, y x ^ 2 * gw a x) +
        d * a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
        (1 - d) * a * (a / 2 * (∫ x in Ioi 0, x ^ 4 * y x ^ 2 * gw a x) -
          3 / 2 * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
    ((px.mul p1).mul p0).integrableOn ha ((cx.mul hc1).mul hc0)
  have ix3 : IntegrableOn (fun x => x ^ 3 * y1 x * y x * gw a x) (Ioi 0) :=
    (((px.pow 3).mul p1).mul p0).integrableOn ha (((cx.pow 3).mul hc1).mul hc0)
  have ixx11 : IntegrableOn (fun x => x ^ 2 * y1 x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p1.pow 2)).integrableOn ha ((cx.pow 2).mul (hc1.pow 2))
  -- `∫y''x²ym = -2∫xyy'm - ‖xy'‖² + a∫x³yy'm`
  have hD : ∫ x in Ioi 0, y2 x * (x ^ 2 * y x) * gw a x =
      -(2 * (∫ x in Ioi 0, x * y1 x * y x * gw a x) +
        1 * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) +
        (-a) * ∫ x in Ioi 0, x ^ 3 * y1 x * y x * gw a x) := by
    have hGd : ∀ x ∈ Ici (0 : ℝ),
        HasDerivAt (fun x => x ^ 2 * y x) (2 * x * y x + x ^ 2 * y1 x) x := by
      intro x hx
      convert (hasDerivAt_pow 2 x).mul (h1 x hx) using 1
      norm_num
    have pG' : PolyGrowth fun x => 2 * x * y x + x ^ 2 * y1 x :=
      (((PolyGrowth.const 2).mul px).mul p0).add ((px.pow 2).mul p1)
    have cG' : ContinuousOn (fun x => 2 * x * y x + x ^ 2 * y1 x) (Ici 0) :=
      ((continuousOn_const.mul cx).mul hc0).add ((cx.pow 2).mul hc1)
    have h := gauss_ibp_halfline_int ha h2 hGd hc2 cG' p1 i2x ((px.pow 2).mul p0) pG' (by simp)
    have e : ∀ x, y1 x * (2 * x * y x + x ^ 2 * y1 x - a * x * (x ^ 2 * y x)) * gw a x =
        2 * (x * y1 x * y x * gw a x) + 1 * (x ^ 2 * y1 x ^ 2 * gw a x) +
          (-a) * (x ^ 3 * y1 x * y x * gw a x) := fun x => by ring
    simp only [e] at h
    rw [setIntegral_lin3 ix ixx11 ix3] at h
    exact h
  have hB := moment_identity_one ha h1 hc1 p0 p1
  have hC := moment_identity_three ha h1 hc1 p0 p1
  have hL : ∫ x in Ioi 0, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
      -d * (∫ x in Ioi 0, y2 x * (x ^ 2 * y x) * gw a x) +
        a * ∫ x in Ioi 0, x ^ 3 * y1 x * y x * gw a x := by
    have e : ∀ x, (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x =
        -d * (y2 x * (x ^ 2 * y x) * gw a x) + a * (x ^ 3 * y1 x * y x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 i2x ix3 _ _
  rw [hL]
  linear_combination (-d) * hD + d * hB + ((1 - d) * a / 2) * hC

/-- `pairing_identity_one` with the integrability of `y''ym`. -/
lemma pairing_identity_one_int {a : ℝ} (ha : 0 < a) (lam d : ℝ) {y y1 y2 q : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (hcq : ContinuousOn q (Ici 0)) (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (i2 : IntegrableOn (fun x => y2 x * y x * gw a x) (Ioi 0)) (pq : PolyGrowth q) (hneu : y1 0 = 0) :
    ∫ x in Ioi 0, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * y x * gw a x =
      lam * (∫ x in Ioi 0, y x ^ 2 * gw a x) + (d * (∫ x in Ioi 0, y1 x ^ 2 * gw a x) +
        (1 - d) * (a / 2) * ∫ x in Ioi 0, y x ^ 2 * (a * x ^ 2 - 1) * gw a x) +
        ∫ x in Ioi 0, q x * y x * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have iyy : IntegrableOn (fun x => y x ^ 2 * gw a x) (Ioi 0) :=
    (p0.pow 2).integrableOn ha (hc0.pow 2)
  have iop : IntegrableOn (fun x => (-d * y2 x + a * x * y1 x) * y x * gw a x) (Ioi 0) := by
    have ix : IntegrableOn (fun x => x * y1 x * y x * gw a x) (Ioi 0) :=
      ((PolyGrowth.id'.mul p1).mul p0).integrableOn ha ((continuousOn_id.mul hc1).mul hc0)
    refine IntegrableOn.congr_fun ((i2.const_mul (-d)).add (ix.const_mul a)) (fun x _ => ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have iq : IntegrableOn (fun x => q x * y x * gw a x) (Ioi 0) :=
    (pq.mul p0).integrableOn ha (hcq.mul hc0)
  have e : ∀ x, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * y x * gw a x =
      lam * (y x ^ 2 * gw a x) + 1 * ((-d * y2 x + a * x * y1 x) * y x * gw a x) +
        1 * (q x * y x * gw a x) := fun x => by ring
  simp only [e]
  rw [setIntegral_lin3 iyy iop iq, energy_identity_one_int ha d h1 h2 hc2 p0 p1 i2 hneu]
  ring

/-- `pairing_identity_sq` with the integrability of `y''x²ym`. -/
lemma pairing_identity_sq_int {a : ℝ} (ha : 0 < a) (lam d : ℝ) {y y1 y2 q : ℝ → ℝ}
    (h1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y (y1 x) x)
    (h2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt y1 (y2 x) x) (hc2 : ContinuousOn y2 (Ici 0))
    (hcq : ContinuousOn q (Ici 0)) (p0 : PolyGrowth y) (p1 : PolyGrowth y1)
    (i2x : IntegrableOn (fun x => y2 x * (x ^ 2 * y x) * gw a x) (Ioi 0))
    (pq : PolyGrowth q) :
    ∫ x in Ioi 0, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * (x ^ 2 * y x) * gw a x =
      lam * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
        (d * (∫ x in Ioi 0, x ^ 2 * y1 x ^ 2 * gw a x) - d * (∫ x in Ioi 0, y x ^ 2 * gw a x) +
          d * a * (∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x) +
          (1 - d) * a * (a / 2 * (∫ x in Ioi 0, x ^ 4 * y x ^ 2 * gw a x) -
            3 / 2 * ∫ x in Ioi 0, x ^ 2 * y x ^ 2 * gw a x)) +
        ∫ x in Ioi 0, x ^ 2 * q x * y x * gw a x := by
  have hc0 : ContinuousOn y (Ici 0) := fun x hx => (h1 x hx).continuousAt.continuousWithinAt
  have hc1 : ContinuousOn y1 (Ici 0) := fun x hx => (h2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have ixx : IntegrableOn (fun x => x ^ 2 * y x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (p0.pow 2)).integrableOn ha ((cx.pow 2).mul (hc0.pow 2))
  have iop : IntegrableOn (fun x => (-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x)
      (Ioi 0) := by
    have ix3 : IntegrableOn (fun x => x ^ 3 * y1 x * y x * gw a x) (Ioi 0) :=
      (((px.pow 3).mul p1).mul p0).integrableOn ha (((cx.pow 3).mul hc1).mul hc0)
    refine IntegrableOn.congr_fun ((i2x.const_mul (-d)).add (ix3.const_mul a)) (fun x _ => ?_)
      measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have iq : IntegrableOn (fun x => x ^ 2 * q x * y x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pq).mul p0).integrableOn ha (((cx.pow 2).mul hcq).mul hc0)
  have e : ∀ x, (lam * y x - (d * y2 x - a * x * y1 x) + q x) * (x ^ 2 * y x) * gw a x =
      lam * (x ^ 2 * y x ^ 2 * gw a x) +
        1 * ((-d * y2 x + a * x * y1 x) * (x ^ 2 * y x) * gw a x) +
        1 * (x ^ 2 * q x * y x * gw a x) := fun x => by ring
  simp only [e]
  rw [setIntegral_lin3 ixx iop iq, energy_identity_sq_int ha d h1 h2 hc2 p0 p1 i2x]
  ring

/-- **`(uc8:en1)` for `g ∈ X²`**: `energy_estimate_one` with `‖g‖_{X²} < ∞` in place of the
polynomial growth of `Y''` (`ν > 0`). -/
theorem energy_estimate_one_int {a ν lam μ ρ R : ℝ} (ha : 0 < a) (hν0 : 0 < ν) (hν1 : ν ≤ 1) (hμ : 0 ≤ μ)
    (hmargin : (1 - ν) * (a / 2) + μ + ρ ≤ 3 / 4 * lam)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv) (hneu : u1 0 = 0) (hnev : v1 0 = 0)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hg : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0))
    (hreact : -(ρ * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, (Qu x * u x + Qv x * v x) * gw a x) :
    lam / 4 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * (∫ x in Ioi 0, u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, v1 x ^ 2 * gw a x ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
        √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R := by
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  -- the right-hand sides as continuous functions of polynomial growth
  have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x)
      (Ici 0) :=
    (((continuousOn_const.mul hcu).sub ((continuousOn_const.mul hcu2).sub
      ((continuousOn_const.mul cx).mul hcu1))).sub (continuousOn_const.mul hcu)).add hcQu
  have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x) (Ici 0) :=
    ((continuousOn_const.mul hcv).sub (hcv2.sub ((continuousOn_const.mul cx).mul hcv1))).add hcQv
  -- integrability
  have iuu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha (hcu.pow 2)
  have ivv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    (pv.pow 2).integrableOn ha (hcv.pow 2)
  have iuxx : IntegrableOn (fun x => x ^ 2 * u x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pu.pow 2)).integrableOn ha ((cx.pow 2).mul (hcu.pow 2))
  have iQu : IntegrableOn (fun x => Qu x * u x * gw a x) (Ioi 0) :=
    (pQu.mul pu).integrableOn ha (hcQu.mul hcu)
  have iQv : IntegrableOn (fun x => Qv x * v x * gw a x) (Ioi 0) :=
    (pQv.mul pv).integrableOn ha (hcQv.mul hcv)
  have mGu : AEStronglyMeasurable gu (volume.restrict (Ioi 0)) := by
    refine ((cGu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => hequ x hx
  have mGv : AEStronglyMeasurable gv (volume.restrict (Ioi 0)) := by
    refine ((cGv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => heqv x hx
  have mu : AEStronglyMeasurable u (volume.restrict (Ioi 0)) :=
    (hcu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have mv : AEStronglyMeasurable v (volume.restrict (Ioi 0)) :=
    (hcv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have igu : IntegrableOn (fun x => gu x * u x * gw a x) (Ioi 0) :=
    integrableOn_mul_of_sq_gw measurableSet_Ioi mGu mu hg iuu
      (fun x _ => by nlinarith [sq_nonneg (gv x)])
  have igv : IntegrableOn (fun x => gv x * v x * gw a x) (Ioi 0) :=
    integrableOn_mul_of_sq_gw measurableSet_Ioi mGv mv hg ivv
      (fun x _ => by nlinarith [sq_nonneg (gu x)])
  have igg : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) := hg
  have iYY : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((pu.pow 2).add (pv.pow 2)).integrableOn ha ((hcu.pow 2).add (hcv.pow 2))
  have igY : IntegrableOn (fun x => (gu x * u x + gv x * v x) * gw a x) (Ioi 0) := by
    refine IntegrableOn.congr_fun (igu.add igv) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  -- the second derivatives, from the equations
  have ixu : IntegrableOn (fun x => x * u1 x * u x * gw a x) (Ioi 0) :=
    ((px.mul pu1).mul pu).integrableOn ha ((cx.mul hcu1).mul hcu)
  have ixv : IntegrableOn (fun x => x * v1 x * v x * gw a x) (Ioi 0) :=
    ((px.mul pv1).mul pv).integrableOn ha ((cx.mul hcv1).mul hcv)
  have i2u : IntegrableOn (fun x => u2 x * u x * gw a x) (Ioi 0) := by
    have h := (((((iuu.const_mul lam).add (ixu.const_mul a)).sub (iuu.const_mul μ)).add
      iQu).sub igu).const_mul ν⁻¹
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← hequ x hx]
    field_simp
    ring
  have i2v : IntegrableOn (fun x => v2 x * v x * gw a x) (Ioi 0) := by
    have h := (((ivv.const_mul lam).add (ixv.const_mul a)).add iQv).sub igv
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← heqv x hx]
    ring
  -- Cauchy–Schwarz
  have hcs := pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) igg iYY igY
  -- the pairing, component by component
  have Pu := pairing_identity_one_int ha lam ν (q := fun x => -μ * u x + Qu x) hu1 hu2 hcu2
    ((continuousOn_const.mul hcu).add hcQu)
    pu pu1 i2u (((PolyGrowth.const (-μ)).mul pu).add pQu) hneu
  have Pv := pairing_identity_one_int ha lam 1 hv1 hv2 hcv2 hcQv pv pv1 i2v pQv hnev
  have Gu : ∫ x in Ioi 0, gu x * u x * gw a x =
      ∫ x in Ioi 0, (lam * u x - (ν * u2 x - a * x * u1 x) + (-μ * u x + Qu x)) * u x *
        gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← hequ x hx]
    ring
  have Gv : ∫ x in Ioi 0, gv x * v x * gw a x =
      ∫ x in Ioi 0, (lam * v x - (1 * v2 x - a * x * v1 x) + Qv x) * v x * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← heqv x hx]
    ring
  have hsplit : ∫ x in Ioi 0, (gu x * u x + gv x * v x) * gw a x =
      (∫ x in Ioi 0, gu x * u x * gw a x) + ∫ x in Ioi 0, gv x * v x * gw a x := by
    have e : ∀ x, (gu x * u x + gv x * v x) * gw a x =
        1 * (gu x * u x * gw a x) + 1 * (gv x * v x * gw a x) := fun x => by ring
    simp only [e]
    rw [setIntegral_lin2 igu igv]
    ring
  have hqu : ∫ x in Ioi 0, (-μ * u x + Qu x) * u x * gw a x =
      -μ * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, Qu x * u x * gw a x := by
    have e : ∀ x, (-μ * u x + Qu x) * u x * gw a x =
        -μ * (u x ^ 2 * gw a x) + 1 * (Qu x * u x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu iQu _ _
  have hQ : ∫ x in Ioi 0, (Qu x * u x + Qv x * v x) * gw a x =
      1 * (∫ x in Ioi 0, Qu x * u x * gw a x) + 1 * ∫ x in Ioi 0, Qv x * v x * gw a x := by
    have e : ∀ x, (Qu x * u x + Qv x * v x) * gw a x =
        1 * (Qu x * u x * gw a x) + 1 * (Qv x * v x * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iQu iQv _ _
  have hYY : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have e : ∀ x, (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (u x ^ 2 * gw a x) + 1 * (v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu ivv _ _
  have hKu : ∫ x in Ioi 0, u x ^ 2 * (a * x ^ 2 - 1) * gw a x =
      a * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) + (-1) * ∫ x in Ioi 0, u x ^ 2 * gw a x := by
    have e : ∀ x, u x ^ 2 * (a * x ^ 2 - 1) * gw a x =
        a * (x ^ 2 * u x ^ 2 * gw a x) + (-1) * (u x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx iuu _ _
  -- signs
  have nuu : 0 ≤ ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nvv : 0 ≤ ∫ x in Ioi 0, v x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nuxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  set S := √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
    √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) with hS
  rw [Pu, hqu] at Gu
  rw [Pv] at Gv
  rw [hsplit, Gu, Gv, hKu] at hcs
  rw [hQ, hYY] at hreact
  rw [hYY]
  have hc1 : 0 ≤ (1 - ν) * (a / 2) * (a * ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) :=
    mul_nonneg (mul_nonneg (by linarith) (by positivity)) (mul_nonneg ha.le nuxx)
  have hc2 : lam / 4 * (∫ x in Ioi 0, u x ^ 2 * gw a x) ≤
      (lam - μ - (1 - ν) * (a / 2) - ρ) * ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    mul_le_mul_of_nonneg_right (by linarith) nuu
  have hc3 : lam / 4 * (∫ x in Ioi 0, v x ^ 2 * gw a x) ≤
      (lam - ρ) * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have : 0 ≤ (1 - ν) * (a / 2) := mul_nonneg (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_right (by linarith) nvv
  linarith

/-- **`(uc8:en2)` for `xg ∈ X²`**: `energy_estimate_sq` with `‖xg‖_{X²} < ∞` in place of the
polynomial growth of `Y''` (`ν > 0`). -/
theorem energy_estimate_sq_int {a ν lam μ ρ R : ℝ} (ha : 0 < a) (hνpos : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : 0 ≤ μ) (hmargin : 3 / 2 * (1 - ν) * a + μ + ρ ≤ 3 / 4 * lam)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hg2 : IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0))
    (hreact : -(ρ * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x) :
    lam / 4 * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * (∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) +
        ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x ≤
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + R := by
  have hν0 : 0 ≤ ν := hνpos.le
  have hcu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have hcu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have hcv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  have px := PolyGrowth.id'
  have cx : ContinuousOn (fun x : ℝ => x) (Ici 0) := continuousOn_id
  have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x)
      (Ici 0) :=
    (((continuousOn_const.mul hcu).sub ((continuousOn_const.mul hcu2).sub
      ((continuousOn_const.mul cx).mul hcu1))).sub (continuousOn_const.mul hcu)).add hcQu
  have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) + Qv x) (Ici 0) :=
    ((continuousOn_const.mul hcv).sub (hcv2.sub ((continuousOn_const.mul cx).mul hcv1))).add hcQv
  -- integrability
  have iuu : IntegrableOn (fun x => u x ^ 2 * gw a x) (Ioi 0) :=
    (pu.pow 2).integrableOn ha (hcu.pow 2)
  have ivv : IntegrableOn (fun x => v x ^ 2 * gw a x) (Ioi 0) :=
    (pv.pow 2).integrableOn ha (hcv.pow 2)
  have iuxx : IntegrableOn (fun x => x ^ 2 * u x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pu.pow 2)).integrableOn ha ((cx.pow 2).mul (hcu.pow 2))
  have ivxx : IntegrableOn (fun x => x ^ 2 * v x ^ 2 * gw a x) (Ioi 0) :=
    ((px.pow 2).mul (pv.pow 2)).integrableOn ha ((cx.pow 2).mul (hcv.pow 2))
  have iQu : IntegrableOn (fun x => x ^ 2 * Qu x * u x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pQu).mul pu).integrableOn ha (((cx.pow 2).mul hcQu).mul hcu)
  have iQv : IntegrableOn (fun x => x ^ 2 * Qv x * v x * gw a x) (Ioi 0) :=
    (((px.pow 2).mul pQv).mul pv).integrableOn ha (((cx.pow 2).mul hcQv).mul hcv)
  have mGu : AEStronglyMeasurable gu (volume.restrict (Ioi 0)) := by
    refine ((cGu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => hequ x hx
  have mGv : AEStronglyMeasurable gv (volume.restrict (Ioi 0)) := by
    refine ((cGv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => heqv x hx
  have mxu : AEStronglyMeasurable (fun x => x * u x) (volume.restrict (Ioi 0)) :=
    ((cx.mul hcu).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have mxv : AEStronglyMeasurable (fun x => x * v x) (volume.restrict (Ioi 0)) :=
    ((cx.mul hcv).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have mxgu : AEStronglyMeasurable (fun x => x * gu x) (volume.restrict (Ioi 0)) :=
    continuous_id.aestronglyMeasurable.mul mGu
  have mxgv : AEStronglyMeasurable (fun x => x * gv x) (volume.restrict (Ioi 0)) :=
    continuous_id.aestronglyMeasurable.mul mGv
  have ixu2 : IntegrableOn (fun x => (x * u x) ^ 2 * gw a x) (Ioi 0) :=
    ((px.mul pu).pow 2).integrableOn ha ((cx.mul hcu).pow 2)
  have ixv2 : IntegrableOn (fun x => (x * v x) ^ 2 * gw a x) (Ioi 0) :=
    ((px.mul pv).pow 2).integrableOn ha ((cx.mul hcv).pow 2)
  have igu : IntegrableOn (fun x => gu x * (x ^ 2 * u x) * gw a x) (Ioi 0) := by
    have h := integrableOn_mul_of_sq_gw measurableSet_Ioi mxgu mxu hg2 ixu2
      (fun x _ => by nlinarith [sq_nonneg (x * gv x)])
    exact h.congr_fun (fun x _ => by ring) measurableSet_Ioi
  have igv : IntegrableOn (fun x => gv x * (x ^ 2 * v x) * gw a x) (Ioi 0) := by
    have h := integrableOn_mul_of_sq_gw measurableSet_Ioi mxgv mxv hg2 ixv2
      (fun x _ => by nlinarith [sq_nonneg (x * gu x)])
    exact h.congr_fun (fun x _ => by ring) measurableSet_Ioi
  have igg : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * (x ^ 2 * gw a x)) (Ioi 0) :=
    hg2.congr_fun (fun x _ => by ring) measurableSet_Ioi
  have iYY : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * (x ^ 2 * gw a x)) (Ioi 0) := by
    have h := (((pu.pow 2).add (pv.pow 2)).mul (px.pow 2)).integrableOn ha
      (((hcu.pow 2).add (hcv.pow 2)).mul (cx.pow 2))
    exact h.congr_fun (fun x _ => mul_assoc _ _ _) measurableSet_Ioi
  have igY : IntegrableOn (fun x => (gu x * u x + gv x * v x) * (x ^ 2 * gw a x)) (Ioi 0) := by
    refine IntegrableOn.congr_fun (igu.add igv) (fun x _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  -- the second derivatives, from the equations
  have ix3u : IntegrableOn (fun x => x ^ 3 * u1 x * u x * gw a x) (Ioi 0) :=
    (((px.pow 3).mul pu1).mul pu).integrableOn ha (((cx.pow 3).mul hcu1).mul hcu)
  have ix3v : IntegrableOn (fun x => x ^ 3 * v1 x * v x * gw a x) (Ioi 0) :=
    (((px.pow 3).mul pv1).mul pv).integrableOn ha (((cx.pow 3).mul hcv1).mul hcv)
  have i2xu : IntegrableOn (fun x => u2 x * (x ^ 2 * u x) * gw a x) (Ioi 0) := by
    have h := (((((iuxx.const_mul lam).add (ix3u.const_mul a)).sub (iuxx.const_mul μ)).add
      iQu).sub igu).const_mul ν⁻¹
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← hequ x hx]
    field_simp
    ring
  have i2xv : IntegrableOn (fun x => v2 x * (x ^ 2 * v x) * gw a x) (Ioi 0) := by
    have h := (((ivxx.const_mul lam).add (ix3v.const_mul a)).add iQv).sub igv
    refine IntegrableOn.congr_fun h (fun x hx => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← heqv x hx]
    ring
  -- Cauchy–Schwarz with the weight `x²m`
  have hcs := pair_cs measurableSet_Ioi (fun x _ => mul_nonneg (sq_nonneg x) (gw_pos a x).le)
    igg iYY igY
  have r1 : ∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * (x ^ 2 * gw a x) =
      ∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x := by
    congr 1; ext x; ring
  have r2 : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * (x ^ 2 * gw a x) =
      ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x := by
    congr 1; ext x; ring
  rw [r1, r2] at hcs
  -- the pairing, component by component
  have Pu := pairing_identity_sq_int ha lam ν (q := fun x => -μ * u x + Qu x) hu1 hu2 hcu2
    ((continuousOn_const.mul hcu).add hcQu)
    pu pu1 i2xu (((PolyGrowth.const (-μ)).mul pu).add pQu)
  have Pv := pairing_identity_sq_int ha lam 1 hv1 hv2 hcv2 hcQv pv pv1 i2xv pQv
  have Gu : ∫ x in Ioi 0, gu x * (x ^ 2 * u x) * gw a x =
      ∫ x in Ioi 0, (lam * u x - (ν * u2 x - a * x * u1 x) + (-μ * u x + Qu x)) *
        (x ^ 2 * u x) * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← hequ x hx]
    ring
  have Gv : ∫ x in Ioi 0, gv x * (x ^ 2 * v x) * gw a x =
      ∫ x in Ioi 0, (lam * v x - (1 * v2 x - a * x * v1 x) + Qv x) * (x ^ 2 * v x) *
        gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [← heqv x hx]
    ring
  have hsplit : ∫ x in Ioi 0, (gu x * u x + gv x * v x) * (x ^ 2 * gw a x) =
      (∫ x in Ioi 0, gu x * (x ^ 2 * u x) * gw a x) +
        ∫ x in Ioi 0, gv x * (x ^ 2 * v x) * gw a x := by
    have e : ∀ x, (gu x * u x + gv x * v x) * (x ^ 2 * gw a x) =
        1 * (gu x * (x ^ 2 * u x) * gw a x) + 1 * (gv x * (x ^ 2 * v x) * gw a x) :=
      fun x => by ring
    simp only [e]
    rw [setIntegral_lin2 igu igv]
    ring
  have hqu : ∫ x in Ioi 0, x ^ 2 * (-μ * u x + Qu x) * u x * gw a x =
      -μ * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * Qu x * u x * gw a x := by
    have e : ∀ x, x ^ 2 * (-μ * u x + Qu x) * u x * gw a x =
        -μ * (x ^ 2 * u x ^ 2 * gw a x) + 1 * (x ^ 2 * Qu x * u x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx iQu _ _
  have hQ : ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x =
      1 * (∫ x in Ioi 0, x ^ 2 * Qu x * u x * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * Qv x * v x * gw a x := by
    have e : ∀ x, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x =
        1 * (x ^ 2 * Qu x * u x * gw a x) + 1 * (x ^ 2 * Qv x * v x * gw a x) :=
      fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iQu iQv _ _
  have hYx : ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x) +
        1 * ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x := by
    have e : ∀ x, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (x ^ 2 * u x ^ 2 * gw a x) + 1 * (x ^ 2 * v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuxx ivxx _ _
  have hYY : ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x =
      1 * (∫ x in Ioi 0, u x ^ 2 * gw a x) + 1 * ∫ x in Ioi 0, v x ^ 2 * gw a x := by
    have e : ∀ x, (u x ^ 2 + v x ^ 2) * gw a x =
        1 * (u x ^ 2 * gw a x) + 1 * (v x ^ 2 * gw a x) := fun x => by ring
    simp only [e]
    exact setIntegral_lin2 iuu ivv _ _
  -- signs
  have nuu : 0 ≤ ∫ x in Ioi 0, u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have nuxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nvxx : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nux4 : 0 ≤ ∫ x in Ioi 0, x ^ 4 * u x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (gw_pos a x).le
  set S := √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
    √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) with hS
  rw [Pu, hqu] at Gu
  rw [Pv] at Gv
  rw [hsplit, Gu, Gv] at hcs
  rw [hQ, hYx] at hreact
  rw [hYx, hYY]
  set Iuu := ∫ x in Ioi 0, u x ^ 2 * gw a x
  set Iuxx := ∫ x in Ioi 0, x ^ 2 * u x ^ 2 * gw a x
  set Ivxx := ∫ x in Ioi 0, x ^ 2 * v x ^ 2 * gw a x
  set Iux4 := ∫ x in Ioi 0, x ^ 4 * u x ^ 2 * gw a x
  have hc1 : 0 ≤ ν * a * Iuxx := mul_nonneg (mul_nonneg hν0 ha.le) nuxx
  have hc1' : 0 ≤ 1 * a * Ivxx := mul_nonneg (by linarith) nvxx
  have hc2 : 0 ≤ (1 - ν) * a * (a / 2 * Iux4) :=
    mul_nonneg (mul_nonneg (by linarith) ha.le) (mul_nonneg (by positivity) nux4)
  have hc3 : lam / 4 * Iuxx ≤ (lam - μ - 3 / 2 * (1 - ν) * a - ρ) * Iuxx :=
    mul_le_mul_of_nonneg_right (by linarith) nuxx
  have hc4 : lam / 4 * Ivxx ≤ (lam - ρ) * Ivxx := by
    have : 0 ≤ 3 / 2 * (1 - ν) * a := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ν) ha.le
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) nvxx
  have hc5 : ν * Iuu ≤ 1 * Iuu := mul_le_mul_of_nonneg_right hν1 nuu
  linarith

/-- **`(uc8:Dbound)` for `xg ∈ X²`**: `energy_Dbound` with `‖xg‖_{X²} < ∞` in place of the
polynomial growth of `Y''`. -/
theorem energy_Dbound_int {a ν lam μ ρ R N₁ P Y₀ : ℝ} (ha : 0 < a) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (hμ : 0 ≤ μ) (hmargin : 3 / 2 * (1 - ν) * a + μ + ρ ≤ 3 / 4 * lam) (hlam : 0 < lam)
    (hN₁ : 0 ≤ N₁) (hP : 1 ≤ P) (hY₀ : 0 ≤ Y₀)
    {u u1 u2 v v1 v2 Qu Qv gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (hcQu : ContinuousOn Qu (Ici 0)) (hcQv : ContinuousOn Qv (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1)
    (pQu : PolyGrowth Qu) (pQv : PolyGrowth Qv)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + Qu x = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) + Qv x = gv x)
    (hg2 : IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0))
    (hreact : -(ρ * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
      ∫ x in Ioi 0, x ^ 2 * (Qu x * u x + Qv x * v x) * gw a x)
    (hR : R ≤ N₁ * Y₀ ^ 2 +
      N₁ * P * Y₀ * √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x)) :
    √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      (4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν)) *
        (√(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * Y₀) := by
  have hen2 := energy_estimate_sq_int ha hν0 hν1 hμ hmargin hu1 hu2 hv1 hv2 hcu2 hcv2 hcQu hcQv
    pu pu1 pv pv1 pQu pQv hequ heqv hg2 hreact
  have nX : 0 ≤ ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (gw_pos a x).le
  have nY : 0 ≤ ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (by positivity) (gw_pos a x).le
  have nu1 : 0 ≤ ∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have nv1 : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  set IX := ∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x
  set IY := ∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x
  set IG := ∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x
  set Iu := ∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x
  set Iv := ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x
  have hD2 : √(Iu + Iv) ^ 2 = Iu + Iv := Real.sq_sqrt (by linarith)
  have hX2 : √IX ^ 2 = IX := Real.sq_sqrt nX
  have hY2 : √IY ^ 2 = IY := Real.sq_sqrt nY
  have hνIv : ν * Iv ≤ Iv := mul_le_of_le_one_left nv1 hν1
  apply dilation_bound_scalar hlam hν0 hN₁ hP (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hY₀ _ hR
  rw [hD2, hX2, hY2]
  linarith

end ThermoBlowup
