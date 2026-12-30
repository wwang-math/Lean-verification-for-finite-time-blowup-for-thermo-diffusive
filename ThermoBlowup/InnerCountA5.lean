/-
# Track I, Part A5: Global ODE Solutions, Wronskian, and Green Kernel `RKer`

Glues the four Volterra/Picard pieces from `InnerCountA3` and `InnerCountA4` into global
holomorphic solutions `uMinusH ℓ`, `uPlusH ℓ` of `u'' = (q + ℓ²) u` on `ℝ`, proves their
Wronskian `wronskH ℓ` is constant and satisfies `wronskH 0 = 1`, identifies `uMinusH 0 = uMinus`
and `uPlusH 0 = innerTheta`, constructs the holomorphic Green kernel `RKer ℓ x y`, establishes
sharp global, right-tail, and `Re ℓ ≥ 0` uniform bounds, and proves that `RKer ℓ` represents
the perturbed scalar resolvent `RRes (ℓ²)` for `Re ℓ > 0`.
-/
import ThermoBlowup.InnerCountA1
import ThermoBlowup.InnerCountA2
import ThermoBlowup.InnerCountA3
import ThermoBlowup.InnerCountA4

open scoped ComplexOrder ComplexConjugate InnerProductSpace BoundedContinuousFunction
open Complex (slitPlane)
open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup.InnerCount

/-! ### Three-interval gluing lemma -/

/-- Gluing three functions with matching values and one-sided derivatives at `a < b`. -/
lemma hasDerivAt_glue3 {a b : ℝ} (hab : a < b) {f g h f' g' h' : ℝ → ℂ}
    (hf : ∀ x ≤ a, HasDerivWithinAt f (f' x) (Iic a) x)
    (hg : ∀ x ∈ Icc a b, HasDerivWithinAt g (g' x) (Icc a b) x)
    (hh : ∀ x ≥ b, HasDerivWithinAt h (h' x) (Ici b) x)
    (hva : f a = g a) (hda : f' a = g' a)
    (hvb : g b = h b) (hdb : g' b = h' b) (x : ℝ) :
    HasDerivAt (fun t => if t ≤ a then f t else if t ≤ b then g t else h t)
      (if x ≤ a then f' x else if x ≤ b then g' x else h' x) x := by
  let F : ℝ → ℂ := fun t => if t ≤ a then f t else if t ≤ b then g t else h t
  show HasDerivAt F _ x
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    have hnhds : Iio a ∈ 𝓝 x := isOpen_Iio.mem_nhds hlt
    have hd : HasDerivAt f (f' x) x := (hf x hlt.le).hasDerivAt (Filter.mem_of_superset hnhds Iio_subset_Iic_self)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnhds] with t ht
    simp [F, le_of_lt (mem_Iio.mp ht)]
  · simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt F (f' x) (Iic x) x :=
      (hf x le_rfl).congr (fun t ht => by simp [F, mem_Iic.mp ht]) (by simp [F])
    have hR : HasDerivWithinAt F (f' x) (Ici x) x := by
      have hg' : HasDerivWithinAt g (f' x) (Icc x b) x := by
        rw [hda]; exact hg x ⟨le_rfl, hab.le⟩
      have hnhds : Icc x b ∈ 𝓝[Ici x] x := by
        rw [mem_nhdsWithin]
        exact ⟨Iio b, isOpen_Iio, hab, fun t ⟨ht1, ht2⟩ => ⟨ht2, le_of_lt ht1⟩⟩
      have hgIci : HasDerivWithinAt g (f' x) (Ici x) x := hg'.mono_of_mem_nhdsWithin hnhds
      refine hgIci.congr_of_eventuallyEq ?_ (by simp [F, hva])
      filter_upwards [hnhds] with t ht
      by_cases htx : t ≤ x
      · have heq : t = x := le_antisymm htx ht.1
        simp [F, heq, hva]
      · simp [F, htx, ht.2]
    have hU := hL.union hR
    rw [Iic_union_Ici] at hU
    exact hU.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy x b with hltb | rfl | hgtb
    · simp only [not_le.mpr hgt, hltb.le, ↓reduceIte]
      have hnhds : Ioo a b ∈ 𝓝 x := isOpen_Ioo.mem_nhds ⟨hgt, hltb⟩
      have hd : HasDerivAt g (g' x) x :=
        (hg x ⟨hgt.le, hltb.le⟩).hasDerivAt (Filter.mem_of_superset hnhds Ioo_subset_Icc_self)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with t ht
      simp [F, not_le.mpr ht.1, le_of_lt ht.2]
    · simp only [not_le.mpr hgt, le_rfl, ↓reduceIte]
      have hL : HasDerivWithinAt F (g' x) (Iic x) x := by
        have hnhds : Icc a x ∈ 𝓝[Iic x] x := by
          rw [mem_nhdsWithin]
          exact ⟨Ioi a, isOpen_Ioi, hgt, fun t ⟨ht1, ht2⟩ => ⟨le_of_lt ht1, ht2⟩⟩
        have hgIic : HasDerivWithinAt g (g' x) (Iic x) x :=
          (hg x ⟨hgt.le, le_rfl⟩).mono_of_mem_nhdsWithin hnhds
        refine hgIic.congr_of_eventuallyEq ?_ (by simp [F, not_le.mpr hgt])
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt), self_mem_nhdsWithin] with t ht1 ht2
        simp [F, not_le.mpr (mem_Ioi.mp ht1), mem_Iic.mp ht2]
      have hR : HasDerivWithinAt F (g' x) (Ici x) x := by
        have hh' : HasDerivWithinAt h (g' x) (Ici x) x := by
          rw [hdb]; exact hh x le_rfl
        refine hh'.congr (fun t ht => ?_) (by simp [F, not_le.mpr hgt, hvb])
        by_cases htx : t ≤ x
        · have heq : t = x := le_antisymm htx ht
          simp [F, heq, not_le.mpr hgt, hvb]
        · have hta : ¬ t ≤ a := fun h => htx (le_trans h hgt.le)
          simp [F, hta, htx]
      have hU := hL.union hR
      rw [Iic_union_Ici] at hU
      exact hU.hasDerivAt Filter.univ_mem
    · simp only [not_le.mpr hgt, not_le.mpr hgtb, ↓reduceIte]
      have hnhds : Ioi b ∈ 𝓝 x := isOpen_Ioi.mem_nhds hgtb
      have hd : HasDerivAt h (h' x) x :=
        (hh x hgtb.le).hasDerivAt (Filter.mem_of_superset hnhds Ioi_subset_Ici_self)
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [hnhds] with t ht
      have hta : ¬ t ≤ a := not_le.mpr (lt_trans hab ht)
      simp [F, hta, not_le.mpr (mem_Ioi.mp ht)]

lemma xLeft_le_xRight : xLeft ≤ xRight := xLeft_lt_xRight.le

lemma innerQ_abs_le_half (s : ℝ) (_hs : s ∈ Icc xLeft xRight) : |innerQ s| ≤ 1 / 2 := by
  rw [abs_of_pos (innerQ_pos' s)]; exact innerQ_le_half s

/-- Reflected potential `s ↦ q(xLeft + xRight - s)` for backward propagation across `[xLeft, xRight]`. -/
noncomputable def innerQRev (s : ℝ) : ℝ := innerQ (xLeft + xRight - s)

lemma continuous_innerQRev : Continuous innerQRev :=
  continuous_innerQ.comp (continuous_const.sub continuous_id)

lemma innerQRev_abs_le_half (s : ℝ) (_hs : s ∈ Icc xLeft xRight) : |innerQRev s| ≤ 1 / 2 := by
  unfold innerQRev; rw [abs_of_pos (innerQ_pos' _)]; exact innerQ_le_half _

/-! ### Global solution `uMinusH` -/

/-- Middle propagation of `u_-^ℓ` across `[xLeft, xRight]`. -/
noncomputable def uMinusMid (ℓ : ℂ) (x : ℝ) : ℂ :=
  cmpU xLeft_le_xRight innerQ continuous_innerQ innerQ_abs_le_half
    (fun z => leftU z xLeft) (fun z => leftU' z xLeft) ℓ x

/-- Derivative of `uMinusMid`. -/
noncomputable def uMinusMid' (ℓ : ℂ) (x : ℝ) : ℂ :=
  cmpU' xLeft_le_xRight innerQ continuous_innerQ innerQ_abs_le_half
    (fun z => leftU z xLeft) (fun z => leftU' z xLeft) ℓ x

/-- Right forward propagation of `u_-^ℓ` on `[xRight, ∞)`. -/
noncomputable def uMinusRight (ℓ : ℂ) (x : ℝ) : ℂ :=
  rightFwdU (fun z => uMinusMid z xRight) (fun z => uMinusMid' z xRight) ℓ x

/-- Derivative of `uMinusRight`. -/
noncomputable def uMinusRight' (ℓ : ℂ) (x : ℝ) : ℂ :=
  rightFwdU' (fun z => uMinusMid z xRight) (fun z => uMinusMid' z xRight) ℓ x

/-- Global holomorphic solution `u_-^ℓ(x)` of `u'' = (q + ℓ²) u` on `ℝ`, normalized by
`e^{-ℓ x} u_-^ℓ(x) → 1` as `x → -∞`. -/
noncomputable def uMinusH (ℓ : ℂ) (x : ℝ) : ℂ :=
  if x ≤ xLeft then leftU ℓ x
  else if x ≤ xRight then uMinusMid ℓ x
  else uMinusRight ℓ x

/-- Its `x`-derivative `(u_-^ℓ)'(x)` on `ℝ`. -/
noncomputable def uMinusH' (ℓ : ℂ) (x : ℝ) : ℂ :=
  if x ≤ xLeft then leftU' ℓ x
  else if x ≤ xRight then uMinusMid' ℓ x
  else uMinusRight' ℓ x

lemma uMinusH_eq_leftU (ℓ : ℂ) {x : ℝ} (hx : x ≤ xLeft) : uMinusH ℓ x = leftU ℓ x := by
  simp [uMinusH, hx]

lemma uMinusH'_eq_leftU' (ℓ : ℂ) {x : ℝ} (hx : x ≤ xLeft) : uMinusH' ℓ x = leftU' ℓ x := by
  simp [uMinusH', hx]

lemma uMinusH_eq_mid {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    uMinusH ℓ x = uMinusMid ℓ x := by
  unfold uMinusH
  split_ifs with h1 h2
  · have heq : x = xLeft := le_antisymm h1 hx.1
    subst heq
    exact (cmpU_spec xLeft_le_xRight continuous_innerQ innerQ_abs_le_half
      (fun z => leftU z xLeft) (fun z => leftU' z xLeft) hℓ).1.symm
  · rfl
  · exact (h2 hx.2).elim

lemma uMinusH'_eq_mid {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    uMinusH' ℓ x = uMinusMid' ℓ x := by
  unfold uMinusH'
  split_ifs with h1 h2
  · have heq : x = xLeft := le_antisymm h1 hx.1
    subst heq
    exact (cmpU_spec xLeft_le_xRight continuous_innerQ innerQ_abs_le_half
      (fun z => leftU z xLeft) (fun z => leftU' z xLeft) hℓ).2.1.symm
  · rfl
  · exact (h2 hx.2).elim

lemma uMinusH_eq_right {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    uMinusH ℓ x = uMinusRight ℓ x := by
  unfold uMinusH
  have h1 : ¬ x ≤ xLeft := not_le.mpr (lt_of_lt_of_le xLeft_lt_xRight hx)
  simp only [h1, ↓reduceIte]
  split_ifs with h2
  · have heq : x = xRight := le_antisymm h2 hx
    subst heq
    exact (rightFwdU_spec (fun z => uMinusMid z xRight) (fun z => uMinusMid' z xRight) hℓ).1.symm
  · rfl

lemma uMinusH'_eq_right {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : xRight ≤ x) :
    uMinusH' ℓ x = uMinusRight' ℓ x := by
  unfold uMinusH'
  have h1 : ¬ x ≤ xLeft := not_le.mpr (lt_of_lt_of_le xLeft_lt_xRight hx)
  simp only [h1, ↓reduceIte]
  split_ifs with h2
  · have heq : x = xRight := le_antisymm h2 hx
    subst heq
    exact (rightFwdU_spec (fun z => uMinusMid z xRight) (fun z => uMinusMid' z xRight) hℓ).2.1.symm
  · rfl

theorem uMinusH_spec {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    HasDerivAt (uMinusH ℓ) (uMinusH' ℓ x) x ∧
      HasDerivAt (uMinusH' ℓ) (((innerQ x : ℂ) + ℓ ^ 2) * uMinusH ℓ x) x := by
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hcmp := cmpU_spec xLeft_le_xRight continuous_innerQ innerQ_abs_le_half
    (fun z => leftU z xLeft) (fun z => leftU' z xLeft) (by linarith : ‖ℓ‖ ≤ 1 / 2)
  have hfwd := rightFwdU_spec (fun z => uMinusMid z xRight) (fun z => uMinusMid' z xRight) hℓ
  constructor
  · exact hasDerivAt_glue3 xLeft_lt_xRight
      (fun t ht => (leftU_hasDerivWithinAt hre ht).1)
      (fun t ht => (hcmp.2.2 t ht).1)
      (fun t ht => (hfwd.2.2 t ht).1)
      hcmp.1.symm hcmp.2.1.symm hfwd.1.symm hfwd.2.1.symm x
  · have hd := hasDerivAt_glue3 xLeft_lt_xRight
      (fun t ht => (leftU_hasDerivWithinAt hre ht).2)
      (fun t ht => (hcmp.2.2 t ht).2)
      (fun t ht => (hfwd.2.2 t ht).2)
      hcmp.2.1.symm (by rw [hcmp.1]) hfwd.2.1.symm (by rw [hfwd.1]; rfl) x
    refine hd.congr_deriv ?_
    unfold uMinusH; split_ifs <;> rfl

lemma uMinusH_continuous {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : Continuous (uMinusH ℓ) :=
  continuous_iff_continuousAt.mpr fun x => (uMinusH_spec hℓ x).1.continuousAt

lemma uMinusH'_continuous {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) : Continuous (uMinusH' ℓ) :=
  continuous_iff_continuousAt.mpr fun x => (uMinusH_spec hℓ x).2.continuousAt

lemma uMinusMid_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) (x : ℝ) :
    DifferentiableAt ℂ (fun z => uMinusMid z x) ℓ :=
  cmpU_differentiableAt xLeft_le_xRight continuous_innerQ innerQ_abs_le_half (by linarith)
    (leftU_differentiableAt hℓ xLeft) (leftU'_xLeft_differentiableAt hℓ) x

lemma uMinusMid'_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    DifferentiableAt ℂ (fun z => uMinusMid' z x) ℓ :=
  cmpU'_differentiableAt xLeft_le_xRight continuous_innerQ innerQ_abs_le_half (by linarith)
    (leftU_differentiableAt hℓ xLeft) (leftU'_xLeft_differentiableAt hℓ) hx

lemma uMinusH_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) (x : ℝ) :
    DifferentiableAt ℂ (fun z => uMinusH z x) ℓ := by
  unfold uMinusH
  split_ifs with h1 h2
  · exact leftU_differentiableAt hℓ x
  · exact uMinusMid_differentiableAt hℓ x
  · exact rightFwdU_differentiableAt (by linarith)
      (uMinusMid_differentiableAt hℓ xRight)
      (uMinusMid'_differentiableAt hℓ ⟨xLeft_le_xRight, le_rfl⟩) x

lemma uMinusMid_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    uMinusMid (conj ℓ) x = conj (uMinusMid ℓ x) ∧
      uMinusMid' (conj ℓ) x = conj (uMinusMid' ℓ x) := by
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  exact cmpU_conj xLeft_le_xRight continuous_innerQ innerQ_abs_le_half (by linarith)
    (leftU_conj hre xLeft) (leftU'_conj hre le_rfl) x

private lemma deriv_eq_conj_of_conj {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (heq : ∀ t, g t = conj (f t)) :
    g' = conj f' := by
  have h1 : HasDerivAt (fun t => conj (f t)) g' x :=
    hg.congr_of_eventuallyEq (Eventually.of_forall fun t => (heq t).symm)
  have h2 : HasDerivAt (fun t => conj (f t)) (conj f') x :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hf
  exact h1.unique h2

lemma uMinusH_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    uMinusH (conj ℓ) x = conj (uMinusH ℓ x) ∧
      uMinusH' (conj ℓ) x = conj (uMinusH' ℓ x) := by
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hmid := uMinusMid_conj hℓ
  have hU : ∀ t : ℝ, uMinusH (conj ℓ) t = conj (uMinusH ℓ t) := fun t => by
    unfold uMinusH
    split_ifs with h1 h2
    · exact leftU_conj hre t
    · exact (hmid t).1
    · exact rightFwdU_conj hℓ (hmid xRight).1 (hmid xRight).2 t
  have hℓc : ‖conj ℓ‖ ≤ 1 / 8 := by simpa using hℓ
  exact ⟨hU x, deriv_eq_conj_of_conj (uMinusH_spec hℓ x).1 (uMinusH_spec hℓc x).1 hU⟩

/-! ### Global solution `uPlusH` (even in `ℓ`) -/

/-- Middle backward propagation of `ũ_+^ℓ` across `[xLeft, xRight]`. -/
noncomputable def uPlusMid (ℓ : ℂ) (x : ℝ) : ℂ :=
  cmpU xLeft_le_xRight innerQRev continuous_innerQRev innerQRev_abs_le_half
    (fun z => rightRecU z xRight) (fun z => -rightRecU' z xRight) ℓ (xLeft + xRight - x)

/-- Derivative of `uPlusMid`. -/
noncomputable def uPlusMid' (ℓ : ℂ) (x : ℝ) : ℂ :=
  -cmpU' xLeft_le_xRight innerQRev continuous_innerQRev innerQRev_abs_le_half
    (fun z => rightRecU z xRight) (fun z => -rightRecU' z xRight) ℓ (xLeft + xRight - x)

/-- Left backward propagation of `ũ_+^ℓ` on `(-∞, xLeft]`. -/
noncomputable def uPlusLeft (ℓ : ℂ) (x : ℝ) : ℂ :=
  backU (fun z => uPlusMid z xLeft) (fun z => uPlusMid' z xLeft) ℓ x

/-- Derivative of `uPlusLeft`. -/
noncomputable def uPlusLeft' (ℓ : ℂ) (x : ℝ) : ℂ :=
  backU' (fun z => uPlusMid z xLeft) (fun z => uPlusMid' z xLeft) ℓ x

/-- Global holomorphic, even solution `ũ_+^ℓ(x)` of `u'' = (q + ℓ²) u` on `ℝ`, normalized by
`e^{γ(ℓ) x} ũ_+^ℓ(x) → C₊` as `x → +∞`. -/
noncomputable def uPlusH (ℓ : ℂ) (x : ℝ) : ℂ :=
  if x ≤ xLeft then uPlusLeft ℓ x
  else if x ≤ xRight then uPlusMid ℓ x
  else rightRecU ℓ x

/-- Its `x`-derivative `(ũ_+^ℓ)'(x)` on `ℝ`. -/
noncomputable def uPlusH' (ℓ : ℂ) (x : ℝ) : ℂ :=
  if x ≤ xLeft then uPlusLeft' ℓ x
  else if x ≤ xRight then uPlusMid' ℓ x
  else rightRecU' ℓ x

lemma uPlusMid_spec {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) :
    uPlusMid ℓ xRight = rightRecU ℓ xRight ∧
      uPlusMid' ℓ xRight = rightRecU' ℓ xRight ∧
      ∀ x ∈ Icc xLeft xRight,
        HasDerivWithinAt (uPlusMid ℓ) (uPlusMid' ℓ x) (Icc xLeft xRight) x ∧
        HasDerivWithinAt (uPlusMid' ℓ) (((innerQ x : ℂ) + ℓ ^ 2) * uPlusMid ℓ x) (Icc xLeft xRight) x := by
  have hcmp := cmpU_spec xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half
    (fun z => rightRecU z xRight) (fun z => -rightRecU' z xRight) hℓ
  have hsubR : xLeft + xRight - xRight = xLeft := by ring
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · unfold uPlusMid; rw [hsubR, hcmp.1]
  · unfold uPlusMid'; rw [hsubR, hcmp.2.1, neg_neg]
  · have hmaps : MapsTo (fun t : ℝ => xLeft + xRight - t) (Icc xLeft xRight) (Icc xLeft xRight) := by
      intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hrefl : HasDerivWithinAt (fun t : ℝ => xLeft + xRight - t) (-1) (Icc xLeft xRight) x :=
      ((hasDerivAt_const x (xLeft + xRight)).sub (hasDerivAt_id' x)).hasDerivWithinAt.congr_deriv (by ring)
    have htx : xLeft + xRight - x ∈ Icc xLeft xRight := hmaps hx
    have h1 := HasDerivWithinAt.scomp x (hcmp.2.2 _ htx).1 hrefl hmaps
    have h2 := (HasDerivWithinAt.scomp x (hcmp.2.2 _ htx).2 hrefl hmaps).neg
    constructor
    · refine h1.congr_deriv ?_
      unfold uPlusMid'; simp
    · refine h2.congr_deriv ?_
      have hq : innerQRev (xLeft + xRight - x) = innerQ x := by
        unfold innerQRev; congr 1; ring
      rw [hq]; unfold uPlusMid; simp

lemma uPlusH_eq_left (ℓ : ℂ) {x : ℝ} (hx : x ≤ xLeft) : uPlusH ℓ x = uPlusLeft ℓ x := by
  simp [uPlusH, hx]

lemma uPlusH_eq_mid {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    uPlusH ℓ x = uPlusMid ℓ x := by
  unfold uPlusH
  split_ifs with h1 h2
  · have heq : x = xLeft := le_antisymm h1 hx.1
    subst heq
    exact (backU_spec _ _ hℓ).1
  · rfl
  · exact (h2 hx.2).elim

lemma uPlusH'_eq_mid {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    uPlusH' ℓ x = uPlusMid' ℓ x := by
  unfold uPlusH'
  split_ifs with h1 h2
  · have heq : x = xLeft := le_antisymm h1 hx.1
    subst heq
    exact (backU_spec _ _ hℓ).2.1
  · rfl
  · exact (h2 hx.2).elim

lemma uPlusH_eq_rightRecU {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) {x : ℝ} (hx : xRight ≤ x) :
    uPlusH ℓ x = rightRecU ℓ x := by
  unfold uPlusH
  have h1 : ¬ x ≤ xLeft := not_le.mpr (lt_of_lt_of_le xLeft_lt_xRight hx)
  simp only [h1, ↓reduceIte]
  split_ifs with h2
  · have heq : x = xRight := le_antisymm h2 hx
    subst heq
    exact (uPlusMid_spec hℓ).1
  · rfl

lemma uPlusH'_eq_rightRecU' {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 2) {x : ℝ} (hx : xRight ≤ x) :
    uPlusH' ℓ x = rightRecU' ℓ x := by
  unfold uPlusH'
  have h1 : ¬ x ≤ xLeft := not_le.mpr (lt_of_lt_of_le xLeft_lt_xRight hx)
  simp only [h1, ↓reduceIte]
  split_ifs with h2
  · have heq : x = xRight := le_antisymm h2 hx
    subst heq
    exact (uPlusMid_spec hℓ).2.1
  · rfl

theorem uPlusH_spec {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    HasDerivAt (uPlusH ℓ) (uPlusH' ℓ x) x ∧
      HasDerivAt (uPlusH' ℓ) (((innerQ x : ℂ) + ℓ ^ 2) * uPlusH ℓ x) x := by
  have hback := backU_spec (fun z => uPlusMid z xLeft) (fun z => uPlusMid' z xLeft) hℓ
  have hmid := uPlusMid_spec (by linarith : ‖ℓ‖ ≤ 1 / 2)
  have hrec : ∀ t ≥ xRight,
      HasDerivWithinAt (rightRecU ℓ) (rightRecU' ℓ t) (Ici xRight) t ∧
      HasDerivWithinAt (rightRecU' ℓ) (((innerQ t : ℂ) + ℓ ^ 2) * rightRecU ℓ t) (Ici xRight) t :=
    fun t ht => rightRecU_hasDerivWithinAt (by linarith : ‖ℓ‖ ≤ 1 / 8) ht
  constructor
  · exact hasDerivAt_glue3 xLeft_lt_xRight
      (fun t ht => (hback.2.2 t ht).1)
      (fun t ht => (hmid.2.2 t ht).1)
      (fun t ht => (hrec t ht).1)
      hback.1 hback.2.1 hmid.1 hmid.2.1 x
  · have hd := hasDerivAt_glue3 xLeft_lt_xRight
      (fun t ht => (hback.2.2 t ht).2)
      (fun t ht => (hmid.2.2 t ht).2)
      (fun t ht => (hrec t ht).2)
      hback.2.1 (by rw [hback.1]) hmid.2.1 (by rw [hmid.1]) x
    refine hd.congr_deriv ?_
    unfold uPlusH; split_ifs <;> rfl

lemma uPlusH_continuous {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) : Continuous (uPlusH ℓ) :=
  continuous_iff_continuousAt.mpr fun x => (uPlusH_spec hℓ x).1.continuousAt

lemma uPlusH'_continuous {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) : Continuous (uPlusH' ℓ) :=
  continuous_iff_continuousAt.mpr fun x => (uPlusH_spec hℓ x).2.continuousAt

lemma uPlusMid_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    DifferentiableAt ℂ (fun z => uPlusMid z x) ℓ :=
  cmpU_differentiableAt xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half (by linarith)
    (rightRecU_differentiableAt hℓ xRight) (rightRecU'_xRight_differentiableAt hℓ).neg
    (xLeft + xRight - x)

lemma uPlusMid'_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) {x : ℝ} (hx : x ∈ Icc xLeft xRight) :
    DifferentiableAt ℂ (fun z => uPlusMid' z x) ℓ := by
  have htx : xLeft + xRight - x ∈ Icc xLeft xRight := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  exact (cmpU'_differentiableAt xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half (by linarith)
    (rightRecU_differentiableAt hℓ xRight) (rightRecU'_xRight_differentiableAt hℓ).neg htx).neg

lemma uPlusH_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    DifferentiableAt ℂ (fun z => uPlusH z x) ℓ := by
  unfold uPlusH
  split_ifs with h1 h2
  · exact backU_differentiableAt hℓ
      (uPlusMid_differentiableAt (by linarith) xLeft)
      (uPlusMid'_differentiableAt (by linarith) ⟨le_rfl, xLeft_le_xRight⟩) x
  · exact uPlusMid_differentiableAt (by linarith) x
  · exact rightRecU_differentiableAt (by linarith) x

lemma uPlusMid_even (ℓ : ℂ) (x : ℝ) :
    uPlusMid (-ℓ) x = uPlusMid ℓ x ∧ uPlusMid' (-ℓ) x = uPlusMid' ℓ x := by
  have h := cmpU_even xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half
    (u₀ := fun z => rightRecU z xRight) (v₀ := fun z => -rightRecU' z xRight) (ℓ := ℓ)
    (rightRecU_even ℓ xRight).1 (by rw [(rightRecU_even ℓ xRight).2]) (xLeft + xRight - x)
  exact ⟨h.1, by unfold uPlusMid'; rw [h.2]⟩

lemma uPlusH_even (ℓ : ℂ) (x : ℝ) :
    uPlusH (-ℓ) x = uPlusH ℓ x ∧ uPlusH' (-ℓ) x = uPlusH' ℓ x := by
  have hmid := uPlusMid_even ℓ
  have hleft := backU_even (A := fun z => uPlusMid z xLeft) (B := fun z => uPlusMid' z xLeft)
    (ℓ := ℓ) (hmid xLeft).1 (hmid xLeft).2 x
  have hrec := rightRecU_even ℓ x
  constructor
  · unfold uPlusH; split_ifs <;> [exact hleft.1; exact (hmid x).1; exact hrec.1]
  · unfold uPlusH'; split_ifs <;> [exact hleft.2; exact (hmid x).2; exact hrec.2]

lemma uPlusMid_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) (x : ℝ) :
    uPlusMid (conj ℓ) x = conj (uPlusMid ℓ x) ∧
      uPlusMid' (conj ℓ) x = conj (uPlusMid' ℓ x) := by
  have h := cmpU_conj xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half
    (u₀ := fun z => rightRecU z xRight) (v₀ := fun z => -rightRecU' z xRight) (ℓ := ℓ)
    (by linarith) (rightRecU_conj hℓ xRight)
    (by rw [map_neg, rightRecU'_conj hℓ le_rfl]) (xLeft + xRight - x)
  exact ⟨h.1, by unfold uPlusMid'; rw [h.2, map_neg]⟩

lemma uPlusH_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    uPlusH (conj ℓ) x = conj (uPlusH ℓ x) ∧
      uPlusH' (conj ℓ) x = conj (uPlusH' ℓ x) := by
  have hmid := uPlusMid_conj (by linarith : ‖ℓ‖ ≤ 1 / 8)
  have hleft := backU_conj (A := fun z => uPlusMid z xLeft) (B := fun z => uPlusMid' z xLeft)
    (ℓ := ℓ) hℓ (hmid xLeft).1 (hmid xLeft).2 x
  constructor
  · unfold uPlusH
    split_ifs with h1 h2
    · exact hleft.1
    · exact (hmid x).1
    · exact rightRecU_conj (by linarith) x
  · unfold uPlusH'
    split_ifs with h1 h2
    · exact hleft.2
    · exact (hmid x).2
    · exact rightRecU'_conj (by linarith) (le_of_lt (lt_of_not_ge h2))

/-! ### The Wronskian `wronskH` -/

/-- Wronskian `W(ℓ) = (u_-^ℓ)'(x) ũ_+^ℓ(x) - u_-^ℓ(x) (ũ_+^ℓ)'(x)`, evaluated at `x = xLeft`. -/
noncomputable def wronskH (ℓ : ℂ) : ℂ :=
  leftU' ℓ xLeft * uPlusMid ℓ xLeft - leftU ℓ xLeft * uPlusMid' ℓ xLeft

lemma wronskH_eq_at {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    uMinusH' ℓ x * uPlusH ℓ x - uMinusH ℓ x * uPlusH' ℓ x = wronskH ℓ := by
  let W : ℝ → ℂ := fun t => uMinusH' ℓ t * uPlusH ℓ t - uMinusH ℓ t * uPlusH' ℓ t
  have hW : ∀ t : ℝ, HasDerivAt W 0 t := fun t => by
    have hm := uMinusH_spec (by linarith : ‖ℓ‖ ≤ 1 / 8) t
    have hp := uPlusH_spec hℓ t
    refine ((hm.2.fun_mul hp.1).fun_sub (hm.1.fun_mul hp.2)).congr_deriv ?_
    ring
  have hconst : W x = W xLeft :=
    is_const_of_deriv_eq_zero (fun t => (hW t).differentiableAt) (fun t => (hW t).deriv) x xLeft
  have hL : W xLeft = wronskH ℓ := by
    unfold W wronskH
    rw [uMinusH_eq_leftU ℓ le_rfl, uMinusH'_eq_leftU' ℓ le_rfl,
      uPlusH_eq_mid hℓ ⟨le_rfl, xLeft_le_xRight⟩, uPlusH'_eq_mid hℓ ⟨le_rfl, xLeft_le_xRight⟩]
  rw [← hL]; exact hconst

lemma wronskH_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ < 1 / 32) :
    DifferentiableAt ℂ wronskH ℓ := by
  unfold wronskH
  exact ((leftU'_xLeft_differentiableAt hℓ).fun_mul
    (uPlusMid_differentiableAt (by linarith) xLeft)).fun_sub
    ((leftU_differentiableAt hℓ xLeft).fun_mul
      (uPlusMid'_differentiableAt (by linarith) ⟨le_rfl, xLeft_le_xRight⟩))

lemma wronskH_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 8) :
    wronskH (conj ℓ) = conj (wronskH ℓ) := by
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hmid := uPlusMid_conj hℓ xLeft
  unfold wronskH
  rw [leftU'_conj hre le_rfl, leftU_conj hre xLeft, hmid.1, hmid.2, map_sub, map_mul, map_mul]

/-! ### Identification at `ℓ = 0` -/

lemma tendsto_uMinus'_atBot : Tendsto uMinus' atBot (𝓝 0) := by
  have hup : Tendsto (fun x => 1 - uMinus x * absD x) atBot (𝓝 (1 - 1 * 1)) :=
    tendsto_const_nhds.sub (tendsto_uMinus_atBot.mul tendsto_absD_atBot)
  rw [mul_one, sub_self] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall uMinus'_nonneg) ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  have h1 : 1 ≤ innerTheta x := one_le_innerTheta hx
  have hw := uMinus_wronskian x
  have hu' := uMinus'_nonneg x
  nlinarith

theorem uMinusH_zero (x : ℝ) :
    uMinusH 0 x = (uMinus x : ℂ) ∧ uMinusH' 0 x = (uMinus' x : ℂ) := by
  -- Show `x ↦ (uMinus x : ℂ)` on `Iic xLeft` is the unique fixed point `leftH 0`.
  have huM_bd : ∀ t : Iic xLeft, ‖(uMinus (t : ℝ) : ℂ)‖ ≤ 2 := fun t => by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (uMinus_pos _)]
    have ht0 : (t : ℝ) ≤ 0 := le_trans t.2 xLeft_neg.le
    calc uMinus (t : ℝ) ≤ (absD (t : ℝ))⁻¹ := uMinus_le _
      _ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (half_le_absD ht0)
      _ = 2 := by norm_num
  let uM : Iic xLeft →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t : Iic xLeft => (uMinus (t : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (continuous_uMinus.comp continuous_subtype_val)) 2 huM_bd
  have huM_ext : ∀ t ≤ xLeft, extIic uM t = (uMinus t : ℂ) := fun t ht => by
    rw [extIic_eq uM ht]; rfl
  have hu'_eq : ∀ u ≤ xLeft, (uMinus' u : ℂ) = leftVolJ 0 uM u := by
    intro u hu
    have hq_int : IntegrableOn (fun t : ℝ => innerQ t * uMinus t) (Iic u) volume := by
      have hint : IntegrableOn (fun t : ℝ => (2 * CqLeft) * Real.exp t) (Iic u) volume :=
        (integrableOn_exp_Iic u).const_mul _
      refine hint.mono' (continuous_innerQ.mul continuous_uMinus).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
      have ht0 : t ≤ 0 := le_trans (le_trans ht hu) xLeft_neg.le
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos (innerQ_pos' t) (uMinus_pos t))]
      have h1 := innerQ_le_exp_neg ht0
      have h2 : uMinus t ≤ 2 := by
        calc uMinus t ≤ (absD t)⁻¹ := uMinus_le t
          _ ≤ (1 / 2)⁻¹ := inv_anti₀ (by norm_num) (half_le_absD ht0)
          _ = 2 := by norm_num
      have hq0 := (innerQ_pos' t).le
      have hu0 := (uMinus_pos t).le
      have hCq := CqLeft_pos
      calc innerQ t * uMinus t ≤ (CqLeft * Real.exp t) * 2 :=
            mul_le_mul h1 h2 hu0 (by positivity)
        _ = 2 * CqLeft * Real.exp t := by ring
    have hreal : ∫ t in Iic u, innerQ t * uMinus t = uMinus' u - 0 := by
      have htop := intervalIntegral_tendsto_integral_Iic u hq_int tendsto_id
      have hdiff : Tendsto (fun a => uMinus' u - uMinus' a) atBot (𝓝 (uMinus' u - 0)) :=
        tendsto_const_nhds.sub tendsto_uMinus'_atBot
      have hcongr : ∀ a ≤ u, ∫ t in a..u, innerQ t * uMinus t = uMinus' u - uMinus' a := fun a _ =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_uMinus' t)
          ((continuous_innerQ.mul continuous_uMinus).intervalIntegrable a u)
      exact tendsto_nhds_unique htop (hdiff.congr' (by
        filter_upwards [eventually_le_atBot u] with a ha; exact (hcongr a ha).symm))
    rw [sub_zero] at hreal
    rw [← hreal, leftVolJ_eq_exp_sub]
    have hcast : ((∫ t in Iic u, innerQ t * uMinus t : ℝ) : ℂ) =
        ∫ t in Iic u, ((innerQ t * uMinus t : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hq_int).symm
    rw [hcast]
    refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
    rw [huM_ext t (le_trans ht hu)]
    simp [Complex.ofReal_mul]
  have huM_fp : uM = BoundedContinuousFunction.const (Iic xLeft) (1 : ℂ) + leftVolOp 0 uM := by
    ext ⟨u, hu⟩
    have hre0 : -(1 / 8 : ℝ) ≤ (0 : ℂ).re := by simp
    change (uMinus u : ℂ) = 1 + leftVolOp 0 uM ⟨u, hu⟩
    rw [leftVolOp_apply hre0, ← integral_leftVolJ_eq hre0 uM hu]
    have hcongr : ∫ s in Iic u, leftVolJ 0 uM s = ∫ s in Iic u, (uMinus' s : ℂ) :=
      setIntegral_congr_fun measurableSet_Iic fun s hs => (hu'_eq s (le_trans hs hu)).symm
    rw [hcongr]
    have hu'_int : IntegrableOn uMinus' (Iic u) volume := by
      have hJint := leftVolJ_integrableOn hre0 uM hu
      have hJreal : IntegrableOn (fun s => (uMinus' s : ℂ)) (Iic u) volume :=
        hJint.congr_fun (fun s hs => (hu'_eq s (le_trans hs hu)).symm) measurableSet_Iic
      exact hJreal.re
    have hreal : ∫ s in Iic u, uMinus' s = uMinus u - 1 := by
      have htop := intervalIntegral_tendsto_integral_Iic u hu'_int tendsto_id
      have hdiff : Tendsto (fun a => uMinus u - uMinus a) atBot (𝓝 (uMinus u - 1)) :=
        tendsto_const_nhds.sub tendsto_uMinus_atBot
      have hcongr' : ∀ a ≤ u, ∫ s in a..u, uMinus' s = uMinus u - uMinus a := fun a _ =>
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_uMinus s)
          (continuous_uMinus'.intervalIntegrable a u)
      exact tendsto_nhds_unique htop (hdiff.congr' (by
        filter_upwards [eventually_le_atBot u] with a ha; exact (hcongr' a ha).symm))
    have hcast : ∫ s in Iic u, (uMinus' s : ℂ) = ((∫ s in Iic u, uMinus' s : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hu'_int
    rw [hcast, hreal]; push_cast; ring
  have hre0 : -(1 / 8 : ℝ) ≤ (0 : ℂ).re := by simp
  have huM_eq_leftH : uM = leftH 0 :=
    holoFixedPt_unique (lt_of_le_of_lt (norm_leftVolOp_le hre0) (by norm_num)) huM_fp
  have hvalL : uMinusH 0 xLeft = (uMinus xLeft : ℂ) := by
    rw [uMinusH_eq_leftU 0 le_rfl]
    unfold leftU
    rw [zero_mul, Complex.exp_zero, one_mul, ← huM_eq_leftH, huM_ext xLeft le_rfl]
  have hderL : uMinusH' 0 xLeft = (uMinus' xLeft : ℂ) := by
    rw [uMinusH'_eq_leftU' 0 le_rfl]
    unfold leftU'
    rw [zero_mul, Complex.exp_zero, one_mul, zero_mul, zero_add, ← huM_eq_leftH,
      ← hu'_eq xLeft le_rfl]
  have huniq := ode_unique_on_univ (V := fun t => (innerQ t : ℂ))
    (u := fun t => uMinusH 0 t - (uMinus t : ℂ))
    (u' := fun t => uMinusH' 0 t - (uMinus' t : ℂ))
    (B := 1 / 2) (by norm_num)
    (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' t)]
      exact innerQ_le_half t)
    (fun t => by
      have h1 := (uMinusH_spec (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 8) t).1
      have h2 : HasDerivAt (fun s => (uMinus s : ℂ)) (uMinus' t : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_uMinus t)
      exact h1.sub h2)
    (fun t => by
      have h1 := (uMinusH_spec (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 8) t).2
      have h2 : HasDerivAt (fun s => (uMinus' s : ℂ)) ((innerQ t * uMinus t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_uMinus' t)
      refine (h1.sub h2).congr_deriv ?_
      rw [Complex.ofReal_mul]; ring)
    (c := xLeft) (sub_eq_zero.mpr hvalL) (sub_eq_zero.mpr hderL) x
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

theorem uPlusH_zero (x : ℝ) :
    uPlusH 0 x = (innerTheta x : ℂ) ∧ uPlusH' 0 x = (-absD x : ℂ) := by
  have hCp : 0 < Cplus := Cplus_pos
  have hs2 : 0 < √2 := by positivity
  -- Define `fθ(t) = ϑ(t) e^{t/√2} / C₊` on `[xRight, ∞)` and show it is `rightRecF 0`.
  have hfθ_bd : ∀ t : Ici xRight,
      ‖((innerTheta (t : ℝ) * Real.exp ((t : ℝ) / √2) / Cplus : ℝ) : ℂ)‖ ≤ 1 := fun t => by
    have ht0 : 0 ≤ (t : ℝ) := le_trans (by norm_num [xRight]) t.2
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (mul_pos (innerTheta_pos _) (Real.exp_pos _)) hCp)]
    rw [div_le_one hCp]
    have h := (innerTheta_bounds_pos ht0).2
    have he : Real.exp (-((t : ℝ) / √2)) * Real.exp ((t : ℝ) / √2) = 1 := by
      rw [← Real.exp_add]; simp
    have hep := Real.exp_pos ((t : ℝ) / √2)
    nlinarith
  let fθ : Ici xRight →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t : Ici xRight => ((innerTheta (t : ℝ) * Real.exp ((t : ℝ) / √2) / Cplus : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp
        (((continuous_innerTheta.comp continuous_subtype_val).mul
          (Real.continuous_exp.comp (continuous_subtype_val.div_const √2))).div_const Cplus))
      1 hfθ_bd
  have hfθ_ext : ∀ t ≥ xRight,
      extIci fθ t = ((innerTheta t * Real.exp (t / √2) / Cplus : ℝ) : ℂ) := fun t ht => by
    rw [extIci_eq fθ ht]; rfl
  have hγ0 : gammaL 0 = ((1 / √2 : ℝ) : ℂ) := by rw [gammaL_zero]
  have hγhalf : (1 / 2 : ℝ) ≤ (gammaL 0).re := by
    linarith [gammaL_re_ge (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 8)]
  have hγre : 0 ≤ (gammaL 0).re := by linarith
  -- Identity: `rightRecJ (gammaL 0) fθ u = (e^{u/√2} / C₊) * (|ϑ'(u)| - ϑ(u)/√2)`
  let Jθ : ℝ → ℝ := fun u => Real.exp (u / √2) / Cplus * (absD u - innerTheta u / √2)
  have hJθ_eq : ∀ u ≥ xRight, (Jθ u : ℂ) = rightRecJ (gammaL 0) fθ u := by
    intro u hu
    let G : ℝ → ℝ := fun t => Real.exp (-(t / √2)) * (absD t - innerTheta t / √2)
    have hGd : ∀ t : ℝ, HasDerivAt G (-Real.exp (-(t / √2)) * innerP t * innerTheta t) t := fun t => by
      have he : HasDerivAt (fun s : ℝ => Real.exp (-(s / √2))) (-(1 / √2) * Real.exp (-(t / √2))) t := by
        have := ((hasDerivAt_id' t).div_const √2).fun_neg.exp
        refine this.congr_deriv ?_; ring
      have hd : HasDerivAt (fun s : ℝ => absD s - innerTheta s / √2)
          (-thV t - (-absD t) / √2) t :=
        (hasDerivAt_absD t).sub ((hasDerivAt_theta_absD t).div_const √2)
      refine (he.mul hd).congr_deriv ?_
      have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      unfold innerP thV
      field_simp [hs2.ne']
      rw [show √2 * (-(√2 * innerTheta t * innerQ t) - -absD t) =
        -(√2 ^ 2 * innerTheta t * innerQ t) + √2 * absD t by ring, hsq]
      ring
    have hG_top : Tendsto G atTop (𝓝 0) := by
      have he0 : Tendsto (fun t : ℝ => Real.exp (-(t / √2))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -(t / √2)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const hs2)
        exact Real.tendsto_exp_atBot.comp h1
      have h2 : Tendsto (fun t : ℝ => absD t - innerTheta t / √2) atTop (𝓝 (0 - 0 / √2)) :=
        tendsto_absD_atTop.sub (tendsto_innerTheta_nhds_zero.div_const √2)
      simpa using he0.mul h2
    have hGp_int : IntegrableOn (fun t : ℝ => -Real.exp (-(t / √2)) * innerP t * innerTheta t)
        (Ici u) volume := by
      have hint : IntegrableOn (fun t : ℝ => (1 : ℝ) * Real.exp (-(t / √2))) (Ici u) volume :=
        (integrableOn_exp_neg_div_sqrt_two u).1.const_mul 1
      have hcont : Continuous fun t : ℝ => -Real.exp (-(t / √2)) * innerP t * innerTheta t := by
        have := continuous_innerP; have := continuous_innerTheta; fun_prop
      refine hint.mono' hcont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      have ht0 : 0 ≤ t := le_trans (le_trans (by norm_num [xRight]) hu) ht
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
        abs_of_pos (innerTheta_pos t), one_mul]
      have h1 : |innerP t| ≤ 1 := (abs_innerP_le ht0).trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg ht0 (Real.sqrt_nonneg _))))
      have h2 : innerTheta t ≤ 1 := innerTheta_le_one ht0
      have h3 : 0 ≤ Real.exp (-(t / √2)) := (Real.exp_pos _).le
      have h4 : 0 ≤ |innerP t| := abs_nonneg _
      have h5 : 0 ≤ innerTheta t := (innerTheta_pos t).le
      calc Real.exp (-(t / √2)) * |innerP t| * innerTheta t ≤ Real.exp (-(t / √2)) * 1 * 1 := by gcongr
        _ = Real.exp (-(t / √2)) := by ring
    have hG_int_eq : ∫ t in Ici u, (-Real.exp (-(t / √2)) * innerP t * innerTheta t) = 0 - G u := by
      have htop := intervalIntegral_tendsto_integral_Ioi u (hGp_int.mono_set Ioi_subset_Ici_self) tendsto_id
      have hdiff : Tendsto (fun b => G b - G u) atTop (𝓝 (0 - G u)) := hG_top.sub tendsto_const_nhds
      have hcongr : ∀ b ≥ u, ∫ t in u..b, (-Real.exp (-(t / √2)) * innerP t * innerTheta t) = G b - G u :=
        fun b _ => intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hGd t)
          ((by have := continuous_innerP; have := continuous_innerTheta; fun_prop :
            Continuous fun t : ℝ => -Real.exp (-(t / √2)) * innerP t * innerTheta t).intervalIntegrable u b)
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      exact tendsto_nhds_unique htop (hdiff.congr' (by
        filter_upwards [eventually_ge_atTop u] with b hb; exact (hcongr b hb).symm))
    have hGu : G u = ∫ t in Ici u, Real.exp (-(t / √2)) * innerP t * innerTheta t := by
      have hneg : ∫ t in Ici u, (-Real.exp (-(t / √2)) * innerP t * innerTheta t) =
          -(∫ t in Ici u, Real.exp (-(t / √2)) * innerP t * innerTheta t) := by
        rw [← MeasureTheory.integral_neg]; refine setIntegral_congr_fun measurableSet_Ici fun t _ => by ring
      linarith
    have hJreal : Jθ u = Real.exp (2 * (1 / √2) * u) *
        ∫ t in Ici u, Real.exp (-2 * (1 / √2) * t) * innerP t *
          (innerTheta t * Real.exp (t / √2) / Cplus) := by
      have hfac : Jθ u = Real.exp (2 * (1 / √2) * u) / Cplus * G u := by
        unfold Jθ G
        have hexp : Real.exp (2 * (1 / √2) * u) * Real.exp (-(u / √2)) = Real.exp (u / √2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (u / √2) / Cplus * (absD u - innerTheta u / √2) =
              Real.exp (2 * (1 / √2) * u) * Real.exp (-(u / √2)) / Cplus *
                (absD u - innerTheta u / √2) := by rw [hexp]
          _ = Real.exp (2 * (1 / √2) * u) / Cplus *
                (Real.exp (-(u / √2)) * (absD u - innerTheta u / √2)) := by ring
      rw [hfac, hGu, div_eq_mul_inv, mul_assoc, ← MeasureTheory.integral_const_mul]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      have hexp : Real.exp (-2 * (1 / √2) * t) * Real.exp (t / √2) = Real.exp (-(t / √2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Cplus⁻¹ * (Real.exp (-(t / √2)) * innerP t * innerTheta t) =
            Cplus⁻¹ * ((Real.exp (-2 * (1 / √2) * t) * Real.exp (t / √2)) *
              innerP t * innerTheta t) := by rw [hexp]
        _ = Real.exp (-2 * (1 / √2) * t) * innerP t * (innerTheta t * Real.exp (t / √2) / Cplus) := by
            ring
    have hI2 : IntegrableOn (fun t : ℝ => Real.exp (-2 * (1 / √2) * t) * innerP t *
        (innerTheta t * Real.exp (t / √2) / Cplus)) (Ici u) volume := by
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-(t / √2)) * innerP t * innerTheta t) (Ici u) volume :=
        hGp_int.neg.congr_fun (fun t _ => by simp only [Pi.neg_apply]; ring) measurableSet_Ici
      have h2 : IntegrableOn (fun t : ℝ => Cplus⁻¹ * (Real.exp (-(t / √2)) * innerP t * innerTheta t))
          (Ici u) volume := h1.const_mul Cplus⁻¹
      refine h2.congr_fun (fun t _ => ?_) measurableSet_Ici
      have hexp : Real.exp (-2 * (1 / √2) * t) * Real.exp (t / √2) = Real.exp (-(t / √2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Cplus⁻¹ * (Real.exp (-(t / √2)) * innerP t * innerTheta t) =
            Cplus⁻¹ * ((Real.exp (-2 * (1 / √2) * t) * Real.exp (t / √2)) *
              innerP t * innerTheta t) := by rw [hexp]
        _ = Real.exp (-2 * (1 / √2) * t) * innerP t * (innerTheta t * Real.exp (t / √2) / Cplus) := by
            ring
    rw [hJreal, Complex.ofReal_mul, Complex.ofReal_exp]
    have hcast : ((∫ t in Ici u, Real.exp (-2 * (1 / √2) * t) * innerP t *
          (innerTheta t * Real.exp (t / √2) / Cplus) : ℝ) : ℂ) =
        ∫ t in Ici u, ((Real.exp (-2 * (1 / √2) * t) * innerP t *
          (innerTheta t * Real.exp (t / √2) / Cplus) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.integral_comp_comm hI2).symm
    rw [hcast]
    unfold rightRecJ
    rw [hγ0]
    congr 1
    · congr 1; push_cast; ring
    · refine setIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [hfθ_ext t (le_trans hu ht), Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2; congr 1; push_cast; ring
  have hfθ_fp : fθ = BoundedContinuousFunction.const (Ici xRight) (1 : ℂ) +
      rightRecOp (gammaL 0) fθ := by
    ext ⟨u, hu⟩
    change ((innerTheta u * Real.exp (u / √2) / Cplus : ℝ) : ℂ) = 1 + rightRecOp (gammaL 0) fθ ⟨u, hu⟩
    rw [rightRecOp_apply hγhalf, ← integral_rightRecJ_eq hγre fθ hu]
    have hcongr : ∫ s in Ici u, rightRecJ (gammaL 0) fθ s = ∫ s in Ici u, (Jθ s : ℂ) :=
      setIntegral_congr_fun measurableSet_Ici fun s hs => (hJθ_eq s (le_trans hu hs)).symm
    rw [hcongr]
    have hJθ_int : IntegrableOn Jθ (Ici u) volume := by
      have h1 := (rightRecJ_integrableOn hγre fθ hu).congr_fun
        (fun s hs => (hJθ_eq s (le_trans hu hs)).symm) measurableSet_Ici
      exact h1.re
    have hd_fθ : ∀ s : ℝ, HasDerivAt (fun t => innerTheta t * Real.exp (t / √2) / Cplus) (-Jθ s) s := fun s => by
      have he : HasDerivAt (fun t : ℝ => Real.exp (t / √2)) ((1 / √2) * Real.exp (s / √2)) s := by
        have := ((hasDerivAt_id' s).div_const √2).exp
        refine this.congr_deriv ?_; ring
      refine (((hasDerivAt_theta_absD s).mul he).div_const Cplus).congr_deriv ?_
      unfold Jθ; ring
    have hlim_top : Tendsto (fun t => innerTheta t * Real.exp (t / √2) / Cplus) atTop (𝓝 1) := by
      have := innerTheta_asymp_atTop.div_const Cplus
      rwa [div_self hCp.ne'] at this
    have hreal : ∫ s in Ici u, Jθ s = innerTheta u * Real.exp (u / √2) / Cplus - 1 := by
      have htop := intervalIntegral_tendsto_integral_Ioi u (hJθ_int.mono_set Ioi_subset_Ici_self) tendsto_id
      have hdiff : Tendsto (fun b => innerTheta u * Real.exp (u / √2) / Cplus -
          innerTheta b * Real.exp (b / √2) / Cplus) atTop
          (𝓝 (innerTheta u * Real.exp (u / √2) / Cplus - 1)) :=
        tendsto_const_nhds.sub hlim_top
      have hJc : Continuous Jθ := by
        unfold Jθ; have := continuous_absD; have := continuous_innerTheta; fun_prop
      have hcongr' : ∀ b ≥ u, ∫ s in u..b, Jθ s =
          innerTheta u * Real.exp (u / √2) / Cplus - innerTheta b * Real.exp (b / √2) / Cplus := by
        intro b _
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ => (hd_fθ s).neg.congr_deriv (neg_neg (Jθ s)))
          (hJc.intervalIntegrable u b)
        rw [h]; simp only [Pi.neg_apply]; ring
      rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
      exact tendsto_nhds_unique htop (hdiff.congr' (by
        filter_upwards [eventually_ge_atTop u] with b hb; exact (hcongr' b hb).symm))
    have hcast : ∫ s in Ici u, (Jθ s : ℂ) = ((∫ s in Ici u, Jθ s : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hJθ_int
    rw [hcast, hreal]; push_cast; ring
  have hfθ_eq : fθ = rightRecF 0 :=
    holoFixedPt_unique (L := rightRecOp ∘ gammaL)
      (lt_of_le_of_lt (norm_rightRecOp_le (by linarith [gammaL_re_ge (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 8)]))
        (by norm_num)) hfθ_fp
  have hexpR : Complex.exp (-((1 / √2 : ℝ) : ℂ) * (xRight : ℂ)) * (Real.exp (xRight / √2) : ℂ) = 1 := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have : -(1 / √2) * xRight + xRight / √2 = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one]
  have hCne : (Cplus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hCp.ne'
  have hvalR : uPlusH 0 xRight = (innerTheta xRight : ℂ) := by
    rw [uPlusH_eq_rightRecU (by norm_num) le_rfl]
    unfold rightRecU
    rw [← hfθ_eq, hfθ_ext xRight le_rfl, hγ0,
      show ((innerTheta xRight * Real.exp (xRight / √2) / Cplus : ℝ) : ℂ) =
        (innerTheta xRight : ℂ) * (Real.exp (xRight / √2) : ℂ) / (Cplus : ℂ) by push_cast; rfl]
    calc (Cplus : ℂ) * Complex.exp (-((1 / √2 : ℝ) : ℂ) * (xRight : ℂ)) *
          ((innerTheta xRight : ℂ) * (Real.exp (xRight / √2) : ℂ) / (Cplus : ℂ)) =
        (innerTheta xRight : ℂ) * ((Cplus : ℂ) / (Cplus : ℂ)) *
          (Complex.exp (-((1 / √2 : ℝ) : ℂ) * (xRight : ℂ)) * (Real.exp (xRight / √2) : ℂ)) := by ring
      _ = (innerTheta xRight : ℂ) := by rw [div_self hCne, hexpR]; ring
  have hderR : uPlusH' 0 xRight = (-absD xRight : ℂ) := by
    rw [uPlusH'_eq_rightRecU' (by norm_num) le_rfl]
    unfold rightRecU'
    rw [← hfθ_eq, hfθ_ext xRight le_rfl, ← hJθ_eq xRight le_rfl, hγ0]
    unfold Jθ
    have hcomb : -((1 / √2 : ℝ) : ℂ) * ((innerTheta xRight * Real.exp (xRight / √2) / Cplus : ℝ) : ℂ) -
        ((Real.exp (xRight / √2) / Cplus * (absD xRight - innerTheta xRight / √2) : ℝ) : ℂ) =
        -((Real.exp (xRight / √2) : ℂ) * (absD xRight : ℂ) / (Cplus : ℂ)) := by
      push_cast; ring
    rw [hcomb]
    calc (Cplus : ℂ) * Complex.exp (-((1 / √2 : ℝ) : ℂ) * (xRight : ℂ)) *
          -((Real.exp (xRight / √2) : ℂ) * (absD xRight : ℂ) / (Cplus : ℂ)) =
        -((absD xRight : ℂ) * ((Cplus : ℂ) / (Cplus : ℂ)) *
          (Complex.exp (-((1 / √2 : ℝ) : ℂ) * (xRight : ℂ)) * (Real.exp (xRight / √2) : ℂ))) := by ring
      _ = (-absD xRight : ℂ) := by rw [div_self hCne, hexpR]; ring
  have huniq := ode_unique_on_univ (V := fun t => (innerQ t : ℂ))
    (u := fun t => uPlusH 0 t - (innerTheta t : ℂ))
    (u' := fun t => uPlusH' 0 t - (-absD t : ℂ))
    (B := 1 / 2) (by norm_num)
    (fun t => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' t)]
      exact innerQ_le_half t)
    (fun t => by
      have h1 := (uPlusH_spec (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 64) t).1
      have h2 : HasDerivAt (fun s => (innerTheta s : ℂ)) ((-absD t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (theta_solves t).1
      exact h1.sub h2)
    (fun t => by
      have h1 := (uPlusH_spec (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 64) t).2
      have h2 : HasDerivAt (fun s => ((-absD s : ℝ) : ℂ)) ((innerQ t * innerTheta t : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (theta_solves t).2
      refine (h1.sub h2).congr_deriv ?_
      rw [Complex.ofReal_mul]; ring)
    (c := xRight) (sub_eq_zero.mpr hvalR) (sub_eq_zero.mpr hderR) x
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

theorem wronskH_zero : wronskH 0 = 1 := by
  rw [← wronskH_eq_at (by norm_num : ‖(0 : ℂ)‖ ≤ 1 / 64) 0,
    (uMinusH_zero 0).1, (uMinusH_zero 0).2, (uPlusH_zero 0).1, (uPlusH_zero 0).2]
  have h := uMinus_wronskian 0
  exact_mod_cast h

/-! ### Uniform radius `deltaR`, uniform ODE bounds, and the holomorphic Green kernel `RKer` -/

lemma exists_deltaR :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 128 ∧ ∀ ℓ : ℂ, ‖ℓ‖ ≤ δ → 1 / 2 ≤ ‖wronskH ℓ‖ := by
  have hc : ContinuousAt wronskH 0 := (wronskH_differentiableAt (by norm_num)).continuousAt
  have hopen : {ℓ : ℂ | 1 / 2 < ‖wronskH ℓ‖} ∈ 𝓝 (0 : ℂ) :=
    (hc.norm.eventually (lt_mem_nhds (by simp only [wronskH_zero, norm_one]; norm_num)))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hopen
  refine ⟨min (r / 2) (1 / 128), lt_min (half_pos hr) (by norm_num), min_le_right _ _, fun ℓ hℓ => ?_⟩
  have hmem : ℓ ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (hℓ.trans (min_le_left _ _)) (half_lt_self hr)
  exact le_of_lt (hball hmem)

/-- Fixed radius `0 < deltaR ≤ 1/128` on which `‖wronskH ℓ‖ ≥ 1/2`. -/
noncomputable def deltaR : ℝ := Classical.choose exists_deltaR

lemma deltaR_pos : 0 < deltaR := (Classical.choose_spec exists_deltaR).1

lemma deltaR_le : deltaR ≤ 1 / 128 := (Classical.choose_spec exists_deltaR).2.1

lemma half_le_norm_wronskH {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) : 1 / 2 ≤ ‖wronskH ℓ‖ :=
  (Classical.choose_spec exists_deltaR).2.2 ℓ hℓ

lemma wronskH_ne_zero {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) : wronskH ℓ ≠ 0 := fun h => by
  have := half_le_norm_wronskH hℓ; rw [h, norm_zero] at this; linarith

/-- Uniform upper bounds on `uMinusH` over `‖ℓ‖ ≤ 1 / 128`. -/
lemma exists_uMinusH_bounds :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ ℓ : ℂ, ‖ℓ‖ ≤ 1 / 128 →
      (∀ x ≤ xLeft, ‖uMinusH ℓ x‖ ≤ 2 * Real.exp (ℓ.re * x)) ∧
      (∀ x ∈ Icc xLeft xRight, ‖uMinusH ℓ x‖ ≤ C) ∧
      (∀ x ≤ xRight, ‖uMinusH ℓ x‖ ≤ C * Real.exp (max (-x) 0 / 128)) ∧
      (∀ x ≥ xRight, ‖uMinusH ℓ x‖ ≤ C * Real.exp ((gammaL ℓ).re * (x - xRight))) := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (1 / 128)) := isCompact_closedBall 0 _
  have hsub : ∀ ℓ ∈ Metric.closedBall (0 : ℂ) (1 / 128), ‖ℓ‖ < 1 / 32 := fun ℓ hℓ => by
    rw [Metric.mem_closedBall, dist_zero_right] at hℓ; linarith
  have hc1 : ContinuousOn (fun ℓ => leftU ℓ xLeft) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (leftU_differentiableAt (hsub ℓ hℓ) xLeft).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun ℓ => leftU' ℓ xLeft) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (leftU'_xLeft_differentiableAt (hsub ℓ hℓ)).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn (fun ℓ => uMinusMid ℓ xRight) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (uMinusMid_differentiableAt (hsub ℓ hℓ) xRight).continuousAt.continuousWithinAt
  have hc4 : ContinuousOn (fun ℓ => uMinusMid' ℓ xRight) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (uMinusMid'_differentiableAt (hsub ℓ hℓ) ⟨xLeft_le_xRight, le_rfl⟩).continuousAt.continuousWithinAt
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := hcomp.exists_bound_of_continuousOn hc3
  obtain ⟨M4, hM4⟩ := hcomp.exists_bound_of_continuousOn hc4
  set M := max (max (max M1 M2) (max M3 M4)) 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C := max (2 * Real.exp (2 * (xRight - xLeft)) * (2 * M)) (6 * M)
  have hC2 : 2 ≤ C := by
    have : 1 ≤ M := le_max_right _ _
    have : 6 * M ≤ C := le_max_right _ _
    linarith
  refine ⟨C, hC2, fun ℓ hℓ => ?_⟩
  have hmem : ℓ ∈ Metric.closedBall (0 : ℂ) (1 / 128) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  have hL : ∀ x ≤ xLeft, ‖uMinusH ℓ x‖ ≤ 2 * Real.exp (ℓ.re * x) := fun x hx => by
    rw [uMinusH_eq_leftU ℓ hx]
    unfold leftU
    rw [norm_mul, Complex.norm_exp]
    have hr : (ℓ * (x : ℂ)).re = ℓ.re * x := by simp [Complex.mul_re]
    rw [hr]
    have h1 : ‖extIic (leftH ℓ) x‖ ≤ 2 := (norm_extIic_le _ x).trans (leftH_norm_le hre)
    have he := Real.exp_pos (ℓ.re * x)
    nlinarith
  have hm1 : ‖leftU ℓ xLeft‖ ≤ M := (hM1 ℓ hmem).trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hm2 : ‖leftU' ℓ xLeft‖ ≤ M := (hM2 ℓ hmem).trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hm3 : ‖uMinusMid ℓ xRight‖ ≤ M := (hM3 ℓ hmem).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hm4 : ‖uMinusMid' ℓ xRight‖ ≤ M := (hM4 ℓ hmem).trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hMid : ∀ x ∈ Icc xLeft xRight, ‖uMinusH ℓ x‖ ≤ C := fun x hx => by
    rw [uMinusH_eq_mid (by linarith) hx]
    have hmid := cmpU_norm_le xLeft_le_xRight continuous_innerQ innerQ_abs_le_half
      (u₀ := fun z => leftU z xLeft) (v₀ := fun z => leftU' z xLeft) (ℓ := ℓ) (by linarith) hx
    calc ‖uMinusMid ℓ x‖ ≤ 2 * Real.exp (2 * (xRight - xLeft)) * (‖leftU ℓ xLeft‖ + ‖leftU' ℓ xLeft‖) := hmid
      _ ≤ 2 * Real.exp (2 * (xRight - xLeft)) * (2 * M) := by gcongr; linarith
      _ ≤ C := le_max_left _ _
  refine ⟨hL, hMid, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxL : x ≤ xLeft
    · have h1 := hL x hxL
      have hnegx : 0 ≤ -x := by linarith [xLeft_neg]
      have hre_abs : |ℓ.re| ≤ 1 / 128 := (Complex.abs_re_le_norm ℓ).trans hℓ
      have hexp : ℓ.re * x ≤ max (-x) 0 / 128 := by
        rw [max_eq_left hnegx]
        have := (abs_le.mp hre_abs).1
        nlinarith
      calc ‖uMinusH ℓ x‖ ≤ 2 * Real.exp (ℓ.re * x) := h1
        _ ≤ C * Real.exp (max (-x) 0 / 128) := by gcongr
    · have hxIcc : x ∈ Icc xLeft xRight := ⟨le_of_lt (lt_of_not_ge hxL), hx⟩
      have he1 : (1 : ℝ) ≤ Real.exp (max (-x) 0 / 128) :=
        Real.one_le_exp (div_nonneg (le_max_right _ _) (by norm_num))
      calc ‖uMinusH ℓ x‖ ≤ C := hMid x hxIcc
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * Real.exp (max (-x) 0 / 128) := by gcongr
  · rw [uMinusH_eq_right (by linarith) hx]
    unfold uMinusRight
    have hr := rightFwdU_norm_le (u₁ := fun z => uMinusMid z xRight)
      (v₁ := fun z => uMinusMid' z xRight) (ℓ := ℓ) (by linarith) x
    have hbd : 2 * (‖uMinusMid ℓ xRight‖ + 2 * ‖uMinusMid' ℓ xRight‖) ≤ C := by
      have h1 : 2 * (‖uMinusMid ℓ xRight‖ + 2 * ‖uMinusMid' ℓ xRight‖) ≤ 6 * M := by linarith
      exact h1.trans (le_max_right _ _)
    have he := Real.exp_pos ((gammaL ℓ).re * (x - xRight))
    nlinarith

/-- Uniform upper bounds on `uPlusH` over `‖ℓ‖ ≤ 1 / 128`. -/
lemma exists_uPlusH_bounds :
    ∃ C : ℝ, 4 ≤ C ∧ ∀ ℓ : ℂ, ‖ℓ‖ ≤ 1 / 128 →
      (∀ y ≥ xRight, ‖uPlusH ℓ y‖ ≤ 4 * Real.exp (-(gammaL ℓ).re * y)) ∧
      (∀ y ≥ xLeft, ‖uPlusH ℓ y‖ ≤ C) ∧
      (∀ y ≤ xLeft, ‖uPlusH ℓ y‖ ≤ C * Real.exp ((1 / 32 : ℝ) * (xLeft - y))) ∧
      (∀ y ≤ xRight, ‖uPlusH ℓ y‖ ≤ C * Real.exp (|y| / 32)) := by
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) (1 / 128)) := isCompact_closedBall 0 _
  have hsub : ∀ ℓ ∈ Metric.closedBall (0 : ℂ) (1 / 128), ‖ℓ‖ ≤ 1 / 8 := fun ℓ hℓ => by
    rw [Metric.mem_closedBall, dist_zero_right] at hℓ; linarith
  have hc1 : ContinuousOn (fun ℓ => rightRecU ℓ xRight) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (rightRecU_differentiableAt (hsub ℓ hℓ) xRight).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (fun ℓ => rightRecU' ℓ xRight) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (rightRecU'_xRight_differentiableAt (hsub ℓ hℓ)).continuousAt.continuousWithinAt
  have hc3 : ContinuousOn (fun ℓ => uPlusMid ℓ xLeft) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (uPlusMid_differentiableAt (hsub ℓ hℓ) xLeft).continuousAt.continuousWithinAt
  have hc4 : ContinuousOn (fun ℓ => uPlusMid' ℓ xLeft) (Metric.closedBall 0 (1 / 128)) := fun ℓ hℓ =>
    (uPlusMid'_differentiableAt (hsub ℓ hℓ) ⟨le_rfl, xLeft_le_xRight⟩).continuousAt.continuousWithinAt
  obtain ⟨M1, hM1⟩ := hcomp.exists_bound_of_continuousOn hc1
  obtain ⟨M2, hM2⟩ := hcomp.exists_bound_of_continuousOn hc2
  obtain ⟨M3, hM3⟩ := hcomp.exists_bound_of_continuousOn hc3
  obtain ⟨M4, hM4⟩ := hcomp.exists_bound_of_continuousOn hc4
  set M := max (max (max M1 M2) (max M3 M4)) 1
  have hMpos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C := max (max (2 * Real.exp (2 * (xRight - xLeft)) * (2 * M)) (66 * M)) 4
  have hC4 : 4 ≤ C := le_max_right _ _
  refine ⟨C, hC4, fun ℓ hℓ => ?_⟩
  have hmem : ℓ ∈ Metric.closedBall (0 : ℂ) (1 / 128) := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hm1 : ‖rightRecU ℓ xRight‖ ≤ M := (hM1 ℓ hmem).trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hm2 : ‖rightRecU' ℓ xRight‖ ≤ M := (hM2 ℓ hmem).trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hm3 : ‖uPlusMid ℓ xLeft‖ ≤ M := (hM3 ℓ hmem).trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hm4 : ‖uPlusMid' ℓ xLeft‖ ≤ M := (hM4 ℓ hmem).trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  have hR : ∀ y ≥ xRight, ‖uPlusH ℓ y‖ ≤ 4 * Real.exp (-(gammaL ℓ).re * y) := fun y hy => by
    rw [uPlusH_eq_rightRecU (by linarith) hy]
    exact rightRecU_norm_le (by linarith) y
  have hMid : ∀ y ∈ Icc xLeft xRight, ‖uPlusH ℓ y‖ ≤ C := fun y hy => by
    rw [uPlusH_eq_mid (by linarith) hy]
    have hty : xLeft + xRight - y ∈ Icc xLeft xRight := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hbd := cmpU_norm_le xLeft_le_xRight continuous_innerQRev innerQRev_abs_le_half
      (u₀ := fun z => rightRecU z xRight) (v₀ := fun z => -rightRecU' z xRight) (ℓ := ℓ) (by linarith) hty
    calc ‖uPlusMid ℓ y‖ ≤
          2 * Real.exp (2 * (xRight - xLeft)) * (‖rightRecU ℓ xRight‖ + ‖-rightRecU' ℓ xRight‖) := hbd
      _ = 2 * Real.exp (2 * (xRight - xLeft)) * (‖rightRecU ℓ xRight‖ + ‖rightRecU' ℓ xRight‖) := by rw [norm_neg]
      _ ≤ 2 * Real.exp (2 * (xRight - xLeft)) * (2 * M) := by gcongr; linarith
      _ ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hLeft : ∀ y ≤ xLeft, ‖uPlusH ℓ y‖ ≤ C * Real.exp ((1 / 32 : ℝ) * (xLeft - y)) := fun y hyL => by
    rw [uPlusH_eq_left ℓ hyL]
    have hb := backU_norm_le (A := fun z => uPlusMid z xLeft) (B := fun z => uPlusMid' z xLeft)
      (ℓ := ℓ) (by linarith) y
    have hbd : 2 * (‖uPlusMid ℓ xLeft‖ + 32 * ‖uPlusMid' ℓ xLeft‖) ≤ C := by
      have : 2 * (‖uPlusMid ℓ xLeft‖ + 32 * ‖uPlusMid' ℓ xLeft‖) ≤ 66 * M := by linarith
      exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
    calc ‖uPlusLeft ℓ y‖ ≤
          2 * (‖uPlusMid ℓ xLeft‖ + 32 * ‖uPlusMid' ℓ xLeft‖) * Real.exp ((1 / 32 : ℝ) * (xLeft - y)) := hb
      _ ≤ C * Real.exp ((1 / 32 : ℝ) * (xLeft - y)) := by gcongr
  refine ⟨hR, fun y hy => ?_, hLeft, fun y hy => ?_⟩
  · by_cases hyR : y ≤ xRight
    · exact hMid y ⟨hy, hyR⟩
    · have hyR' : xRight ≤ y := le_of_lt (lt_of_not_ge hyR)
      have h1 := hR y hyR'
      have hγ := gammaL_re_ge (by linarith : ‖ℓ‖ ≤ 1 / 8)
      have hy0 : 0 ≤ y := le_trans (by norm_num [xRight]) hyR'
      have he1 : Real.exp (-(gammaL ℓ).re * y) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
  · by_cases hyL : y ≤ xLeft
    · have hexp : (1 / 32 : ℝ) * (xLeft - y) ≤ |y| / 32 := by
        have hy0 : y ≤ 0 := le_trans hyL xLeft_neg.le
        rw [abs_of_nonpos hy0]; linarith [xLeft_neg]
      calc ‖uPlusH ℓ y‖ ≤ C * Real.exp ((1 / 32 : ℝ) * (xLeft - y)) := hLeft y hyL
        _ ≤ C * Real.exp (|y| / 32) := by gcongr
    · have hyIcc : y ∈ Icc xLeft xRight := ⟨le_of_lt (lt_of_not_ge hyL), hy⟩
      have he1 : (1 : ℝ) ≤ Real.exp (|y| / 32) := Real.one_le_exp (by positivity)
      calc ‖uPlusH ℓ y‖ ≤ C := hMid y hyIcc
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * Real.exp (|y| / 32) := by gcongr

/-- **The holomorphic Green kernel** `R_ℓ(x, y) = u_-^ℓ(min x y) ũ_+^ℓ(max x y) / W(ℓ)`. -/
noncomputable def RKer (ℓ : ℂ) (x y : ℝ) : ℂ :=
  uMinusH ℓ (min x y) * uPlusH ℓ (max x y) / wronskH ℓ

lemma RKer_symm (ℓ : ℂ) (x y : ℝ) : RKer ℓ x y = RKer ℓ y x := by
  unfold RKer; rw [min_comm, max_comm]

lemma RKer_of_le (ℓ : ℂ) {x y : ℝ} (h : x ≤ y) :
    RKer ℓ x y = uMinusH ℓ x * uPlusH ℓ y / wronskH ℓ := by
  unfold RKer; rw [min_eq_left h, max_eq_right h]

lemma RKer_of_ge (ℓ : ℂ) {x y : ℝ} (h : y ≤ x) :
    RKer ℓ x y = uMinusH ℓ y * uPlusH ℓ x / wronskH ℓ := by
  unfold RKer; rw [min_eq_right h, max_eq_left h]

lemma RKer_zero (x y : ℝ) : RKer 0 x y = (R0 x y : ℂ) := by
  unfold RKer R0
  rw [(uMinusH_zero (min x y)).1, (uPlusH_zero (max x y)).1, wronskH_zero, div_one,
    Complex.ofReal_mul]

lemma RKer_conj {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x y : ℝ) :
    RKer (conj ℓ) x y = conj (RKer ℓ x y) := by
  unfold RKer
  rw [(uMinusH_conj (by linarith) (min x y)).1, (uPlusH_conj hℓ (max x y)).1,
    wronskH_conj (by linarith), map_div₀, map_mul]

lemma RKer_continuous {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) :
    Continuous fun p : ℝ × ℝ => RKer ℓ p.1 p.2 := by
  unfold RKer
  exact (((uMinusH_continuous (by linarith)).comp (continuous_fst.min continuous_snd)).mul
    ((uPlusH_continuous hℓ).comp (continuous_fst.max continuous_snd))).div_const _

lemma RKer_continuous_right {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ 1 / 64) (x : ℝ) :
    Continuous fun y : ℝ => RKer ℓ x y := by
  unfold RKer
  exact (((uMinusH_continuous (by linarith)).comp (continuous_const.min continuous_id)).mul
    ((uPlusH_continuous hℓ).comp (continuous_const.max continuous_id))).div_const _

lemma RKer_differentiableAt {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) (x y : ℝ) :
    DifferentiableAt ℂ (fun z => RKer z x y) ℓ := by
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  unfold RKer
  exact ((uMinusH_differentiableAt (by linarith) (min x y)).fun_mul
    (uPlusH_differentiableAt (by linarith) (max x y))).fun_div
    (wronskH_differentiableAt (by linarith)) (wronskH_ne_zero hℓ)

/-- Unified sharp bounds on `RKer ℓ x y` for `‖ℓ‖ ≤ deltaR`:
1. Global growth: `‖RKer ℓ x y‖ ≤ CR * e^{(|x|+|y|)/32}`.
2. Right-tail decay: for `max y xRight ≤ t`, `‖RKer ℓ t y‖ ≤ CR * e^{-(3/5)(t - max y xRight) + |y|/32}`.
3. Uniform `t`-bound when `0 ≤ ℓ.re`: `‖RKer ℓ t y‖ ≤ CR * e^{|y|/32}`. -/
theorem exists_RKer_bounds :
    ∃ CR : ℝ, 0 < CR ∧ ∀ ℓ : ℂ, ‖ℓ‖ ≤ deltaR →
      (∀ x y : ℝ, ‖RKer ℓ x y‖ ≤ CR * Real.exp ((|x| + |y|) / 32)) ∧
      (∀ t y : ℝ, max y xRight ≤ t →
        ‖RKer ℓ t y‖ ≤ CR * Real.exp (-(3 / 5 : ℝ) * (t - max y xRight) + |y| / 32)) ∧
      (0 ≤ ℓ.re → ∀ t y : ℝ, ‖RKer ℓ t y‖ ≤ CR * Real.exp (|y| / 32)) := by
  obtain ⟨CuM, hCuM_ge2, hCuM⟩ := exists_uMinusH_bounds
  obtain ⟨CuP, hCuP_ge4, hCuP⟩ := exists_uPlusH_bounds
  have hCuM_pos : 0 < CuM := by linarith
  have hCuP_pos : 0 < CuP := by linarith
  set CR := max (2 * (4 * CuM)) (2 * (CuM * CuP))
  have hCR_pos : 0 < CR := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨CR, hCR_pos, fun ℓ hℓ => ?_⟩
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  have hW : (1 / 2 : ℝ) ≤ ‖wronskH ℓ‖ := half_le_norm_wronskH hℓ
  have hγ : (3 / 5 : ℝ) ≤ (gammaL ℓ).re := gammaL_re_ge (by linarith)
  have hdiv : ∀ a b : ℝ, ‖RKer ℓ a b‖ ≤ 2 * (‖uMinusH ℓ (min a b)‖ * ‖uPlusH ℓ (max a b)‖) := fun a b => by
    unfold RKer
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    have hnn : 0 ≤ ‖uMinusH ℓ (min a b)‖ * ‖uPlusH ℓ (max a b)‖ := by positivity
    nlinarith
  obtain ⟨hM_L, hM_mid, hM_leR, hM_geR⟩ := hCuM ℓ h128
  obtain ⟨hP_geR, hP_geL, hP_leL, hP_leR⟩ := hCuP ℓ h128
  -- Helper: Case `xRight ≤ a ≤ b`
  have hCase1 : ∀ a b : ℝ, xRight ≤ a → a ≤ b →
      ‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖ ≤ (4 * CuM) * Real.exp (-(3 / 5 : ℝ) * (b - a)) := fun a b ha hab => by
    have h1 := hM_geR a ha
    have h2 := hP_geR b (le_trans ha hab)
    have hexp : Real.exp ((gammaL ℓ).re * (a - xRight)) * Real.exp (-(gammaL ℓ).re * b) =
        Real.exp (-(gammaL ℓ).re * xRight) * Real.exp (-(gammaL ℓ).re * (b - a)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have he1 : Real.exp (-(gammaL ℓ).re * xRight) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hxR0 : (0 : ℝ) ≤ xRight := by norm_num [xRight]
      nlinarith
    have he2 : Real.exp (-(gammaL ℓ).re * (b - a)) ≤ Real.exp (-(3 / 5 : ℝ) * (b - a)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖ ≤
          (CuM * Real.exp ((gammaL ℓ).re * (a - xRight))) * (4 * Real.exp (-(gammaL ℓ).re * b)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (4 * CuM) * (Real.exp (-(gammaL ℓ).re * xRight) * Real.exp (-(gammaL ℓ).re * (b - a))) := by
            linear_combination (4 * CuM) * hexp
      _ ≤ (4 * CuM) * (1 * Real.exp (-(3 / 5 : ℝ) * (b - a))) := by gcongr
      _ = (4 * CuM) * Real.exp (-(3 / 5 : ℝ) * (b - a)) := by ring
  -- Helper: Case `a ≤ xRight ≤ b`
  have hCase2 : ∀ a b : ℝ, a ≤ xRight → xRight ≤ b →
      ‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖ ≤ (4 * CuM) * Real.exp (-(3 / 5 : ℝ) * (b - xRight) + max (-a) 0 / 128) :=
    fun a b ha hb => by
    have h1 := hM_leR a ha
    have h2 := hP_geR b hb
    have hb0 : 0 ≤ b - xRight := sub_nonneg.mpr hb
    have hexp : -(gammaL ℓ).re * b ≤ -(3 / 5 : ℝ) * (b - xRight) := by
      have : (0 : ℝ) ≤ xRight := by norm_num [xRight]
      nlinarith
    calc ‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖ ≤
          (CuM * Real.exp (max (-a) 0 / 128)) * (4 * Real.exp (-(gammaL ℓ).re * b)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (4 * CuM) * (Real.exp (-(gammaL ℓ).re * b) * Real.exp (max (-a) 0 / 128)) := by ring
      _ ≤ (4 * CuM) * (Real.exp (-(3 / 5 : ℝ) * (b - xRight)) * Real.exp (max (-a) 0 / 128)) := by
            gcongr
      _ = (4 * CuM) * Real.exp (-(3 / 5 : ℝ) * (b - xRight) + max (-a) 0 / 128) := by
            rw [← Real.exp_add]
  refine ⟨fun x y => ?_, fun t y hty => ?_, fun hre t y => ?_⟩
  · -- (1) Global growth
    set a := min x y; set b := max x y
    have hab : a ≤ b := min_le_max
    have habs : |a| + |b| = |x| + |y| := by
      rcases le_total x y with h | h <;> simp [a, b, h, add_comm]
    have hprod : 2 * (‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖) ≤ CR * Real.exp ((|a| + |b|) / 32) := by
      by_cases haR : xRight ≤ a
      · have h1 := hCase1 a b haR hab
        have he1 : Real.exp (-(3 / 5 : ℝ) * (b - a)) ≤ Real.exp ((|a| + |b|) / 32) :=
          Real.exp_le_exp.mpr (by have := abs_nonneg a; have := abs_nonneg b; nlinarith)
        have : 2 * (4 * CuM) ≤ CR := le_max_left _ _
        calc 2 * (‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖) ≤
              (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (b - a)) := by linarith [h1]
          _ ≤ CR * Real.exp ((|a| + |b|) / 32) := by gcongr
      · have haR' : a ≤ xRight := le_of_lt (lt_of_not_ge haR)
        by_cases hbR : xRight ≤ b
        · have h2 := hCase2 a b haR' hbR
          have he2 : -(3 / 5 : ℝ) * (b - xRight) + max (-a) 0 / 128 ≤ (|a| + |b|) / 32 := by
            have hma : max (-a) 0 ≤ |a| := max_le (neg_le_abs a) (abs_nonneg a)
            have := abs_nonneg a; have := abs_nonneg b
            nlinarith
          have : 2 * (4 * CuM) ≤ CR := le_max_left _ _
          calc 2 * (‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖) ≤
                (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (b - xRight) + max (-a) 0 / 128) := by
                  linarith [h2]
            _ ≤ CR * Real.exp ((|a| + |b|) / 32) := by gcongr
        · have hbR' : b ≤ xRight := le_of_lt (lt_of_not_ge hbR)
          have h1 := hM_leR a haR'
          have h2 := hP_leR b hbR'
          have hma : max (-a) 0 / 128 ≤ |a| / 32 := by
            have := max_le (neg_le_abs a) (abs_nonneg a); have := abs_nonneg a; linarith
          have : 2 * (CuM * CuP) ≤ CR := le_max_right _ _
          calc 2 * (‖uMinusH ℓ a‖ * ‖uPlusH ℓ b‖) ≤
                2 * ((CuM * Real.exp (max (-a) 0 / 128)) * (CuP * Real.exp (|b| / 32))) := by
                  gcongr
            _ = (2 * (CuM * CuP)) * Real.exp (max (-a) 0 / 128 + |b| / 32) := by
                  rw [Real.exp_add]; ring
            _ ≤ CR * Real.exp ((|a| + |b|) / 32) := by
                  gcongr; linarith
    rw [habs] at hprod
    exact (hdiv x y).trans hprod
  · -- (2) Right-tail decay for `max y xRight ≤ t`
    have hyt : y ≤ t := le_trans (le_max_left _ _) hty
    have hRt : xRight ≤ t := le_trans (le_max_right _ _) hty
    have h1 := hdiv t y
    rw [min_eq_right hyt, max_eq_left hyt] at h1
    by_cases hyR : xRight ≤ y
    · have hc := hCase1 y t hyR hyt
      rw [max_eq_left hyR]
      have hexp : -(3 / 5 : ℝ) * (t - y) ≤ -(3 / 5 : ℝ) * (t - y) + |y| / 32 := by
        have := abs_nonneg y; linarith
      have : 2 * (4 * CuM) ≤ CR := le_max_left _ _
      calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ y‖ * ‖uPlusH ℓ t‖) := h1
        _ ≤ (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (t - y)) := by linarith [hc]
        _ ≤ CR * Real.exp (-(3 / 5 : ℝ) * (t - y) + |y| / 32) := by gcongr
    · have hyR' : y ≤ xRight := le_of_lt (lt_of_not_ge hyR)
      have hc := hCase2 y t hyR' hRt
      rw [max_eq_right hyR']
      have hmy : max (-y) 0 / 128 ≤ |y| / 32 := by
        have := max_le (neg_le_abs y) (abs_nonneg y); have := abs_nonneg y; linarith
      have : 2 * (4 * CuM) ≤ CR := le_max_left _ _
      calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ y‖ * ‖uPlusH ℓ t‖) := h1
        _ ≤ (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (t - xRight) + max (-y) 0 / 128) := by
              linarith [hc]
        _ ≤ CR * Real.exp (-(3 / 5 : ℝ) * (t - xRight) + |y| / 32) := by gcongr
  · -- (3) Uniform `t`-bound when `0 ≤ ℓ.re`: `‖RKer ℓ t y‖ ≤ CR * exp (|y| / 32)`
    have hM_leR_pos : ∀ s ≤ xRight, ‖uMinusH ℓ s‖ ≤ CuM := fun s hs => by
      by_cases hsL : s ≤ xLeft
      · have h1 := hM_L s hsL
        have he1 : Real.exp (ℓ.re * s) ≤ 1 := Real.exp_le_one_iff.mpr (by
          have : s ≤ 0 := le_trans hsL xLeft_neg.le; nlinarith)
        nlinarith
      · exact hM_mid s ⟨le_of_lt (lt_of_not_ge hsL), hs⟩
    have he_y : (1 : ℝ) ≤ Real.exp (|y| / 32) := Real.one_le_exp (by positivity)
    have h1CR : 2 * (4 * CuM) ≤ CR := le_max_left _ _
    have h2CR : 2 * (CuM * CuP) ≤ CR := le_max_right _ _
    rcases le_total t y with hty | hyt
    · -- `t ≤ y`: `min = t`, `max = y`
      have hbd := hdiv t y
      rw [min_eq_left hty, max_eq_right hty] at hbd
      by_cases htR : xRight ≤ t
      · have hc := hCase1 t y htR hty
        have he0 : Real.exp (-(3 / 5 : ℝ) * (y - t)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ t‖ * ‖uPlusH ℓ y‖) := hbd
          _ ≤ (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (y - t)) := by linarith [hc]
          _ ≤ CR * 1 := by gcongr
          _ ≤ CR * Real.exp (|y| / 32) := by gcongr
      · have htR' : t ≤ xRight := le_of_lt (lt_of_not_ge htR)
        have hm := hM_leR_pos t htR'
        by_cases hyR : y ≤ xRight
        · have hp := hP_leR y hyR
          calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ t‖ * ‖uPlusH ℓ y‖) := hbd
            _ ≤ 2 * (CuM * (CuP * Real.exp (|y| / 32))) := by gcongr
            _ = (2 * (CuM * CuP)) * Real.exp (|y| / 32) := by ring
            _ ≤ CR * Real.exp (|y| / 32) := by gcongr
        · have hp := hP_geL y (le_trans xLeft_le_xRight (le_of_lt (lt_of_not_ge hyR)))
          calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ t‖ * ‖uPlusH ℓ y‖) := hbd
            _ ≤ 2 * (CuM * CuP) := by gcongr
            _ ≤ CR := h2CR
            _ = CR * 1 := (mul_one CR).symm
            _ ≤ CR * Real.exp (|y| / 32) := by gcongr
    · -- `y ≤ t`: `min = y`, `max = t`
      have hbd := hdiv t y
      rw [min_eq_right hyt, max_eq_left hyt] at hbd
      by_cases hyR : xRight ≤ y
      · have hc := hCase1 y t hyR hyt
        have he0 : Real.exp (-(3 / 5 : ℝ) * (t - y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ y‖ * ‖uPlusH ℓ t‖) := hbd
          _ ≤ (2 * (4 * CuM)) * Real.exp (-(3 / 5 : ℝ) * (t - y)) := by linarith [hc]
          _ ≤ CR * 1 := by gcongr
          _ ≤ CR * Real.exp (|y| / 32) := by gcongr
      · have hyR' : y ≤ xRight := le_of_lt (lt_of_not_ge hyR)
        have hm := hM_leR_pos y hyR'
        by_cases htL : t ≤ xLeft
        · have hp := hP_leL t htL
          have hy0 : y ≤ 0 := le_trans (le_trans hyt htL) xLeft_neg.le
          have hexp : (1 / 32 : ℝ) * (xLeft - t) ≤ |y| / 32 := by
            rw [abs_of_nonpos hy0]; linarith [xLeft_neg]
          calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ y‖ * ‖uPlusH ℓ t‖) := hbd
            _ ≤ 2 * (CuM * (CuP * Real.exp ((1 / 32 : ℝ) * (xLeft - t)))) := by gcongr
            _ = (2 * (CuM * CuP)) * Real.exp ((1 / 32 : ℝ) * (xLeft - t)) := by ring
            _ ≤ CR * Real.exp (|y| / 32) := by gcongr
        · have hp := hP_geL t (le_of_lt (lt_of_not_ge htL))
          calc ‖RKer ℓ t y‖ ≤ 2 * (‖uMinusH ℓ y‖ * ‖uPlusH ℓ t‖) := hbd
            _ ≤ 2 * (CuM * CuP) := by gcongr
            _ ≤ CR := h2CR
            _ = CR * 1 := (mul_one CR).symm
            _ ≤ CR * Real.exp (|y| / 32) := by gcongr

/-! ### Agreement of `RKer ℓ` with the perturbed scalar resolvent `RRes (ℓ²)` for `Re ℓ > 0` -/

lemma sq_mem_slitPlane_of_re_pos {ℓ : ℂ} (hℓ : 0 < ℓ.re) : ℓ ^ 2 ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases him : ℓ.im = 0
  · left
    simp only [sq, Complex.mul_re, him, mul_zero, sub_zero]
    positivity
  · right
    simp only [sq, Complex.mul_im]
    have : ℓ.re * ℓ.im + ℓ.im * ℓ.re = 2 * ℓ.re * ℓ.im := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hℓ.ne') him

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * |x|)) volume := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  have hIoi : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume := by
    have hd : ∀ x ∈ Ioi (0 : ℝ),
        HasDerivAt (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * x)) x := fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-a)).exp
      refine (h1.const_mul (-a⁻¹)).congr_deriv ?_
      field_simp [ha.ne']
    have htop : Tendsto (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ha) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-a⁻¹)
    exact integrableOn_Ioi_deriv_of_nonneg (continuous_const.mul (by fun_prop)).continuousWithinAt
      hd (fun x _ => (Real.exp_pos _).le) htop
  refine IntegrableOn.union ?_ ?_
  · have hIic : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic 0) volume := by
      have hd : ∀ x ≤ (0 : ℝ),
          HasDerivAt (fun t : ℝ => a⁻¹ * Real.exp (a * t)) (Real.exp (a * x)) x := fun x _ => by
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (a * t)) (a * Real.exp (a * x)) x := by
          simpa [mul_comm] using ((hasDerivAt_id' x).const_mul a).exp
        refine (h1.const_mul a⁻¹).congr_deriv ?_
        field_simp [ha.ne']
      have hbot : Tendsto (fun t : ℝ => a⁻¹ * Real.exp (a * t)) atBot (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => a * t) atBot atBot :=
          Tendsto.const_mul_atBot ha tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul a⁻¹
      exact integrableOn_Iic_of_deriv_nonneg hd (by fun_prop : Continuous fun x => Real.exp (a * x)).continuousOn
        (fun x _ => (Real.exp_pos _).le) hbot
    refine hIic.congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    rw [abs_of_nonpos hx]
    exact congrArg Real.exp (by ring)
  · refine hIoi.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [abs_of_pos hx]

lemma memLp_two_of_exp_decay {f : ℝ → ℂ} (hfc : Continuous f) {C a : ℝ} (_hC : 0 ≤ C) (ha : 0 < a)
    (hbd : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-a * |x|)) : MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hfc.aestronglyMeasurable]
  refine ((integrable_exp_neg_mul_abs (by linarith : 0 < 2 * a)).const_mul (C ^ 2)).mono'
    (hfc.norm.pow 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 := hbd x
  calc ‖f x‖ ^ 2 ≤ (C * Real.exp (-a * |x|)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = C ^ 2 * (Real.exp (-a * |x|) * Real.exp (-a * |x|)) := by ring
    _ = C ^ 2 * Real.exp (-(2 * a) * |x|) := by rw [← Real.exp_add]; congr 2; ring

lemma uMinusH'_left_norm_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) {x : ℝ} (hx : x ≤ xLeft) :
    ‖uMinusH' ℓ x‖ ≤ (1 + 4 * CqLeft) * Real.exp (ℓ.re * x) := by
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  have hre : -(1 / 8 : ℝ) ≤ ℓ.re := by
    have := Complex.abs_re_le_norm ℓ; linarith [(abs_le.mp this).1]
  rw [uMinusH'_eq_leftU' ℓ hx]
  unfold leftU'
  rw [norm_mul, Complex.norm_exp]
  have hrex : (ℓ * (x : ℂ)).re = ℓ.re * x := by simp [Complex.mul_re]
  rw [hrex]
  have hh : ‖extIic (leftH ℓ) x‖ ≤ 2 := (norm_extIic_le _ x).trans (leftH_norm_le hre)
  have hJ : ‖leftVolJ ℓ (leftH ℓ) x‖ ≤ (4 / 3) * CqLeft * 2 * Real.exp x := by
    have hCq := CqLeft_pos
    calc ‖leftVolJ ℓ (leftH ℓ) x‖ ≤ (4 / 3) * CqLeft * Real.exp x * ‖leftH ℓ‖ :=
          norm_leftVolJ_le hre (leftH ℓ) hx
      _ ≤ (4 / 3) * CqLeft * Real.exp x * 2 :=
          mul_le_mul_of_nonneg_left (leftH_norm_le hre) (by positivity)
      _ = (4 / 3) * CqLeft * 2 * Real.exp x := by ring
  have hex : Real.exp x ≤ 1 := Real.exp_le_one_iff.mpr (le_trans hx xLeft_neg.le)
  have hCq := CqLeft_pos
  have hinner : ‖ℓ * extIic (leftH ℓ) x + leftVolJ ℓ (leftH ℓ) x‖ ≤ 1 + 4 * CqLeft := by
    calc ‖ℓ * extIic (leftH ℓ) x + leftVolJ ℓ (leftH ℓ) x‖ ≤
          ‖ℓ‖ * ‖extIic (leftH ℓ) x‖ + ‖leftVolJ ℓ (leftH ℓ) x‖ := by
            rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ (1 / 128) * 2 + (4 / 3) * CqLeft * 2 * 1 := by
            have hJ1 : ‖leftVolJ ℓ (leftH ℓ) x‖ ≤ (4 / 3) * CqLeft * 2 * 1 := by
              calc ‖leftVolJ ℓ (leftH ℓ) x‖ ≤ (4 / 3) * CqLeft * 2 * Real.exp x := hJ
                _ ≤ (4 / 3) * CqLeft * 2 * 1 := by gcongr
            gcongr
      _ ≤ 1 + 4 * CqLeft := by linarith
  have he := Real.exp_pos (ℓ.re * x)
  nlinarith

lemma uPlusH'_right_norm_le {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) {x : ℝ} (hx : xRight ≤ x) :
    ‖uPlusH' ℓ x‖ ≤ 16 * Real.exp (-(3 / 5 : ℝ) * x) := by
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  have hγ : (3 / 5 : ℝ) ≤ (gammaL ℓ).re := gammaL_re_ge (by linarith)
  rw [uPlusH'_eq_rightRecU' (by linarith) hx]
  unfold rightRecU'
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Cplus_pos,
    Complex.norm_exp]
  have hrex : (-gammaL ℓ * (x : ℂ)).re = -(gammaL ℓ).re * x := by simp [Complex.mul_re]
  rw [hrex]
  have hγ_norm : ‖gammaL ℓ‖ ≤ 1 := by
    have hsq : ‖gammaL ℓ‖ ^ 2 = ‖gammaL ℓ ^ 2‖ := (norm_pow _ 2).symm
    have h1 : ‖gammaL ℓ ^ 2‖ ≤ 1 := by
      rw [gammaL_sq (by linarith)]
      calc ‖(1 / 2 : ℂ) + ℓ ^ 2‖ ≤ ‖(1 / 2 : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
        _ = 1 / 2 + ‖ℓ‖ ^ 2 := by rw [norm_pow]; norm_num
        _ ≤ 1 / 2 + (1 / 128) ^ 2 := by gcongr
        _ ≤ 1 := by norm_num
    nlinarith [norm_nonneg (gammaL ℓ)]
  have hf : ‖extIci (rightRecF ℓ) x‖ ≤ 2 := (norm_extIci_le _ x).trans (rightRecF_norm_le (by linarith))
  have hJ : ‖rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ ≤ 4 := by
    have h1 := norm_rightRecJ_le (by linarith : (0 : ℝ) ≤ (gammaL ℓ).re) (rightRecF ℓ) hx
    have h2 : ‖rightRecF ℓ‖ ≤ 2 := rightRecF_norm_le (by linarith)
    have h3 : Real.exp (-(x / √2)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have hx0 : (0 : ℝ) ≤ x := le_trans (by norm_num [xRight]) hx
      exact neg_nonpos.mpr (div_nonneg hx0 (Real.sqrt_nonneg _)))
    have hs2 : √2 ≤ 2 := by
      have : (2 : ℝ) = √4 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_le_sqrt (by norm_num)
    calc ‖rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ ≤ √2 * Real.exp (-(x / √2)) * ‖rightRecF ℓ‖ := h1
      _ ≤ 2 * 1 * 2 := by gcongr
      _ = 4 := by norm_num
  have hinner : ‖-gammaL ℓ * extIci (rightRecF ℓ) x - rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ ≤ 6 := by
    calc ‖-gammaL ℓ * extIci (rightRecF ℓ) x - rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ ≤
          ‖-gammaL ℓ * extIci (rightRecF ℓ) x‖ + ‖rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ := norm_sub_le _ _
      _ = ‖gammaL ℓ‖ * ‖extIci (rightRecF ℓ) x‖ + ‖rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ := by
            rw [norm_mul, norm_neg]
      _ ≤ 1 * 2 + 4 := by gcongr
      _ = 6 := by norm_num
  have hCp : Cplus < 2 := Cplus_lt_two
  have hexp : Real.exp (-(gammaL ℓ).re * x) ≤ Real.exp (-(3 / 5 : ℝ) * x) :=
    Real.exp_le_exp.mpr (by have : (0 : ℝ) ≤ x := le_trans (by norm_num [xRight]) hx; nlinarith)
  have h0 : 0 ≤ Real.exp (-(gammaL ℓ).re * x) := (Real.exp_pos _).le
  calc Cplus * Real.exp (-(gammaL ℓ).re * x) *
        ‖-gammaL ℓ * extIci (rightRecF ℓ) x - rightRecJ (gammaL ℓ) (rightRecF ℓ) x‖ ≤
      2 * Real.exp (-(3 / 5 : ℝ) * x) * 6 := by gcongr
    _ ≤ 16 * Real.exp (-(3 / 5 : ℝ) * x) := by linarith [Real.exp_pos (-(3 / 5 : ℝ) * x)]

set_option maxHeartbeats 600000 in
/-- On any compactly supported `gN = 1_{[-N, N]} g`, the perturbed resolvent `RRes (ℓ²)` is given
explicitly by the Green kernel `RKer ℓ` for `‖ℓ‖ ≤ deltaR` and `0 < ℓ.re`. -/
theorem RRes_sq_apply_compact {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) (hre : 0 < ℓ.re)
    {N : ℝ} (hN : 0 ≤ N) (g : L2R) :
    let gN : L2R := ((Lp.memLp g).indicator measurableSet_Icc.nullMeasurableSet).toLp
      ((Icc (-N) N).indicator (g : ℝ → ℂ))
    (RRes (ℓ ^ 2) gN : ℝ → ℂ) =ᵐ[volume] fun x => ∫ y in Icc (-N) N, RKer ℓ x y * g y := by
  intro gN
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  have h64 : ‖ℓ‖ ≤ 1 / 64 := le_trans h128 (by norm_num)
  have h8 : ‖ℓ‖ ≤ 1 / 8 := le_trans h128 (by norm_num)
  have hWne : wronskH ℓ ≠ 0 := wronskH_ne_zero hℓ
  have hsq : ℓ ^ 2 ∈ slitPlane := sq_mem_slitPlane_of_re_pos hre
  let gN_fn : ℝ → ℂ := (Icc (-N) N).indicator (g : ℝ → ℂ)
  have hgN2 : MemLp gN_fn 2 volume := (Lp.memLp g).indicator measurableSet_Icc.nullMeasurableSet
  have hgN_int : Integrable gN_fn volume := by
    rw [integrable_indicator_iff measurableSet_Icc]
    exact memLp_two_integrableOn_Icc (Lp.memLp g) (-N) N
  have hmu_int : Integrable (fun y => uMinusH ℓ y * gN_fn y) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (uMinusH_continuous h8).continuousOn (s := Icc (-N) N)
    refine (hgN_int.norm.const_mul (max M 0)).mono'
      ((uMinusH_continuous h8).aestronglyMeasurable.mul hgN_int.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Icc (-N) N
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [gN_fn, indicator_of_notMem hy]
  have hpu_int : Integrable (fun y => uPlusH ℓ y * gN_fn y) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (uPlusH_continuous h64).continuousOn (s := Icc (-N) N)
    refine (hgN_int.norm.const_mul (max M 0)).mono'
      ((uPlusH_continuous h64).aestronglyMeasurable.mul hgN_int.aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    by_cases hy : y ∈ Icc (-N) N
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [gN_fn, indicator_of_notMem hy]
  have hpu_neg : Integrable (fun y => -(uPlusH ℓ y * gN_fn y)) volume := hpu_int.neg
  let I1 : ℝ → ℂ := fun x => ∫ y in Iic x, uMinusH ℓ y * gN_fn y
  let I2 : ℝ → ℂ := fun x => ∫ y in Ioi x, uPlusH ℓ y * gN_fn y
  let u : ℝ → ℂ := fun x => (wronskH ℓ)⁻¹ * (uPlusH ℓ x * I1 x + uMinusH ℓ x * I2 x)
  let u' : ℝ → ℂ := fun x => (wronskH ℓ)⁻¹ * (uPlusH' ℓ x * I1 x + uMinusH' ℓ x * I2 x)
  let u'' : ℝ → ℂ := fun x => ((innerQ x : ℂ) + ℓ ^ 2) * u x - gN_fn x
  -- Step 1: `u x = ∫ y in Icc (-N) N, RKer ℓ x y * g y`
  have hu_eq : ∀ x : ℝ, u x = ∫ y in Icc (-N) N, RKer ℓ x y * g y := fun x => by
    have h1 : (wronskH ℓ)⁻¹ * (uPlusH ℓ x * I1 x) =
        ∫ y in Icc (-N) N ∩ Iic x, RKer ℓ x y * g y := by
      unfold I1
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have hsub : (fun y => (wronskH ℓ)⁻¹ * (uPlusH ℓ x * (uMinusH ℓ y * gN_fn y))) =
          (Icc (-N) N).indicator (fun y => (wronskH ℓ)⁻¹ * (uPlusH ℓ x * (uMinusH ℓ y * g y))) := by
        funext y
        by_cases hy : y ∈ Icc (-N) N
        · simp [gN_fn, indicator_of_mem hy]
        · simp [gN_fn, indicator_of_notMem hy]
      rw [hsub, MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc]
      refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Iic) fun y hy => ?_
      rw [RKer_of_ge ℓ hy.2]; ring
    have h2 : (wronskH ℓ)⁻¹ * (uMinusH ℓ x * I2 x) =
        ∫ y in Icc (-N) N ∩ Ioi x, RKer ℓ x y * g y := by
      unfold I2
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
      have hsub : (fun y => (wronskH ℓ)⁻¹ * (uMinusH ℓ x * (uPlusH ℓ y * gN_fn y))) =
          (Icc (-N) N).indicator (fun y => (wronskH ℓ)⁻¹ * (uMinusH ℓ x * (uPlusH ℓ y * g y))) := by
        funext y
        by_cases hy : y ∈ Icc (-N) N
        · simp [gN_fn, indicator_of_mem hy]
        · simp [gN_fn, indicator_of_notMem hy]
      rw [hsub, MeasureTheory.integral_indicator measurableSet_Icc,
        Measure.restrict_restrict measurableSet_Icc]
      refine setIntegral_congr_fun (measurableSet_Icc.inter measurableSet_Ioi) fun y hy => ?_
      rw [RKer_of_le ℓ (le_of_lt hy.2)]; ring
    have hRint : IntegrableOn (fun y => RKer ℓ x y * g y) (Icc (-N) N) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (RKer_continuous_right h64 x).continuousOn (s := Icc (-N) N)
      refine ((memLp_two_integrableOn_Icc (Lp.memLp g) (-N) N).norm.const_mul (max M 0)).mono'
        ((RKer_continuous_right h64 x).aestronglyMeasurable.mul
          (Lp.memLp g).aestronglyMeasurable.restrict) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
    have hunion : Icc (-N) N = (Icc (-N) N ∩ Iic x) ∪ (Icc (-N) N ∩ Ioi x) := by
      ext y; simp only [mem_union, mem_inter_iff, mem_Iic, mem_Ioi]
      constructor
      · intro hy; by_cases h : y ≤ x; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, lt_of_not_ge h⟩
      · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    have hdisj : Disjoint (Icc (-N) N ∩ Iic x) (Icc (-N) N ∩ Ioi x) :=
      disjoint_left.mpr fun y h1 h2 => not_lt_of_ge (mem_Iic.mp h1.2) (mem_Ioi.mp h2.2)
    show (wronskH ℓ)⁻¹ * (uPlusH ℓ x * I1 x + uMinusH ℓ x * I2 x) = _
    rw [mul_add, h1, h2, ← MeasureTheory.setIntegral_union hdisj
      (measurableSet_Icc.inter measurableSet_Ioi)
      (hRint.mono_set inter_subset_left) (hRint.mono_set inter_subset_left), ← hunion]
  -- Step 2: Increment formulas for `I1` and `I2`
  have hI1_diff : ∀ a b : ℝ, I1 b - I1 a = ∫ t in a..b, uMinusH ℓ t * gN_fn t := by
    have hle : ∀ a b : ℝ, a ≤ b → I1 b - I1 a = ∫ t in a..b, uMinusH ℓ t * gN_fn t := fun a b hab => by
      have hunion : Iic b = Iic a ∪ Ioc a b := by
        ext t; simp only [mem_Iic, mem_union, mem_Ioc]
        constructor
        · intro ht; by_cases h : t ≤ a; exact Or.inl h; exact Or.inr ⟨lt_of_not_ge h, ht⟩
        · rintro (h | ⟨_, h⟩); exact le_trans h hab; exact h
      have hdisj : Disjoint (Iic a) (Ioc a b) :=
        disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1 h2.1
      unfold I1
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
        hmu_int.integrableOn hmu_int.integrableOn, intervalIntegral.integral_of_le hab]
      ring
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · rw [intervalIntegral.integral_symm, ← hle b a hba]; ring
  have hI2_diff : ∀ a b : ℝ, I2 b - I2 a = -(∫ t in a..b, uPlusH ℓ t * gN_fn t) := by
    have hle : ∀ a b : ℝ, a ≤ b → I2 b - I2 a = -(∫ t in a..b, uPlusH ℓ t * gN_fn t) := fun a b hab => by
      have hunion : Ioi a = Ioc a b ∪ Ioi b := by
        ext t; simp only [mem_Ioi, mem_union, mem_Ioc]
        constructor
        · intro ht; by_cases h : t ≤ b; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
        · rintro (⟨h, _⟩ | h); exact h; exact lt_of_le_of_lt hab h
      have hdisj : Disjoint (Ioc a b) (Ioi b) :=
        disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
      unfold I2
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hpu_int.integrableOn hpu_int.integrableOn, intervalIntegral.integral_of_le hab]
      ring
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · have h := hle b a hba
      rw [intervalIntegral.integral_symm]; linear_combination -h
  -- Step 3: Continuity and integration by parts for `u` and `u'`
  have hI1c : Continuous I1 :=
    continuous_of_forall_intervalIntegral (fun a b => hmu_int.intervalIntegrable) hI1_diff
  have hI2c : Continuous I2 :=
    continuous_of_forall_intervalIntegral (fun a b => hpu_neg.intervalIntegrable) (fun a b => by
      rw [hI2_diff a b, ← intervalIntegral.integral_neg])
  have huc : Continuous u := by
    unfold u
    exact continuous_const.mul (((uPlusH_continuous h64).mul hI1c).add
      ((uMinusH_continuous h8).mul hI2c))
  have hu'c : Continuous u' := by
    unfold u'
    exact continuous_const.mul (((uPlusH'_continuous h64).mul hI1c).add
      ((uMinusH'_continuous h8).mul hI2c))
  have hu_diff : ∀ a b : ℝ, u b - u a = ∫ t in a..b, u' t := by
    have hle : ∀ a b : ℝ, a ≤ b → u b - u a = ∫ t in a..b, u' t := fun a b hab => by
      have hp_int : ∀ c d : ℝ, IntervalIntegrable (uPlusH' ℓ) volume c d := fun c d =>
        (uPlusH'_continuous h64).intervalIntegrable c d
      have hm_int : ∀ c d : ℝ, IntervalIntegrable (uMinusH' ℓ) volume c d := fun c d =>
        (uMinusH'_continuous h8).intervalIntegrable c d
      have hp_diff : ∀ c d : ℝ, uPlusH ℓ d - uPlusH ℓ c = ∫ t in c..d, uPlusH' ℓ t := fun c d =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (uPlusH_spec h64 t).1)
          (hp_int c d)).symm
      have hm_diff : ∀ c d : ℝ, uMinusH ℓ d - uMinusH ℓ c = ∫ t in c..d, uMinusH' ℓ t := fun c d =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (uMinusH_spec h8 t).1)
          (hm_int c d)).symm
      have hibp1 := ibp_ac_interval hp_int (fun c d => hmu_int.intervalIntegrable) hp_diff hI1_diff hab
      have hibp2 := ibp_ac_interval hm_int (fun c d => hpu_neg.intervalIntegrable) hm_diff
        (fun c d => by rw [hI2_diff c d, ← intervalIntegral.integral_neg]) hab
      have hi1 : IntervalIntegrable (fun t => uPlusH' ℓ t * I1 t + uPlusH ℓ t * (uMinusH ℓ t * gN_fn t))
          volume a b :=
        (((uPlusH'_continuous h64).mul hI1c).intervalIntegrable a b).add
          (by
            have := hmu_int.intervalIntegrable (a := a) (b := b)
            have hcont := uPlusH_continuous h64
            obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn (s := uIcc a b)
            rw [intervalIntegrable_iff] at this ⊢
            refine (this.norm.const_mul (max C 0)).mono'
              (hcont.aestronglyMeasurable.mul this.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hC t (uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (norm_nonneg _))
      have hi2 : IntervalIntegrable (fun t => uMinusH' ℓ t * I2 t + uMinusH ℓ t * -(uPlusH ℓ t * gN_fn t))
          volume a b :=
        (((uMinusH'_continuous h8).mul hI2c).intervalIntegrable a b).add
          (by
            have := hpu_neg.intervalIntegrable (a := a) (b := b)
            have hcont := uMinusH_continuous h8
            obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn (s := uIcc a b)
            rw [intervalIntegrable_iff] at this ⊢
            refine (this.norm.const_mul (max C 0)).mono'
              (hcont.aestronglyMeasurable.mul this.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hC t (uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (norm_nonneg _))
      have hsum : (uPlusH ℓ b * I1 b + uMinusH ℓ b * I2 b) -
          (uPlusH ℓ a * I1 a + uMinusH ℓ a * I2 a) =
          ∫ t in a..b, (uPlusH' ℓ t * I1 t + uMinusH' ℓ t * I2 t) := by
        have hadd := congrArg₂ (· + ·) hibp1 hibp2
        rw [← intervalIntegral.integral_add hi1 hi2] at hadd
        have hcongr : (∫ t in a..b,
            ((uPlusH' ℓ t * I1 t + uPlusH ℓ t * (uMinusH ℓ t * gN_fn t)) +
              (uMinusH' ℓ t * I2 t + uMinusH ℓ t * -(uPlusH ℓ t * gN_fn t)))) =
            ∫ t in a..b, (uPlusH' ℓ t * I1 t + uMinusH' ℓ t * I2 t) :=
          intervalIntegral.integral_congr fun t _ => by ring
        rw [hcongr] at hadd
        linear_combination -hadd
      unfold u u'
      rw [← mul_sub, hsum, intervalIntegral.integral_const_mul]
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · rw [intervalIntegral.integral_symm, ← hle b a hba]; ring
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x => by
    have hprim : HasDerivAt (fun t => u 0 + ∫ s in (0 : ℝ)..t, u' s) (u' x) x :=
      (intervalIntegral.integral_hasDerivAt_right (hu'c.intervalIntegrable 0 x)
        (hu'c.stronglyMeasurableAtFilter volume (𝓝 x)) hu'c.continuousAt).const_add (u 0)
    refine hprim.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have h := hu_diff 0 t
    exact eq_add_of_sub_eq' h
  have hu'_diff : ∀ a b : ℝ, u' b - u' a = ∫ t in a..b, u'' t := by
    have hle : ∀ a b : ℝ, a ≤ b → u' b - u' a = ∫ t in a..b, u'' t := fun a b hab => by
      have hp''_c : Continuous fun t => ((innerQ t : ℂ) + ℓ ^ 2) * uPlusH ℓ t :=
        ((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul
          (uPlusH_continuous h64)
      have hm''_c : Continuous fun t => ((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t :=
        ((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul
          (uMinusH_continuous h8)
      have hp'_diff : ∀ c d : ℝ, uPlusH' ℓ d - uPlusH' ℓ c =
          ∫ t in c..d, ((innerQ t : ℂ) + ℓ ^ 2) * uPlusH ℓ t := fun c d =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (uPlusH_spec h64 t).2)
          (hp''_c.intervalIntegrable c d)).symm
      have hm'_diff : ∀ c d : ℝ, uMinusH' ℓ d - uMinusH' ℓ c =
          ∫ t in c..d, ((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t := fun c d =>
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (uMinusH_spec h8 t).2)
          (hm''_c.intervalIntegrable c d)).symm
      have hibp1 := ibp_ac_interval (fun c d => hp''_c.intervalIntegrable c d)
        (fun c d => hmu_int.intervalIntegrable) hp'_diff hI1_diff hab
      have hibp2 := ibp_ac_interval (fun c d => hm''_c.intervalIntegrable c d)
        (fun c d => hpu_neg.intervalIntegrable) hm'_diff
        (fun c d => by rw [hI2_diff c d, ← intervalIntegral.integral_neg]) hab
      have hi1 : IntervalIntegrable (fun t =>
          ((innerQ t : ℂ) + ℓ ^ 2) * uPlusH ℓ t * I1 t + uPlusH' ℓ t * (uMinusH ℓ t * gN_fn t))
          volume a b :=
        ((hp''_c.mul hI1c).intervalIntegrable a b).add
          (by
            have := hmu_int.intervalIntegrable (a := a) (b := b)
            have hcont := uPlusH'_continuous h64
            obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn (s := uIcc a b)
            rw [intervalIntegrable_iff] at this ⊢
            refine (this.norm.const_mul (max C 0)).mono'
              (hcont.aestronglyMeasurable.mul this.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hC t (uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (norm_nonneg _))
      have hi2 : IntervalIntegrable (fun t =>
          ((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t * I2 t + uMinusH' ℓ t * -(uPlusH ℓ t * gN_fn t))
          volume a b :=
        ((hm''_c.mul hI2c).intervalIntegrable a b).add
          (by
            have := hpu_neg.intervalIntegrable (a := a) (b := b)
            have hcont := uMinusH'_continuous h8
            obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hcont.continuousOn (s := uIcc a b)
            rw [intervalIntegrable_iff] at this ⊢
            refine (this.norm.const_mul (max C 0)).mono'
              (hcont.aestronglyMeasurable.mul this.aestronglyMeasurable) ?_
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right ((hC t (uIoc_subset_uIcc ht)).trans (le_max_left _ _)) (norm_nonneg _))
      have hadd := congrArg₂ (· + ·) hibp1 hibp2
      rw [← intervalIntegral.integral_add hi1 hi2] at hadd
      have hcongr : (∫ t in a..b,
          ((((innerQ t : ℂ) + ℓ ^ 2) * uPlusH ℓ t * I1 t + uPlusH' ℓ t * (uMinusH ℓ t * gN_fn t)) +
            (((innerQ t : ℂ) + ℓ ^ 2) * uMinusH ℓ t * I2 t + uMinusH' ℓ t * -(uPlusH ℓ t * gN_fn t)))) =
          ∫ t in a..b, wronskH ℓ * u'' t := by
        refine intervalIntegral.integral_congr fun t _ => ?_
        have hw := wronskH_eq_at h64 t
        unfold u'' u
        have hW : wronskH ℓ * (wronskH ℓ)⁻¹ = 1 := mul_inv_cancel₀ hWne
        linear_combination (-gN_fn t) * hw -
          (((innerQ t : ℂ) + ℓ ^ 2) * (uPlusH ℓ t * I1 t + uMinusH ℓ t * I2 t)) * hW
      rw [hcongr, intervalIntegral.integral_const_mul] at hadd
      unfold u'
      rw [← mul_sub]
      have hmul := congrArg ((wronskH ℓ)⁻¹ * ·) hadd
      rw [← mul_assoc, inv_mul_cancel₀ hWne, one_mul] at hmul
      linear_combination -hmul
    intro a b
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · rw [intervalIntegral.integral_symm, ← hle b a hba]; ring
  -- Step 4: Exponential decay at `±∞` gives `u, u', u'' ∈ L²(ℝ)`
  set M := max (N + 1) (max (-xLeft) xRight) with hMdef
  have hMpos : 0 < M := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  set a := min ℓ.re (3 / 5 : ℝ) with hadef
  have hapos : 0 < a := lt_min hre (by norm_num)
  set c1 := ∫ y, uMinusH ℓ y * gN_fn y
  set c2 := ∫ y, uPlusH ℓ y * gN_fn y
  have hI1_left : ∀ x ≤ -M, I1 x = 0 := fun x hx => by
    have hlt : x < -N := by
      have : N + 1 ≤ M := le_max_left _ _; linarith
    unfold I1
    have h0 : EqOn (fun y => uMinusH ℓ y * gN_fn y) (fun _ => 0) (Iic x) := fun y hy => by
      have hnot : y ∉ Icc (-N) N := fun h => by linarith [h.1, mem_Iic.mp hy]
      simp [gN_fn, indicator_of_notMem hnot]
    rw [setIntegral_congr_fun measurableSet_Iic h0, MeasureTheory.integral_zero]
  have hI2_left : ∀ x ≤ -M, I2 x = c2 := fun x hx => by
    have hlt : x < -N := by
      have : N + 1 ≤ M := le_max_left _ _; linarith
    unfold I2 c2
    have hsub : (fun y => uPlusH ℓ y * gN_fn y) = (Ioi x).indicator (fun y => uPlusH ℓ y * gN_fn y) := by
      funext y
      by_cases hy : y ∈ Icc (-N) N
      · rw [indicator_of_mem (show y ∈ Ioi x from lt_of_lt_of_le hlt hy.1)]
      · by_cases hx' : y ∈ Ioi x <;> simp [gN_fn, indicator_of_notMem hy, hx']
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← hsub]
  have hI2_right : ∀ x ≥ M, I2 x = 0 := fun x hx => by
    have hgt : N < x := by
      have : N + 1 ≤ M := le_max_left _ _; linarith
    unfold I2
    have h0 : EqOn (fun y => uPlusH ℓ y * gN_fn y) (fun _ => 0) (Ioi x) := fun y hy => by
      have hnot : y ∉ Icc (-N) N := fun h => by linarith [h.2, mem_Ioi.mp hy]
      simp [gN_fn, indicator_of_notMem hnot]
    rw [setIntegral_congr_fun measurableSet_Ioi h0, MeasureTheory.integral_zero]
  have hI1_right : ∀ x ≥ M, I1 x = c1 := fun x hx => by
    have hgt : N < x := by
      have : N + 1 ≤ M := le_max_left _ _; linarith
    unfold I1 c1
    have hsub : (fun y => uMinusH ℓ y * gN_fn y) = (Iic x).indicator (fun y => uMinusH ℓ y * gN_fn y) := by
      funext y
      by_cases hy : y ∈ Icc (-N) N
      · rw [indicator_of_mem (show y ∈ Iic x from le_trans hy.2 hgt.le)]
      · by_cases hx' : y ∈ Iic x <;> simp [gN_fn, indicator_of_notMem hy, hx']
    rw [← MeasureTheory.integral_indicator measurableSet_Iic, ← hsub]
  obtain ⟨CuM, _, hCuM⟩ := exists_uMinusH_bounds
  obtain ⟨CuP, _, hCuP⟩ := exists_uPlusH_bounds
  obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn huc.continuousOn (s := Icc (-M) M)
  obtain ⟨Bu', hBu'⟩ := isCompact_Icc.exists_bound_of_continuousOn hu'c.continuousOn (s := Icc (-M) M)
  have hu2 : MemLp u 2 volume := by
    set C := max (max Bu 0 * Real.exp (a * M))
      (max (‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * 2) (‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 4))
    refine memLp_two_of_exp_decay huc (C := C)
      (le_trans (mul_nonneg (le_max_right Bu 0) (Real.exp_pos (a * M)).le) (le_max_left _ _)) hapos fun x => ?_
    by_cases hxL : x ≤ -M
    · have hxLeft : x ≤ xLeft := by
        have : -xLeft ≤ M := le_trans (le_max_left _ _) (le_max_right _ _); linarith
      have hx0 : x ≤ 0 := le_trans hxLeft xLeft_neg.le
      have hu_val : u x = (wronskH ℓ)⁻¹ * (uMinusH ℓ x * c2) := by
        unfold u; rw [hI1_left x hxL, hI2_left x hxL]; ring
      rw [hu_val, norm_mul, norm_mul]
      have h1 := (hCuM ℓ h128).1 x hxLeft
      have he : Real.exp (ℓ.re * x) ≤ Real.exp (-a * |x|) := by
        rw [abs_of_nonpos hx0]; exact Real.exp_le_exp.mpr (by have := min_le_left ℓ.re (3 / 5 : ℝ); nlinarith)
      have hC1 : ‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * 2 ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖(wronskH ℓ)⁻¹‖ * (‖uMinusH ℓ x‖ * ‖c2‖) ≤
            ‖(wronskH ℓ)⁻¹‖ * ((2 * Real.exp (ℓ.re * x)) * ‖c2‖) := by gcongr
        _ = (‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * 2) * Real.exp (ℓ.re * x) := by ring
        _ ≤ C * Real.exp (-a * |x|) := by gcongr
    · by_cases hxR : M ≤ x
      · have hxRight : xRight ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxR
        have hx0 : 0 ≤ x := le_trans (by norm_num [xRight]) hxRight
        have hu_val : u x = (wronskH ℓ)⁻¹ * (uPlusH ℓ x * c1) := by
          unfold u; rw [hI1_right x hxR, hI2_right x hxR]; ring
        rw [hu_val, norm_mul, norm_mul]
        have h1 := (hCuP ℓ h128).1 x hxRight
        have hγ := gammaL_re_ge (by linarith : ‖ℓ‖ ≤ 1 / 8)
        have he : Real.exp (-(gammaL ℓ).re * x) ≤ Real.exp (-a * |x|) := by
          rw [abs_of_nonneg hx0]
          exact Real.exp_le_exp.mpr (by have := min_le_right ℓ.re (3 / 5 : ℝ); nlinarith)
        have hC2 : ‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 4 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        calc ‖(wronskH ℓ)⁻¹‖ * (‖uPlusH ℓ x‖ * ‖c1‖) ≤
              ‖(wronskH ℓ)⁻¹‖ * ((4 * Real.exp (-(gammaL ℓ).re * x)) * ‖c1‖) := by gcongr
          _ = (‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 4) * Real.exp (-(gammaL ℓ).re * x) := by ring
          _ ≤ C * Real.exp (-a * |x|) := by gcongr
      · have hxIcc : x ∈ Icc (-M) M := ⟨le_of_lt (lt_of_not_ge hxL), le_of_lt (lt_of_not_ge hxR)⟩
        have habs : |x| ≤ M := abs_le.mpr hxIcc
        have h1 : 1 ≤ Real.exp (a * M) * Real.exp (-a * |x|) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have hC0 : max Bu 0 * Real.exp (a * M) ≤ C := le_max_left _ _
        calc ‖u x‖ ≤ max Bu 0 := (hBu x hxIcc).trans (le_max_left _ _)
          _ = max Bu 0 * 1 := (mul_one _).symm
          _ ≤ max Bu 0 * (Real.exp (a * M) * Real.exp (-a * |x|)) := by gcongr
          _ = (max Bu 0 * Real.exp (a * M)) * Real.exp (-a * |x|) := by ring
          _ ≤ C * Real.exp (-a * |x|) := by gcongr
  have hu'2 : MemLp u' 2 volume := by
    set C := max (max Bu' 0 * Real.exp (a * M))
      (max (‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * (1 + 4 * CqLeft)) (‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 16))
    refine memLp_two_of_exp_decay hu'c (C := C)
      (le_trans (mul_nonneg (le_max_right Bu' 0) (Real.exp_pos (a * M)).le) (le_max_left _ _)) hapos fun x => ?_
    by_cases hxL : x ≤ -M
    · have hxLeft : x ≤ xLeft := by
        have : -xLeft ≤ M := le_trans (le_max_left _ _) (le_max_right _ _); linarith
      have hx0 : x ≤ 0 := le_trans hxLeft xLeft_neg.le
      have hu'_val : u' x = (wronskH ℓ)⁻¹ * (uMinusH' ℓ x * c2) := by
        unfold u'; rw [hI1_left x hxL, hI2_left x hxL]; ring
      rw [hu'_val, norm_mul, norm_mul]
      have h1 := uMinusH'_left_norm_le hℓ hxLeft
      have he : Real.exp (ℓ.re * x) ≤ Real.exp (-a * |x|) := by
        rw [abs_of_nonpos hx0]; exact Real.exp_le_exp.mpr (by have := min_le_left ℓ.re (3 / 5 : ℝ); nlinarith)
      have hC1 : ‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * (1 + 4 * CqLeft) ≤ C :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hCq := CqLeft_pos
      calc ‖(wronskH ℓ)⁻¹‖ * (‖uMinusH' ℓ x‖ * ‖c2‖) ≤
            ‖(wronskH ℓ)⁻¹‖ * (((1 + 4 * CqLeft) * Real.exp (ℓ.re * x)) * ‖c2‖) := by gcongr
        _ = (‖(wronskH ℓ)⁻¹‖ * ‖c2‖ * (1 + 4 * CqLeft)) * Real.exp (ℓ.re * x) := by ring
        _ ≤ C * Real.exp (-a * |x|) := by gcongr
    · by_cases hxR : M ≤ x
      · have hxRight : xRight ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxR
        have hx0 : 0 ≤ x := le_trans (by norm_num [xRight]) hxRight
        have hu'_val : u' x = (wronskH ℓ)⁻¹ * (uPlusH' ℓ x * c1) := by
          unfold u'; rw [hI1_right x hxR, hI2_right x hxR]; ring
        rw [hu'_val, norm_mul, norm_mul]
        have h1 := uPlusH'_right_norm_le hℓ hxRight
        have he : Real.exp (-(3 / 5 : ℝ) * x) ≤ Real.exp (-a * |x|) := by
          rw [abs_of_nonneg hx0]
          exact Real.exp_le_exp.mpr (by have := min_le_right ℓ.re (3 / 5 : ℝ); nlinarith)
        have hC2 : ‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 16 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
        calc ‖(wronskH ℓ)⁻¹‖ * (‖uPlusH' ℓ x‖ * ‖c1‖) ≤
              ‖(wronskH ℓ)⁻¹‖ * ((16 * Real.exp (-(3 / 5 : ℝ) * x)) * ‖c1‖) := by gcongr
          _ = (‖(wronskH ℓ)⁻¹‖ * ‖c1‖ * 16) * Real.exp (-(3 / 5 : ℝ) * x) := by ring
          _ ≤ C * Real.exp (-a * |x|) := by gcongr
      · have hxIcc : x ∈ Icc (-M) M := ⟨le_of_lt (lt_of_not_ge hxL), le_of_lt (lt_of_not_ge hxR)⟩
        have habs : |x| ≤ M := abs_le.mpr hxIcc
        have h1 : 1 ≤ Real.exp (a * M) * Real.exp (-a * |x|) := by
          rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
        have hC0 : max Bu' 0 * Real.exp (a * M) ≤ C := le_max_left _ _
        calc ‖u' x‖ ≤ max Bu' 0 := (hBu' x hxIcc).trans (le_max_left _ _)
          _ = max Bu' 0 * 1 := (mul_one _).symm
          _ ≤ max Bu' 0 * (Real.exp (a * M) * Real.exp (-a * |x|)) := by gcongr
          _ = (max Bu' 0 * Real.exp (a * M)) * Real.exp (-a * |x|) := by ring
          _ ≤ C * Real.exp (-a * |x|) := by gcongr
  have hu''2 : MemLp u'' 2 volume := by
    have hq_mul : MemLp (fun x => ((innerQ x : ℂ) + ℓ ^ 2) * u x) 2 volume := by
      refine (hu2.norm.const_mul (1 / 2 + ‖ℓ‖ ^ 2)).mono'
        (((Complex.continuous_ofReal.comp continuous_innerQ).add continuous_const).mul huc).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul]
      have h1 : ‖(innerQ x : ℂ) + ℓ ^ 2‖ ≤ 1 / 2 + ‖ℓ‖ ^ 2 := by
        calc ‖(innerQ x : ℂ) + ℓ ^ 2‖ ≤ ‖(innerQ x : ℂ)‖ + ‖ℓ ^ 2‖ := norm_add_le _ _
          _ = innerQ x + ‖ℓ‖ ^ 2 := by
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (innerQ_pos' x), norm_pow]
          _ ≤ 1 / 2 + ‖ℓ‖ ^ 2 := by linarith [innerQ_le_half x]
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    exact hq_mul.sub hgN2
  -- Step 5: Assemble `H2Domain` membership and apply `RRes_isResolventOn.left`
  set uLp : L2R := hu2.toLp u
  have hu_rep : IsH2Rep uLp u u' u'' :=
    ⟨hu2.coeFn_toLp, hu'2, hu''2, hu_deriv, hu'_diff⟩
  have hu_mem : uLp ∈ H2Domain := ⟨u, u', u'', hu_rep⟩
  set uH2 : H2Domain := ⟨uLp, hu_mem⟩
  have hres_eq : (ℓ ^ 2) • uLp - d2SubQ uH2 = gN := by
    apply Lp.ext
    have hd2 : d2Op uH2 = hu''2.toLp u'' := d2Op_eq_toLp (u := uH2) hu_rep
    filter_upwards [Lp.coeFn_sub ((ℓ ^ 2) • uLp) (d2SubQ uH2),
      Lp.coeFn_smul (ℓ ^ 2) uLp,
      Lp.coeFn_sub (d2Op uH2) (qMult uLp),
      qMult_ae uLp, hu2.coeFn_toLp, hu''2.coeFn_toLp, hgN2.coeFn_toLp]
      with x h1 h2 h3 h4 h5 h6 h7
    have hd2x : (d2Op uH2 : ℝ → ℂ) x = u'' x := by
      rw [hd2]; exact h6
    change ((ℓ ^ 2 • uLp - d2SubQ uH2 : L2R) : ℝ → ℂ) x = (gN : ℝ → ℂ) x
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
    change ℓ ^ 2 * (uLp : ℝ → ℂ) x - ((d2Op uH2 - qMult uLp : L2R) : ℝ → ℂ) x = (gN : ℝ → ℂ) x
    rw [h3, Pi.sub_apply, hd2x, h4, h5, h7]
    unfold u''; ring
  have hleft := RRes_isResolventOn.left (ℓ ^ 2) hsq uH2
  rw [hres_eq] at hleft
  rw [hleft]
  filter_upwards [hu2.coeFn_toLp] with x hx
  rw [hx, hu_eq x]

lemma l2_norm_sq_eq_integral (h : L2R) : ‖h‖ ^ 2 = ∫ x, ‖(h : ℝ → ℂ) x‖ ^ 2 := by
  have hint : Integrable (fun x => ‖(h : ℝ → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp h).aestronglyMeasurable).mp (Lp.memLp h)
  have h1 : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪h, h⟫_ℂ = ∫ x, ((‖(h : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h3 : ((‖h‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖(h : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h1, h2, integral_complex_ofReal]
  exact Complex.ofReal_injective h3

/-- For `‖ℓ‖ ≤ deltaR`, `0 < ℓ.re`, and any `f ∈ L²(ℝ)`, the perturbed resolvent applied to
`w f` is represented a.e. by the Green kernel integral `x ↦ ∫ y, RKer ℓ x y * w(y) f(y) dy`. -/
theorem RRes_sq_wMult_ae {ℓ : ℂ} (hℓ : ‖ℓ‖ ≤ deltaR) (hre : 0 < ℓ.re) (f : L2R) :
    (RRes (ℓ ^ 2) (wMult f) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ y, RKer ℓ x y * ((uVec y : ℂ) * f y) := by
  obtain ⟨CR, hCR_pos, hCR⟩ := exists_RKer_bounds
  have hR_unif : ∀ x y : ℝ, ‖RKer ℓ x y‖ ≤ CR * Real.exp (|y| / 32) := (hCR ℓ hℓ).2.2 hre.le
  have h128 : ‖ℓ‖ ≤ 1 / 128 := hℓ.trans deltaR_le
  set g : L2R := wMult f with hgdef
  let gN_fn : ℕ → ℝ → ℂ := fun N => (Icc (-(N : ℝ)) N).indicator (g : ℝ → ℂ)
  let gN : ℕ → L2R := fun N => ((Lp.memLp g).indicator measurableSet_Icc.nullMeasurableSet).toLp (gN_fn N)
  -- Step 1: `gN N → g` in `L2R`
  have hgN_tendsto : Tendsto gN atTop (𝓝 g) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq : Tendsto (fun N : ℕ => ‖gN N - g‖ ^ 2) atTop (𝓝 0) := by
      have hbound : Integrable (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2) volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.memLp g).aestronglyMeasurable).mp (Lp.memLp g)
      have hdom : Tendsto (fun N : ℕ => ∫ x, ((Icc (-(N : ℝ)) N)ᶜ).indicator (fun t => ‖(g : ℝ → ℂ) t‖ ^ 2) x)
          atTop (𝓝 (∫ _x : ℝ, (0 : ℝ))) := by
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖(g : ℝ → ℂ) x‖ ^ 2)
          (fun N => hbound.aestronglyMeasurable.indicator measurableSet_Icc.compl) hbound
          (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
        · by_cases hx : x ∈ (Icc (-(N : ℝ)) N)ᶜ
          · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          · rw [indicator_of_notMem hx, norm_zero]; positivity
        · refine tendsto_const_nhds.congr' ?_
          obtain ⟨M, hM⟩ := exists_nat_gt |x|
          filter_upwards [eventually_ge_atTop M] with N hN
          have hxI : x ∈ Icc (-(N : ℝ)) N := abs_le.mp (le_trans hM.le (Nat.cast_le.mpr hN))
          rw [indicator_of_notMem (notMem_compl_iff.mpr hxI)]
      rw [MeasureTheory.integral_zero] at hdom
      refine hdom.congr fun N => ?_
      rw [l2_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (gN N) g,
        ((Lp.memLp g).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp]
        with x h1 h2
      rw [h1, Pi.sub_apply, h2]
      by_cases hx : x ∈ Icc (-(N : ℝ)) N
      · rw [indicator_of_mem hx, indicator_of_notMem (notMem_compl_iff.mpr hx), sub_self,
          norm_zero, zero_pow two_ne_zero]
      · rw [indicator_of_notMem hx, indicator_of_mem (mem_compl hx), zero_sub, norm_neg]
    have hrt := hsq.sqrt
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun N => Real.sqrt_sq (norm_nonneg _)
  have hRes_tendsto : Tendsto (fun N : ℕ => RRes (ℓ ^ 2) (gN N)) atTop (𝓝 (RRes (ℓ ^ 2) g)) :=
    (RRes (ℓ ^ 2)).continuous.continuousAt.tendsto.comp hgN_tendsto
  -- Step 2: Uniform integrable majorant for `y ↦ RKer ℓ x y * w(y) f(y)`
  let maj : ℝ → ℝ := fun y => (CR * CwDecay) * Real.exp (-(29 / 96 : ℝ) * |y|) * ‖(f : ℝ → ℂ) y‖
  have hmaj_int : Integrable maj volume := by
    have hexp2 : MemLp (fun y : ℝ => (CR * CwDecay) * Real.exp (-(29 / 96 : ℝ) * |y|)) 2 volume := by
      have hc : Continuous fun y : ℝ => (CR * CwDecay) * Real.exp (-(29 / 96 : ℝ) * |y|) := by fun_prop
      rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
      refine ((integrable_exp_neg_mul_abs (by norm_num : (0 : ℝ) < 2 * (29 / 96))).const_mul
        ((CR * CwDecay) ^ 2)).mono' (hc.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
        abs_of_nonneg (by have := CwDecay_pos; positivity)]
      have : ((CR * CwDecay) * Real.exp (-(29 / 96 : ℝ) * |y|)) ^ 2 =
          (CR * CwDecay) ^ 2 * Real.exp (-(2 * (29 / 96 : ℝ)) * |y|) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [this]
    exact hexp2.integrable_mul (Lp.memLp f).norm
  have hdom_y : ∀ x y : ℝ, ‖RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)‖ ≤ maj y := fun x y => by
    have hu_nn : 0 ≤ uVec y := Real.sqrt_nonneg (thV y)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu_nn]
    have h1 := hR_unif x y
    have h2 := uVec_le_exp_neg_third y
    have h3 : Real.exp (|y| / 32) * Real.exp (-|y| / 3) = Real.exp (-(29 / 96 : ℝ) * |y|) := by
      rw [← Real.exp_add]; congr 1; ring
    have hCw := CwDecay_pos
    calc ‖RKer ℓ x y‖ * (uVec y * ‖(f : ℝ → ℂ) y‖) ≤
          (CR * Real.exp (|y| / 32)) * ((CwDecay * Real.exp (-|y| / 3)) * ‖(f : ℝ → ℂ) y‖) := by gcongr
      _ = (CR * CwDecay) * (Real.exp (|y| / 32) * Real.exp (-|y| / 3)) * ‖(f : ℝ → ℂ) y‖ := by ring
      _ = maj y := by rw [h3]
  let uN : ℕ → ℝ → ℂ := fun N x => ∫ y in Icc (-(N : ℝ)) N, RKer ℓ x y * (g : ℝ → ℂ) y
  let uInf : ℝ → ℂ := fun x => ∫ y, RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)
  have huN_eq : ∀ N x, uN N x = ∫ y, (Icc (-(N : ℝ)) N).indicator
      (fun y => RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)) y := fun N x => by
    unfold uN
    rw [MeasureTheory.integral_indicator measurableSet_Icc]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [wMult_ae f] with y hy _
    rw [hgdef, hy]
  have h64 : ‖ℓ‖ ≤ 1 / 64 := le_trans h128 (by norm_num)
  have huN_tendsto : ∀ x : ℝ, Tendsto (fun N : ℕ => uN N x) atTop (𝓝 (uInf x)) := fun x => by
    have hcontR : Continuous (fun y => RKer ℓ x y) := RKer_continuous_right h64 x
    have hmeas : AEStronglyMeasurable (fun y => RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)) volume :=
      hcontR.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp continuous_uVec).aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence maj
      (fun N => hmeas.indicator measurableSet_Icc) hmaj_int
      (fun N => Eventually.of_forall fun y => by
        by_cases hy : y ∈ Icc (-(N : ℝ)) N
        · rw [indicator_of_mem hy]; exact hdom_y x y
        · rw [indicator_of_notMem hy, norm_zero]
          have := CwDecay_pos; positivity)
      (Eventually.of_forall fun y => by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨M, hM⟩ := exists_nat_gt |y|
        filter_upwards [eventually_ge_atTop M] with N hN
        rw [indicator_of_mem (abs_le.mp (le_trans hM.le (Nat.cast_le.mpr hN)))])
    exact h.congr fun N => (huN_eq N x).symm
  set K0 := ∫ y, maj y with hK0def
  have hK0_nn : 0 ≤ K0 := integral_nonneg fun y => by have := CwDecay_pos; positivity
  have huN_bd : ∀ N x, ‖uN N x‖ ≤ K0 := fun N x => by
    rw [huN_eq N x]
    calc ‖∫ y, (Icc (-(N : ℝ)) N).indicator (fun y => RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)) y‖ ≤
          ∫ y, ‖(Icc (-(N : ℝ)) N).indicator (fun y => RKer ℓ x y * ((uVec y : ℂ) * (f : ℝ → ℂ) y)) y‖ :=
            norm_integral_le_integral_norm _
      _ ≤ ∫ y, maj y := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hmaj_int
              (Eventually.of_forall fun y => ?_)
            dsimp only
            by_cases hy : y ∈ Icc (-(N : ℝ)) N
            · rw [indicator_of_mem hy]; exact hdom_y x y
            · rw [indicator_of_notMem hy, norm_zero]; have := CwDecay_pos; positivity
  have huInf_bd : ∀ x, ‖uInf x‖ ≤ K0 := fun x =>
    le_of_tendsto (huN_tendsto x).norm (Eventually.of_forall fun N => huN_bd N x)
  -- Step 3: Show `uInf` is measurable (pointwise limit of continuous/a.e.-eq functions)
  have huN_ae : ∀ N : ℕ, (RRes (ℓ ^ 2) (gN N) : ℝ → ℂ) =ᵐ[volume] uN N := fun N =>
    RRes_sq_apply_compact hℓ hre (Nat.cast_nonneg N) g
  have huN_meas : ∀ N : ℕ, AEStronglyMeasurable (uN N) volume := fun N =>
    (Lp.memLp (RRes (ℓ ^ 2) (gN N))).aestronglyMeasurable.congr (huN_ae N)
  have huInf_meas : AEStronglyMeasurable uInf volume :=
    aestronglyMeasurable_of_tendsto_ae atTop huN_meas (Eventually.of_forall huN_tendsto)
  -- Step 4: On every compact interval `[-M, M]`, `RRes (ℓ^2) g =ᵐ uInf`
  have hM_ae : ∀ M : ℕ, (RRes (ℓ ^ 2) g : ℝ → ℂ) =ᵐ[volume.restrict (Icc (-(M : ℝ)) M)] uInf := by
    intro M
    set s := Icc (-(M : ℝ)) M
    have hfin : IsFiniteMeasure (volume.restrict s) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have hI_diff : IntegrableOn (fun x => ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2) s volume := by
      have h1 : IntegrableOn (fun x => ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x‖ ^ 2) s volume :=
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)).integrableOn
      have h2 : IntegrableOn (fun _x : ℝ => K0 ^ 2) s volume := integrableOn_const (by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      refine ((h1.add h2).const_mul 2).mono'
        ((((Lp.memLp _).aestronglyMeasurable.sub huInf_meas).norm.pow 2).restrict)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      have hsub := norm_sub_le ((RRes (ℓ ^ 2) g : ℝ → ℂ) x) (uInf x)
      have hb := huInf_bd x
      have : (‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x‖ + ‖uInf x‖) ^ 2 ≤
          2 * (‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x‖ ^ 2 + ‖uInf x‖ ^ 2) := by
        nlinarith [sq_nonneg (‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x‖ - ‖uInf x‖)]
      have : ‖uInf x‖ ^ 2 ≤ K0 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      have : ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2 ≤
          (‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x‖ + ‖uInf x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hsub 2
      linarith
    have hRHS_tendsto : Tendsto (fun N : ℕ =>
        2 * ‖RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N)‖ ^ 2 +
          2 * ∫ x in s, ‖uN N x - uInf x‖ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => 2 * ‖RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N)‖ ^ 2) atTop (𝓝 0) := by
        have ht : Tendsto (fun N : ℕ => ‖RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N)‖) atTop (𝓝 0) := by
          have := (tendsto_iff_norm_sub_tendsto_zero.mp hRes_tendsto).congr fun N => norm_sub_rev _ _
          exact this
        simpa using (ht.pow 2).const_mul 2
      have h2 : Tendsto (fun N : ℕ => 2 * ∫ x in s, ‖uN N x - uInf x‖ ^ 2) atTop (𝓝 0) := by
        have hdom : Tendsto (fun N : ℕ => ∫ x in s, ‖uN N x - uInf x‖ ^ 2) atTop
            (𝓝 (∫ _x in s, (0 : ℝ))) := by
          refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => (2 * K0) ^ 2)
            (fun N => (((huN_meas N).sub huInf_meas).norm.pow 2).restrict)
            (integrable_const _)
            (fun N => Eventually.of_forall fun x => ?_)
            (Eventually.of_forall fun x => ?_)
          · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hle : ‖uN N x - uInf x‖ ≤ 2 * K0 :=
              (norm_sub_le _ _).trans (by linarith [huN_bd N x, huInf_bd x])
            exact pow_le_pow_left₀ (norm_nonneg _) hle 2
          · simpa using ((huN_tendsto x).sub (tendsto_const_nhds (x := uInf x))).norm.pow 2
        rw [MeasureTheory.integral_zero] at hdom
        simpa using hdom.const_mul 2
      simpa using h1.add h2
    have hle_N : ∀ N : ℕ, ∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2 ≤
        2 * ‖RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N)‖ ^ 2 + 2 * ∫ x in s, ‖uN N x - uInf x‖ ^ 2 := by
      intro N
      have h_int1 : IntegrableOn (fun x => ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ ^ 2) s volume := by
        have h1 : Integrable (fun x => ‖(RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N) : L2R) x‖ ^ 2) volume :=
          (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
        refine h1.integrableOn.congr ?_
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (RRes (ℓ ^ 2) g) (RRes (ℓ ^ 2) (gN N))),
          ae_restrict_of_ae (huN_ae N)] with x hx1 hx2
        rw [hx1, Pi.sub_apply, hx2]
      have h_int2 : IntegrableOn (fun x => ‖uN N x - uInf x‖ ^ 2) s volume :=
        (integrable_const ((2 * K0) ^ 2)).mono'
          ((((huN_meas N).sub huInf_meas).norm.pow 2).restrict)
          (Eventually.of_forall fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (by linarith [huN_bd N x, huInf_bd x])) 2)
      have hpt : ∀ x : ℝ, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2 ≤
          2 * ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ ^ 2 + 2 * ‖uN N x - uInf x‖ ^ 2 := fun x => by
        have htri : ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ≤
            ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ + ‖uN N x - uInf x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ - ‖uN N x - uInf x‖)]
      have h1 : ∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2 ≤
          2 * (∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ ^ 2) +
            2 * (∫ x in s, ‖uN N x - uInf x‖ ^ 2) := by
        rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
          ← integral_add (h_int1.const_mul 2) (h_int2.const_mul 2)]
        exact integral_mono hI_diff ((h_int1.const_mul 2).add (h_int2.const_mul 2)) hpt
      have h2 : ∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ ^ 2 ≤
          ‖RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N)‖ ^ 2 := by
        rw [l2_norm_sq_eq_integral]
        have hcongr : ∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uN N x‖ ^ 2 =
            ∫ x in s, ‖(RRes (ℓ ^ 2) g - RRes (ℓ ^ 2) (gN N) : L2R) x‖ ^ 2 := by
          refine setIntegral_congr_ae measurableSet_Icc ?_
          filter_upwards [Lp.coeFn_sub (RRes (ℓ ^ 2) g) (RRes (ℓ ^ 2) (gN N)), huN_ae N] with x hx1 hx2 _
          rw [hx1, Pi.sub_apply, hx2]
        rw [hcongr]
        exact setIntegral_le_integral
          ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _))
          (Eventually.of_forall fun _ => sq_nonneg _)
      linarith
    have hzero : ∫ x in s, ‖(RRes (ℓ ^ 2) g : ℝ → ℂ) x - uInf x‖ ^ 2 = 0 :=
      le_antisymm (ge_of_tendsto hRHS_tendsto (Eventually.of_forall hle_N))
        (integral_nonneg fun _ => sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hI_diff).mp hzero
    filter_upwards [hae0] with x hx
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  have hall : ∀ᵐ x ∂volume, ∀ M : ℕ, x ∈ Icc (-(M : ℝ)) M → (RRes (ℓ ^ 2) g : ℝ → ℂ) x = uInf x := by
    rw [ae_all_iff]
    intro M
    exact (ae_restrict_iff' measurableSet_Icc).mp (hM_ae M)
  filter_upwards [hall] with x hx
  obtain ⟨M, hM⟩ := exists_nat_gt |x|
  exact hx M (abs_le.mp hM.le)

end ThermoBlowup.InnerCount

