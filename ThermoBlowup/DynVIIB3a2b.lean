/-
Copyright (c) 2026. All rights reserved.

# Track EVIIB (Part 3a2b): `#41 uc8:pinned` Helpers — Steps 3 & 5a

Strip interior derivative bound, Green's identity, reduction of order (`pinned_strip_step`),
and weighted `X²` upper/lower/dilation bounds (`pinned_x2_bounds`), each decomposed into focused
sub-lemmas for low elaboration memory.
-/
import ThermoBlowup.DynVIIB3a2a

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.VIIB.PinnedInternal

private noncomputable def stripX (P η : ℝ) : ℝ := 1 + (η - innerC0) / P

private noncomputable def stripCF (a K Np_val : ℝ) (Np_deg : ℕ) : ℝ :=
  (20 + 4 * K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20

private noncomputable def stripResF (ν a P μ lam K : ℝ) (E f u u1 v : ℝ → ℝ) (η : ℝ) : ℝ :=
  let X := stripX P
  let dstar := u (X (-(K * Real.log P))) + v (X (-(K * Real.log P)))
  (E (X η) / (ν * P ^ 2) * (1 - f (X η)) - innerQ η * (1 - innerTheta η)) * u (X η) +
  (E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η) * (u (X η) + v (X η)) +
  innerQ η * innerTheta η * ((u (X η) + v (X η)) - dstar) +
  a * X η / (ν * P) * (u1 (X η) / P) + (lam - μ) / (ν * P ^ 2) * u (X η)

set_option maxHeartbeats 600000 in
private lemma pinned_strip_deriv_bound {ν a P μ lam K A0 : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hA0_nn : 0 ≤ A0)
    (h3a_P : 3 * a / P ≤ 1)
    (hxm1_pos : 0 ≤ cutPoint (-K) P - 1 / P) (hxZ_le2 : cutPoint K P ≤ 2)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hA0_def : A0 = sSup ((fun x => |u x| + |v x|) '' Icc (cutPoint (-K) P) (cutPoint K P)))
    (hcold_val : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0) :
    ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u1 (stripX P η) / P| ≤ 500 * A0 ∧ |v1 (stripX P η) / P| ≤ 500 * A0 := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  set Z := K * Real.log P
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set U2 : ℝ → ℝ := fun η => u2 (X η) / P ^ 2
  set V : ℝ → ℝ := fun η => v (X η)
  set V1 : ℝ → ℝ := fun η => v1 (X η) / P
  set V2 : ℝ → ℝ := fun η => v2 (X η) / P ^ 2
  have hX_d : ∀ η, HasDerivAt X P⁻¹ η := fun η => by
    unfold X stripX; convert ((hasDerivAt_id' η).sub_const innerC0 |>.div_const P).const_add 1 using 1; ring
  have hU_d : ∀ η, HasDerivAt U (U1 η) η := fun η =>
    ((hu_d (X η)).comp η (hX_d η)).congr_deriv (by unfold U1; rw [div_eq_mul_inv])
  have hU1_d : ∀ η, HasDerivAt U1 (U2 η) η := fun η =>
    (((hu1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold U2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hV_d : ∀ η, HasDerivAt V (V1 η) η := fun η =>
    ((hv_d (X η)).comp η (hX_d η)).congr_deriv (by unfold V1; rw [div_eq_mul_inv])
  have hV1_d : ∀ η, HasDerivAt V1 (V2 η) η := fun η =>
    (((hv1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold V2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hX_mem_Icc : ∀ η ∈ Icc (-Z) Z, X η ∈ Icc xc xZ := fun η hη => by
    unfold Z at hη; unfold X stripX xc xZ cutPoint
    constructor
    · have : -K * Real.log P - innerC0 ≤ η - innerC0 := by linarith only [hη.1]
      linarith only [div_le_div_of_nonneg_right this hP0.le]
    · have : η - innerC0 ≤ K * Real.log P - innerC0 := by linarith only [hη.2]
      linarith only [div_le_div_of_nonneg_right this hP0.le]
  have hX_mem_ext : ∀ η ∈ Icc (-Z - 1) Z, 0 ≤ X η ∧ X η ≤ 2 := fun η hη => by
    unfold Z at hη
    constructor
    · have h1 : xc - 1 / P ≤ X η := by
        unfold X stripX xc cutPoint
        have : -K * Real.log P - 1 - innerC0 ≤ η - innerC0 := by linarith only [hη.1]
        have hd := div_le_div_of_nonneg_right this hP0.le
        have heq : (-K * Real.log P - 1 - innerC0) / P = (-K * Real.log P - innerC0) / P - 1 / P := by ring
        linarith only [hd, heq]
      linarith only [hxm1_pos, h1]
    · have h2 : X η ≤ xZ := by
        unfold X stripX xZ cutPoint
        have : η - innerC0 ≤ K * Real.log P - innerC0 := by linarith only [hη.2]
        linarith only [div_le_div_of_nonneg_right this hP0.le]
      exact h2.trans hxZ_le2
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have hA0_bdd : BddAbove ((fun x => |u x| + |v x|) '' Icc xc xZ) :=
    (isCompact_Icc.image_of_continuousOn (hu_c.abs.add hv_c.abs).continuousOn).bddAbove
  have hstrip_A0 : ∀ η ∈ Icc (-Z) Z, |U η| + |V η| ≤ A0 := fun η hη => by
    rw [hA0_def]; exact le_csSup hA0_bdd ⟨X η, hX_mem_Icc η hη, rfl⟩
  have hext_2A0 : ∀ η ∈ Icc (-Z - 1) Z, |U η| + |V η| ≤ 2 * A0 := fun η hη => by
    by_cases h1 : -Z ≤ η
    · linarith only [hstrip_A0 η ⟨h1, hη.2⟩, hA0_nn]
    · push Not at h1
      have hX_le : X η ≤ xc := by
        unfold Z at h1; unfold X stripX xc cutPoint
        have : η - innerC0 ≤ -K * Real.log P - innerC0 := by linarith only [h1]
        linarith only [div_le_div_of_nonneg_right this hP0.le]
      exact hcold_val (X η) ⟨(hX_mem_ext η hη).1, hX_le⟩
  have hU1V1_strip : ∀ η ∈ Icc (-Z) Z, |U1 η| ≤ 500 * A0 ∧ |V1 η| ≤ 500 * A0 := by
    intro η hη
    have hsub : Icc (η - 1) η ⊆ Icc (-Z - 1) Z := fun s hs => ⟨by linarith only [hη.1, hs.1], hs.2.trans hη.2⟩
    have hb_u : ∀ s ∈ Icc (η - 1) η, |a * X s / (ν * P)| ≤ 1 := fun s hs => by
      have hm := hX_mem_ext s (hsub hs)
      have hXs0 : 0 ≤ X s := hm.1
      rw [abs_of_nonneg (by positivity)]
      calc a * X s / (ν * P) ≤ a * 2 / (2 / 3 * P) :=
            div_le_div₀ (by positivity) (by nlinarith only [ha0, hm.2]) (by positivity) (by nlinarith only [hν23, hP0])
        _ = 3 * a / P := by field_simp [hP0.ne']
        _ ≤ 1 := h3a_P
    have hFU : ∀ s ∈ Icc (η - 1) η,
        |(lam - μ) / (ν * P ^ 2) * U s + E (X s) / (ν * P ^ 2) * (U s + f (X s) * V s)| ≤ 50 * A0 := fun s hs => by
      have hm := hX_mem_ext s (hsub hs)
      have hUV := hext_2A0 s (hsub hs)
      have h1 : |(lam - μ) / (ν * P ^ 2) * U s| ≤ 2 * A0 := by
        have hc : (lam - μ) / (ν * P ^ 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : 3 * a ≤ P := (div_le_one hP0).mp h3a_P
          nlinarith only [hlam_hi, hμ0, this, hP1e8, hν23]
        rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith only [hlam_lo, hμ1, ha5]) (by positivity))]
        exact mul_le_of_le_one_left (abs_nonneg _) hc |>.trans (by linarith only [hUV, abs_nonneg (V s)])
      have h2 : |E (X s) / (ν * P ^ 2) * U s| ≤ 18 * A0 := by
        rw [abs_mul, abs_of_pos (div_pos (hEf_pos (X s) hm.1).2 (by positivity))]
        have hq : E (X s) / (ν * P ^ 2) ≤ 9 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hE_global (X s) hm.1, hν23, sq_nonneg P]
        have hu := le_trans (le_add_of_nonneg_right (abs_nonneg (V s))) hUV
        exact (mul_le_mul hq hu (abs_nonneg _) (by norm_num)).trans (by linarith only [hA0_nn])
      have h3 : |E (X s) * f (X s) / (ν * P ^ 2) * V s| ≤ 30 * A0 := by
        rw [abs_mul, abs_of_pos (div_pos (mul_pos (hEf_pos (X s) hm.1).2 (hEf_pos (X s) hm.1).1) (by positivity))]
        have hqf : E (X s) * f (X s) / (ν * P ^ 2) ≤ 15 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith only [hEf_global (X s) hm.1, hν23, sq_nonneg P]
        have hv := le_trans (le_add_of_nonneg_left (abs_nonneg (U s))) hUV
        exact (mul_le_mul hqf hv (abs_nonneg _) (by norm_num)).trans (by linarith only [hA0_nn])
      have heq : (lam - μ) / (ν * P ^ 2) * U s + E (X s) / (ν * P ^ 2) * (U s + f (X s) * V s) =
          (lam - μ) / (ν * P ^ 2) * U s + E (X s) / (ν * P ^ 2) * U s + E (X s) * f (X s) / (ν * P ^ 2) * V s := by ring
      rw [heq]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith only [h1, h2, h3])
    have he2 : Real.exp (2 * 1) ≤ 8 := by
      rw [mul_one, show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 2).trans (by norm_num)
    have hsu := strip_deriv_bound (η₀ := η) (b₀ := 1) (M := 2 * A0) (Fs := 50 * A0)
      (y := U) (y' := U1) (y'' := U2) (b := fun s => a * X s / (ν * P))
      (F := fun s => (lam - μ) / (ν * P ^ 2) * U s + E (X s) / (ν * P ^ 2) * (U s + f (X s) * V s))
      (by unfold X stripX; fun_prop) hb_u
      (fun s _ => (hU_d s).continuousAt.continuousWithinAt) (fun s _ => hU_d s) (fun s _ => hU1_d s)
      (fun s hs => by
        have h1 := hode1 (X s) (hX_mem_ext s (hsub (Ioc_subset_Icc_self hs))).1
        have h2 : ν * u2 (X s) = a * X s * u1 (X s) + (lam - μ) * u (X s) + E (X s) * (u (X s) + f (X s) * v (X s)) := by
          linarith only [h1]
        simp only [U2, U1, U, V]
        have : u2 (X s) / P ^ 2 = (ν * u2 (X s)) / (ν * P ^ 2) := by field_simp [hν0.ne', hP0.ne']
        rw [this, h2]; field_simp [hν0.ne', hP0.ne']; ring)
      (fun s hs => le_trans (le_add_of_nonneg_right (abs_nonneg (V s))) (hext_2A0 s (hsub hs))) hFU
    have hsv := strip_deriv_bound (η₀ := η) (b₀ := 1) (M := 2 * A0) (Fs := 50 * A0)
      (y := V) (y' := V1) (y'' := V2) (b := fun s => a * X s / P)
      (F := fun s => lam / P ^ 2 * V s - ν⁻¹ * E (X s) / P ^ 2 * (U s + f (X s) * V s))
      (by unfold X stripX; fun_prop)
      (fun s hs => by
        have hm := hX_mem_ext s (hsub hs); have hXs0 : 0 ≤ X s := hm.1; rw [abs_of_nonneg (by positivity)]
        calc a * X s / P ≤ 2 * a / P := div_le_div_of_nonneg_right (by nlinarith only [ha0, hm.2]) hP0.le
          _ ≤ 3 * a / P := div_le_div_of_nonneg_right (by linarith only [ha0]) hP0.le
          _ ≤ 1 := h3a_P)
      (fun s _ => (hV_d s).continuousAt.continuousWithinAt) (fun s _ => hV_d s) (fun s _ => hV1_d s)
      (fun s hs => by
        have h2 := hode2 (X s) (hX_mem_ext s (hsub (Ioc_subset_Icc_self hs))).1
        simp only [V2, V1, U, V]
        have hv2 : v2 (X s) = a * X s * v1 (X s) + lam * v (X s) - ν⁻¹ * E (X s) * (u (X s) + f (X s) * v (X s)) := by
          linarith only [h2]
        rw [hv2]; field_simp [hP0.ne']; ring)
      (fun s hs => le_trans (le_add_of_nonneg_left (abs_nonneg (U s))) (hext_2A0 s (hsub hs)))
      (fun s hs => by
        have hm := hX_mem_ext s (hsub hs); have hUV := hext_2A0 s (hsub hs)
        have h1 : |lam / P ^ 2 * V s| ≤ 2 * A0 := by
          have hc : lam / P ^ 2 ≤ 1 := by
            rw [div_le_one (by positivity)]; have : 3 * a ≤ P := (div_le_one hP0).mp h3a_P
            nlinarith only [hlam_hi, this, hP1e8]
          rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith only [hlam_lo, ha0]) (by positivity))]
          exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (by linarith only [hUV, abs_nonneg (U s)])
        have h2 : |ν⁻¹ * E (X s) / P ^ 2 * U s| ≤ 18 * A0 := by
          rw [abs_mul, abs_of_pos (div_pos (mul_pos (inv_pos.mpr hν0) (hEf_pos (X s) hm.1).2) (by positivity))]
          have hq : ν⁻¹ * E (X s) / P ^ 2 ≤ 9 := by
            have e : ν⁻¹ * E (X s) / P ^ 2 = E (X s) / (ν * P ^ 2) := by field_simp [hν0.ne', hP0.ne']
            rw [e, div_le_iff₀ (by positivity)]; nlinarith only [hE_global (X s) hm.1, hν23, sq_nonneg P]
          exact (mul_le_mul hq (le_trans (le_add_of_nonneg_right (abs_nonneg (V s))) hUV) (abs_nonneg _) (by norm_num)).trans (by linarith only [hA0_nn])
        have h3 : |ν⁻¹ * E (X s) * f (X s) / P ^ 2 * V s| ≤ 30 * A0 := by
          rw [abs_mul, abs_of_pos (div_pos (mul_pos (mul_pos (inv_pos.mpr hν0) (hEf_pos (X s) hm.1).2) (hEf_pos (X s) hm.1).1) (by positivity))]
          have hqf : ν⁻¹ * E (X s) * f (X s) / P ^ 2 ≤ 15 := by
            have e : ν⁻¹ * E (X s) * f (X s) / P ^ 2 = E (X s) * f (X s) / (ν * P ^ 2) := by field_simp [hν0.ne', hP0.ne']
            rw [e, div_le_iff₀ (by positivity)]; nlinarith only [hEf_global (X s) hm.1, hν23, sq_nonneg P]
          exact (mul_le_mul hqf (le_trans (le_add_of_nonneg_left (abs_nonneg (U s))) hUV) (abs_nonneg _) (by norm_num)).trans (by linarith only [hA0_nn])
        have heq : lam / P ^ 2 * V s - ν⁻¹ * E (X s) / P ^ 2 * (U s + f (X s) * V s) =
            lam / P ^ 2 * V s - ν⁻¹ * E (X s) / P ^ 2 * U s - ν⁻¹ * E (X s) * f (X s) / P ^ 2 * V s := by ring
        rw [heq]
        exact ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans (by linarith only [h1, h2, h3]))
    exact ⟨hsu.trans (by nlinarith only [he2, hA0_nn]), hsv.trans (by nlinarith only [he2, hA0_nn])⟩
  exact hU1V1_strip

set_option maxHeartbeats 600000 in
private lemma pinned_strip_D_diff {ν a P μ lam K ϖj A0 : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hK10 : 10 ≤ K)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hlogPa : Real.log P ≤ a)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hxm1_pos : 0 ≤ cutPoint (-K) P - 1 / P) (hxZ_le2 : cutPoint K P ≤ 2)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hstrip_A0 : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P), |u (stripX P η)| + |v (stripX P η)| ≤ A0)
    (hU1V1_strip : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u1 (stripX P η) / P| ≤ 500 * A0 ∧ |v1 (stripX P η) / P| ≤ 500 * A0)
    (hcold_end : |u1 (cutPoint (-K) P)| + |v1 (cutPoint (-K) P)| ≤ 20 * a * ϖj * A0) :
    let Z := K * Real.log P
    let D : ℝ → ℝ := fun η => u (stripX P η) + v (stripX P η)
    ∀ η ∈ Icc (-Z) Z, |D η - D (-Z)| ≤ 40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hνi_le : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
  set Z := K * Real.log P
  have hZ_Ka : Z ≤ K * a := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hK10])
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set U2 : ℝ → ℝ := fun η => u2 (X η) / P ^ 2
  set V : ℝ → ℝ := fun η => v (X η)
  set V1 : ℝ → ℝ := fun η => v1 (X η) / P
  set V2 : ℝ → ℝ := fun η => v2 (X η) / P ^ 2
  set D : ℝ → ℝ := fun η => U η + V η
  set D1 : ℝ → ℝ := fun η => U1 η + V1 η
  set D2 : ℝ → ℝ := fun η => U2 η + V2 η
  have hX_d : ∀ η, HasDerivAt X P⁻¹ η := fun η => by
    unfold X stripX; convert ((hasDerivAt_id' η).sub_const innerC0 |>.div_const P).const_add 1 using 1; ring
  have hU_d : ∀ η, HasDerivAt U (U1 η) η := fun η =>
    ((hu_d (X η)).comp η (hX_d η)).congr_deriv (by unfold U1; rw [div_eq_mul_inv])
  have hU1_d : ∀ η, HasDerivAt U1 (U2 η) η := fun η =>
    (((hu1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold U2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hV_d : ∀ η, HasDerivAt V (V1 η) η := fun η =>
    ((hv_d (X η)).comp η (hX_d η)).congr_deriv (by unfold V1; rw [div_eq_mul_inv])
  have hV1_d : ∀ η, HasDerivAt V1 (V2 η) η := fun η =>
    (((hv1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold V2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hD_d : ∀ η, HasDerivAt D (D1 η) η := fun η => (hU_d η).add (hV_d η)
  have hD1_d : ∀ η, HasDerivAt D1 (D2 η) η := fun η => (hU1_d η).add (hV1_d η)
  have hX_mZ : X (-Z) = xc := by unfold X stripX xc Z cutPoint; ring
  have hX_mem_ext : ∀ η ∈ Icc (-Z - 1) Z, 0 ≤ X η ∧ X η ≤ 2 := fun η hη => by
    unfold Z at hη
    constructor
    · have h1 : xc - 1 / P ≤ X η := by
        unfold X stripX xc cutPoint
        have : -K * Real.log P - 1 - innerC0 ≤ η - innerC0 := by linarith only [hη.1]
        have hd := div_le_div_of_nonneg_right this hP0.le
        have heq : (-K * Real.log P - 1 - innerC0) / P = (-K * Real.log P - innerC0) / P - 1 / P := by ring
        linarith only [hd, heq]
      linarith only [hxm1_pos, h1]
    · have h2 : X η ≤ xZ := by
        unfold X stripX xZ cutPoint
        have : η - innerC0 ≤ K * Real.log P - innerC0 := by linarith only [hη.2]
        linarith only [div_le_div_of_nonneg_right this hP0.le]
      exact h2.trans hxZ_le2
  have hD2_bd : ∀ η ∈ Icc (-Z) Z, |D2 η| ≤ 10000 * a * A0 / P := by
    intro η hη
    have hm := hX_mem_ext η ⟨by linarith only [hη.1], hη.2⟩
    have h1 := hode1 (X η) hm.1; have h2 := hode2 (X η) hm.1
    have hDt := Dtilde_equation (lam := lam) (μ := μ) (ν := ν) (L := ν⁻¹) (a := a) (x := X η)
      (u := u (X η)) (u' := u1 (X η)) (u'' := u2 (X η)) (v := v (X η)) (v' := v1 (X η)) (v'' := v2 (X η))
      (R := E (X η) * (u (X η) + f (X η) * v (X η))) (inv_mul_cancel₀ hν0.ne') (by linarith only [h1]) (by linarith only [h2])
    have heq : D2 η = a * X η / P * (ν⁻¹ * U1 η + V1 η) + lam / P ^ 2 * (ν⁻¹ * U η + V η) - ν⁻¹ * μ / P ^ 2 * U η := by
      simp only [D2, U2, V2, U1, V1, U, V]
      have : u2 (X η) + v2 (X η) = a * X η * (ν⁻¹ * u1 (X η) + v1 (X η)) + lam * (ν⁻¹ * u (X η) + v (X η)) -
          ν⁻¹ * μ * u (X η) := by linarith only [hDt]
      rw [← add_div, this]; field_simp [hP0.ne']
    rw [heq]
    have hUV := hstrip_A0 η hη; have hUV1 := hU1V1_strip η hη
    have hXη0 : 0 ≤ X η := hm.1
    have h1a : |a * X η / P * (ν⁻¹ * U1 η + V1 η)| ≤ 2500 * a * A0 / P := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h1b : |ν⁻¹ * U1 η + V1 η| ≤ 1250 * A0 := by
        calc |ν⁻¹ * U1 η + V1 η| ≤ |ν⁻¹ * U1 η| + |V1 η| := abs_add_le _ _
          _ = ν⁻¹ * |U1 η| + |V1 η| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          _ ≤ (3 / 2) * (500 * A0) + 500 * A0 := add_le_add (mul_le_mul hνi_le hUV1.1 (abs_nonneg _) (by norm_num)) hUV1.2
          _ = 1250 * A0 := by ring
      calc a * X η / P * |ν⁻¹ * U1 η + V1 η| ≤ (a * 2 / P) * (1250 * A0) :=
            mul_le_mul (div_le_div_of_nonneg_right (by nlinarith only [ha0, hm.2]) hP0.le) h1b (abs_nonneg _) (by positivity)
        _ = 2500 * a * A0 / P := by ring
    have h2a : |lam / P ^ 2 * (ν⁻¹ * U η + V η)| ≤ 10 * a * A0 / P := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith only [hlam_lo, ha0]) (by positivity))]
      have h2b : |ν⁻¹ * U η + V η| ≤ 2 * A0 := by
        calc |ν⁻¹ * U η + V η| ≤ |ν⁻¹ * U η| + |V η| := abs_add_le _ _
          _ = ν⁻¹ * |U η| + |V η| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hν0)]
          _ ≤ (3 / 2) * |U η| + (3 / 2) * |V η| := by
              have := mul_le_mul_of_nonneg_right hνi_le (abs_nonneg (U η)); linarith only [this, abs_nonneg (V η)]
          _ ≤ 2 * A0 := by linarith only [hUV, hA0_nn]
      have hlam_P : lam / P ^ 2 ≤ 3 * a / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have h1 : lam * P ≤ 3 * a * P := mul_le_mul_of_nonneg_right (by linarith only [hlam_hi, ha0]) hP0.le
        have h2 := mul_le_mul_of_nonneg_left hP12 (show 0 ≤ 3 * a by positivity)
        linarith only [h1, h2]
      calc lam / P ^ 2 * |ν⁻¹ * U η + V η| ≤ (3 * a / P) * (2 * A0) :=
            mul_le_mul hlam_P h2b (abs_nonneg _) (by positivity)
        _ = 6 * (a * A0 / P) := by ring
        _ ≤ 10 * a * A0 / P := by
            have hnn : 0 ≤ a * A0 / P := by positivity
            have e : 10 * a * A0 / P = 10 * (a * A0 / P) := by ring
            linarith only [hnn, e]
    have h3a : |ν⁻¹ * μ / P ^ 2 * U η| ≤ 10 * a * A0 / P := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h3b : ν⁻¹ * μ / P ^ 2 ≤ 3 * a / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have h1 : ν⁻¹ * μ ≤ 3 * a := by nlinarith only [hνi_le, hμ0, hμ1, ha5]
        have h2 := mul_le_mul h1 hP12 hP0.le (by positivity)
        linarith only [h2]
      calc ν⁻¹ * μ / P ^ 2 * |U η| ≤ (3 * a / P) * A0 :=
            mul_le_mul h3b (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hUV) (abs_nonneg _) (by positivity)
        _ = 3 * (a * A0 / P) := by ring
        _ ≤ 10 * a * A0 / P := by
            have hnn : 0 ≤ a * A0 / P := by positivity
            have e : 10 * a * A0 / P = 10 * (a * A0 / P) := by ring
            linarith only [hnn, e]
    have hnn : 0 ≤ a * A0 / P := by positivity
    have e1 : 2500 * a * A0 / P + 10 * a * A0 / P + 10 * a * A0 / P = 2520 * (a * A0 / P) := by ring
    have e2 : 10000 * a * A0 / P = 10000 * (a * A0 / P) := by ring
    exact ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (by linarith only [h1a, h2a, h3a, hnn, e1, e2])
  have hD1_mZ : |D1 (-Z)| ≤ 20 * a * ϖj * A0 / P := by
    simp only [D1, U1, V1, hX_mZ]
    rw [← add_div, abs_div, abs_of_pos hP0]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans hcold_end) hP0.le
  have hD1_bd : ∀ η ∈ Icc (-Z) Z, |D1 η| ≤ 20020 * K * a ^ 2 * ϖj * A0 / P := fun η hη => by
    have h1 := strip_value_chain (p := D1) (p' := D2) (η₀ := -Z) (η := η) (S := 10000 * a * A0 / P)
      hη.1 hD1_d (fun t ht => hD2_bd t ⟨ht.1, ht.2.trans hη.2⟩)
    have hlen : η - -Z ≤ 2 * K * a := by linarith only [hη.2, hZ_Ka]
    have h2 : (η - -Z) * (10000 * a * A0 / P) ≤ 20000 * K * a ^ 2 * ϖj * A0 / P := by
      have h2a := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10000 * a * A0 / P by positivity)
      have h2b : 2 * K * a * (10000 * a * A0 / P) = 20000 * K * a ^ 2 * A0 / P := by ring
      rw [h2b] at h2a
      exact h2a.trans (div_le_div_of_nonneg_right (by
        have hK0 : 0 ≤ K := by linarith only [hK10]
        have hnn : 0 ≤ 20000 * K * a ^ 2 * A0 := by positivity
        have hmul := le_mul_of_one_le_left hnn hϖj_ge1
        have e : ϖj * (20000 * K * a ^ 2 * A0) = 20000 * K * a ^ 2 * ϖj * A0 := by ring
        linarith only [hmul, e]) hP0.le)
    have h3 : 20 * a * ϖj * A0 / P ≤ 20 * K * a ^ 2 * ϖj * A0 / P := by
      apply div_le_div_of_nonneg_right _ hP0.le
      have hKa : 1 ≤ K * a := by nlinarith only [hK10, ha5]
      have hnn : 0 ≤ 20 * a * ϖj * A0 := by positivity
      have hmul := le_mul_of_one_le_left hnn hKa
      have e : K * a * (20 * a * ϖj * A0) = 20 * K * a ^ 2 * ϖj * A0 := by ring
      linarith only [hmul, e]
    have e : 20 * K * a ^ 2 * ϖj * A0 / P + 20000 * K * a ^ 2 * ϖj * A0 / P = 20020 * K * a ^ 2 * ϖj * A0 / P := by ring
    linarith only [h1, hD1_mZ, h2, h3, e]
  set dstar := D (-Z)
  have hD_diff : ∀ η ∈ Icc (-Z) Z, |D η - dstar| ≤ 40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P := fun η hη => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := D) (f' := D1)
      (s := Icc (-Z) η) (fun t _ => (hD_d t).hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hD1_bd t ⟨ht.1, ht.2.trans hη.2⟩)
      (convex_Icc (-Z) η) (left_mem_Icc.mpr hη.1) (right_mem_Icc.mpr hη.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show |η - -Z| = η - -Z from abs_of_nonneg (by linarith only [hη.1])] at h
    have hlen : η - -Z ≤ 2 * K * a := by linarith only [hη.2, hZ_Ka]
    have hK0 : 0 ≤ K := by linarith only [hK10]
    have h2 := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 20020 * K * a ^ 2 * ϖj * A0 / P by positivity)
    have e : 20020 * K * a ^ 2 * ϖj * A0 / P * (2 * K * a) = 40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P := by ring
    linarith only [h, h2, e]
  exact hD_diff

set_option maxHeartbeats 600000 in
private lemma pinned_strip_F_bound {ν a P μ lam K Np_val ϖj A0 : ℝ} {Np_deg : ℕ}
    {E f u u1 u2 v v1 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hK10 : 10 ≤ K) (hNp_pos : 0 < Np_val)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hlogPa : Real.log P ≤ a)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hxm1_pos : 0 ≤ cutPoint (-K) P - 1 / P) (hxZ_le2 : cutPoint K P ≤ 2)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hH2 : ∀ x ≥ 0, |etaCoord P x| ≤ K * Real.log P →
      |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
        |f x - innerTheta (etaCoord P x)| ≤ Np_val * P⁻¹ * (1 + |etaCoord P x|) ^ (Np_deg : ℕ))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hstrip_A0 : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P), |u (stripX P η)| + |v (stripX P η)| ≤ A0)
    (hU1V1_strip : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u1 (stripX P η) / P| ≤ 500 * A0 ∧ |v1 (stripX P η) / P| ≤ 500 * A0)
    (hD_diff : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |(u (stripX P η) + v (stripX P η)) - (u (stripX P (-(K * Real.log P))) + v (stripX P (-(K * Real.log P))))| ≤
        40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P) :
    let Z := K * Real.log P
    let dstar := u (stripX P (-Z)) + v (stripX P (-Z))
    (∀ η ∈ Icc (-Z) Z, u2 (stripX P η) / P ^ 2 - innerQ η * (1 - innerTheta η) * u (stripX P η) =
      innerQ η * innerTheta η * dstar + stripResF ν a P μ lam K E f u u1 v η) ∧
    (∀ η ∈ Icc (-Z) Z, |stripResF ν a P μ lam K E f u u1 v η| ≤ stripCF a K Np_val Np_deg * ϖj * A0 / P) := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  set Z := K * Real.log P
  have hZ_Ka : Z ≤ K * a := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hK10])
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set U2 : ℝ → ℝ := fun η => u2 (X η) / P ^ 2
  set V : ℝ → ℝ := fun η => v (X η)
  set D : ℝ → ℝ := fun η => U η + V η
  set dstar := D (-Z)
  have hX_eta : ∀ η, etaCoord P (X η) = η := fun η => by unfold etaCoord X stripX; field_simp [hP0.ne']; ring
  have hX_mem_ext : ∀ η ∈ Icc (-Z - 1) Z, 0 ≤ X η ∧ X η ≤ 2 := fun η hη => by
    unfold Z at hη
    constructor
    · have h1 : xc - 1 / P ≤ X η := by
        unfold X stripX xc cutPoint
        have : -K * Real.log P - 1 - innerC0 ≤ η - innerC0 := by linarith only [hη.1]
        have hd := div_le_div_of_nonneg_right this hP0.le
        have heq : (-K * Real.log P - 1 - innerC0) / P = (-K * Real.log P - innerC0) / P - 1 / P := by ring
        linarith only [hd, heq]
      linarith only [hxm1_pos, h1]
    · have h2 : X η ≤ xZ := by
        unfold X stripX xZ cutPoint
        have : η - innerC0 ≤ K * Real.log P - innerC0 := by linarith only [hη.2]
        linarith only [div_le_div_of_nonneg_right this hP0.le]
      exact h2.trans hxZ_le2
  set F : ℝ → ℝ := fun η =>
    (E (X η) / (ν * P ^ 2) * (1 - f (X η)) - innerQ η * (1 - innerTheta η)) * U η +
    (E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η) * D η +
    innerQ η * innerTheta η * (D η - dstar) +
    a * X η / (ν * P) * U1 η + (lam - μ) / (ν * P ^ 2) * U η
  have hode_F : ∀ η ∈ Icc (-Z) Z, U2 η - innerQ η * (1 - innerTheta η) * U η =
      innerQ η * innerTheta η * dstar + F η := fun η hη => by
    have h1 := hode1 (X η) (hX_mem_ext η ⟨by linarith only [hη.1], hη.2⟩).1
    have h2 : U2 η = a * X η / (ν * P) * U1 η + (lam - μ) / (ν * P ^ 2) * U η +
        E (X η) / (ν * P ^ 2) * ((1 - f (X η)) * U η + f (X η) * D η) := by
      simp only [U2, U1, U, D, V]
      have : ν * u2 (X η) = a * X η * u1 (X η) + (lam - μ) * u (X η) + E (X η) * (u (X η) + f (X η) * v (X η)) := by
        linarith only [h1]
      have hu2 : u2 (X η) / P ^ 2 = (ν * u2 (X η)) / (ν * P ^ 2) := by field_simp [hν0.ne', hP0.ne']
      rw [hu2, this]; field_simp [hν0.ne', hP0.ne']; ring
    rw [h2]; simp only [F]; ring
  set CF_val : ℝ := (20 + 4 * K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20
  have hF_bd : ∀ η ∈ Icc (-Z) Z, |F η| ≤ CF_val * ϖj * A0 / P := by
    intro η hη
    have hm := hX_mem_ext η ⟨by linarith only [hη.1], hη.2⟩
    have hηZ : |etaCoord P (X η)| ≤ Z := by rw [hX_eta]; exact abs_le.mpr hη
    have h2 := hH2 (X η) hm.1 hηZ
    rw [hX_eta] at h2
    have hpow : (1 + |η|) ^ (Np_deg : ℕ) ≤ (1 + K * a) ^ (Np_deg : ℕ) :=
      pow_le_pow_left₀ (by positivity) (by have := abs_le.mpr hη; linarith only [this, hZ_Ka]) _
    have hδ2 : |E (X η) / (ν * P ^ 2) - innerQ η| + |f (X η) - innerTheta η| ≤
        Np_val * (1 + K * a) ^ (Np_deg : ℕ) / P := by
      unfold innerQ
      calc |E (X η) / (ν * P ^ 2) - Real.exp (-innerTheta η) / 2| + |f (X η) - innerTheta η|
          ≤ Np_val * P⁻¹ * (1 + |η|) ^ (Np_deg : ℕ) := h2
        _ ≤ Np_val * P⁻¹ * (1 + K * a) ^ (Np_deg : ℕ) := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = Np_val * (1 + K * a) ^ (Np_deg : ℕ) / P := by ring
    have hϑ_le : innerTheta η ≤ 8 + K * a := by
      rcases le_or_gt η 0 with hη0 | hη0
      · have h1 := two_add_innerTheta_le hη0
        have hc := innerC0_bounds
        have hc_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc.1], by linarith only [hc.2]⟩
        have h2' : |η| ≤ K * a := (abs_le.mpr hη).trans hZ_Ka
        linarith only [h1, hc_abs, h2']
      · have h1 := innerTheta_le_one hη0.le
        have hKa : 0 ≤ K * a := mul_nonneg (by linarith only [hK10]) ha0.le
        linarith only [h1, hKa]
    have hq_le : innerQ η ≤ 1 / 2 := by
      unfold innerQ
      have : Real.exp (-innerTheta η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos η])
      linarith only [this]
    have hqβ_le : E (X η) / (ν * P ^ 2) ≤ 9 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hE_global (X η) hm.1, hν23, sq_nonneg P]
    have hqf_diff : |E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η| ≤
        (17 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) / P := by
      have heq : E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η =
          E (X η) / (ν * P ^ 2) * (f (X η) - innerTheta η) + (E (X η) / (ν * P ^ 2) - innerQ η) * innerTheta η := by ring
      rw [heq]
      have h1a : |E (X η) / (ν * P ^ 2) * (f (X η) - innerTheta η)| ≤ 9 * |f (X η) - innerTheta η| := by
        rw [abs_mul, abs_of_pos (div_pos (hEf_pos (X η) hm.1).2 (by positivity))]
        exact mul_le_mul_of_nonneg_right hqβ_le (abs_nonneg _)
      have h1b : |(E (X η) / (ν * P ^ 2) - innerQ η) * innerTheta η| ≤
          (8 + K * a) * |E (X η) / (ν * P ^ 2) - innerQ η| := by
        rw [abs_mul, abs_of_pos (innerTheta_pos η), mul_comm]
        exact mul_le_mul_of_nonneg_right hϑ_le (abs_nonneg _)
      have hK0 : 0 ≤ K * a := mul_nonneg (by linarith only [hK10]) ha0.le
      have h1c : 9 * |f (X η) - innerTheta η| + (8 + K * a) * |E (X η) / (ν * P ^ 2) - innerQ η| ≤
          (17 + K * a) * (|E (X η) / (ν * P ^ 2) - innerQ η| + |f (X η) - innerTheta η|) := by
        nlinarith only [abs_nonneg (f (X η) - innerTheta η), abs_nonneg (E (X η) / (ν * P ^ 2) - innerQ η), hK0]
      have hmid : |E (X η) / (ν * P ^ 2) * (f (X η) - innerTheta η) + (E (X η) / (ν * P ^ 2) - innerQ η) * innerTheta η| ≤
          (17 + K * a) * (|E (X η) / (ν * P ^ 2) - innerQ η| + |f (X η) - innerTheta η|) :=
        (abs_add_le _ _).trans (by linarith only [h1a, h1b, h1c])
      have hmul := mul_le_mul_of_nonneg_left hδ2 (by linarith only [hK0] : 0 ≤ 17 + K * a)
      have e : (17 + K * a) * (Np_val * (1 + K * a) ^ Np_deg / P) = (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg / P := by ring
      linarith only [hmid, hmul, e]
    have hq1f_diff : |E (X η) / (ν * P ^ 2) * (1 - f (X η)) - innerQ η * (1 - innerTheta η)| ≤
        (18 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) / P := by
      have heq : E (X η) / (ν * P ^ 2) * (1 - f (X η)) - innerQ η * (1 - innerTheta η) =
          (E (X η) / (ν * P ^ 2) - innerQ η) - (E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η) := by ring
      rw [heq]
      have h1 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hδ2
      have e : Np_val * (1 + K * a) ^ Np_deg / P + (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg / P =
          (18 + K * a) * Np_val * (1 + K * a) ^ Np_deg / P := by ring
      exact (abs_sub _ _).trans (by linarith only [h1, hqf_diff, e])
    have hqϑ_le1 : innerQ η * innerTheta η ≤ 1 := by
      unfold innerQ
      have h1 := Real.add_one_le_exp (innerTheta η)
      have h2' : Real.exp (-innerTheta η) * Real.exp (innerTheta η) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : Real.exp (-innerTheta η) * innerTheta η ≤ 1 := by nlinarith only [h1, h2', Real.exp_pos (-innerTheta η)]
      linarith only [h3]
    have hUV := hstrip_A0 η hη; have hUV1 := hU1V1_strip η hη
    have ht1 : |(E (X η) / (ν * P ^ 2) * (1 - f (X η)) - innerQ η * (1 - innerTheta η)) * U η| ≤
        (18 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) * ϖj * A0 / P := by
      rw [abs_mul]
      have h1 := mul_le_mul hq1f_diff (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hUV) (abs_nonneg _) (by positivity)
      have hnn : 0 ≤ (18 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) * A0 / P := by
        have : 0 ≤ K * a := mul_nonneg (by linarith only [hK10]) ha0.le; positivity
      have h2 := le_mul_of_one_le_left hnn hϖj_ge1
      have e1 : (18 + K * a) * Np_val * (1 + K * a) ^ Np_deg / P * A0 = (18 + K * a) * Np_val * (1 + K * a) ^ Np_deg * A0 / P := by ring
      have e2 : ϖj * ((18 + K * a) * Np_val * (1 + K * a) ^ Np_deg * A0 / P) = (18 + K * a) * Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P := by ring
      linarith only [h1, h2, e1, e2]
    have ht2 : |(E (X η) / (ν * P ^ 2) * f (X η) - innerQ η * innerTheta η) * D η| ≤
        (17 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) * ϖj * A0 / P := by
      rw [abs_mul]
      have hD : |D η| ≤ A0 := (abs_add_le _ _).trans hUV
      have h1 := mul_le_mul hqf_diff hD (abs_nonneg _) (by positivity)
      have hnn : 0 ≤ (17 + K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) * A0 / P := by
        have : 0 ≤ K * a := mul_nonneg (by linarith only [hK10]) ha0.le; positivity
      have h2 := le_mul_of_one_le_left hnn hϖj_ge1
      have e1 : (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg / P * A0 = (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg * A0 / P := by ring
      have e2 : ϖj * ((17 + K * a) * Np_val * (1 + K * a) ^ Np_deg * A0 / P) = (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P := by ring
      linarith only [h1, h2, e1, e2]
    have ht3 : |innerQ η * innerTheta η * (D η - dstar)| ≤ 40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P := by
      have hqϑ_pos : 0 < innerQ η * innerTheta η := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos η)
      rw [abs_mul, abs_of_pos hqϑ_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) hqϑ_le1).trans (hD_diff η hη)
    have ht4 : |a * X η / (ν * P) * U1 η| ≤ 1500 * a * ϖj * A0 / P := by
      have hXη0 : 0 ≤ X η := hm.1
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have h1 : a * X η / (ν * P) ≤ 3 * a / P := by
        calc a * X η / (ν * P) ≤ a * 2 / (2 / 3 * P) :=
              div_le_div₀ (by positivity) (by nlinarith only [ha0, hm.2]) (by positivity) (by nlinarith only [hν23, hP0])
          _ = 3 * a / P := by field_simp [hP0.ne']
      have h2 := mul_le_mul h1 hUV1.1 (abs_nonneg _) (by positivity)
      have h3 := le_mul_of_one_le_left (show 0 ≤ 1500 * a * A0 / P by positivity) hϖj_ge1
      have e1 : 3 * a / P * (500 * A0) = 1500 * a * A0 / P := by ring
      have e2 : ϖj * (1500 * a * A0 / P) = 1500 * a * ϖj * A0 / P := by ring
      linarith only [h2, h3, e1, e2]
    have ht5 : |(lam - μ) / (ν * P ^ 2) * U η| ≤ 4 * a * ϖj * A0 / P := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith only [hlam_lo, hμ1, ha5]) (by positivity))]
      have h1 : (lam - μ) / (ν * P ^ 2) ≤ 4 * a / P := by
        rw [div_le_div_iff₀ (by positivity) hP0]
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have h1a : lam - μ ≤ 4 * a * ν := by nlinarith only [hlam_hi, hμ0, hν23, ha0]
        have h1b := mul_le_mul h1a hP12 hP0.le (by positivity)
        linarith only [h1b]
      have h2 := mul_le_mul h1 (le_trans (le_add_of_nonneg_right (abs_nonneg _)) hUV) (abs_nonneg _) (by positivity)
      have h3 := le_mul_of_one_le_left (show 0 ≤ 4 * a * A0 / P by positivity) hϖj_ge1
      have e1 : 4 * a / P * A0 = 4 * a * A0 / P := by ring
      have e2 : ϖj * (4 * a * A0 / P) = 4 * a * ϖj * A0 / P := by ring
      linarith only [h2, h3, e1, e2]
    have htri5 : ∀ a1 a2 a3 a4 a5 : ℝ, |a1 + a2 + a3 + a4 + a5| ≤ |a1| + |a2| + |a3| + |a4| + |a5| :=
      fun a1 a2 a3 a4 a5 => by
        have h1 := abs_add_le (a1 + a2 + a3 + a4) a5
        have h2 := abs_add_le (a1 + a2 + a3) a4
        have h3 := abs_add_le (a1 + a2) a3
        have h4 := abs_add_le a1 a2
        linarith only [h1, h2, h3, h4]
    have hKa_ge : 35 + 2 * K * a ≤ 20 + 4 * K * a := by nlinarith only [hK10, ha5]
    have hnn1 : 0 ≤ Np_val * (1 + K * a) ^ (Np_deg : ℕ) * ϖj * A0 / P := by
      have hKa0 : 0 ≤ K * a := mul_nonneg (by linarith only [hK10]) ha0.le
      positivity
    have h12 := mul_le_mul_of_nonneg_right hKa_ge hnn1
    have hnn2 : 0 ≤ a * ϖj * A0 / P := by positivity
    have hnn3 : 0 ≤ ϖj * A0 / P := by positivity
    have e1 : (18 + K * a) * Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P +
        (17 + K * a) * Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P =
        (35 + 2 * K * a) * (Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P) := by ring
    have e2 : ((20 + 4 * K * a) * Np_val * (1 + K * a) ^ Np_deg + 40040 * K ^ 2 * a ^ 3 + 6000 * a + 20) * ϖj * A0 / P =
        (20 + 4 * K * a) * (Np_val * (1 + K * a) ^ Np_deg * ϖj * A0 / P) +
        40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P + 6000 * (a * ϖj * A0 / P) + 20 * (ϖj * A0 / P) := by ring
    have e3 : 1500 * a * ϖj * A0 / P + 4 * a * ϖj * A0 / P = 1504 * (a * ϖj * A0 / P) := by ring
    unfold F CF_val
    refine (htri5 _ _ _ _ _).trans ?_
    linarith only [ht1, ht2, ht3, ht4, ht5, h12, hnn2, hnn3, e1, e2, e3]
  exact ⟨hode_F, hF_bd⟩

set_option maxHeartbeats 600000 in
private lemma pinned_strip_green_D_bound {ν a P μ lam K Np_val ϖj A0 C_D_val : ℝ} {Np_deg : ℕ}
    {E f u u1 u2 v : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hK10 : 10 ≤ K) (hNp_pos : 0 < Np_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hZ_exp_lo : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / 4)
    (hZ_exp_hi : Real.exp (-(K * Real.log P) / 2) ≤ 1 / 4)
    (hZ_P1 : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / P)
    (hZ_P2 : Real.exp (-(K * Real.log P) / 4) ≤ 1 / P)
    (hCD_ge : 8 * (20 * a + 1002 + 2 * K * a * stripCF a K Np_val Np_deg) + 40040 * K ^ 2 * a ^ 3 ≤ C_D_val)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hu2_c : Continuous u2)
    (hcold_u1 : |u1 (cutPoint (-K) P)| ≤ 20 * a * ϖj * A0)
    (hstrip_A0 : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P), |u (stripX P η)| + |v (stripX P η)| ≤ A0)
    (hU1_strip : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P), |u1 (stripX P η) / P| ≤ 500 * A0)
    (hD_diff : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |(u (stripX P η) + v (stripX P η)) - (u (stripX P (-(K * Real.log P))) + v (stripX P (-(K * Real.log P))))| ≤
        40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P)
    (hode_F : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      u2 (stripX P η) / P ^ 2 - innerQ η * (1 - innerTheta η) * u (stripX P η) =
        innerQ η * innerTheta η * (u (stripX P (-(K * Real.log P))) + v (stripX P (-(K * Real.log P)))) +
          stripResF ν a P μ lam K E f u u1 v η)
    (hF_bd : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |stripResF ν a P μ lam K E f u u1 v η| ≤ stripCF a K Np_val Np_deg * ϖj * A0 / P) :
    ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u (stripX P η) + v (stripX P η)| ≤ C_D_val * ϖj * A0 / P := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  set Z := K * Real.log P
  have hZ1 : 1 ≤ Z := by unfold Z; nlinarith only [hK10, hlogP10]
  have hZ_Ka : Z ≤ K * a := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hK10])
  set xc := cutPoint (-K) P
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set U2 : ℝ → ℝ := fun η => u2 (X η) / P ^ 2
  set V : ℝ → ℝ := fun η => v (X η)
  set D : ℝ → ℝ := fun η => U η + V η
  set dstar := D (-Z)
  set F : ℝ → ℝ := stripResF ν a P μ lam K E f u u1 v
  set CF_val : ℝ := stripCF a K Np_val Np_deg
  have hX_d : ∀ η, HasDerivAt X P⁻¹ η := fun η => by
    unfold X stripX; convert ((hasDerivAt_id' η).sub_const innerC0 |>.div_const P).const_add 1 using 1; ring
  have hU_d : ∀ η, HasDerivAt U (U1 η) η := fun η =>
    ((hu_d (X η)).comp η (hX_d η)).congr_deriv (by unfold U1; rw [div_eq_mul_inv])
  have hU1_d : ∀ η, HasDerivAt U1 (U2 η) η := fun η =>
    (((hu1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold U2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hX_mZ : X (-Z) = xc := by unfold X stripX xc Z cutPoint; ring
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  -- Green's identity: `W(η) = (-h η) * U1 η - (q η * ϑ η) * U η`
  obtain ⟨hdh, hh_pos_le, hh0_ge, hh_anti, hh_pos_side, hd_h, hd_qϑ, hgreen_int⟩ := innerTheta_h_bounds
  set h : ℝ → ℝ := fun η => √(innerF (innerTheta η))
  set W : ℝ → ℝ := fun η => (-h η) * U1 η - (innerQ η * innerTheta η) * U η
  have hW_d : ∀ η ∈ Icc (-Z) Z, HasDerivAt W ((-h η) * (innerQ η * innerTheta η * dstar + F η)) η := by
    intro η hη
    have h1 := ((hd_h η).neg.mul (hU1_d η)).sub ((hd_qϑ η).mul (hU_d η))
    convert h1 using 1
    have hode := hode_F η hη
    dsimp only [Pi.neg_apply, h]; linear_combination √(innerF (innerTheta η)) * hode
  have hh_c : Continuous h := (continuous_innerF.comp continuous_innerTheta).sqrt
  have hqϑ_c : Continuous (fun η => innerQ η * innerTheta η) :=
    ((Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2).mul continuous_innerTheta
  have hU2_c : Continuous U2 := (hu2_c.comp (by unfold X stripX; fun_prop)).div_const _
  have hU_c : Continuous U := hu_c.comp (by unfold X stripX; fun_prop)
  have hFc : ContinuousOn F (Icc (-Z) Z) := by
    have h1 : Continuous (fun η => U2 η - innerQ η * (1 - innerTheta η) * U η - innerQ η * innerTheta η * dstar) :=
      (hU2_c.sub ((((Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2).mul (continuous_const.sub continuous_innerTheta)).mul hU_c)).sub
        (hqϑ_c.mul continuous_const)
    exact h1.continuousOn.congr fun η hη => by have := hode_F η hη; linarith only [this]
  have hWc_int : IntervalIntegrable (fun η => (-h η) * (innerQ η * innerTheta η * dstar + F η)) volume (-Z) Z := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le (by linarith only [hZ1])]
    exact (hh_c.continuousOn.neg).mul ((hqϑ_c.continuousOn.mul continuousOn_const).add hFc)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith only [hZ1])
    (fun η _ => (hh_c.continuousAt.neg.mul (hU1_d η).continuousAt |>.sub (hqϑ_c.continuousAt.mul (hU_d η).continuousAt)).continuousWithinAt)
    (fun η hη => hW_d η (Ioo_subset_Icc_self hη)) hWc_int
  have hsplit_int : ∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η * dstar + F η) =
      dstar * (∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η)) + ∫ η in (-Z)..Z, (-h η) * F η := by
    have hi1 : IntervalIntegrable (fun η => dstar * ((-h η) * (innerQ η * innerTheta η))) volume (-Z) Z :=
      ((hh_c.neg.mul hqϑ_c).const_mul dstar).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun η => (-h η) * F η) volume (-Z) Z := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith only [hZ1])]
      exact hh_c.continuousOn.neg.mul hFc
    have heq : (fun η => (-h η) * (innerQ η * innerTheta η * dstar + F η)) =
        fun η => dstar * ((-h η) * (innerQ η * innerTheta η)) + (-h η) * F η := by funext η; ring
    rw [heq, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
  have hWmZ : |W (-Z)| ≤ (20 * a + 1) * ϖj * A0 / P := by
    unfold W
    have h1 : |(-h (-Z)) * U1 (-Z)| ≤ 20 * a * ϖj * A0 / P := by
      rw [abs_mul, abs_neg, abs_of_pos (hh_pos_le (-Z)).1]
      have hU1 : |U1 (-Z)| ≤ 20 * a * ϖj * A0 / P := by
        simp only [U1, hX_mZ, abs_div, abs_of_pos hP0]
        exact div_le_div_of_nonneg_right hcold_u1 hP0.le
      exact (mul_le_of_le_one_left (abs_nonneg _) (hh_pos_le (-Z)).2).trans hU1
    have h2 : |(innerQ (-Z) * innerTheta (-Z)) * U (-Z)| ≤ ϖj * A0 / P := by
      have hqϑ_pos : 0 < innerQ (-Z) * innerTheta (-Z) := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos (-Z))
      rw [abs_mul, abs_of_pos hqϑ_pos]
      have hqϑ_mZ : innerQ (-Z) * innerTheta (-Z) ≤ 1 / P := by
        unfold innerQ
        have hle0 : -Z ≤ 0 := by linarith only [hZ1]
        have h2a := two_add_innerTheta_le hle0
        rw [show |-Z| = Z by rw [abs_neg, abs_of_nonneg (by linarith only [hZ1])]] at h2a
        have h2b := exp_neg_innerTheta_le hle0
        have h2c : Real.exp (-innerTheta (-Z)) / 2 * innerTheta (-Z) ≤
            (6 + |innerC0| + Z) * Real.exp (-innerC0 - Z) := by
          have hmul := mul_le_mul h2b (show innerTheta (-Z) ≤ 6 + |innerC0| + Z by linarith only [h2a])
            (innerTheta_pos (-Z)).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          rw [show Real.exp (-innerC0) * Real.exp (-Z) = Real.exp (-innerC0 - Z) by rw [← Real.exp_add, sub_eq_add_neg]] at hmul
          linarith only [hmul, mul_pos (Real.exp_pos (-innerTheta (-Z))) (innerTheta_pos (-Z))]
        exact h2c.trans hZ_P1
      have hUmZ : |U (-Z)| ≤ A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (hstrip_A0 (-Z) ⟨le_rfl, by linarith only [hZ1]⟩)
      have h3 := mul_le_mul hqϑ_mZ hUmZ (abs_nonneg _) (by positivity)
      have h4 := le_mul_of_one_le_left (show 0 ≤ A0 / P by positivity) hϖj_ge1
      have e1 : 1 / P * A0 = A0 / P := by ring
      have e2 : ϖj * (A0 / P) = ϖj * A0 / P := by ring
      linarith only [h3, h4, e1, e2]
    have e3 : 20 * a * ϖj * A0 / P + ϖj * A0 / P = (20 * a + 1) * ϖj * A0 / P := by ring
    exact (abs_sub _ _).trans (by linarith only [h1, h2, e3])
  have hWZ : |W Z| ≤ 501 * ϖj * A0 / P := by
    unfold W
    have hϑZ := (hh_pos_side Z (by linarith only [hZ1])).1.trans hZ_P2
    have hhZ : h Z ≤ 1 / P := by
      have h1 := sqrt_innerF_le (innerTheta_pos Z).le
      have h2 : innerTheta Z / √2 ≤ innerTheta Z := div_le_self (innerTheta_pos Z).le (by
        rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num))
      exact (h1.trans h2).trans hϑZ
    have hqϑZ : innerQ Z * innerTheta Z ≤ 1 / P := by
      unfold innerQ
      have he1 : Real.exp (-innerTheta Z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [innerTheta_pos Z])
      have h1 := mul_le_mul_of_nonneg_right he1 (innerTheta_pos Z).le
      linarith only [h1, hϑZ, innerTheta_pos Z]
    have h1 : |(-h Z) * U1 Z| ≤ 500 * ϖj * A0 / P := by
      rw [abs_mul, abs_neg, abs_of_pos (hh_pos_le Z).1]
      have hU1 := hU1_strip Z ⟨by linarith only [hZ1], le_rfl⟩
      have h2 := mul_le_mul hhZ hU1 (abs_nonneg _) (by positivity)
      have h3 := le_mul_of_one_le_left (show 0 ≤ 500 * A0 / P by positivity) hϖj_ge1
      have e1 : 1 / P * (500 * A0) = 500 * A0 / P := by ring
      have e2 : ϖj * (500 * A0 / P) = 500 * ϖj * A0 / P := by ring
      linarith only [h2, h3, e1, e2]
    have h2 : |(innerQ Z * innerTheta Z) * U Z| ≤ ϖj * A0 / P := by
      have hqϑ_pos : 0 < innerQ Z * innerTheta Z := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos Z)
      rw [abs_mul, abs_of_pos hqϑ_pos]
      have hUZ : |U Z| ≤ A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _))
        (hstrip_A0 Z ⟨by linarith only [hZ1], le_rfl⟩)
      have h3 := mul_le_mul hqϑZ hUZ (abs_nonneg _) (by positivity)
      have h4 := le_mul_of_one_le_left (show 0 ≤ A0 / P by positivity) hϖj_ge1
      have e1 : 1 / P * A0 = A0 / P := by ring
      have e2 : ϖj * (A0 / P) = ϖj * A0 / P := by ring
      linarith only [h3, h4, e1, e2]
    have e3 : 500 * ϖj * A0 / P + ϖj * A0 / P = 501 * ϖj * A0 / P := by ring
    exact (abs_sub _ _).trans (by linarith only [h1, h2, e3])
  have hint_F : |∫ η in (-Z)..Z, (-h η) * F η| ≤ 2 * K * a * CF_val * ϖj * A0 / P := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Z) (b := Z)
      (C := CF_val * ϖj * A0 / P) (f := fun η => (-h η) * F η) fun η hη => by
        rw [uIoc_of_le (by linarith only [hZ1])] at hη
        rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (hh_pos_le η).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hh_pos_le η).2).trans (hF_bd η ⟨hη.1.le, hη.2⟩)
    rw [Real.norm_eq_abs, show Z - -Z = 2 * Z by ring, show |2 * Z| = 2 * Z from abs_of_nonneg (by linarith only [hZ1])] at h1
    have hK0 : 0 ≤ K := by linarith only [hK10]
    have hCF_nn : 0 ≤ CF_val := by unfold CF_val stripCF; positivity
    have h2 := mul_le_mul_of_nonneg_left (show 2 * Z ≤ 2 * K * a by linarith only [hZ_Ka])
      (show 0 ≤ CF_val * ϖj * A0 / P by positivity)
    have e : CF_val * ϖj * A0 / P * (2 * K * a) = 2 * K * a * CF_val * ϖj * A0 / P := by ring
    linarith only [h1, h2, e]
  have hdstar_bd : |dstar| ≤ 4 * (20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P := by
    have hI := hgreen_int Z hZ1 hZ_exp_lo hZ_exp_hi
    have hI_abs : 1 / 4 ≤ |∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η)| := by
      rw [abs_of_nonpos (by linarith only [hI])]; linarith only [hI]
    have heq : dstar * (∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η)) =
        W Z - W (-Z) - ∫ η in (-Z)..Z, (-h η) * F η := by
      have h1 : dstar * (∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η)) +
          ∫ η in (-Z)..Z, (-h η) * F η = W Z - W (-Z) := by
        rw [← hsplit_int]; exact hftc
      linarith only [h1]
    have hprod : |dstar| * (1 / 4) ≤ (20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P := by
      have h1 : |dstar| * (1 / 4) ≤ |dstar * ∫ η in (-Z)..Z, (-h η) * (innerQ η * innerTheta η)| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI_abs (abs_nonneg dstar)
      rw [heq] at h1
      have htri : |W Z - W (-Z) - ∫ η in (-Z)..Z, (-h η) * F η| ≤
          |W Z| + |W (-Z)| + |∫ η in (-Z)..Z, (-h η) * F η| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have e : 501 * ϖj * A0 / P + (20 * a + 1) * ϖj * A0 / P + 2 * K * a * CF_val * ϖj * A0 / P =
          (20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P := by ring
      linarith only [h1, htri, hWZ, hWmZ, hint_F, e]
    have e4 : 4 * ((20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P) =
        4 * (20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P := by ring
    linarith only [hprod, e4]
  have hD_bd : ∀ η ∈ Icc (-Z) Z, |D η| ≤ C_D_val * ϖj * A0 / P := fun η hη => by
    have h1 : |D η| ≤ |dstar| + |D η - dstar| := by
      have := abs_add_le dstar (D η - dstar); rwa [add_sub_cancel] at this
    have h2 : (4 * (20 * a + 502 + 2 * K * a * CF_val) + 40040 * K ^ 2 * a ^ 3) ≤ C_D_val := by
      have hK0 : 0 ≤ K := by linarith only [hK10]
      have hCF_nn : 0 ≤ CF_val := by unfold CF_val stripCF; positivity
      have hKa : 0 ≤ K * a := mul_nonneg hK0 ha0.le
      have hKCF : 0 ≤ 2 * K * a * CF_val := by positivity
      linarith only [hCD_ge, ha0, hKCF]
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ ϖj * A0 / P by positivity)
    have e1 : 4 * (20 * a + 502 + 2 * K * a * CF_val) * ϖj * A0 / P + 40040 * K ^ 2 * a ^ 3 * ϖj * A0 / P =
        (4 * (20 * a + 502 + 2 * K * a * CF_val) + 40040 * K ^ 2 * a ^ 3) * (ϖj * A0 / P) := by ring
    have e2 : C_D_val * (ϖj * A0 / P) = C_D_val * ϖj * A0 / P := by ring
    linarith only [h1, hdstar_bd, hD_diff η hη, h3, e1, e2]
  exact hD_bd

set_option maxHeartbeats 600000 in
private lemma pinned_strip_reduction {ν a P μ lam K Np_val ϖj A0 C_D_val C_ρ_val : ℝ} {Np_deg : ℕ}
    {E f u u1 u2 v : ℝ → ℝ}
    (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P) (hK10 : 10 ≤ K) (hNp_pos : 0 < Np_val)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hZ_P1 : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / P)
    (hCD_ge : 8 * (20 * a + 1002 + 2 * K * a * stripCF a K Np_val Np_deg) + 40040 * K ^ 2 * a ^ 3 ≤ C_D_val)
    (hCρ_ge : (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * (C_D_val + stripCF a K Np_val Np_deg)) + C_D_val + 20 ≤ C_ρ_val)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hu2_c : Continuous u2)
    (hcold_u1 : |u1 (cutPoint (-K) P)| ≤ 20 * a * ϖj * A0)
    (hhot_end : |u (cutPoint K P)| ≤ P ^ (-2 : ℝ) * A0 ∧ |u1 (cutPoint K P)| ≤ P ^ (-1 : ℝ) * A0)
    (hstrip_A0 : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P), |u (stripX P η)| + |v (stripX P η)| ≤ A0)
    (hode_F : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      u2 (stripX P η) / P ^ 2 - innerQ η * (1 - innerTheta η) * u (stripX P η) =
        innerQ η * innerTheta η * (u (stripX P (-(K * Real.log P))) + v (stripX P (-(K * Real.log P)))) +
          stripResF ν a P μ lam K E f u u1 v η)
    (hF_bd : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |stripResF ν a P μ lam K E f u u1 v η| ≤ stripCF a K Np_val Np_deg * ϖj * A0 / P)
    (hD_bd : ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u (stripX P η) + v (stripX P η)| ≤ C_D_val * ϖj * A0 / P) :
    ∀ η ∈ Icc (-(K * Real.log P)) (K * Real.log P),
      |u (stripX P η) - (u (stripX P 0) / √(innerF (innerTheta 0))) * √(innerF (innerTheta η))| ≤
        (C_ρ_val - C_D_val) * ϖj * A0 / P := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  set Z := K * Real.log P
  have hZ1 : 1 ≤ Z := by unfold Z; nlinarith only [hK10, hlogP10]
  have hZ_Ka : Z ≤ K * a := mul_le_mul_of_nonneg_left hlogPa (by linarith only [hK10])
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set U2 : ℝ → ℝ := fun η => u2 (X η) / P ^ 2
  set V : ℝ → ℝ := fun η => v (X η)
  set D : ℝ → ℝ := fun η => U η + V η
  set dstar := D (-Z)
  set F : ℝ → ℝ := stripResF ν a P μ lam K E f u u1 v
  set CF_val : ℝ := stripCF a K Np_val Np_deg
  have hX_d : ∀ η, HasDerivAt X P⁻¹ η := fun η => by
    unfold X stripX; convert ((hasDerivAt_id' η).sub_const innerC0 |>.div_const P).const_add 1 using 1; ring
  have hU_d : ∀ η, HasDerivAt U (U1 η) η := fun η =>
    ((hu_d (X η)).comp η (hX_d η)).congr_deriv (by unfold U1; rw [div_eq_mul_inv])
  have hU1_d : ∀ η, HasDerivAt U1 (U2 η) η := fun η =>
    (((hu1_d (X η)).comp η (hX_d η)).div_const P).congr_deriv (by unfold U2; rw [div_eq_mul_inv, div_eq_mul_inv, sq, mul_inv]; ring)
  have hX_mZ : X (-Z) = xc := by unfold X stripX xc Z cutPoint; ring
  have hX_Z : X Z = xZ := by unfold X stripX xZ Z cutPoint; rfl
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  obtain ⟨_, hh_pos_le, hh0_ge, hh_anti, hh_pos_side, hd_h, hd_qϑ, _⟩ := innerTheta_h_bounds
  set h : ℝ → ℝ := fun η => √(innerF (innerTheta η))
  have hh_c : Continuous h := (continuous_innerF.comp continuous_innerTheta).sqrt
  have hqϑ_c : Continuous (fun η => innerQ η * innerTheta η) :=
    ((Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2).mul continuous_innerTheta
  have hU2_c : Continuous U2 := (hu2_c.comp (by unfold X stripX; fun_prop)).div_const _
  have hU_c : Continuous U := hu_c.comp (by unfold X stripX; fun_prop)
  have hFc : ContinuousOn F (Icc (-Z) Z) := by
    have h1 : Continuous (fun η => U2 η - innerQ η * (1 - innerTheta η) * U η - innerQ η * innerTheta η * dstar) :=
      (hU2_c.sub ((((Real.continuous_exp.comp continuous_innerTheta.neg).div_const 2).mul (continuous_const.sub continuous_innerTheta)).mul hU_c)).sub
        (hqϑ_c.mul continuous_const)
    exact h1.continuousOn.congr fun η hη => by have := hode_F η hη; linarith only [this]
  -- 4. Reduction of order `u = τ h + w`
  set Ftot : ℝ → ℝ := fun η => innerQ η * innerTheta η * dstar + F η
  set epsF : ℝ := (C_D_val + CF_val) * ϖj * A0 / P
  have hFtot_bd : ∀ η ∈ Icc (-Z) Z, |Ftot η| ≤ epsF := fun η hη => by
    have hqϑ1 : innerQ η * innerTheta η ≤ 1 := by
      unfold innerQ
      have h1 := Real.add_one_le_exp (innerTheta η)
      have h2' : Real.exp (-innerTheta η) * Real.exp (innerTheta η) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h3 : Real.exp (-innerTheta η) * innerTheta η ≤ 1 := by nlinarith only [h1, h2', Real.exp_pos (-innerTheta η)]
      linarith only [h3]
    have h1 : |innerQ η * innerTheta η * dstar| ≤ C_D_val * ϖj * A0 / P := by
      have hqϑ_pos : 0 < innerQ η * innerTheta η := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos η)
      rw [abs_mul, abs_of_pos hqϑ_pos]
      exact (mul_le_of_le_one_left (abs_nonneg _) hqϑ1).trans (hD_bd (-Z) ⟨le_rfl, by linarith only [hZ1]⟩)
    unfold Ftot epsF
    have e : C_D_val * ϖj * A0 / P + CF_val * ϖj * A0 / P = (C_D_val + CF_val) * ϖj * A0 / P := by ring
    exact (abs_add_le _ _).trans (by linarith only [h1, hF_bd η hη, e])
  have hFtot_c : ContinuousOn Ftot (Icc (-Z) Z) :=
    (hqϑ_c.continuousOn.mul continuousOn_const).add hFc
  set τ : ℝ := U 0 / h 0
  set w : ℝ → ℝ := fun η => U η - τ * h η
  set J : ℝ → ℝ := fun η => h η * U1 η + innerQ η * innerTheta η * U η
  have hJ_d : ∀ η ∈ Icc (-Z) Z, HasDerivAt J (h η * Ftot η) η := fun η hη => by
    have h1 := ((hd_h η).mul (hU1_d η)).add ((hd_qϑ η).mul (hU_d η))
    convert h1 using 1
    have hode := hode_F η hη
    unfold Ftot; dsimp only [h]; linear_combination (-√(innerF (innerTheta η))) * hode
  have hwh_d : ∀ η : ℝ, HasDerivAt (fun t => w t / h t) (J η / h η ^ 2) η := fun η => by
    have hh_ne : h η ≠ 0 := (hh_pos_le η).1.ne'
    have hw_d : HasDerivAt w (U1 η - τ * (-(innerQ η * innerTheta η))) η := (hU_d η).sub ((hd_h η).const_mul τ)
    have h1 := hw_d.div (hd_h η) hh_ne
    convert h1 using 1
    unfold w J; field_simp [hh_ne]; ring
  have hw0 : w 0 = 0 := by unfold w τ; rw [div_mul_cancel₀ _ (hh_pos_le 0).1.ne', sub_self]
  have hJc : Continuous J := (hh_c.mul ((hu1_d · |>.continuousAt) |> continuous_iff_continuousAt.mpr |>.comp (by unfold X stripX; fun_prop) |>.div_const _)).add (hqϑ_c.mul hU_c)
  have hJh2_c : Continuous (fun s => J s / h s ^ 2) :=
    hJc.div (hh_c.pow 2) fun s => pow_ne_zero 2 (hh_pos_le s).1.ne'
  have hw_int : ∀ η : ℝ, w η = h η * ∫ s in (0 : ℝ)..η, J s / h s ^ 2 := fun η => by
    have hftc_w := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := η)
      (fun s _ => hwh_d s) (hJh2_c.intervalIntegrable 0 η)
    rw [hw0, zero_div, sub_zero] at hftc_w
    have hh_ne : h η ≠ 0 := (hh_pos_le η).1.ne'
    rw [hftc_w]; field_simp [hh_ne]
  have hJ_neg_side : ∀ s ∈ Icc (-Z) 0, |J s| ≤ (20 * a + 1 + K * a * (C_D_val + CF_val)) * ϖj * A0 / P := by
    intro s hs
    have hJ_mZ : |J (-Z)| ≤ (20 * a + 1) * ϖj * A0 / P := by
      have h1 : |h (-Z) * U1 (-Z)| ≤ 20 * a * ϖj * A0 / P := by
        rw [abs_mul, abs_of_pos (hh_pos_le (-Z)).1]
        have hU1 : |U1 (-Z)| ≤ 20 * a * ϖj * A0 / P := by
          simp only [U1, hX_mZ, abs_div, abs_of_pos hP0]
          exact div_le_div_of_nonneg_right hcold_u1 hP0.le
        exact (mul_le_of_le_one_left (abs_nonneg _) (hh_pos_le (-Z)).2).trans hU1
      have h2 : |innerQ (-Z) * innerTheta (-Z) * U (-Z)| ≤ ϖj * A0 / P := by
        have hqϑ_pos : 0 < innerQ (-Z) * innerTheta (-Z) := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos (-Z))
        rw [abs_mul, abs_of_pos hqϑ_pos]
        have hqϑ_mZ : innerQ (-Z) * innerTheta (-Z) ≤ 1 / P := by
          unfold innerQ
          have hle0 : -Z ≤ 0 := by linarith only [hZ1]
          have h2a := two_add_innerTheta_le hle0
          rw [show |-Z| = Z by rw [abs_neg, abs_of_nonneg (by linarith only [hZ1])]] at h2a
          have h2b := exp_neg_innerTheta_le hle0
          have h2c : Real.exp (-innerTheta (-Z)) / 2 * innerTheta (-Z) ≤ (6 + |innerC0| + Z) * Real.exp (-innerC0 - Z) := by
            have hmul := mul_le_mul h2b (show innerTheta (-Z) ≤ 6 + |innerC0| + Z by linarith only [h2a])
              (innerTheta_pos (-Z)).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            rw [show Real.exp (-innerC0) * Real.exp (-Z) = Real.exp (-innerC0 - Z) by rw [← Real.exp_add, sub_eq_add_neg]] at hmul
            linarith only [hmul, mul_pos (Real.exp_pos (-innerTheta (-Z))) (innerTheta_pos (-Z))]
          exact h2c.trans hZ_P1
        have hUmZ : |U (-Z)| ≤ A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _))
          (hstrip_A0 (-Z) ⟨le_rfl, by linarith only [hZ1]⟩)
        have h3 := mul_le_mul hqϑ_mZ hUmZ (abs_nonneg _) (by positivity)
        have h4 := le_mul_of_one_le_left (show 0 ≤ A0 / P by positivity) hϖj_ge1
        have e1 : 1 / P * A0 = A0 / P := by ring
        have e2 : ϖj * (A0 / P) = ϖj * A0 / P := by ring
        linarith only [h3, h4, e1, e2]
      have e3 : 20 * a * ϖj * A0 / P + ϖj * A0 / P = (20 * a + 1) * ϖj * A0 / P := by ring
      exact (abs_add_le _ _).trans (by linarith only [h1, h2, e3])
    have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := J) (f' := fun t => h t * Ftot t)
      (s := Icc (-Z) s) (fun t ht => (hJ_d t ⟨ht.1, ht.2.trans (by linarith only [hs.2, hZ1])⟩).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hh_pos_le t).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hh_pos_le t).2).trans
          (hFtot_bd t ⟨ht.1, ht.2.trans (by linarith only [hs.2, hZ1])⟩))
      (convex_Icc (-Z) s) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show |s - -Z| = s - -Z from abs_of_nonneg (by linarith only [hs.1])] at hdiff
    have htri : |J s| ≤ |J (-Z)| + |J s - J (-Z)| := by
      have := abs_add_le (J (-Z)) (J s - J (-Z)); rwa [add_sub_cancel] at this
    have heps_nn : 0 ≤ epsF := le_trans (abs_nonneg _) (hFtot_bd 0 ⟨by linarith only [hZ1], by linarith only [hZ1]⟩)
    have hlen : s - -Z ≤ K * a := by linarith only [hs.2, hZ_Ka]
    have hmul := mul_le_mul_of_nonneg_left hlen heps_nn
    unfold epsF at hmul
    have e : (20 * a + 1) * ϖj * A0 / P + (C_D_val + CF_val) * ϖj * A0 / P * (K * a) =
        (20 * a + 1 + K * a * (C_D_val + CF_val)) * ϖj * A0 / P := by ring
    linarith only [htri, hJ_mZ, hdiff, hmul, e]
  have hJ_pos_side : ∀ s ∈ Icc (0 : ℝ) Z, |J s| ≤ (3 * P ^ (-2 : ℝ) * A0 + 4 * epsF) * h s := by
    intro s hs
    have hJZ : |J Z| ≤ 3 * P ^ (-2 : ℝ) * A0 * h Z := by
      unfold J
      have hU1Z : |U1 Z| ≤ P ^ (-2 : ℝ) * A0 := by
        simp only [U1, hX_Z, abs_div, abs_of_pos hP0]
        calc |u1 xZ| / P ≤ (P ^ (-1 : ℝ) * A0) / P := div_le_div_of_nonneg_right hhot_end.2 hP0.le
          _ = P ^ (-2 : ℝ) * A0 := by
              rw [div_eq_mul_inv, show P⁻¹ = P ^ (-1 : ℝ) from (Real.rpow_neg_one P).symm,
                mul_right_comm, ← Real.rpow_add hP0]; norm_num
      have h1 : |h Z * U1 Z| ≤ P ^ (-2 : ℝ) * A0 * h Z := by
        rw [abs_mul, abs_of_pos (hh_pos_le Z).1, mul_comm]; exact mul_le_mul_of_nonneg_right hU1Z (hh_pos_le Z).1.le
      have h2 : |innerQ Z * innerTheta Z * U Z| ≤ 2 * P ^ (-2 : ℝ) * A0 * h Z := by
        have hqϑ_pos : 0 < innerQ Z * innerTheta Z := by unfold innerQ; exact mul_pos (div_pos (Real.exp_pos _) two_pos) (innerTheta_pos Z)
        rw [abs_mul, abs_of_pos hqϑ_pos]
        have hq := (hh_pos_side Z (by linarith only [hZ1])).2.2
        have hUZ : |U Z| ≤ P ^ (-2 : ℝ) * A0 := hhot_end.1
        have := mul_le_mul hq hUZ (abs_nonneg _) (by positivity)
        linarith only [this]
      exact (abs_add_le _ _).trans (by linarith only [h1, h2])
    have hhZ_le : h Z ≤ h s := by
      apply Real.sqrt_le_sqrt
      exact innerF_monotoneOn (innerTheta_pos Z).le (innerTheta_pos s).le
        (innerTheta_strictAnti.antitone hs.2)
    have hftc_J := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (fun t _ => hJc.continuousAt.continuousWithinAt)
      (fun t ht => hJ_d t ⟨by linarith only [hZ1, hs.1, ht.1], ht.2.le⟩)
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hs.2]
        exact (hh_c.continuousOn).mul (hFtot_c.mono fun t ht => ⟨by linarith only [hZ1, hs.1, ht.1], ht.2⟩)))
    have hint_J : |∫ t in s..Z, h t * Ftot t| ≤ 4 * epsF * h s := by
      have hi_l : IntervalIntegrable (fun t => |h t * Ftot t|) volume s Z :=
        ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le hs.2]
          exact continuous_abs.comp_continuousOn ((hh_c.continuousOn).mul (hFtot_c.mono fun t ht => ⟨by linarith only [hZ1, hs.1, ht.1], ht.2⟩)))
      have hi_r : IntervalIntegrable (fun t => 4 * epsF * (innerQ t * innerTheta t)) volume s Z :=
        (hqϑ_c.const_mul _).intervalIntegrable _ _
      have heps_nn : 0 ≤ epsF := le_trans (abs_nonneg _) (hFtot_bd 0 ⟨by linarith only [hZ1], by linarith only [hZ1]⟩)
      have hmono := intervalIntegral.integral_mono_on hs.2 hi_l hi_r fun t ht => by
        rw [abs_mul, abs_of_pos (hh_pos_le t).1]
        have h1 := mul_le_mul_of_nonneg_left (hFtot_bd t ⟨by linarith only [hZ1, hs.1, ht.1], ht.2⟩) (hh_pos_le t).1.le
        have h2 := (hh_pos_side t (by linarith only [hs.1, ht.1])).2.1
        have h3 := mul_le_mul_of_nonneg_right (show h t ≤ 4 * (innerQ t * innerTheta t) by linarith only [h2]) heps_nn
        linarith only [h1, h3]
      have hnorm : |∫ t in s..Z, h t * Ftot t| ≤ ∫ t in s..Z, |h t * Ftot t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun t => h t * Ftot t) hs.2
      have hqint : ∫ t in s..Z, innerQ t * innerTheta t = h s - h Z := by
        have hd_negh : ∀ t, HasDerivAt (fun x => -h x) (innerQ t * innerTheta t) t := fun t => by
          convert (hd_h t).neg using 1; ring
        have hftc_h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd_negh t)
          (hqϑ_c.intervalIntegrable s Z)
        linarith only [hftc_h]
      rw [intervalIntegral.integral_const_mul, hqint] at hmono
      have h4 : 4 * epsF * (h s - h Z) ≤ 4 * epsF * h s :=
        mul_le_mul_of_nonneg_left (by linarith only [(hh_pos_le Z).1]) (by linarith only [heps_nn])
      exact (hnorm.trans hmono).trans h4
    have htri : |J s| ≤ |J Z| + |J Z - J s| := by
      have := abs_sub (J Z) (J Z - J s); rw [sub_sub_cancel] at this; exact this
    rw [← hftc_J] at htri
    have hJZ' : |J Z| ≤ 3 * P ^ (-2 : ℝ) * A0 * h s :=
      hJZ.trans (mul_le_mul_of_nonneg_left hhZ_le (by positivity))
    linarith only [htri, hJZ', hint_J]
  have hw_bd : ∀ η ∈ Icc (-Z) Z, |w η| ≤ (C_ρ_val - C_D_val) * ϖj * A0 / P := by
    intro η hη
    have hK0 : 0 ≤ K := by linarith only [hK10]
    have hCF_nn : 0 ≤ CF_val := by unfold CF_val stripCF; positivity
    have hCD_nn : 0 ≤ C_D_val := by
      have h1 : 0 ≤ 8 * (20 * a + 1002 + 2 * K * a * CF_val) + 40040 * K ^ 2 * a ^ 3 := by positivity
      linarith only [hCD_ge, h1]
    have heps_nn : 0 ≤ epsF := by unfold epsF; positivity
    rcases le_or_gt η 0 with hη0 | hη0
    · rw [hw_int η, abs_mul, abs_of_pos (hh_pos_le η).1]
      set Jneg := (20 * a + 1 + K * a * (C_D_val + CF_val)) * ϖj * A0 / P
      have hJneg_nn : 0 ≤ Jneg := by unfold Jneg; positivity
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := η)
        (C := 4 * Jneg) (f := fun s => J s / h s ^ 2) fun s hs => by
          rw [uIoc_of_ge hη0] at hs
          have hsI : s ∈ Icc (-Z) 0 := ⟨by linarith only [hη.1, hs.1], hs.2⟩
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (hh_pos_le s).1)]
          have hh4 : 1 / 4 ≤ h s ^ 2 := by
            have := hh0_ge.trans (hh_anti s hsI.2); nlinarith only [this]
          calc |J s| / h s ^ 2 ≤ Jneg / (1 / 4) :=
                div_le_div₀ hJneg_nn (hJ_neg_side s hsI) (by norm_num) hh4
            _ = 4 * Jneg := by ring
      rw [Real.norm_eq_abs, sub_zero, show |η| = -η from abs_of_nonpos hη0] at h1
      have hlen : -η ≤ K * a := by linarith only [hη.1, hZ_Ka]
      have h2 : |w η| ≤ 4 * K * a * Jneg := by
        have h2a := (mul_le_of_le_one_left (abs_nonneg _) (hh_pos_le η).2).trans h1
        have h2b := mul_le_mul_of_nonneg_left hlen (show 0 ≤ 4 * Jneg by linarith only [hJneg_nn])
        have e : 4 * Jneg * (K * a) = 4 * K * a * Jneg := by ring
        rw [hw_int η, abs_mul, abs_of_pos (hh_pos_le η).1]
        linarith only [h2a, h2b, e]
      have h3 : 4 * K * a * (20 * a + 1 + K * a * (C_D_val + CF_val)) ≤ C_ρ_val - C_D_val := by
        have hX_nn : 0 ≤ 20 * a + 2 + 2 * K * a * (C_D_val + CF_val) := by positivity
        have hKa_nn : 0 ≤ K * a := mul_nonneg hK0 ha0.le
        have h4 : 20 * a + 1 + K * a * (C_D_val + CF_val) ≤ 20 * a + 2 + 2 * K * a * (C_D_val + CF_val) := by
          have hnn : 0 ≤ K * a * (C_D_val + CF_val) := mul_nonneg hKa_nn (add_nonneg hCD_nn hCF_nn)
          linarith only [hnn]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * K * a by linarith only [hKa_nn])
        have h6 : 4 * K * a * (20 * a + 2 + 2 * K * a * (C_D_val + CF_val)) ≤
            (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * (C_D_val + CF_val)) := by
          nlinarith only [hKa_nn, hX_nn]
        linarith only [h5, h6, hCρ_ge]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ ϖj * A0 / P by positivity)
      have e1 : 4 * K * a * ((20 * a + 1 + K * a * (C_D_val + CF_val)) * ϖj * A0 / P) =
          4 * K * a * (20 * a + 1 + K * a * (C_D_val + CF_val)) * (ϖj * A0 / P) := by ring
      have e2 : (C_ρ_val - C_D_val) * (ϖj * A0 / P) = (C_ρ_val - C_D_val) * ϖj * A0 / P := by ring
      have h2' : h η * |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤ 4 * K * a * Jneg := by
        rwa [hw_int η, abs_mul, abs_of_pos (hh_pos_le η).1] at h2
      unfold Jneg at h2'; linarith only [h2', h4, e1, e2]
    · rw [hw_int η, abs_mul, abs_of_pos (hh_pos_le η).1]
      have hnorm : |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤ ∫ s in (0 : ℝ)..η, |J s / h s ^ 2| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun s => J s / h s ^ 2) hη0.le
      set Cpos := 3 * P ^ (-2 : ℝ) * A0 + 4 * epsF
      have hCpos_nn : 0 ≤ Cpos := by
        unfold Cpos
        have h1 : 0 ≤ 3 * P ^ (-2 : ℝ) * A0 := by positivity
        linarith only [h1, heps_nn]
      have hi_l : IntervalIntegrable (fun s => |J s / h s ^ 2|) volume 0 η :=
        hJh2_c.abs.intervalIntegrable _ _
      have hi_r : IntervalIntegrable (fun s => 4 * Cpos * (innerQ s * innerTheta s / h s ^ 2)) volume 0 η :=
        ((hqϑ_c.div (hh_c.pow 2) fun s => pow_ne_zero 2 (hh_pos_le s).1.ne').const_mul _).intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on hη0.le hi_l hi_r fun s hs => by
        rw [abs_div, abs_of_pos (sq_pos_of_pos (hh_pos_le s).1)]
        have h1 := hJ_pos_side s ⟨hs.1, hs.2.trans hη.2⟩
        have h2 : |J s| / h s ^ 2 ≤ Cpos / h s := by
          calc |J s| / h s ^ 2 ≤ (Cpos * h s) / h s ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg _)
            _ = Cpos / h s := by field_simp [(hh_pos_le s).1.ne']
        have h3 := (hh_pos_side s hs.1).2.1
        have h4 : (h s)⁻¹ ≤ 4 * (innerQ s * innerTheta s / h s ^ 2) := by
          have h4a := div_le_div_of_nonneg_right (show h s ≤ 4 * (innerQ s * innerTheta s) by linarith only [h3])
            (sq_nonneg (h s))
          have e1 : h s / h s ^ 2 = (h s)⁻¹ := by field_simp [(hh_pos_le s).1.ne']
          have e2 : 4 * (innerQ s * innerTheta s) / h s ^ 2 = 4 * (innerQ s * innerTheta s / h s ^ 2) := by ring
          linarith only [h4a, e1, e2]
        have h5 := mul_le_mul_of_nonneg_left h4 hCpos_nn
        have e3 : Cpos * (4 * (innerQ s * innerTheta s / h s ^ 2)) = 4 * Cpos * (innerQ s * innerTheta s / h s ^ 2) := by ring
        rw [show Cpos / h s = Cpos * (h s)⁻¹ from div_eq_mul_inv _ _] at h2
        linarith only [h2, h5, e3]
      have hftc_inv : ∫ s in (0 : ℝ)..η, innerQ s * innerTheta s / h s ^ 2 = (h η)⁻¹ - (h 0)⁻¹ := by
        have hd_inv : ∀ s, HasDerivAt (fun t => (h t)⁻¹) (innerQ s * innerTheta s / h s ^ 2) s := fun s => by
          have := (hd_h s).inv (hh_pos_le s).1.ne'
          convert this using 1; ring
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd_inv s)
          ((hqϑ_c.div (hh_c.pow 2) fun s => pow_ne_zero 2 (hh_pos_le s).1.ne').intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul, hftc_inv] at hmono
      have hle_inv : (h η)⁻¹ - (h 0)⁻¹ ≤ (h η)⁻¹ := by linarith only [inv_pos.mpr (hh_pos_le 0).1]
      have h3 : h η * |∫ s in (0 : ℝ)..η, J s / h s ^ 2| ≤ 4 * Cpos := by
        have h3a := mul_le_mul_of_nonneg_left ((hnorm.trans hmono).trans
          (mul_le_mul_of_nonneg_left hle_inv (show 0 ≤ 4 * Cpos by linarith only [hCpos_nn]))) (hh_pos_le η).1.le
        have hh_ne : h η ≠ 0 := (hh_pos_le η).1.ne'
        have e : h η * (4 * Cpos * (h η)⁻¹) = 4 * Cpos := by field_simp [hh_ne]
        linarith only [h3a, e]
      have hP2_le : 12 * P ^ (-2 : ℝ) * A0 ≤ 12 * ϖj * A0 / P := by
        have h1 : P ^ (-2 : ℝ) ≤ P⁻¹ := by
          rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
        have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 12 * A0 by positivity)
        have h3 := le_mul_of_one_le_left (show 0 ≤ 12 * A0 / P by positivity) hϖj_ge1
        have e1 : P ^ (-2 : ℝ) * (12 * A0) = 12 * P ^ (-2 : ℝ) * A0 := by ring
        have e2 : P⁻¹ * (12 * A0) = 12 * A0 / P := by ring
        have e3 : ϖj * (12 * A0 / P) = 12 * ϖj * A0 / P := by ring
        linarith only [h2, h3, e1, e2, e3]
      have h4 : 12 + 16 * (C_D_val + CF_val) ≤ C_ρ_val - C_D_val := by
        have hKa_ge1 : 1 ≤ K * a := by nlinarith only [hK10, ha5]
        have h1 : C_D_val + CF_val ≤ 2 * K * a * (C_D_val + CF_val) := by
          have hnn : 0 ≤ C_D_val + CF_val := add_nonneg hCD_nn hCF_nn
          nlinarith only [hKa_ge1, hnn]
        have h2 : 16 * (C_D_val + CF_val) ≤ 20 * (20 * a + 2 + 2 * K * a * (C_D_val + CF_val)) := by
          linarith only [h1, ha0, add_nonneg hCD_nn hCF_nn]
        have h3 : 0 ≤ 16 * K * a * (20 * a + 2 + 2 * K * a * (C_D_val + CF_val)) := by
          have hnn1 : 0 ≤ 16 * K * a := by nlinarith only [hK10, ha0]
          have hnn2 : 0 ≤ 20 * a + 2 + 2 * K * a * (C_D_val + CF_val) := by
            have := mul_nonneg (show 0 ≤ 2 * K * a by linarith only [hnn1]) (add_nonneg hCD_nn hCF_nn)
            linarith only [ha0, this]
          exact mul_nonneg hnn1 hnn2
        linarith only [h2, h3, hCρ_ge]
      have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ ϖj * A0 / P by positivity)
      have e1 : 4 * (3 * P ^ (-2 : ℝ) * A0 + 4 * ((C_D_val + CF_val) * ϖj * A0 / P)) =
          12 * P ^ (-2 : ℝ) * A0 + 16 * (C_D_val + CF_val) * (ϖj * A0 / P) := by ring
      have e2 : 12 * ϖj * A0 / P + 16 * (C_D_val + CF_val) * (ϖj * A0 / P) =
          (12 + 16 * (C_D_val + CF_val)) * (ϖj * A0 / P) := by ring
      have e3 : (C_ρ_val - C_D_val) * (ϖj * A0 / P) = (C_ρ_val - C_D_val) * ϖj * A0 / P := by ring
      unfold Cpos epsF at h3; linarith only [h3, hP2_le, h5, e1, e2, e3]
  exact hw_bd

set_option maxHeartbeats 600000 in
/-- Step 3 of `uc8:pinned`: strip interior derivative bound, Green's identity for `d_* = D(-Z)`,
and reduction of order `u = τ h + w` on `[-Z, Z]`. -/
lemma pinned_strip_step {ν a P μ lam K Np_val ϖj A0 C_D_val C_ρ_val : ℝ} {Np_deg : ℕ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (_hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hK10 : 10 ≤ K) (hNp_pos : 0 < Np_val)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hlogP10 : 10 ≤ Real.log P) (hlogPa : Real.log P ≤ a)
    (hϖj_ge1 : 1 ≤ ϖj) (hA0_nn : 0 ≤ A0)
    (hZ_exp_lo : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / 4)
    (hZ_exp_hi : Real.exp (-(K * Real.log P) / 2) ≤ 1 / 4)
    (hZ_P1 : (6 + |innerC0| + K * Real.log P) * Real.exp (-innerC0 - K * Real.log P) ≤ 1 / P)
    (hZ_P2 : Real.exp (-(K * Real.log P) / 4) ≤ 1 / P)
    (h3a_P : 3 * a / P ≤ 1)
    (hxm1_pos : 0 ≤ cutPoint (-K) P - 1 / P) (hxZ_le2 : cutPoint K P ≤ 2)
    (_hC_F_def : 0 < Np_val * (1 + K * a) ^ (Np_deg : ℕ) + 1)
    (hCD_ge : 8 * (20 * a + 1002 + 2 * K * a * ((20 + 4 * K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) +
      40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) + 40040 * K ^ 2 * a ^ 3 ≤ C_D_val)
    (hCρ_ge : (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * (C_D_val + (20 + 4 * K * a) * Np_val * (1 + K * a) ^ (Np_deg : ℕ) +
      40040 * K ^ 2 * a ^ 3 + 6000 * a + 20)) + C_D_val + 20 ≤ C_ρ_val)
    (hCρ_small : C_ρ_val * ϖj / P ≤ 1 / 6)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hH2 : ∀ x ≥ 0, |etaCoord P x| ≤ K * Real.log P →
      |E x / (ν * P ^ 2) - Real.exp (-(innerTheta (etaCoord P x))) / 2| +
        |f x - innerTheta (etaCoord P x)| ≤ Np_val * P⁻¹ * (1 + |etaCoord P x|) ^ (Np_deg : ℕ))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu2_c : Continuous u2)
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hA0_def : A0 = sSup ((fun x => |u x| + |v x|) '' Icc (cutPoint (-K) P) (cutPoint K P)))
    (hcold_val : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hcold_end : |u1 (cutPoint (-K) P)| + |v1 (cutPoint (-K) P)| ≤ 20 * a * ϖj * A0)
    (hhot_end : |u (cutPoint K P)| ≤ P ^ (-2 : ℝ) * A0 ∧ |u1 (cutPoint K P)| ≤ P ^ (-1 : ℝ) * A0) :
    (∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u1 x| + |v1 x| ≤ 1000 * P * A0) ∧
    |u (cutPoint K P) + v (cutPoint K P)| ≤ C_D_val * ϖj * A0 / P ∧
    ∃ τ : ℝ, A0 ≤ 3 * |τ| ∧
      ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P),
        |u x - τ * (-deriv innerTheta (etaCoord P x))| ≤ C_ρ_val * ϖj * A0 / P ∧
        |v x - τ * (deriv innerTheta (etaCoord P x))| ≤ C_ρ_val * ϖj * A0 / P := by
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  set Z := K * Real.log P
  have hZ1 : 1 ≤ Z := by unfold Z; nlinarith only [hK10, hlogP10]
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hxc_le_xZ : xc ≤ xZ := cutPoint_mono hP1 (by linarith only [hK10])
  set X : ℝ → ℝ := stripX P
  set U : ℝ → ℝ := fun η => u (X η)
  set U1 : ℝ → ℝ := fun η => u1 (X η) / P
  set V : ℝ → ℝ := fun η => v (X η)
  set V1 : ℝ → ℝ := fun η => v1 (X η) / P
  set D : ℝ → ℝ := fun η => U η + V η
  set CF_val : ℝ := stripCF a K Np_val Np_deg
  have hX_Z : X Z = xZ := by unfold X stripX xZ Z cutPoint; rfl
  have hX_inv : ∀ x, X (etaCoord P x) = x := fun x => by unfold X stripX etaCoord; field_simp [hP0.ne']; ring
  have hX_mem_Icc : ∀ η ∈ Icc (-Z) Z, X η ∈ Icc xc xZ := fun η hη => by
    unfold Z at hη; unfold X stripX xc xZ cutPoint
    constructor
    · have : -K * Real.log P - innerC0 ≤ η - innerC0 := by linarith only [hη.1]
      linarith only [div_le_div_of_nonneg_right this hP0.le]
    · have : η - innerC0 ≤ K * Real.log P - innerC0 := by linarith only [hη.2]
      linarith only [div_le_div_of_nonneg_right this hP0.le]
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have hA0_bdd : BddAbove ((fun x => |u x| + |v x|) '' Icc xc xZ) :=
    (isCompact_Icc.image_of_continuousOn (hu_c.abs.add hv_c.abs).continuousOn).bddAbove
  have hstrip_A0 : ∀ η ∈ Icc (-Z) Z, |U η| + |V η| ≤ A0 := fun η hη => by
    rw [hA0_def]; exact le_csSup hA0_bdd ⟨X η, hX_mem_Icc η hη, rfl⟩
  have hU1V1_strip := pinned_strip_deriv_bound hν23 ha5 hP1e8 hμ0 hμ1 hlam_lo hlam_hi hA0_nn
    h3a_P hxm1_pos hxZ_le2 hEf_pos hE_global hEf_global hu_d hu1_d hv_d hv1_d hode1 hode2 hA0_def hcold_val
  have hD_diff := pinned_strip_D_diff hν23 ha5 hP1e8 hμ0 hμ1 hK10 hlam_lo hlam_hi hlogPa hϖj_ge1 hA0_nn
    hxm1_pos hxZ_le2 hu_d hu1_d hv_d hv1_d hode1 hode2 hstrip_A0 hU1V1_strip hcold_end
  obtain ⟨hode_F, hF_bd⟩ := pinned_strip_F_bound (Np_deg := Np_deg) hν23 ha5 hP1e8 hμ0 hμ1 hK10 hNp_pos
    hlam_lo hlam_hi hlogPa hϖj_ge1 hA0_nn hxm1_pos hxZ_le2 hEf_pos hE_global hH2 hode1 hstrip_A0 hU1V1_strip hD_diff
  have hcold_u1 : |u1 xc| ≤ 20 * a * ϖj * A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hcold_end
  have hD_bd := pinned_strip_green_D_bound (Np_deg := Np_deg) ha5 hP1e8 hK10 hNp_pos hlogP10 hlogPa hϖj_ge1 hA0_nn
    hZ_exp_lo hZ_exp_hi hZ_P1 hZ_P2 hCD_ge hu_d hu1_d hu2_c hcold_u1 hstrip_A0 (fun η hη => (hU1V1_strip η hη).1)
    hD_diff hode_F hF_bd
  obtain ⟨hdh, hh_pos_le, _, _, _, _, _, _⟩ := innerTheta_h_bounds
  set h : ℝ → ℝ := fun η => √(innerF (innerTheta η))
  set τ : ℝ := U 0 / h 0
  set w : ℝ → ℝ := fun η => U η - τ * h η
  have hCρ_ge' : (16 * K * a + 20) * (20 * a + 2 + 2 * K * a * (C_D_val + stripCF a K Np_val Np_deg)) + C_D_val + 20 ≤ C_ρ_val := by
    unfold stripCF; linarith only [hCρ_ge]
  have hw_bd : ∀ η ∈ Icc (-Z) Z, |w η| ≤ (C_ρ_val - C_D_val) * ϖj * A0 / P :=
    pinned_strip_reduction (Np_deg := Np_deg) ha5 hP1e8 hK10 hNp_pos hlogP10 hlogPa hϖj_ge1 hA0_nn
      hZ_P1 hCD_ge hCρ_ge' hu_d hu1_d hu2_c hcold_u1 hhot_end hstrip_A0 hode_F hF_bd hD_bd
  -- 5. Assemble strip derivative bound, `|u xZ + v xZ|`, and `(u, v) = τ(h, -h) + ρ` with `A0 ≤ 3 |τ|`
  have hderiv_out : ∀ x ∈ Icc xc xZ, |u1 x| + |v1 x| ≤ 1000 * P * A0 := by
    intro x hx
    set η := etaCoord P x
    have hη : η ∈ Icc (-Z) Z := by
      unfold η etaCoord Z; unfold xc xZ cutPoint at hx
      constructor
      · have h1 := (div_le_iff₀ hP0).mp (show (-K * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx.1])
        linarith only [h1]
      · have h2 := (le_div_iff₀ hP0).mp (show x - 1 ≤ (K * Real.log P - innerC0) / P by linarith only [hx.2])
        linarith only [h2]
    have h1 : |u1 (X η) / P| ≤ 500 * A0 ∧ |v1 (X η) / P| ≤ 500 * A0 := hU1V1_strip η hη
    simp only [η, hX_inv, abs_div, abs_of_pos hP0] at h1
    have hu1 := (div_le_iff₀ hP0).mp h1.1; have hv1 := (div_le_iff₀ hP0).mp h1.2
    linarith only [hu1, hv1]
  have hDxZ : |u xZ + v xZ| ≤ C_D_val * ϖj * A0 / P := by
    have h1 : |u (X Z) + v (X Z)| ≤ C_D_val * ϖj * A0 / P := hD_bd Z ⟨by linarith only [hZ1], le_rfl⟩
    rwa [hX_Z] at h1
  have hrep : ∀ x ∈ Icc xc xZ,
      |u x - τ * (-deriv innerTheta (etaCoord P x))| ≤ C_ρ_val * ϖj * A0 / P ∧
      |v x - τ * deriv innerTheta (etaCoord P x)| ≤ C_ρ_val * ϖj * A0 / P := by
    intro x hx
    set η := etaCoord P x
    have hη : η ∈ Icc (-Z) Z := by
      unfold η etaCoord Z; unfold xc xZ cutPoint at hx
      constructor
      · have h1 := (div_le_iff₀ hP0).mp (show (-K * Real.log P - innerC0) / P ≤ x - 1 by linarith only [hx.1])
        linarith only [h1]
      · have h2 := (le_div_iff₀ hP0).mp (show x - 1 ≤ (K * Real.log P - innerC0) / P by linarith only [hx.2])
        linarith only [h2]
    rw [hdh η]
    have hu_eq : u x - τ * h η = w η := by unfold w U; rw [hX_inv]
    have hv_eq : v x - τ * (-h η) = D η - w η := by
      have : deriv innerTheta η = -h η := by linarith only [hdh η]
      unfold D w U V; rw [hX_inv]; ring
    have hCD_nn : 0 ≤ C_D_val := by
      have hK0 : 0 ≤ K := by linarith only [hK10]
      have hCF_nn : 0 ≤ CF_val := by unfold CF_val stripCF; positivity
      have h1 : 0 ≤ 8 * (20 * a + 1002 + 2 * K * a * CF_val) + 40040 * K ^ 2 * a ^ 3 := by positivity
      unfold CF_val stripCF at h1; linarith only [hCD_ge, h1]
    have hw := hw_bd η hη; have hD := hD_bd η hη
    have e_sum : (C_ρ_val - C_D_val) * ϖj * A0 / P + C_D_val * ϖj * A0 / P = C_ρ_val * ϖj * A0 / P := by ring
    refine ⟨?_, ?_⟩
    · rw [hu_eq]
      have hnn : 0 ≤ C_D_val * ϖj * A0 / P := by positivity
      linarith only [hw, hnn, e_sum]
    · have : deriv innerTheta η = -h η := by linarith only [hdh η]
      rw [this, hv_eq]
      exact (abs_sub _ _).trans (by linarith only [hD, hw, e_sum])
  have hA0_3τ : A0 ≤ 3 * |τ| := by
    have h1 : A0 ≤ 2 * |τ| + (1 / 3) * A0 := by
      conv_lhs => rw [hA0_def]
      refine csSup_le ((nonempty_Icc.mpr hxc_le_xZ).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨hru, hrv⟩ := hrep x hx
      have hη := hh_pos_le (etaCoord P x)
      have hτh : |τ * (-deriv innerTheta (etaCoord P x))| ≤ |τ| := by
        rw [hdh, abs_mul, abs_of_pos hη.1]; exact mul_le_of_le_one_right (abs_nonneg τ) hη.2
      have hτh' : |τ * deriv innerTheta (etaCoord P x)| ≤ |τ| := by
        have : deriv innerTheta (etaCoord P x) = -h (etaCoord P x) := by linarith only [hdh (etaCoord P x)]
        rw [this, abs_mul, abs_neg, abs_of_pos hη.1]; exact mul_le_of_le_one_right (abs_nonneg τ) hη.2
      have hu : |u x| ≤ |τ| + C_ρ_val * ϖj * A0 / P := by
        have := abs_add_le (u x - τ * (-deriv innerTheta (etaCoord P x))) (τ * (-deriv innerTheta (etaCoord P x)))
        rw [sub_add_cancel] at this; linarith only [this, hru, hτh]
      have hv : |v x| ≤ |τ| + C_ρ_val * ϖj * A0 / P := by
        have := abs_add_le (v x - τ * deriv innerTheta (etaCoord P x)) (τ * deriv innerTheta (etaCoord P x))
        rw [sub_add_cancel] at this; linarith only [this, hrv, hτh']
      have hsmall : C_ρ_val * ϖj * A0 / P ≤ (1 / 6) * A0 := by
        have e : C_ρ_val * ϖj * A0 / P = (C_ρ_val * ϖj / P) * A0 := by ring
        rw [e]; exact mul_le_mul_of_nonneg_right hCρ_small hA0_nn
      linarith only [hu, hv, hsmall]
    linarith only [h1]
  exact ⟨hderiv_out, hDxZ, τ, hA0_3τ, hrep⟩

set_option maxHeartbeats 600000 in
private lemma pinned_x2_upper {ν a P K Np_val θ A0 cj NX_val : ℝ}
    {u u1 v v1 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hNp_pos : 0 < Np_val) (hθ_lo : 3 / 4 ≤ θ)
    (hcj_pos : 0 < |cj|) (hA0_nn : 0 ≤ A0) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hxc_lo : 1 / 2 ≤ cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P) (hxZ_2 : cutPoint K P ≤ 2) (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hNX_ge : 1000 * (Np_val + 1) ≤ NX_val)
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hv_d : ∀ x, HasDerivAt v (v1 x) x)
    (pu : PolyGrowth u) (pv : PolyGrowth v)
    (hcold_u : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |u x| ≤ (gaussW a ν (cutPoint (-K) P) / gaussW a ν x) ^ θ * |u (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0)
    (hcold_v : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |v x| ≤ (gaussW a 1 (cutPoint (-K) P) / gaussW a 1 x) ^ θ * |v (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0)
    (hstrip_A0 : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x)) :
    (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ 20800 * (Np_val + 1) * P * |cj| ^ 2) ∧
    x2Norm a u v ≤ NX_val * √P * |cj| := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have huc : ContinuousOn u (Ici 0) := hu_c.continuousOn
  have hvc : ContinuousOn v (Ici 0) := hv_c.continuousOn
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hint_uv : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((pu.pow 2).add (pv.pow 2)).integrableOn ha0 ((huc.pow 2).add (hvc.pow 2))
  have huv_P1 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤
      20800 * (Np_val + 1) * P * |cj| ^ 2 := by
    have hi_xc := hint_uv.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ xc by linarith only [hxc_lo]))
    have hi_xZ := hint_uv.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ xZ by linarith only [hxZ_1]))
    have hsp1 := intervalIntegral.integral_interval_add_Ioi hint_uv hi_xc
    have hsp2 := intervalIntegral.integral_interval_add_Ioi hi_xc hi_xZ
    have hratio_gw : ∀ d ∈ ({ν, (1 : ℝ)} : Set ℝ), ∀ x ∈ Icc (0 : ℝ) xc,
        (gaussW a d xc / gaussW a d x) ^ (2 * θ) * gw a x ≤ gw a xc := by
      intro d hd x hx
      have hd_pos : 0 < d := by rcases hd with rfl | rfl; exact hν0; exact one_pos
      have hd_le1 : d ≤ 1 := by rcases hd with rfl | rfl; exact hν1.le; exact le_rfl
      rw [div_rpow (gaussW_pos a d xc).le (gaussW_pos a d x).le, gaussW_rpow, gaussW_rpow]
      unfold gw; rw [div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcoef : 0 ≤ (2 * θ / d - 1) * a / 2 := by
        have h1 : 1 ≤ 2 * θ / d := by rw [one_le_div hd_pos]; linarith only [hθ_lo, hd_le1]
        have : 0 ≤ 2 * θ / d - 1 := by linarith only [h1]
        positivity
      have hdiff : 0 ≤ xc ^ 2 - x ^ 2 := by nlinarith only [hx.1, hx.2]
      have hprod := mul_nonneg hcoef hdiff
      have heq : -(2 * θ * a * xc ^ 2) / (2 * d) + -(-(2 * θ * a * x ^ 2) / (2 * d)) + -(a * x ^ 2) / 2 =
          -(a * xc ^ 2) / 2 - ((2 * θ / d - 1) * a / 2) * (xc ^ 2 - x ^ 2) := by
        field_simp [hd_pos.ne']; ring
      linarith only [heq, hprod]
    have hpart1 : ∫ x in (0 : ℝ)..xc, (u x ^ 2 + v x ^ 2) * gw a x ≤ (7 * Np_val + 1) * A0 ^ 2 / P := by
      have hpt : ∀ x ∈ Icc (0 : ℝ) xc, (u x ^ 2 + v x ^ 2) * gw a x ≤ (7 * Np_val + 1) * A0 ^ 2 / P := by
        intro x hx
        have hu1 := hcold_u x hx; have hv1 := hcold_v x hx
        have hsq_u : u x ^ 2 ≤ 2 * (gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * u xc ^ 2 + 2 * P ^ (-8 : ℝ) * A0 ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
          rw [sq_abs] at h1
          have h2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by nlinarith only [sq_nonneg (p - q)]
          have h3 := h1.trans (h2 _ _)
          have h4 : ((gaussW a ν xc / gaussW a ν x) ^ θ * |u xc|) ^ 2 =
              (gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * u xc ^ 2 := by
            rw [mul_pow, sq_abs, ← Real.rpow_natCast (_ ^ θ) 2, ← Real.rpow_mul (div_nonneg (gaussW_pos a ν xc).le (gaussW_pos a ν x).le)]; congr 2; ring
          have h5 : (P ^ (-4 : ℝ) * A0) ^ 2 = P ^ (-8 : ℝ) * A0 ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (P ^ (-4 : ℝ)) 2, ← Real.rpow_mul hP0.le]; congr 2; norm_num
          rw [h4, h5] at h3; linarith only [h3]
        have hsq_v : v x ^ 2 ≤ 2 * (gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * v xc ^ 2 + 2 * P ^ (-8 : ℝ) * A0 ^ 2 := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hv1 2
          rw [sq_abs] at h1
          have h2 : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * p ^ 2 + 2 * q ^ 2 := fun p q => by nlinarith only [sq_nonneg (p - q)]
          have h3 := h1.trans (h2 _ _)
          have h4 : ((gaussW a 1 xc / gaussW a 1 x) ^ θ * |v xc|) ^ 2 =
              (gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * v xc ^ 2 := by
            rw [mul_pow, sq_abs, ← Real.rpow_natCast (_ ^ θ) 2, ← Real.rpow_mul (div_nonneg (gaussW_pos a 1 xc).le (gaussW_pos a 1 x).le)]; congr 2; ring
          have h5 : (P ^ (-4 : ℝ) * A0) ^ 2 = P ^ (-8 : ℝ) * A0 ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (P ^ (-4 : ℝ)) 2, ← Real.rpow_mul hP0.le]; congr 2; norm_num
          rw [h4, h5] at h3; linarith only [h3]
        have hru := hratio_gw ν (Or.inl rfl) x hx |>.trans hgw_xc
        have hrv := hratio_gw 1 (Or.inr rfl) x hx |>.trans hgw_xc
        have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg x])
        have hP8 : 4 * P ^ (-8 : ℝ) ≤ 1 / P := by
          rw [one_div, show (-8 : ℝ) = -(8 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast]
          have h1 : 4 * P ≤ P ^ 8 := by
            have h2 : P ^ 2 ≤ P ^ 8 := pow_le_pow_right₀ hP1 (by omega)
            nlinarith only [hP1e8, h2]
          rw [show 4 * (P ^ 8)⁻¹ = 4 / P ^ 8 by ring, div_le_iff₀ (pow_pos hP0 8),
            inv_mul_eq_div, le_div_iff₀ hP0]
          linarith only [h1]
        have hxc_sq : u xc ^ 2 + v xc ^ 2 ≤ A0 ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) (hstrip_A0 xc ⟨le_rfl, by linarith only [hxc_le1, hxZ_1]⟩) 2
          nlinarith only [h1, sq_abs (u xc), sq_abs (v xc), mul_nonneg (abs_nonneg (u xc)) (abs_nonneg (v xc))]
        have hterm1 : (2 * (gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * u xc ^ 2 +
            2 * (gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * v xc ^ 2) * gw a x ≤ 6 * Np_val * A0 ^ 2 / P := by
          have h1 := mul_le_mul_of_nonneg_right hru (sq_nonneg (u xc))
          have h2 := mul_le_mul_of_nonneg_right hrv (sq_nonneg (v xc))
          have h3 := mul_le_mul_of_nonneg_left hxc_sq (show 0 ≤ 6 * Np_val / P by positivity)
          have e1 : (2 * (gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * u xc ^ 2 +
              2 * (gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * v xc ^ 2) * gw a x =
              2 * ((gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * gw a x * u xc ^ 2) +
              2 * ((gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * gw a x * v xc ^ 2) := by ring
          have e2 : 2 * (3 * Np_val / P * u xc ^ 2) + 2 * (3 * Np_val / P * v xc ^ 2) = 6 * Np_val / P * (u xc ^ 2 + v xc ^ 2) := by ring
          have e3 : 6 * Np_val / P * A0 ^ 2 = 6 * Np_val * A0 ^ 2 / P := by ring
          linarith only [h1, h2, h3, e1, e2, e3]
        have hterm2 : (4 * P ^ (-8 : ℝ) * A0 ^ 2) * gw a x ≤ A0 ^ 2 / P := by
          have h1 := mul_le_of_le_one_right (show 0 ≤ 4 * P ^ (-8 : ℝ) * A0 ^ 2 by positivity) hgw1
          have h2 := mul_le_mul_of_nonneg_right hP8 (sq_nonneg A0)
          have e : 1 / P * A0 ^ 2 = A0 ^ 2 / P := by ring
          linarith only [h1, h2, e]
        have hmul := mul_le_mul_of_nonneg_right (show u x ^ 2 + v x ^ 2 ≤
          (2 * (gaussW a ν xc / gaussW a ν x) ^ (2 * θ) * u xc ^ 2 +
            2 * (gaussW a 1 xc / gaussW a 1 x) ^ (2 * θ) * v xc ^ 2) + 4 * P ^ (-8 : ℝ) * A0 ^ 2 by linarith only [hsq_u, hsq_v]) (gw_pos a x).le
        have hnn : 0 ≤ Np_val * A0 ^ 2 / P := by positivity
        have e : 6 * Np_val * A0 ^ 2 / P + A0 ^ 2 / P + Np_val * A0 ^ 2 / P = (7 * Np_val + 1) * A0 ^ 2 / P := by ring
        linarith only [hmul, hterm1, hterm2, hnn, e]
      have hmono : ∫ x in (0 : ℝ)..xc, (u x ^ 2 + v x ^ 2) * gw a x ≤
          ∫ x in (0 : ℝ)..xc, ((7 * Np_val + 1) * A0 ^ 2 / P : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith only [hxc_lo])
          ((((hu_c.pow 2).add (hv_c.pow 2)).mul (continuous_gw a)).intervalIntegrable _ _)
          intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      exact hmono.trans (mul_le_of_le_one_left (by positivity) hxc_le1)
    have hpart2 : ∫ x in xc..xZ, (u x ^ 2 + v x ^ 2) * gw a x ≤ 6 * Np_val * A0 ^ 2 / P := by
      have hpt : ∀ x ∈ Icc xc xZ, (u x ^ 2 + v x ^ 2) * gw a x ≤ 3 * Np_val * A0 ^ 2 / P := fun x hx => by
        have hsq : u x ^ 2 + v x ^ 2 ≤ A0 ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) (hstrip_A0 x hx) 2
          nlinarith only [h1, sq_abs (u x), sq_abs (v x), mul_nonneg (abs_nonneg (u x)) (abs_nonneg (v x))]
        have hgw : gw a x ≤ 3 * Np_val / P := by
          have h1 : gw a x ≤ gw a xc := by
            unfold gw; apply Real.exp_le_exp.mpr
            have hx2 : xc ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_lo, hx.1]
            nlinarith only [ha0, hx2]
          exact h1.trans hgw_xc
        have h1 := mul_le_mul hsq hgw (gw_pos a x).le (sq_nonneg A0)
        have e : A0 ^ 2 * (3 * Np_val / P) = 3 * Np_val * A0 ^ 2 / P := by ring
        linarith only [h1, e]
      have hmono : ∫ x in xc..xZ, (u x ^ 2 + v x ^ 2) * gw a x ≤
          ∫ x in xc..xZ, (3 * Np_val * A0 ^ 2 / P : ℝ) :=
        intervalIntegral.integral_mono_on (by linarith only [hxc_le1, hxZ_1])
          ((((hu_c.pow 2).add (hv_c.pow 2)).mul (continuous_gw a)).intervalIntegrable _ _)
          intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlen : xZ - xc ≤ 2 := by linarith only [hxc_lo, hxZ_2]
      have h1 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 3 * Np_val * A0 ^ 2 / P by positivity)
      have e : 2 * (3 * Np_val * A0 ^ 2 / P) = 6 * Np_val * A0 ^ 2 / P := by ring
      linarith only [hmono, h1, e]
    have hpart3 : ∫ x in Ioi xZ, (u x ^ 2 + v x ^ 2) * gw a x ≤ 1200 * Np_val * A0 ^ 2 / P := by
      have hpt : ∀ x ∈ Ioi xZ, (u x ^ 2 + v x ^ 2) * gw a x ≤ (145 * A0 ^ 2) * ((1 + x) ^ 2 * gw a x) := fun x hx => by
        have hx' : xZ ≤ x := (mem_Ioi.mp hx).le
        have hP5 : P ^ (-5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
        have hu1 : |u x| ≤ A0 * (1 + x) := (hhot_u x hx').trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA0_nn hP5) (by linarith only [hxZ_1, hx']))
        have hv1 := hhot_v x hx'
        have hu2 : u x ^ 2 ≤ A0 ^ 2 * (1 + x) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hu1 2; rw [sq_abs, mul_pow] at this; exact this
        have hv2 : v x ^ 2 ≤ 144 * A0 ^ 2 * (1 + x) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) hv1 2; rw [sq_abs, mul_pow, mul_pow] at this; linarith only [this]
        have := mul_le_mul_of_nonneg_right (show u x ^ 2 + v x ^ 2 ≤ 145 * A0 ^ 2 * (1 + x) ^ 2 by linarith only [hu2, hv2]) (gw_pos a x).le
        linarith only [this]
      have hi2 : IntegrableOn (fun x => (145 * A0 ^ 2) * ((1 + x) ^ 2 * gw a x)) (Ioi xZ) :=
        (((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 2).integrableOn ha0
          ((continuousOn_const.add continuousOn_id).pow 2)).mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1])) |>.const_mul _
      have hmono := setIntegral_mono_on hi_xZ hi2 measurableSet_Ioi hpt
      rw [integral_const_mul] at hmono
      have hsub : ∫ x in Ioi xZ, (1 + x) ^ 2 * gw a x ≤ ∫ x in Ioi (1 : ℝ), (1 + x) ^ 2 * gw a x :=
        setIntegral_mono_set
          ((((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 2).integrableOn ha0
            ((continuousOn_const.add continuousOn_id).pow 2)).mono_set (Ioi_subset_Ioi zero_le_one))
          (Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
          (Eventually.of_forall (Ioi_subset_Ioi hxZ_1))
      have htail := gaussian_poly_tail_bound (a := a) (R := 1) (k := 2) (by norm_num; linarith only [ha5]) le_rfl
      have hgw1 : gw a 1 ≤ Np_val / P := (le_div_iff₀ hP0).mpr (by linarith only [hH1_hi])
      have h8 : (2 : ℝ) ^ (2 + 1) * (1 : ℝ) ^ 2 * gw a 1 ≤ 8 * Np_val / P := by
        have h1 := mul_le_mul_of_nonneg_left hgw1 (by norm_num : (0 : ℝ) ≤ 8)
        have e : (2 : ℝ) ^ (2 + 1) * (1 : ℝ) ^ 2 = 8 := by norm_num
        have e2 : 8 * (Np_val / P) = 8 * Np_val / P := by ring
        rw [e]; linarith only [h1, e2]
      have htot := hmono.trans (mul_le_mul_of_nonneg_left (hsub.trans (htail.trans h8)) (by positivity))
      have hnn : 0 ≤ Np_val * A0 ^ 2 / P := by positivity
      have e1 : 145 * A0 ^ 2 * (8 * Np_val / P) = 1160 * (Np_val * A0 ^ 2 / P) := by ring
      have e2 : 1200 * Np_val * A0 ^ 2 / P = 1200 * (Np_val * A0 ^ 2 / P) := by ring
      linarith only [htot, hnn, e1, e2]
    have hA0sq : A0 ^ 2 ≤ 16 * P ^ 2 * |cj| ^ 2 := by
      have := pow_le_pow_left₀ hA0_nn hA0_4P 2; linarith only [this]
    have htot_A0 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ 1300 * (Np_val + 1) * A0 ^ 2 / P := by
      have hnn1 : 0 ≤ Np_val * A0 ^ 2 / P := by positivity
      have hnn2 : 0 ≤ A0 ^ 2 / P := by positivity
      have e1 : (7 * Np_val + 1) * A0 ^ 2 / P + 6 * Np_val * A0 ^ 2 / P + 1200 * Np_val * A0 ^ 2 / P =
          1213 * (Np_val * A0 ^ 2 / P) + A0 ^ 2 / P := by ring
      have e2 : 1300 * (Np_val + 1) * A0 ^ 2 / P = 1300 * (Np_val * A0 ^ 2 / P) + 1300 * (A0 ^ 2 / P) := by ring
      linarith only [hsp1, hsp2, hpart1, hpart2, hpart3, hnn1, hnn2, e1, e2]
    have hsub1 : 1300 * (Np_val + 1) * A0 ^ 2 / P ≤ 20800 * (Np_val + 1) * P * |cj| ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hA0sq (show 0 ≤ 1300 * (Np_val + 1) / P by positivity)
      have e1 : 1300 * (Np_val + 1) / P * A0 ^ 2 = 1300 * (Np_val + 1) * A0 ^ 2 / P := by ring
      have e2 : 1300 * (Np_val + 1) / P * (16 * P ^ 2 * |cj| ^ 2) = 20800 * (Np_val + 1) * P * |cj| ^ 2 := by
        field_simp [hP0.ne']; ring
      linarith only [h1, e1, e2]
    exact htot_A0.trans hsub1
  have hx2_sq_up : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ (NX_val * √P * |cj|) ^ 2 := by
    have hNX_sq : 20800 * (Np_val + 1) ≤ NX_val ^ 2 := by
      have h1 : 1 ≤ Np_val + 1 := by linarith only [hNp_pos]
      have h2 : (Np_val + 1) ≤ (Np_val + 1) ^ 2 := by nlinarith only [h1]
      have h3 : (1000 * (Np_val + 1)) ^ 2 ≤ NX_val ^ 2 := pow_le_pow_left₀ (by positivity) hNX_ge 2
      nlinarith only [h2, h3]
    have hfin : 20800 * (Np_val + 1) * P * |cj| ^ 2 ≤ (NX_val * √P * |cj|) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le]
      have := mul_le_mul_of_nonneg_right hNX_sq (show 0 ≤ P * |cj| ^ 2 by positivity)
      linarith only [this]
    exact huv_P1.trans hfin
  have hx2_up : x2Norm a u v ≤ NX_val * √P * |cj| := by
    unfold x2Norm
    have hNX0 : 0 ≤ NX_val := by linarith only [hNX_ge, hNp_pos]
    exact (Real.sqrt_le_sqrt hx2_sq_up).trans (by rw [Real.sqrt_sq (by positivity)])
  exact ⟨huv_P1, hx2_up⟩

set_option maxHeartbeats 600000 in
private lemma pinned_x2_lower {ν a P lam K Cf Np_val A0 cj τ Nlo_val : ℝ}
    {E f u u1 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hcj_pos : 0 < |cj|) (hA0_nn : 0 ≤ A0) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hτ_lo : (1 / 2) * P * |cj| ≤ |τ|)
    (hH1_lo : Np_val⁻¹ ≤ P * gw a 1)
    (hxc_lo : 1 / 2 ≤ cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hcold_G_small : ν⁻¹ * Cf * P ^ (3 - K) * 8 ≤ P ^ (-4 : ℝ))
    (hNlo_ge : 200 * a * (Np_val + 1) ≤ Nlo_val)
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hH1_f : ∀ x ∈ Icc 0 (cutPoint (-K) P), f x ≤ P)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hv1_0 : v1 0 = 0)
    (pu : PolyGrowth u) (pv : PolyGrowth v)
    (hode_v : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) v x = ν⁻¹ * (E x * (u x + f x * v x)))
    (hcold_2A0 : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hv_xc_lo : (3 / 8) * |τ| ≤ |v (cutPoint (-K) P)|) :
    Nlo_val⁻¹ * √P * |cj| ≤ x2Norm a u v := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have huc : ContinuousOn u (Ici 0) := hu_c.continuousOn
  have hvc : ContinuousOn v (Ici 0) := hv_c.continuousOn
  set xc := cutPoint (-K) P
  have hint_uv : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    ((pu.pow 2).add (pv.pow 2)).integrableOn ha0 ((huc.pow 2).add (hvc.pow 2))
  have hx2_lo : Nlo_val⁻¹ * √P * |cj| ≤ x2Norm a u v := by
    have hv_band : ∀ x ∈ Icc (xc - a⁻¹) xc, (1 / 200) * P * |cj| ≤ |v x| := by
      have hG_cold : ∀ x ∈ Icc (0 : ℝ) xc, |ν⁻¹ * (E x * (u x + f x * v x))| ≤ ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) := by
        intro x hx
        have hE4 := hH4 x hx; have hf1 := hH1_f x hx
        have h1 : |u x + f x * v x| ≤ P * (2 * A0) := by
          have htri : |u x + f x * v x| ≤ |u x| + f x * |v x| := by
            calc |u x + f x * v x| ≤ |u x| + |f x * v x| := abs_add_le _ _
              _ = |u x| + f x * |v x| := by rw [abs_mul, abs_of_pos (hEf_pos x hx.1).1]
          have h2 : |u x| + f x * |v x| ≤ P * (|u x| + |v x|) := by
            have h3 := mul_le_mul_of_nonneg_right hf1 (abs_nonneg (v x))
            have h4 := le_mul_of_one_le_left (abs_nonneg (u x)) hP1
            linarith only [h3, h4]
          exact htri.trans (h2.trans (mul_le_mul_of_nonneg_left (hcold_2A0 x hx) hP0.le))
        have hExp : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0), abs_of_pos (hEf_pos x hx.1).2]
        calc ν⁻¹ * (E x * |u x + f x * v x|)
            ≤ ν⁻¹ * ((Cf * P ^ 2 * P ^ (-K)) * (P * (2 * A0))) := by
              rw [← hExp]; exact mul_le_mul_of_nonneg_left (mul_le_mul hE4 h1 (abs_nonneg _) (by positivity)) (inv_nonneg.mpr hν0.le)
          _ = ν⁻¹ * Cf * (P ^ (2 : ℝ) * P ^ (1 : ℝ) * P ^ (-K)) * (2 * A0) := by norm_cast; ring
          _ = ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) := by
              rw [← Real.rpow_add hP0, ← Real.rpow_add hP0, show (2 : ℝ) + 1 + -K = 3 - K by ring]
      have hcb_abs : ∀ x ∈ Icc (0 : ℝ) xc,
          (gaussW a 1 xc / gaussW a 1 x) ^ (3 : ℝ) * |v xc| - ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) / lam ≤ |v x| := by
        have hv_ne : v xc ≠ 0 := by intro h0; rw [h0, abs_zero] at hv_xc_lo; nlinarith only [hv_xc_lo, hτ_lo, hP0, hcj_pos]
        rcases lt_or_gt_of_ne hv_ne with hneg | hpos
        · have hcb := coldcomp_b (d := 1) (a := a) (xc := xc) (lam := lam) (Θ := 3)
            (G := ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0)) (y := fun t => -v t)
            (g := fun t => -(ν⁻¹ * (E t * (u t + f t * v t)))) (U := Set.univ)
            one_pos ha0 (by linarith only [hxc_lo]) (by linarith only [hlam_lo, ha0]) (by norm_num)
            (by rw [div_le_iff₀ ha0]; linarith only [hlam_hi, ha0]) isOpen_univ (subset_univ _)
            (fun t _ => (hv_d t).neg.differentiableAt)
            (fun t _ => by
              have hd : deriv (fun s => -v s) = fun s => -v1 s := funext fun s => (hv_d s).neg.deriv
              rw [hd]; exact (hv1_d t).neg.differentiableAt)
            (by
              have hd : deriv (fun s => -v s) = fun s => -v1 s := funext fun s => (hv_d s).neg.deriv
              rw [hd]; dsimp only; rw [hv1_0, neg_zero]) (by linarith only [hneg])
            (fun t ht => by
              have h := hode_v t ht.1; unfold odeOp at h ⊢
              have hd1 : deriv (fun s => -v s) = fun s => -v1 s := funext fun s => (hv_d s).neg.deriv
              have hd2 : deriv (fun s => -v1 s) t = -v2 t := (hv1_d t).neg.deriv
              rw [hd1, hd2]; rw [hdv, (hv1_d t).deriv] at h; linarith only [h])
            (fun t ht => by rw [abs_neg]; exact hG_cold t ht)
          intro x hx
          have h1 := hcb x hx
          rw [abs_of_neg hneg]
          exact h1.trans (neg_le_abs (v x))
        · have hcb := coldcomp_b (d := 1) (a := a) (xc := xc) (lam := lam) (Θ := 3)
            (G := ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0)) (y := v)
            (g := fun t => ν⁻¹ * (E t * (u t + f t * v t))) (U := Set.univ)
            one_pos ha0 (by linarith only [hxc_lo]) (by linarith only [hlam_lo, ha0]) (by norm_num)
            (by rw [div_le_iff₀ ha0]; linarith only [hlam_hi, ha0]) isOpen_univ (subset_univ _)
            (fun t _ => (hv_d t).differentiableAt) (fun t _ => by rw [hdv]; exact (hv1_d t).differentiableAt)
            (by rw [hdv]; exact hv1_0) hpos (fun t ht => hode_v t ht.1) hG_cold
          intro x hx
          rw [abs_of_pos hpos]; exact (hcb x hx).trans (le_abs_self (v x))
      intro x hx
      have hx0 : 0 ≤ x := by
        have ha14 : a⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith only [ha5]
        linarith only [hxc_lo, hx.1, ha14]
      have hcb := hcb_abs x ⟨hx0, hx.2⟩
      have hrat : (1 / 25 : ℝ) ≤ (gaussW a 1 xc / gaussW a 1 x) ^ (3 : ℝ) := by
        rw [div_rpow (gaussW_pos a 1 xc).le (gaussW_pos a 1 x).le, gaussW_rpow, gaussW_rpow, ← Real.exp_sub]
        have hexp_ge : Real.exp (-3) ≤ Real.exp (-(3 * a * xc ^ 2) / (2 * 1) - -(3 * a * x ^ 2) / (2 * 1)) := by
          apply Real.exp_le_exp.mpr
          have hdiff : xc ^ 2 - x ^ 2 ≤ 2 * a⁻¹ := by
            have h1 : xc - x ≤ a⁻¹ := by linarith only [hx.1]
            have h2 : xc + x ≤ 2 := by linarith only [hx.2, hxc_le1]
            have h3 : 0 ≤ xc - x := by linarith only [hx.2]
            have h4 : 0 ≤ xc + x := by linarith only [hx0, hxc_lo]
            have := mul_le_mul h2 h1 h3 (by norm_num)
            linarith only [this]
          have h5 : a * (xc ^ 2 - x ^ 2) ≤ 2 := by
            have := mul_le_mul_of_nonneg_left hdiff ha0.le
            rwa [mul_left_comm, mul_inv_cancel₀ ha0.ne', mul_one] at this
          linarith only [h5]
        have he3 : (1 / 25 : ℝ) ≤ Real.exp (-3) := by
          rw [Real.exp_neg, show (1 / 25 : ℝ) = (25 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by norm_num) (Real.exp_pos 3)]
          rw [show (3 : ℝ) = (3 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          have h1 : Real.exp 1 ≤ 2.72 := le_trans Real.exp_one_lt_d9.le (by norm_num)
          exact (pow_le_pow_left₀ (Real.exp_pos 1).le h1 3).trans (by norm_num)
        exact he3.trans hexp_ge
      have hG_small : ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) / lam ≤ (1 / 1000) * P * |cj| := by
        have hlam1 : 1 ≤ lam := by linarith only [hlam_lo, ha5]
        have h1 : ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) / lam ≤ ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) :=
          div_le_self (by positivity) hlam1
        have h2 : ν⁻¹ * Cf * P ^ (3 - K) * (2 * A0) ≤ (ν⁻¹ * Cf * P ^ (3 - K) * 8) * (P * |cj|) := by
          have := mul_le_mul_of_nonneg_left hA0_4P (show 0 ≤ ν⁻¹ * Cf * P ^ (3 - K) * 2 by positivity)
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_right hcold_G_small (show 0 ≤ P * |cj| by positivity)
        have hP4 : P ^ (-4 : ℝ) ≤ 1 / 1000 := by
          rw [show (-4 : ℝ) = -(4 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
            inv_le_comm₀ (pow_pos hP0 4) (by norm_num)]
          have hP14 : P ≤ P ^ 4 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 4 by omega)
          linarith only [hP1e8, hP14]
        have h4 := mul_le_mul_of_nonneg_right hP4 (show 0 ≤ P * |cj| by positivity)
        linarith only [h1, h2, h3, h4]
      have hv_xc_P : (3 / 16) * P * |cj| ≤ |v xc| := by linarith only [hv_xc_lo, hτ_lo]
      have hterm1 := mul_le_mul hrat hv_xc_P (by positivity) (by positivity)
      have hnn : 0 ≤ P * |cj| := by positivity
      linarith only [hcb, hterm1, hG_small, hnn]
    have hband_int : (Nlo_val⁻¹ * √P * |cj|) ^ 2 ≤ ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x := by
      have ha14 : a⁻¹ ≤ 1 / 4 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith only [ha5]
      have hsub_pos : 0 < xc - a⁻¹ := by linarith only [hxc_lo, ha14]
      have hset : Ioc (xc - a⁻¹) xc ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hsub_pos ht.1
      have h1 : ∫ x in Ioc (xc - a⁻¹) xc, (u x ^ 2 + v x ^ 2) * gw a x ≤
          ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x :=
        setIntegral_mono_set hint_uv (Eventually.of_forall fun x => mul_nonneg (by positivity) (gw_pos a x).le)
          (Eventually.of_forall hset)
      have hpt : ∀ x ∈ Icc (xc - a⁻¹) xc,
          ((1 / 200) * P * |cj|) ^ 2 * (Np_val * P)⁻¹ ≤ (u x ^ 2 + v x ^ 2) * gw a x := fun x hx => by
        have hv2 : ((1 / 200) * P * |cj|) ^ 2 ≤ u x ^ 2 + v x ^ 2 := by
          have h2 := pow_le_pow_left₀ (by positivity) (hv_band x hx) 2
          rw [sq_abs] at h2; linarith only [h2, sq_nonneg (u x)]
        have hgw : (Np_val * P)⁻¹ ≤ gw a x := by
          have h2 : gw a 1 ≤ gw a x := by
            unfold gw; apply Real.exp_le_exp.mpr
            have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hsub_pos, hx.1, hx.2, hxc_le1]
            nlinarith only [ha0, hx2]
          have h3 : (Np_val * P)⁻¹ ≤ gw a 1 := by
            rw [inv_le_iff_one_le_mul₀' (by positivity)]
            have := (inv_le_iff_one_le_mul₀' hNp_pos).mp hH1_lo; linarith only [this]
          exact h3.trans h2
        exact mul_le_mul hv2 hgw (by positivity) (by positivity)
      have hmono : ∫ x in (xc - a⁻¹)..xc, (((1 / 200) * P * |cj|) ^ 2 * (Np_val * P)⁻¹ : ℝ) ≤
          ∫ x in (xc - a⁻¹)..xc, (u x ^ 2 + v x ^ 2) * gw a x :=
        intervalIntegral.integral_mono_on (by linarith only [inv_pos.mpr ha0]) intervalIntegrable_const
          ((((hu_c.pow 2).add (hv_c.pow 2)).mul (continuous_gw a)).intervalIntegrable _ _) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_of_le (by linarith only [inv_pos.mpr ha0])] at hmono
      have hlen : xc - (xc - a⁻¹) = a⁻¹ := by ring
      rw [hlen] at hmono
      have hsimp : a⁻¹ * (((1 / 200) * P * |cj|) ^ 2 * (Np_val * P)⁻¹) =
          (40000 * a * Np_val)⁻¹ * P * |cj| ^ 2 := by field_simp [ha0.ne', hP0.ne', hNp_pos.ne']; ring
      rw [hsimp] at hmono
      have hNlo_sq : (Nlo_val⁻¹ * √P * |cj|) ^ 2 ≤ (40000 * a * Np_val)⁻¹ * P * |cj| ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hP0.le, inv_pow]
        have hpos_lo : 0 < 40000 * a * Np_val := by positivity
        have hle : 40000 * a * Np_val ≤ Nlo_val ^ 2 := by
          have h4' : 40000 * a * Np_val ≤ (200 * a * (Np_val + 1)) ^ 2 := by
            have ha2 : a ≤ a ^ 2 := by nlinarith only [ha5]
            have hNp2 : Np_val ≤ (Np_val + 1) ^ 2 := by nlinarith only [hNp_pos]
            have hmul := mul_le_mul ha2 hNp2 hNp_pos.le (sq_nonneg a)
            linarith only [hmul]
          have h5' : (200 * a * (Np_val + 1)) ^ 2 ≤ Nlo_val ^ 2 := pow_le_pow_left₀ (by positivity) hNlo_ge 2
          linarith only [h4', h5']
        have hinv := inv_anti₀ hpos_lo hle
        have := mul_le_mul_of_nonneg_right hinv (show 0 ≤ P * |cj| ^ 2 by positivity)
        linarith only [this]
      exact (hNlo_sq.trans hmono).trans h1
    unfold x2Norm
    have hNlo_pos : 0 < Nlo_val := by
      have h1 : 0 < 200 * a * (Np_val + 1) := by positivity
      linarith only [hNlo_ge, h1]
    calc Nlo_val⁻¹ * √P * |cj| = √((Nlo_val⁻¹ * √P * |cj|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) := Real.sqrt_le_sqrt hband_int
  exact hx2_lo

set_option maxHeartbeats 600000 in
private lemma pinned_x2_dil_upper {ν a P μ lam K Cf Np_val A0 cj ND_val : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hK20 : 20 ≤ K) (hlam_lo : (9 / 10) * a ≤ lam)
    (hlogPa : Real.log P ≤ a)
    (hcj_pos : 0 < |cj|) (hA0_nn : 0 ≤ A0) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hH1_hi : P * gw a 1 ≤ Np_val)
    (hxc_lo : 1 / 2 ≤ cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P) (hxZ_2 : cutPoint K P ≤ 2)
    (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hEf_cold_1 : Cf * P ^ (3 - K) ≤ 1 / 10)
    (hND_ge : 1000 * (K * a + 1) * (Np_val + 1) ≤ ND_val)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint K P, E x * f x ≤ P ^ (-6 : ℝ))
    (hH1_f : ∀ x ∈ Icc 0 (cutPoint (-K) P), f x ≤ P)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu2_c : Continuous u2) (hv2_c : Continuous v2)
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hstrip_A0 : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x))
    (huv_P1 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤ 20800 * (Np_val + 1) * P * |cj| ^ 2) :
    x2Norm a (dilOp u) (dilOp v) ≤ ND_val * P * |cj| := by
  have hν0 : 0 < ν := by linarith only [hν23]
  have ha0 : 0 < a := by linarith only [ha5]
  have hP1 : 1 ≤ P := by linarith only [hP1e8]
  have hP0 : 0 < P := by linarith only [hP1]
  have hdu : deriv u = u1 := funext fun x => (hu_d x).deriv
  have hdv : deriv v = v1 := funext fun x => (hv_d x).deriv
  have hu_c : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu_d x).continuousAt
  have hv_c : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_d x).continuousAt
  have huc : ContinuousOn u (Ici 0) := hu_c.continuousOn
  have hvc : ContinuousOn v (Ici 0) := hv_c.continuousOn
  set xc := cutPoint (-K) P
  set xZ := cutPoint K P
  have hdil_up : x2Norm a (dilOp u) (dilOp v) ≤ ND_val * P * |cj| := by
    set R := (10 ^ 5 * K * a * Np_val + 5 * Np_val + 1) * P ^ 2 * |cj| ^ 2
    have hreact : -(1 * (∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
        ∫ x in Ioi (0 : ℝ), x ^ 2 * (E x * (u x + f x * v x) * u x + (-(ν⁻¹ * E x * (u x + f x * v x))) * v x) * gw a x := by
      set Qfn : ℝ → ℝ := fun x => x ^ 2 * (E x * (u x + f x * v x) * u x + (-(ν⁻¹ * E x * (u x + f x * v x))) * v x) * gw a x
      set Bfn : ℝ → ℝ := fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x
      have hiQ : IntegrableOn Qfn (Ioi 0) :=
        ((((PolyGrowth.id'.pow 2).mul (((pE.mul pu).add (pEf.mul pv)).mul pu |>.add
          ((((pE.mul pu).add (pEf.mul pv)).const_mul ν⁻¹).neg.mul pv)))).integrableOn ha0
          (((continuousOn_id.pow 2).mul ((((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).mul huc).add
            ((((hEc.mul huc).add ((hEc.mul hfc).mul hvc)).const_mul ν⁻¹).neg.mul hvc))))).congr_fun
          (fun x _ => by simp only [Qfn]; ring) measurableSet_Ioi
      have hiB : IntegrableOn Bfn (Ioi 0) :=
        ((PolyGrowth.id'.pow 2).mul ((pu.pow 2).add (pv.pow 2))).integrableOn ha0
          ((continuousOn_id.pow 2).mul ((huc.pow 2).add (hvc.pow 2)))
      have hiSum : IntegrableOn (fun x => Qfn x + Bfn x) (Ioi 0) := hiQ.add hiB
      have hi_xc := hiSum.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ xc by linarith only [hxc_lo]))
      have hi_xZ := hiSum.mono_set (Ioi_subset_Ioi (show (0 : ℝ) ≤ xZ by linarith only [hxZ_1]))
      have hsp1 := intervalIntegral.integral_interval_add_Ioi hiSum hi_xc
      have hsp2 := intervalIntegral.integral_interval_add_Ioi hi_xc hi_xZ
      have hQ_neg : ∀ x ≥ 0, -(x ^ 2 * ((ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2) * gw a x) ≤ Qfn x := by
        intro x hx
        have hE0 := (hEf_pos x hx).2.le; have hf0 := (hEf_pos x hx).1.le
        have h1 : E x * (u x + f x * v x) * u x + (-(ν⁻¹ * E x * (u x + f x * v x))) * v x =
            E x * u x ^ 2 + (E x * f x - ν⁻¹ * E x) * (u x * v x) - ν⁻¹ * E x * f x * v x ^ 2 := by ring
        have h2 : -((ν⁻¹ * E x + E x * f x) * |u x * v x|) ≤ (E x * f x - ν⁻¹ * E x) * (u x * v x) := by
          have h2a : |(E x * f x - ν⁻¹ * E x) * (u x * v x)| ≤ (ν⁻¹ * E x + E x * f x) * |u x * v x| := by
            rw [abs_mul]; apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact (abs_sub _ _).trans (by rw [abs_of_nonneg (mul_nonneg hE0 hf0), abs_of_nonneg (by positivity)]; linarith only [])
          exact (abs_le.mp h2a).1
        have h3 : -( (ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2) ≤
            E x * (u x + f x * v x) * u x + (-(ν⁻¹ * E x * (u x + f x * v x))) * v x := by
          rw [h1]; have : 0 ≤ E x * u x ^ 2 := by positivity
          linarith only [h2, this]
        have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg x)) (gw_pos a x).le
        simp only [Qfn]; linarith only [h4]
      have hp1 : 0 ≤ ∫ x in (0 : ℝ)..xc, (Qfn x + Bfn x) := by
        apply intervalIntegral.integral_nonneg (by linarith only [hxc_lo])
        intro x hx
        have hQn := hQ_neg x hx.1
        have hE4 := hH4 x hx; have hf1 := hH1_f x hx
        have hExp : Real.exp (-(K * Real.log P)) = P ^ (-K) := by rw [Real.rpow_def_of_pos hP0]; congr 1; ring
        have hE_sm : E x ≤ Cf * P ^ (3 - K) := by
          rw [hExp] at hE4
          have h1 : P ^ (2 : ℝ) * P ^ (-K) = P ^ (2 - K) := by rw [← Real.rpow_add hP0, sub_eq_add_neg]
          have h2 : P ^ (2 - K) ≤ P ^ (3 - K) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [])
          calc E x ≤ Cf * (P ^ (2 : ℝ) * P ^ (-K)) := by
                rw [show P ^ (2 : ℝ) = P ^ 2 by norm_cast]; linarith only [hE4]
            _ = Cf * P ^ (2 - K) := by rw [h1]
            _ ≤ Cf * P ^ (3 - K) := mul_le_mul_of_nonneg_left h2 hCf.le
        have hEf_sm : E x * f x ≤ Cf * P ^ (3 - K) := by
          rw [hExp] at hE4
          calc E x * f x ≤ (Cf * P ^ 2 * P ^ (-K)) * P := mul_le_mul hE4 hf1 (hEf_pos x hx.1).1.le (by positivity)
            _ = Cf * (P ^ (2 : ℝ) * P ^ (1 : ℝ) * P ^ (-K)) := by norm_cast; ring
            _ = Cf * P ^ (3 - K) := by rw [← Real.rpow_add hP0, ← Real.rpow_add hP0]; congr 2; ring
        have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
        have hab : |u x * v x| ≤ (u x ^ 2 + v x ^ 2) / 2 := by
          rw [abs_mul]; nlinarith only [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x)]
        have hleB : (ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2 ≤ u x ^ 2 + v x ^ 2 := by
          have h1 : ν⁻¹ * E x + E x * f x ≤ 1 / 4 := by
            have h1a : ν⁻¹ * E x ≤ (3 / 2) * (1 / 10) := mul_le_mul hνi (hE_sm.trans hEf_cold_1) (hEf_pos x hx.1).2.le (by norm_num)
            linarith only [h1a, hEf_sm, hEf_cold_1]
          have h2 : ν⁻¹ * E x * f x ≤ 1 / 4 := by
            rw [mul_assoc]; exact (mul_le_mul hνi (hEf_sm.trans hEf_cold_1) (mul_nonneg (hEf_pos x hx.1).2.le (hEf_pos x hx.1).1.le) (by norm_num)).trans (by norm_num)
          have h3 := mul_le_mul h1 hab (abs_nonneg _) (by norm_num)
          have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (v x))
          linarith only [h3, h4, sq_nonneg (u x), sq_nonneg (v x)]
        have h5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hleB (sq_nonneg x)) (gw_pos a x).le
        simp only [Bfn]; linarith only [hQn, h5]
      have hp2 : -(10 ^ 5 * K * a * Np_val * P ^ 2 * |cj| ^ 2) ≤ ∫ x in xc..xZ, (Qfn x + Bfn x) := by
        have hpt : ∀ x ∈ Icc xc xZ, -(4 * (25 * P ^ 2) * A0 ^ 2 * (3 * Np_val / P)) ≤ Qfn x + Bfn x := fun x hx => by
          have hx0 : 0 ≤ x := by linarith only [hxc_lo, hx.1]
          have hQn := hQ_neg x hx0
          have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
          have h1 : ν⁻¹ * E x + E x * f x ≤ 19 * P ^ 2 := by
            have h1a := mul_le_mul hνi (hE_global x hx0) (hEf_pos x hx0).2.le (by norm_num)
            linarith only [h1a, hEf_global x hx0]
          have h2 : ν⁻¹ * E x * f x ≤ 15 * P ^ 2 := by
            rw [mul_assoc]
            have h2a := mul_le_mul hνi (hEf_global x hx0) (mul_nonneg (hEf_pos x hx0).2.le (hEf_pos x hx0).1.le) (by norm_num)
            linarith only [h2a]
          have hUV := hstrip_A0 x hx
          have huA : |u x| ≤ A0 := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hUV
          have hvA : |v x| ≤ A0 := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hUV
          have hv2 : v x ^ 2 ≤ A0 ^ 2 := by
            have := pow_le_pow_left₀ (abs_nonneg _) hvA 2; rwa [sq_abs] at this
          have huv_amgm : |u x * v x| ≤ A0 ^ 2 / 4 := by
            have hsq := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (abs_nonneg _)) hUV 2
            rw [abs_mul]; nlinarith only [hsq, sq_nonneg (|u x| - |v x|)]
          have hbig' : (ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2 ≤ 25 * P ^ 2 * A0 ^ 2 := by
            have h3 := mul_le_mul h1 huv_amgm (abs_nonneg _) (by positivity)
            have h4 := mul_le_mul h2 hv2 (sq_nonneg _) (by positivity)
            have hnn : 0 ≤ P ^ 2 * A0 ^ 2 := by positivity
            linarith only [h3, h4, hnn]
          have hx2 : x ^ 2 ≤ 4 := by nlinarith only [hx0, hx.2, hxZ_2]
          have hgw_le : gw a x ≤ gw a xc := by
            unfold gw; apply Real.exp_le_exp.mpr
            have hxc2 : xc ^ 2 ≤ x ^ 2 := by nlinarith only [hxc_lo, hx.1]
            nlinarith only [ha0, hxc2]
          have hgw : gw a x ≤ 3 * Np_val / P := hgw_le.trans hgw_xc
          have hE0 := (hEf_pos x hx0).2.le; have hf0 := (hEf_pos x hx0).1.le
          have h5 : x ^ 2 * ((ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2) * gw a x ≤
              4 * (25 * P ^ 2) * A0 ^ 2 * (3 * Np_val / P) := by
            have h5a := mul_le_mul hx2 hbig' (by positivity) (by norm_num)
            have h5b := mul_le_mul h5a hgw (gw_pos a x).le (by positivity)
            linarith only [h5b]
          have hB0 : 0 ≤ Bfn x := mul_nonneg (by positivity) (gw_pos a x).le
          linarith only [hQn, h5, hB0]
        have hi_c : IntervalIntegrable (fun x => Qfn x + Bfn x) volume xc xZ :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith only [hxc_le1, hxZ_1])).mpr
            (hiSum.mono_set fun t ht => lt_trans (by linarith only [hxc_lo] : (0 : ℝ) < xc) ht.1)
        have hmono : ∫ x in xc..xZ, (-(4 * (25 * P ^ 2) * A0 ^ 2 * (3 * Np_val / P)) : ℝ) ≤
            ∫ x in xc..xZ, (Qfn x + Bfn x) :=
          intervalIntegral.integral_mono_on (by linarith only [hxc_le1, hxZ_1]) intervalIntegrable_const hi_c hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : xZ - xc ≤ 2 * K * a / P := by
          unfold xZ xc cutPoint
          have e : 1 + (K * Real.log P - innerC0) / P - (1 + (-K * Real.log P - innerC0) / P) =
              2 * K * Real.log P / P := by ring
          rw [e]; exact div_le_div_of_nonneg_right (by nlinarith only [hK20, hlogPa]) hP0.le
        have hA0sq : A0 ^ 2 ≤ 16 * P ^ 2 * |cj| ^ 2 := by
          have := pow_le_pow_left₀ hA0_nn hA0_4P 2; linarith only [this]
        have hbd : (xZ - xc) * (4 * (25 * P ^ 2) * A0 ^ 2 * (3 * Np_val / P)) ≤
            10 ^ 5 * K * a * Np_val * P ^ 2 * |cj| ^ 2 := by
          calc (xZ - xc) * (4 * (25 * P ^ 2) * A0 ^ 2 * (3 * Np_val / P))
              ≤ (2 * K * a / P) * (4 * (25 * P ^ 2) * (16 * P ^ 2 * |cj| ^ 2) * (3 * Np_val / P)) :=
                mul_le_mul hlen (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA0sq (by positivity)) (by positivity))
                  (by positivity) (by positivity)
            _ = 9600 * K * a * Np_val * P ^ 2 * |cj| ^ 2 := by field_simp [hP0.ne']; ring
            _ ≤ 10 ^ 5 * K * a * Np_val * P ^ 2 * |cj| ^ 2 := by
                have hK0 : 0 ≤ K := by linarith only [hK20]
                have hnn : 0 ≤ K * a * Np_val * P ^ 2 * |cj| ^ 2 := by positivity
                linarith only [hnn]
        linarith only [hmono, hbd]
      have hp3 : -(5 * Np_val * P ^ 2 * |cj| ^ 2) ≤ ∫ x in Ioi xZ, (Qfn x + Bfn x) := by
        have hpt : ∀ x ∈ Ioi xZ, -((200 * A0 ^ 2 * P ^ (-3 : ℝ)) * ((1 + x) ^ 4 * gw a x)) ≤ Qfn x + Bfn x := fun x hx => by
          have hx' : xZ ≤ x := (mem_Ioi.mp hx).le
          have hx0 : 0 ≤ x := by linarith only [hxZ_1, hx']
          have hQn := hQ_neg x hx0
          have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
          have h1 : ν⁻¹ * E x * |u x * v x| ≤ 108 * A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 2 := by
            rw [abs_mul]
            have hE : ν⁻¹ * E x ≤ 9 * P ^ 2 := by
              have hEa := mul_le_mul hνi (hE_global x hx0) (hEf_pos x hx0).2.le (by norm_num)
              linarith only [hEa]
            have huv := mul_le_mul (hhot_u x hx') (hhot_v x hx') (abs_nonneg _) (by positivity)
            have hP25 : P ^ 2 * P ^ (-5 : ℝ) = P ^ (-3 : ℝ) := by
              rw [show P ^ 2 = P ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hP0]; norm_num
            calc ν⁻¹ * E x * (|u x| * |v x|)
                ≤ (9 * P ^ 2) * (P ^ (-5 : ℝ) * A0 * (1 + x) * (12 * A0 * (1 + x))) :=
                  mul_le_mul hE huv (by positivity) (by positivity)
              _ = 108 * A0 ^ 2 * (P ^ 2 * P ^ (-5 : ℝ)) * (1 + x) ^ 2 := by ring
              _ = 108 * A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 2 := by rw [hP25]
          have h2 : E x * f x * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2 ≤
              92 * A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 2 := by
            have hEf := (hEf_hot x hx').trans (Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num : (-6 : ℝ) ≤ -3))
            have hP5 : P ^ (-5 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
            have huv : |u x * v x| ≤ 12 * A0 ^ 2 * (1 + x) ^ 2 := by
              rw [abs_mul]
              have hu1 := (hhot_u x hx').trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hA0_nn hP5) (by linarith only [hx0]))
              have := mul_le_mul hu1 (hhot_v x hx') (abs_nonneg _) (by positivity)
              linarith only [this]
            have hv2 : v x ^ 2 ≤ 144 * A0 ^ 2 * (1 + x) ^ 2 := by
              have := pow_le_pow_left₀ (abs_nonneg _) (hhot_v x hx') 2; rw [sq_abs, mul_pow, mul_pow] at this; linarith only [this]
            have hEf6 : E x * f x ≤ (1 / 4) * P ^ (-3 : ℝ) := by
              have hP3 : P ^ (-3 : ℝ) ≤ 1 / 4 := by
                rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg hP0.le, Real.rpow_natCast,
                  inv_le_comm₀ (pow_pos hP0 3) (by norm_num)]
                have : P ≤ P ^ 3 := by simpa only [pow_one] using pow_le_pow_right₀ hP1 (show 1 ≤ 3 by omega)
                linarith only [hP1e8, this]
              have heq : P ^ (-6 : ℝ) = P ^ (-3 : ℝ) * P ^ (-3 : ℝ) := by rw [← Real.rpow_add hP0]; norm_num
              have h1' := hEf_hot x hx'; rw [heq] at h1'
              nlinarith only [h1', hP3, Real.rpow_nonneg hP0.le (-3 : ℝ)]
            have h2a := mul_le_mul hEf6 huv (abs_nonneg _) (by positivity)
            have h2b : ν⁻¹ * E x * f x ≤ (3 / 8) * P ^ (-3 : ℝ) := by
              rw [mul_assoc]; exact (mul_le_mul hνi hEf6 (mul_nonneg (hEf_pos x hx0).2.le (hEf_pos x hx0).1.le) (by norm_num)).trans (by
                have := Real.rpow_nonneg hP0.le (-3 : ℝ); linarith only [this])
            have h2c := mul_le_mul h2b hv2 (sq_nonneg _) (by positivity)
            have hnn : 0 ≤ A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 2 := by positivity
            linarith only [h2a, h2c, hnn]
          have hx2 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith only []) 2
          have hE0 := (hEf_pos x hx0).2.le; have hf0 := (hEf_pos x hx0).1.le
          have h3 : x ^ 2 * ((ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2) ≤
              200 * A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 4 := by
            have h3a := mul_le_mul hx2 (show (ν⁻¹ * E x + E x * f x) * |u x * v x| + ν⁻¹ * E x * f x * v x ^ 2 ≤
              200 * A0 ^ 2 * P ^ (-3 : ℝ) * (1 + x) ^ 2 by linarith only [h1, h2]) (by positivity) (by positivity)
            linarith only [h3a]
          have h4 := mul_le_mul_of_nonneg_right h3 (gw_pos a x).le
          have hB0 : 0 ≤ Bfn x := mul_nonneg (by positivity) (gw_pos a x).le
          linarith only [hQn, h4, hB0]
        have hi4 : IntegrableOn (fun x => -((200 * A0 ^ 2 * P ^ (-3 : ℝ)) * ((1 + x) ^ 4 * gw a x))) (Ioi xZ) :=
          ((((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 4).integrableOn ha0
            ((continuousOn_const.add continuousOn_id).pow 4)).mono_set (Ioi_subset_Ioi (by linarith only [hxZ_1]))).const_mul _ |>.neg
        have hmono := setIntegral_mono_on hi4 hi_xZ measurableSet_Ioi hpt
        rw [integral_neg, integral_const_mul] at hmono
        have hsub : ∫ x in Ioi xZ, (1 + x) ^ 4 * gw a x ≤ ∫ x in Ioi (1 : ℝ), (1 + x) ^ 4 * gw a x :=
          setIntegral_mono_set
            ((((PolyGrowth.const 1 |>.add PolyGrowth.id').pow 4).integrableOn ha0
              ((continuousOn_const.add continuousOn_id).pow 4)).mono_set (Ioi_subset_Ioi zero_le_one))
            (Eventually.of_forall fun x => mul_nonneg (by positivity) (gw_pos a x).le)
            (Eventually.of_forall (Ioi_subset_Ioi hxZ_1))
        have htail := gaussian_poly_tail_bound (a := a) (R := 1) (k := 4) (by norm_num; linarith only [ha5]) le_rfl
        have hgw1 : gw a 1 ≤ Np_val / P := (le_div_iff₀ hP0).mpr (by linarith only [hH1_hi])
        have h32 : (2 : ℝ) ^ (4 + 1) * (1 : ℝ) ^ 4 * gw a 1 ≤ 32 * Np_val / P := by
          have h1 := mul_le_mul_of_nonneg_left hgw1 (by norm_num : (0 : ℝ) ≤ 32)
          have e1 : (2 : ℝ) ^ (4 + 1) * (1 : ℝ) ^ 4 * gw a 1 = 32 * gw a 1 := by ring
          have e2 : 32 * (Np_val / P) = 32 * Np_val / P := by ring
          linarith only [h1, e1, e2]
        have hA0sq : A0 ^ 2 ≤ 16 * P ^ 2 * |cj| ^ 2 := by
          have := pow_le_pow_left₀ hA0_nn hA0_4P 2; linarith only [this]
        have hbd : (200 * A0 ^ 2 * P ^ (-3 : ℝ)) * (32 * Np_val / P) ≤ 5 * Np_val * P ^ 2 * |cj| ^ 2 := by
          have h1 : (200 * A0 ^ 2 * P ^ (-3 : ℝ)) * (32 * Np_val / P) ≤
              (200 * (16 * P ^ 2 * |cj| ^ 2) * P ^ (-3 : ℝ)) * (32 * Np_val / P) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA0sq (by norm_num)) (Real.rpow_nonneg hP0.le _)) (by positivity)
          have hP4_inv : P ^ 2 * P ^ (-3 : ℝ) / P = P ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv, show P ^ 2 = P ^ (2 : ℝ) by norm_cast, show P⁻¹ = P ^ (-1 : ℝ) from (Real.rpow_neg_one P).symm,
              ← Real.rpow_add hP0, ← Real.rpow_add hP0]; norm_num
          have hP2_sm : 102400 * P ^ (-2 : ℝ) ≤ 5 * P ^ 2 := by
            have h1' : P ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
            nlinarith only [h1', hP1e8]
          have e : (200 * (16 * P ^ 2 * |cj| ^ 2) * P ^ (-3 : ℝ)) * (32 * Np_val / P) =
              (102400 * P ^ (-2 : ℝ)) * (Np_val * |cj| ^ 2) := by
            rw [show (200 * (16 * P ^ 2 * |cj| ^ 2) * P ^ (-3 : ℝ)) * (32 * Np_val / P) =
              102400 * (P ^ 2 * P ^ (-3 : ℝ) / P) * (Np_val * |cj| ^ 2) by ring, hP4_inv]
          rw [e] at h1
          exact h1.trans (by have := mul_le_mul_of_nonneg_right hP2_sm (show 0 ≤ Np_val * |cj| ^ 2 by positivity); linarith only [this])
        have h2 := mul_le_mul_of_nonneg_left (hsub.trans (htail.trans h32)) (show 0 ≤ 200 * A0 ^ 2 * P ^ (-3 : ℝ) by positivity)
        linarith only [hmono, h2, hbd]
      have htot : -(R) ≤ ∫ x in Ioi (0 : ℝ), (Qfn x + Bfn x) := by
        have hnn : 0 ≤ P ^ 2 * |cj| ^ 2 := by positivity
        unfold R; linarith only [hsp1, hsp2, hp1, hp2, hp3, hnn]
      rw [integral_add hiQ hiB] at htot
      linarith only [htot]
    have hmargin : 3 / 2 * (1 - ν) * a + μ + 1 ≤ 3 / 4 * lam := by nlinarith only [hν23, hμ1, ha5, hlam_lo]
    have hen := energy_estimate_sq (a := a) (ν := ν) (lam := lam) (μ := μ) (ρ := 1) (R := R)
      (Qu := fun x => E x * (u x + f x * v x))
      (Qv := fun x => -(ν⁻¹ * E x * (u x + f x * v x)))
      (gu := fun _ => 0) (gv := fun _ => 0)
      ha0 hν0.le hν1.le hμ0.le hmargin (fun x _ => hu_d x) (fun x _ => hu1_d x)
      (fun x _ => hv_d x) (fun x _ => hv1_d x) hu2_c.continuousOn hv2_c.continuousOn
      (hEc.mul (huc.add (hfc.mul hvc)))
      (((continuousOn_const.mul hEc).mul (huc.add (hfc.mul hvc))).neg)
      pu pu1 pu2 pv pv1 pv2
      (polyGrowth_of_eqOn ((pE.mul pu).add (pEf.mul pv)) fun x _ => by ring)
      (polyGrowth_of_eqOn (((pE.mul pu).add (pEf.mul pv)).const_mul ν⁻¹).neg fun x _ => by ring)
      (fun x hx => hode1 x hx.le)
      (fun x hx => by have := hode2 x hx.le; linarith only [this])
      hreact
    simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, mul_zero, integral_zero, Real.sqrt_zero, zero_mul, zero_add] at hen
    have hnn1 : 0 ≤ lam / 4 * ∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x :=
      mul_nonneg (by linarith only [hlam_lo, ha0])
        (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le)
    have hiu1 : IntegrableOn (fun x => x ^ 2 * u1 x ^ 2 * gw a x) (Ioi 0) :=
      ((PolyGrowth.id'.pow 2).mul (pu1.pow 2)).integrableOn ha0
        ((continuousOn_id.pow 2).mul (fun x _ => ((hu1_d x).continuousAt.pow 2).continuousWithinAt))
    have hiv1 : IntegrableOn (fun x => x ^ 2 * v1 x ^ 2 * gw a x) (Ioi 0) :=
      ((PolyGrowth.id'.pow 2).mul (pv1.pow 2)).integrableOn ha0
        ((continuousOn_id.pow 2).mul (fun x _ => ((hv1_d x).continuousAt.pow 2).continuousWithinAt))
    have hnn_v1 : 0 ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x :=
      setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le
    have hν_sum : ν * ((∫ x in Ioi (0 : ℝ), x ^ 2 * u1 x ^ 2 * gw a x) +
        ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x) ≤ (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) + R := by
      have : ν * ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x ≤ ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x :=
        mul_le_of_le_one_left hnn_v1 hν1.le
      linarith only [hen, hnn1, this]
    have hsum_eq : ∫ x in Ioi (0 : ℝ), (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x =
        (∫ x in Ioi (0 : ℝ), x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x := by
      rw [← integral_add hiu1 hiv1]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => by unfold dilOp; rw [hdu, hdv]; ring
    have htot_D : ∫ x in Ioi (0 : ℝ), (dilOp u x ^ 2 + dilOp v x ^ 2) * gw a x ≤ (ND_val * P * |cj|) ^ 2 := by
      rw [hsum_eq]
      have h1 : (∫ x in Ioi (0 : ℝ), x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi (0 : ℝ), x ^ 2 * v1 x ^ 2 * gw a x ≤
          (3 / 2) * ((∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) + R) := by
        have hνi : ν⁻¹ ≤ 3 / 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith only [hν23]
        have hm := mul_le_mul_of_nonneg_left hν_sum (inv_nonneg.mpr hν0.le)
        rw [← mul_assoc, inv_mul_cancel₀ hν0.ne', one_mul] at hm
        have hpos_r : 0 ≤ (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) + R :=
          add_nonneg (setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (by positivity) (gw_pos a x).le) (by unfold R; positivity)
        exact hm.trans (mul_le_mul_of_nonneg_right hνi hpos_r)
      have huv_P2 : ∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x ≤
          20800 * (Np_val + 1) * P ^ 2 * |cj| ^ 2 := by
        have hP12 : P ≤ P ^ 2 := by nlinarith only [hP1]
        have h1' := mul_le_mul_of_nonneg_left hP12 (show 0 ≤ 20800 * (Np_val + 1) by positivity)
        have h2' := mul_le_mul_of_nonneg_right h1' (sq_nonneg |cj|)
        linarith only [huv_P1, h2']
      have hcomb : (3 / 2) * ((∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x) + R) ≤
          (1000 * (K * a + 1) * (Np_val + 1)) ^ 2 * P ^ 2 * |cj| ^ 2 := by
        have hKa1 : 1 ≤ K * a + 1 := by have : 0 ≤ K * a := mul_nonneg (by linarith only [hK20]) ha0.le; linarith only [this]
        have hNp1 : 1 ≤ Np_val + 1 := by linarith only [hNp_pos]
        have hprod1 : 1 ≤ (K * a + 1) * (Np_val + 1) := by nlinarith only [hKa1, hNp1]
        have hsq : (K * a + 1) * (Np_val + 1) ≤ ((K * a + 1) * (Np_val + 1)) ^ 2 := by nlinarith only [hprod1]
        have hKaNp : K * a * Np_val ≤ (K * a + 1) * (Np_val + 1) := by
          have : 0 ≤ K * a := mul_nonneg (by linarith only [hK20]) ha0.le; nlinarith only [this, hNp_pos]
        have hcoef : (3 / 2) * (20800 * (Np_val + 1) + (10 ^ 5 * K * a * Np_val + 5 * Np_val + 1)) ≤
            (1000 * (K * a + 1) * (Np_val + 1)) ^ 2 := by
          have h1' : (Np_val + 1) ≤ (K * a + 1) * (Np_val + 1) := by nlinarith only [hKa1, hNp1]
          have h2' : (1000 * (K * a + 1) * (Np_val + 1)) ^ 2 = 10 ^ 6 * ((K * a + 1) * (Np_val + 1)) ^ 2 := by ring
          linarith only [hsq, hKaNp, h1', h2', hNp_pos, hprod1]
        have h3' := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ P ^ 2 * |cj| ^ 2 by positivity)
        unfold R at h1 ⊢; linarith only [h1, huv_P2, h3']
      have hND_sq : (1000 * (K * a + 1) * (Np_val + 1)) ^ 2 ≤ ND_val ^ 2 := by
        have hK0 : 0 ≤ K := by linarith only [hK20]
        exact pow_le_pow_left₀ (by positivity) hND_ge 2
      have h4' := mul_le_mul_of_nonneg_right hND_sq (show 0 ≤ P ^ 2 * |cj| ^ 2 by positivity)
      have heq' : (ND_val * P * |cj|) ^ 2 = ND_val ^ 2 * P ^ 2 * |cj| ^ 2 := by ring
      linarith only [h1, hcomb, h4', heq']
    unfold x2Norm
    have hK0 : 0 ≤ K := by linarith only [hK20]
    have hND_nn : 0 ≤ ND_val := by
      have h1 : 0 ≤ 1000 * (K * a + 1) * (Np_val + 1) := by positivity
      linarith only [hND_ge, h1]
    exact (Real.sqrt_le_sqrt htot_D).trans (by rw [Real.sqrt_sq (by positivity)])
  exact hdil_up

/-- Step 5a of `uc8:pinned`: upper and lower bounds on `x2Norm a u v`, and upper bound on
`x2Norm a (dilOp u) (dilOp v)` via `coldcomp_b` and `WeightedEnergy.energy_estimate_sq`. -/
lemma pinned_x2_bounds {ν a P μ lam K Cf Np_val θ A0 cj τ NX_val Nlo_val ND_val : ℝ}
    {E f u u1 u2 v v1 v2 : ℝ → ℝ}
    (hν23 : 2 / 3 ≤ ν) (hν1 : ν < 1) (ha5 : 50000 ≤ a) (hP1e8 : 10 ^ 8 ≤ P)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hCf : 0 < Cf) (hNp_pos : 0 < Np_val)
    (hK20 : 20 ≤ K) (hlam_lo : (9 / 10) * a ≤ lam) (hlam_hi : lam ≤ (22 / 10) * a)
    (hθ_lo : 3 / 4 ≤ θ) (_hθ_le1 : θ ≤ 1) (hlogPa : Real.log P ≤ a)
    (hcj_pos : 0 < |cj|) (hA0_nn : 0 ≤ A0) (hA0_4P : A0 ≤ 4 * P * |cj|)
    (hτ_lo : (1 / 2) * P * |cj| ≤ |τ|) (_hτ_hi : |τ| ≤ 2 * P * |cj|)
    (hH1_lo : Np_val⁻¹ ≤ P * gw a 1) (hH1_hi : P * gw a 1 ≤ Np_val)
    (hxc_lo : 1 / 2 ≤ cutPoint (-K) P) (hxc_le1 : cutPoint (-K) P ≤ 1)
    (hxZ_1 : 1 ≤ cutPoint K P) (hxZ_2 : cutPoint K P ≤ 2)
    (hgw_xc : gw a (cutPoint (-K) P) ≤ 3 * Np_val / P)
    (hcold_G_small : ν⁻¹ * Cf * P ^ (3 - K) * 8 ≤ P ^ (-4 : ℝ))
    (hEf_cold_1 : Cf * P ^ (3 - K) ≤ 1 / 10)
    (hNX_ge : 1000 * (Np_val + 1) ≤ NX_val)
    (hNlo_ge : 200 * a * (Np_val + 1) ≤ Nlo_val)
    (hND_ge : 1000 * (K * a + 1) * (Np_val + 1) ≤ ND_val)
    (hEc : ContinuousOn E (Ici 0)) (hfc : ContinuousOn f (Ici 0))
    (hEf_pos : ∀ x ≥ 0, 0 < f x ∧ 0 < E x)
    (hE_global : ∀ x ≥ 0, E x ≤ 6 * P ^ 2)
    (hEf_global : ∀ x ≥ 0, E x * f x ≤ 10 * P ^ 2)
    (hEf_hot : ∀ x ≥ cutPoint K P, E x * f x ≤ P ^ (-6 : ℝ))
    (hH1_f : ∀ x ∈ Icc 0 (cutPoint (-K) P), f x ≤ P)
    (hH4 : ∀ x ∈ Icc 0 (cutPoint (-K) P), E x ≤ Cf * P ^ 2 * Real.exp (-(K * Real.log P)))
    (hu_d : ∀ x, HasDerivAt u (u1 x) x) (hu1_d : ∀ x, HasDerivAt u1 (u2 x) x)
    (hv_d : ∀ x, HasDerivAt v (v1 x) x) (hv1_d : ∀ x, HasDerivAt v1 (v2 x) x)
    (hu2_c : Continuous u2) (hv2_c : Continuous v2)
    (hv1_0 : v1 0 = 0)
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1) (pu2 : PolyGrowth u2)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1) (pv2 : PolyGrowth v2)
    (pE : PolyGrowth E) (pEf : PolyGrowth (fun x => E x * f x))
    (hode1 : ∀ x ≥ 0, lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = 0)
    (hode2 : ∀ x ≥ 0, lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = 0)
    (hode_v : ∀ x ≥ 0, odeOp 1 (fun t => a * t) (fun _ => lam) v x = ν⁻¹ * (E x * (u x + f x * v x)))
    (hcold_u : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |u x| ≤ (gaussW a ν (cutPoint (-K) P) / gaussW a ν x) ^ θ * |u (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0)
    (hcold_v : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P),
      |v x| ≤ (gaussW a 1 (cutPoint (-K) P) / gaussW a 1 x) ^ θ * |v (cutPoint (-K) P)| + P ^ (-4 : ℝ) * A0)
    (hcold_2A0 : ∀ x ∈ Icc (0 : ℝ) (cutPoint (-K) P), |u x| + |v x| ≤ 2 * A0)
    (hstrip_A0 : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), |u x| + |v x| ≤ A0)
    (hhot_u : ∀ x ≥ cutPoint K P, |u x| ≤ P ^ (-5 : ℝ) * A0 * (1 + x))
    (hhot_v : ∀ x ≥ cutPoint K P, |v x| ≤ 12 * A0 * (1 + x))
    (hv_xc_lo : (3 / 8) * |τ| ≤ |v (cutPoint (-K) P)|) :
    Nlo_val⁻¹ * √P * |cj| ≤ x2Norm a u v ∧
    x2Norm a u v ≤ NX_val * √P * |cj| ∧
    x2Norm a (dilOp u) (dilOp v) ≤ ND_val * P * |cj| := by
  obtain ⟨huv_P1, hx2_up⟩ := pinned_x2_upper hν23 hν1 ha5 hP1e8 hNp_pos hθ_lo
    hcj_pos hA0_nn hA0_4P hH1_hi hxc_lo hxc_le1 hxZ_1 hxZ_2 hgw_xc hNX_ge hu_d hv_d pu pv
    hcold_u hcold_v hstrip_A0 hhot_u hhot_v
  have hx2_lo := pinned_x2_lower hν23 ha5 hP1e8 hCf hNp_pos hlam_lo hlam_hi
    hcj_pos hA0_nn hA0_4P hτ_lo hH1_lo hxc_lo hxc_le1 hcold_G_small hNlo_ge hEf_pos
    hH1_f hH4 hu_d hv_d hv1_d hv1_0 pu pv hode_v hcold_2A0 hv_xc_lo
  have hdil_up := pinned_x2_dil_upper hν23 hν1 ha5 hP1e8 hμ0 hμ1 hCf hNp_pos hK20 hlam_lo
    hlogPa hcj_pos hA0_nn hA0_4P hH1_hi hxc_lo hxc_le1 hxZ_1 hxZ_2 hgw_xc hEf_cold_1 hND_ge
    hEc hfc hEf_pos hE_global hEf_global hEf_hot hH1_f hH4 hu_d hu1_d hv_d hv1_d hu2_c hv2_c
    pu pu1 pu2 pv pv1 pv2 pE pEf hode1 hode2 hstrip_A0 hhot_u hhot_v huv_P1
  exact ⟨hx2_lo, hx2_up, hdil_up⟩

end ThermoBlowup.Dyn.VIIB.PinnedInternal
