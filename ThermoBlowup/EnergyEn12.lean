import ThermoBlowup.EnergyDomain

/-!
# The weighted energy estimates `(uc8:en1)`, `(uc8:en2)` on the domain of `𝓛`

* **`energy_dom_en12`**: `(uc8:en1)`, `(uc8:en2)` for classical solutions of `(λ − 𝓛)Y = g` with
  `Y, xY, Y', xY', (1 + x)g ∈ L²(m)`, without assuming polynomial growth of `Y, Y'`.
-/

open Set Filter Topology MeasureTheory Metric Real

namespace ThermoBlowup.EnergyDom

open ThermoBlowup.FastCol

set_option maxHeartbeats 6000000 in
/-- **The estimates `(uc8:en1)`, `(uc8:en2)` without growth assumptions.** -/
theorem energy_dom_en12 {M a ν μ P : ℝ} {E f : ℝ → ℝ} (hU : UC8Energy M a ν μ P E f) (ha : 1 ≤ a) (hν0 : 0 < ν)
    (hν1 : ν ≤ 1) (hξ : 0 ≤ 1 + (M * log P - innerC0) / P) {KE : ℝ} (hEb : ∀ x, 0 < x → 0 ≤ E x ∧ E x ≤ KE)
    (hEc : ContinuousOn E (Ici 0))
    {lam : ℝ} (hlam : 9 / 10 * a ≤ lam) {u u1 u2 v v1 v2 gu gv : ℝ → ℝ}
    (du : ∀ x, 0 < x → HasDerivAt u (u1 x) x) (du1 : ∀ x, 0 < x → HasDerivAt u1 (u2 x) x)
    (dv : ∀ x, 0 < x → HasDerivAt v (v1 x) x) (dv1 : ∀ x, 0 < x → HasDerivAt v1 (v2 x) x)
    (cu : ContinuousOn u (Ici 0)) (cu1 : ContinuousOn u1 (Ici 0)) (cu2 : ContinuousOn u2 (Ici 0))
    (cv : ContinuousOn v (Ici 0)) (cv1 : ContinuousOn v1 (Ici 0)) (cv2 : ContinuousOn v2 (Ici 0))
    (cgu : ContinuousOn gu (Ici 0)) (cgv : ContinuousOn gv (Ici 0)) (u10 : u1 0 = 0) (v10 : v1 0 = 0)
    (eu : ∀ x, 0 < x → lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x + E x * (u x + f x * v x) = gu x)
    (ev : ∀ x, 0 < x → lam * v x - (v2 x - a * x * v1 x) - ν⁻¹ * E x * (u x + f x * v x) = gv x)
    (i0 : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0))
    (i1 : IntegrableOn (fun x => x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0))
    (i2 : IntegrableOn (fun x => (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0))
    (i3 : IntegrableOn (fun x => x ^ 2 * (u1 x ^ 2 + v1 x ^ 2) * gw a x) (Ioi 0))
    (i4 : IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0)) {Ys Ye : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P → |u x| + |v x| ≤ Ys)
    (hYe : √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye) :
    (lam / 4 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) * √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        (energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun _ => 1) E u v)) ∧
    lam / 4 * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) + (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        (energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun x => x ^ 2) E u v) := by
  obtain ⟨A, hA0, hA⟩ := cutC_bdd
  -- the cut functions
  obtain ⟨R, hRdef⟩ : ∃ R : ℕ → ℝ, R = fun n : ℕ => (n : ℝ) + 1 := ⟨_, rfl⟩
  have hR1 : ∀ n, 1 ≤ R n := fun n => by rw [hRdef]; simp
  have hR0 : ∀ n, 0 < R n := fun n => by linarith [hR1 n]
  obtain ⟨k0, hk0⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => cutC (x / R n) := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => deriv cutC (x / R n) / R n := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k : ℕ → ℝ → ℝ, k = fun n x => deriv (deriv cutC) (x / R n) / R n ^ 2 := ⟨_, rfl⟩
  have dk0 : ∀ n x, HasDerivAt (k0 n) (k1 n x) x := fun n x => by
    rw [hk0, hk1]
    have h := (cutC_deriv (x / R n)).comp x ((hasDerivAt_id x).div_const (R n))
    exact h.congr_deriv (by simp [div_eq_mul_inv])
  have dk1 : ∀ n x, HasDerivAt (k1 n) (k2 n x) x := fun n x => by
    rw [hk1, hk2]
    have h := ((cutC_deriv2 (x / R n)).comp x ((hasDerivAt_id x).div_const (R n))).div_const (R n)
    refine h.congr_deriv ?_
    have := (hR0 n).ne'
    field_simp
  have ck0 : ∀ n, Continuous (k0 n) := fun n => continuous_iff_continuousAt.mpr fun x => (dk0 n x).continuousAt
  have ck1 : ∀ n, Continuous (k1 n) := fun n => continuous_iff_continuousAt.mpr fun x => (dk1 n x).continuousAt
  have ck2 : ∀ n, Continuous (k2 n) := fun n => by
    rw [hk2]; exact (cutC_deriv2_cont.comp (continuous_id.div_const _)).div_const _
  have bk0 : ∀ n x, 0 ≤ k0 n x ∧ k0 n x ≤ 1 := fun n x => by rw [hk0]; exact cutC_mem _
  have bk1 : ∀ n x, |k1 n x| ≤ A / R n := fun n x => by
    rw [hk1]; show |deriv cutC (x / R n) / R n| ≤ _
    rw [abs_div, abs_of_pos (hR0 n)]; exact div_le_div_of_nonneg_right (hA _).1 (hR0 n).le
  have bk2 : ∀ n x, |k2 n x| ≤ A / R n ^ 2 := fun n x => by
    rw [hk2]; show |deriv (deriv cutC) (x / R n) / R n ^ 2| ≤ _
    rw [abs_div, abs_of_pos (pow_pos (hR0 n) 2)]
    exact div_le_div_of_nonneg_right (hA _).2 (pow_pos (hR0 n) 2).le
  have in1 : ∀ n x, x ≤ R n → k0 n x = 1 ∧ k1 n x = 0 ∧ k2 n x = 0 := fun n x hx => by
    have h : x / R n ≤ 1 := (div_le_one (hR0 n)).mpr hx
    obtain ⟨h1, h2⟩ := cutC_deriv_zero (Or.inl h)
    rw [hk0, hk1, hk2]
    exact ⟨cutC_one h, by show deriv cutC (x / R n) / R n = 0; rw [h1, zero_div],
      by show deriv (deriv cutC) (x / R n) / R n ^ 2 = 0; rw [h2, zero_div]⟩
  have out1 : ∀ n x, 2 * R n ≤ x → k0 n x = 0 ∧ k1 n x = 0 ∧ k2 n x = 0 := fun n x hx => by
    have h : 2 ≤ x / R n := (le_div_iff₀ (hR0 n)).mpr hx
    obtain ⟨h1, h2⟩ := cutC_deriv_zero (Or.inr h)
    rw [hk0, hk1, hk2]
    exact ⟨cutC_zero h, by show deriv cutC (x / R n) / R n = 0; rw [h1, zero_div],
      by show deriv (deriv cutC) (x / R n) / R n ^ 2 = 0; rw [h2, zero_div]⟩
  have hevR : ∀ x : ℝ, ∀ᶠ n in atTop, x ≤ R n := fun x => by
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [hRdef]
    have : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn)
    show x ≤ (n : ℝ) + 1; linarith
  -- a scalar component with its cut version
  obtain ⟨cY, hcY⟩ : ∃ c : ℕ → (ℝ → ℝ) → ℝ → ℝ, c = fun n y x => k0 n x * y x := ⟨_, rfl⟩
  obtain ⟨cY1, hcY1⟩ : ∃ c : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun n y y1 x => k1 n x * y x + k0 n x * y1 x := ⟨_, rfl⟩
  obtain ⟨cY2, hcY2⟩ : ∃ c : ℕ → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun n y y1 y2 x => k2 n x * y x + k1 n x * y1 x + (k1 n x * y1 x + k0 n x * y2 x) := ⟨_, rfl⟩
  obtain ⟨cR, hcR⟩ : ∃ c : ℝ → ℕ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ,
    c = fun d n y y1 x => -(d * (2 * k1 n x * y1 x + k2 n x * y x)) + a * x * k1 n x * y x := ⟨_, rfl⟩
  have comp : ∀ {y y1 y2 : ℝ → ℝ}, (∀ x, 0 < x → HasDerivAt y (y1 x) x) → (∀ x, 0 < x → HasDerivAt y1 (y2 x) x) →
      ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ContinuousOn y2 (Ici 0) → y1 0 = 0 → ∀ n,
      (∀ x ∈ Ici (0 : ℝ), HasDerivAt (evenExt (cY n y)) (oddExt (cY1 n y y1) x) x) ∧
      (∀ x ∈ Ici (0 : ℝ), HasDerivAt (oddExt (cY1 n y y1)) (evenExt (cY2 n y y1 y2) x) x) ∧
      ContinuousOn (evenExt (cY2 n y y1 y2)) (Ici 0) ∧ PolyGrowth (evenExt (cY n y)) ∧
      PolyGrowth (oddExt (cY1 n y y1)) ∧ oddExt (cY1 n y y1) 0 = 0 ∧
      ContinuousOn (cY n y) (Ici 0) ∧ ContinuousOn (cY1 n y y1) (Ici 0) := by
    intro y y1 y2 d1 d2 c0 c1 c2 y10 n
    have e0 : ContinuousOn (cY n y) (Ici 0) := by rw [hcY]; exact (ck0 n).continuousOn.mul c0
    have e1 : ContinuousOn (cY1 n y y1) (Ici 0) := by
      rw [hcY1]; exact ((ck1 n).continuousOn.mul c0).add ((ck0 n).continuousOn.mul c1)
    have e2 : ContinuousOn (cY2 n y y1 y2) (Ici 0) := by
      rw [hcY2]
      exact (((ck2 n).continuousOn.mul c0).add ((ck1 n).continuousOn.mul c1)).add
        (((ck1 n).continuousOn.mul c1).add ((ck0 n).continuousOn.mul c2))
    have g1 : ∀ x, 0 < x → HasDerivAt (cY n y) (cY1 n y y1 x) x := fun x hx => by
      rw [hcY, hcY1]; exact (dk0 n x).mul (d1 x hx)
    have g2 : ∀ x, 0 < x → HasDerivAt (cY1 n y y1) (cY2 n y y1 y2 x) x := fun x hx => by
      rw [hcY1, hcY2]; exact ((dk1 n x).mul (d1 x hx)).add ((dk0 n x).mul (d2 x hx))
    have z1 : cY1 n y y1 0 = 0 := by
      rw [hcY1]; show k1 n 0 * y 0 + k0 n 0 * y1 0 = 0
      rw [(in1 n 0 (hR0 n).le).2.1, y10]; ring
    have m0 : ContinuousOn (evenExt (cY2 n y y1 y2)) (Ici 0) :=
      e2.congr fun x hx => evenExt_of_nonneg hx
    refine ⟨fun x _ => evenExt_hasDerivAt' g1 e0 e1 z1 x, fun x hx => ?_, m0, ?_, ?_, ?_, e0, e1⟩
    · have h := oddExt_hasDerivAt' g2 e1 e2 z1 x
      exact h
    · refine polyGrowth_of_support (e0.congr fun x hx => evenExt_of_nonneg hx) (B := 2 * R n) fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith [hR0 n]
      rw [evenExt_of_nonneg hx0, hcY]
      show k0 n x * y x = 0
      rw [(out1 n x hx).1, zero_mul]
    · refine polyGrowth_of_support (e1.congr fun x hx => oddExt_of_nonneg hx) (B := 2 * R n) fun x hx => ?_
      have hx0 : 0 ≤ x := by linarith [hR0 n]
      rw [oddExt_of_nonneg hx0, hcY1]
      show k1 n x * y x + k0 n x * y1 x = 0
      rw [(out1 n x hx).1, (out1 n x hx).2.1]; ring
    · rw [oddExt_of_nonneg le_rfl]; exact z1
  -- the values on the half-line
  have vE : ∀ {g : ℝ → ℝ} {x : ℝ}, 0 < x → evenExt g x = g x := fun hx => evenExt_of_nonneg hx.le
  have vO : ∀ {g : ℝ → ℝ} {x : ℝ}, 0 < x → oddExt g x = g x := fun hx => oddExt_of_nonneg hx.le
  have hgw : ∀ x, 0 < gw a x := fun x => gw_pos a x
  -- the cut sources
  obtain ⟨GU, hGU⟩ : ∃ G : ℕ → ℝ → ℝ, G = fun n x => k0 n x * gu x + cR ν n u u1 x := ⟨_, rfl⟩
  obtain ⟨GV, hGV⟩ : ∃ G : ℕ → ℝ → ℝ, G = fun n x => k0 n x * gv x + cR 1 n v v1 x := ⟨_, rfl⟩
  have cRc : ∀ {d : ℝ} {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ∀ n,
      ContinuousOn (cR d n y y1) (Ici 0) := by
    intro d y y1 c0 c1 n
    rw [hcR]
    exact ((continuousOn_const.mul (((continuousOn_const.mul (ck1 n).continuousOn).mul c1).add
      ((ck2 n).continuousOn.mul c0))).neg).add
        (((continuousOn_const.mul continuousOn_id).mul (ck1 n).continuousOn).mul c0)
  have cGU : ∀ n, ContinuousOn (GU n) (Ici 0) := fun n => by
    rw [hGU]; exact ((ck0 n).continuousOn.mul cgu).add (cRc cu cu1 n)
  have cGV : ∀ n, ContinuousOn (GV n) (Ici 0) := fun n => by
    rw [hGV]; exact ((ck0 n).continuousOn.mul cgv).add (cRc cv cv1 n)
  -- the integrable majorants
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun x => (1 + x) ^ 2 * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) * gw a x :=
    ⟨_, rfl⟩
  have cgwc : ContinuousOn (gw a) (Ici 0) := (continuous_gw a).continuousOn
  have iW : IntegrableOn W (Ioi 0) := by
    have hsum := ((i0.add i1).add (i2.add i3)).const_mul 2
    refine Integrable.mono' hsum ?_ ?_
    · rw [hW]
      refine ContinuousOn.aestronglyMeasurable (ContinuousOn.mono ?_ Ioi_subset_Ici_self) measurableSet_Ioi
      exact (((continuousOn_const.add continuousOn_id).pow 2).mul (((cu.pow 2).add (cv.pow 2)).add
        ((cu1.pow 2).add (cv1.pow 2)))).mul cgwc
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      have q : 0 ≤ u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2) := by positivity
      rw [hW, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) q) (hgw x).le)]
      simp only [Pi.add_apply]
      have h1 : (1 + x) ^ 2 ≤ 2 * (1 + x ^ 2) := by nlinarith [sq_nonneg (1 - x)]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 q) (hgw x).le
      refine h2.trans (le_of_eq (by ring))
  have rbd : ∀ {d : ℝ}, 0 < d → d ≤ 1 → ∀ (y y1 : ℝ → ℝ) n x, 0 < x →
      cR d n y y1 x ^ 2 ≤ 2 * (3 * a * A) ^ 2 * (y x ^ 2 + y1 x ^ 2) := by
    intro d hd0 hd1 y y1 n x hx
    have h1 := cut_comm_bound (y := y x) (y1 := y1 x) ha hd0 hd1 hA0 (hR1 n) hx (bk1 n x) (bk2 n x)
      (fun h => (out1 n x h).2.1)
    have h2 : cR d n y y1 x = -(d * (2 * k1 n x * y1 x + k2 n x * y x)) + a * x * k1 n x * y x := by rw [hcR]
    rw [h2, ← sq_abs]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h3.trans ?_
    have h4 : (|y1 x| + |y x|) ^ 2 ≤ 2 * (y x ^ 2 + y1 x ^ 2) := by
      nlinarith [sq_nonneg (|y1 x| - |y x|), sq_abs (y1 x), sq_abs (y x)]
    calc (3 * a * A * (|y1 x| + |y x|)) ^ 2 = (3 * a * A) ^ 2 * (|y1 x| + |y x|) ^ 2 := by ring
      _ ≤ (3 * a * A) ^ 2 * (2 * (y x ^ 2 + y1 x ^ 2)) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
      _ = _ := by ring
  have k0sq : ∀ n x (t : ℝ), (k0 n x * t) ^ 2 ≤ t ^ 2 := fun n x t => by
    obtain ⟨h1, h2⟩ := bk0 n x
    rw [mul_pow]
    have h3 : k0 n x ^ 2 ≤ 1 := pow_le_one₀ h1 h2
    calc k0 n x ^ 2 * t ^ 2 ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = t ^ 2 := one_mul _
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℝ, K = 4 * (3 * a * A) ^ 2 := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have Gbd : ∀ n x, 0 < x → (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x ≤
      2 * ((1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) + K₂ * W x := by
    intro n x hx
    have h1 := rbd hν0 hν1 u u1 n x hx
    have h2 := rbd one_pos le_rfl v v1 n x hx
    have h3 : GU n x ^ 2 ≤ 2 * gu x ^ 2 + 2 * cR ν n u u1 x ^ 2 := by
      rw [hGU]
      show (k0 n x * gu x + cR ν n u u1 x) ^ 2 ≤ _
      nlinarith [sq_nonneg (k0 n x * gu x - cR ν n u u1 x), k0sq n x (gu x)]
    have h4 : GV n x ^ 2 ≤ 2 * gv x ^ 2 + 2 * cR 1 n v v1 x ^ 2 := by
      rw [hGV]
      show (k0 n x * gv x + cR 1 n v v1 x) ^ 2 ≤ _
      nlinarith [sq_nonneg (k0 n x * gv x - cR 1 n v v1 x), k0sq n x (gv x)]
    have h5 : GU n x ^ 2 + GV n x ^ 2 ≤ 2 * (gu x ^ 2 + gv x ^ 2) +
        K₂ * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) := by rw [hK₂]; linarith
    have h6 : 0 ≤ (1 + x) ^ 2 * gw a x := mul_nonneg (sq_nonneg _) (hgw x).le
    have h7 := mul_le_mul_of_nonneg_left h5 h6
    rw [hW]
    calc (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x = (1 + x) ^ 2 * gw a x * (GU n x ^ 2 + GV n x ^ 2) := by
          ring
      _ ≤ _ := h7
      _ = _ := by ring
  have iB : IntegrableOn (fun x => 2 * ((1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) + K₂ * W x) (Ioi 0) :=
    (i4.const_mul 2).add (iW.const_mul K₂)
  have cG : ∀ n, ContinuousOn (fun x => (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ici 0) := fun n =>
    (((continuousOn_const.add continuousOn_id).pow 2).mul (((cGU n).pow 2).add ((cGV n).pow 2))).mul cgwc
  have Gnn : ∀ n x, 0 ≤ (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x := fun n x =>
    mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le
  have iG : ∀ n, IntegrableOn (fun x => (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := fun n => by
    refine Integrable.mono' iB (((cG n).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Gnn n x)]; exact Gbd n x hx
  -- the weighted reaction integrals
  have hHw : ∀ w : ℝ → ℝ, (∀ x, 0 < x → 0 ≤ w x) → ContinuousOn w (Ici 0) →
      IntegrableOn (fun x => w x * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) → ∀ n,
      energyHw a ν M P w E (evenExt (cY n u)) (evenExt (cY n v)) ≤ energyHw a ν M P w E u v := by
    intro w hw0 hwc hwi n
    have hsub : Ioi (1 + (M * log P - innerC0) / P) ⊆ Ioi 0 := Ioi_subset_Ioi hξ
    have iH : IntegrableOn (fun x => w x * E x * (|u x| * |v x|) * gw a x) (Ioi 0) := by
      refine Integrable.mono' (hwi.const_mul KE) ?_ ?_
      · exact ((((hwc.mul hEc).mul (cu.abs.mul cv.abs)).mul cgwc).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        obtain ⟨e1, e2⟩ := hEb x hx0
        have h0 := hw0 x hx0
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h0 e1)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hgw x).le)]
        have h1 : |u x| * |v x| ≤ u x ^ 2 + v x ^ 2 := by
          nlinarith [sq_nonneg (|u x| - |v x|), sq_abs (u x), sq_abs (v x), sq_nonneg (u x), sq_nonneg (v x)]
        have h2 : w x * E x * (|u x| * |v x|) ≤ w x * KE * (u x ^ 2 + v x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left e2 h0) h1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            (mul_nonneg h0 (e1.trans e2))
        calc _ ≤ w x * KE * (u x ^ 2 + v x ^ 2) * gw a x := mul_le_mul_of_nonneg_right h2 (hgw x).le
          _ = _ := by ring
    unfold energyHw
    have hLp : 0 ≤ ν⁻¹ + 1 := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hLp
    refine integral_mono_of_nonneg ?_ (iH.mono_set hsub) ?_
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 < x := lt_of_le_of_lt hξ hx
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw0 x hx0) (hEb x hx0).1)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))) (hgw x).le
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 < x := lt_of_le_of_lt hξ hx
      have habs : ∀ y : ℝ → ℝ, |cY n y x| ≤ |y x| := fun y => by
        rw [hcY]; show |k0 n x * y x| ≤ |y x|
        obtain ⟨b1, b2⟩ := bk0 n x
        rw [abs_mul, abs_of_nonneg b1]; exact mul_le_of_le_one_left (abs_nonneg _) b2
      rw [vE hx0, vE hx0]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (habs u) (habs v) (abs_nonneg _)
        (abs_nonneg _)) (mul_nonneg (hw0 x hx0) (hEb x hx0).1)) (hgw x).le
  -- the estimate for the cut solution
  have key : ∀ n, (lam / 4 * (∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, cY1 n u u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, cY1 n v v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, (GU n x ^ 2 + GV n x ^ 2) * gw a x) * √(∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
        (energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun _ => 1) E u v)) ∧
    lam / 4 * (∫ x in Ioi 0, x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, x ^ 2 * cY1 n u u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * cY1 n v v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, x ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
            (∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) +
        (energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun x => x ^ 2) E u v) := by
    intro n
    obtain ⟨p1, p2, p3, p4, p5, p6, -, -⟩ := comp du du1 cu cu1 cu2 u10 n
    obtain ⟨q1, q2, q3, q4, q5, q6, -, -⟩ := comp dv dv1 cv cv1 cv2 v10 n
    have r1 : ∀ x ∈ Ioi (0 : ℝ), lam * evenExt (cY n u) x - (ν * evenExt (cY2 n u u1 u2) x -
        a * x * oddExt (cY1 n u u1) x) - μ * evenExt (cY n u) x +
        E x * (evenExt (cY n u) x + f x * evenExt (cY n v) x) = GU n x := by
      intro x hx
      have hx0 : 0 < x := hx
      rw [vE hx0, vE hx0, vE hx0, vO hx0, hcY, hcY1, hcY2, hGU, hcR]
      show lam * (k0 n x * u x) - (ν * (k2 n x * u x + k1 n x * u1 x + (k1 n x * u1 x + k0 n x * u2 x)) -
        a * x * (k1 n x * u x + k0 n x * u1 x)) - μ * (k0 n x * u x) +
        E x * (k0 n x * u x + f x * (k0 n x * v x)) =
        k0 n x * gu x + (-(ν * (2 * k1 n x * u1 x + k2 n x * u x)) + a * x * k1 n x * u x)
      linear_combination (k0 n x) * eu x hx0
    have r2 : ∀ x ∈ Ioi (0 : ℝ), lam * evenExt (cY n v) x - (evenExt (cY2 n v v1 v2) x -
        a * x * oddExt (cY1 n v v1) x) - ν⁻¹ * E x * (evenExt (cY n u) x + f x * evenExt (cY n v) x) =
        GV n x := by
      intro x hx
      have hx0 : 0 < x := hx
      rw [vE hx0, vE hx0, vE hx0, vO hx0, hcY, hcY1, hcY2, hGV, hcR]
      show lam * (k0 n x * v x) - (k2 n x * v x + k1 n x * v1 x + (k1 n x * v1 x + k0 n x * v2 x) -
        a * x * (k1 n x * v x + k0 n x * v1 x)) - ν⁻¹ * E x * (k0 n x * u x + f x * (k0 n x * v x)) =
        k0 n x * gv x + (-(1 * (2 * k1 n x * v1 x + k2 n x * v x)) + a * x * k1 n x * v x)
      linear_combination (k0 n x) * ev x hx0
    have r3 : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P →
        |evenExt (cY n u) x| + |evenExt (cY n v) x| ≤ Ys := by
      intro x hx0 hx
      rw [evenExt_of_nonneg hx0, evenExt_of_nonneg hx0, hcY]
      show |k0 n x * u x| + |k0 n x * v x| ≤ Ys
      obtain ⟨b1, b2⟩ := bk0 n x
      rw [abs_mul, abs_mul, abs_of_nonneg b1]
      have h1 := hYs x hx0 hx
      have h2 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (u x))
      have h3 := mul_le_mul_of_nonneg_right b2 (abs_nonneg (v x))
      linarith
    have iE : IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0) := by
      refine Integrable.mono' (i0.const_mul KE) ?_ ?_
      · exact ((((hEc.mul (cu.pow 2)).mul cgwc).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        obtain ⟨e1, e2⟩ := hEb x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg e1 (sq_nonneg _)) (hgw x).le)]
        have h1 : E x * u x ^ 2 ≤ KE * (u x ^ 2 + v x ^ 2) :=
          mul_le_mul e2 (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (e1.trans e2)
        calc _ ≤ KE * (u x ^ 2 + v x ^ 2) * gw a x := mul_le_mul_of_nonneg_right h1 (hgw x).le
          _ = _ := by ring
    have r4 : √(∫ x in Ioi 0, E x * evenExt (cY n u) x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye := by
      refine le_trans (Real.sqrt_le_sqrt ?_) hYe
      refine setIntegral_mono_of_nonneg_of_le' iE (fun x hx => ?_) fun x hx => ?_
      · exact mul_nonneg (mul_nonneg (hEb x hx).1 (sq_nonneg _)) (hgw x).le
      · rw [vE hx, hcY]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (k0sq n x (u x)) (hEb x hx).1) (hgw x).le
    have hres := hU lam hlam _ _ _ _ _ _ (GU n) (GV n) p1 p2 q1 q2 p3 q3 p4 p5 q4 q5 p6 q6 r1 r2 Ys Ye r3 r4
    have j1 : IntegrableOn (fun x => (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := by
      refine Integrable.mono' (iG n) ?_ ?_
      · exact ((((((cGU n).pow 2).add ((cGV n).pow 2)).mul cgwc).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (hgw x).le)]
        refine mul_le_mul_of_nonneg_right ?_ (hgw x).le
        exact le_mul_of_one_le_left h0 (one_le_pow₀ (by linarith))
    have j2 : IntegrableOn (fun x => x ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) (Ioi 0) := by
      refine Integrable.mono' (iG n) ?_ ?_
      · exact ((((((continuousOn_id.pow 2)).mul (((cGU n).pow 2).add ((cGV n).pow 2))).mul cgwc).mono
          Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx0 : 0 < x := hx
        have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h0) (hgw x).le)]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h0) (hgw x).le
        exact pow_le_pow_left₀ hx0.le (by linarith) 2
    have hA := hres.1 j1
    have hB := hres.2.1 j2
    have c1 : ∫ x in Ioi 0, x ^ 2 * (evenExt (cY n u) x ^ 2 + evenExt (cY n v) x ^ 2) * gw a x =
        ∫ x in Ioi 0, x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vE hx, vE hx]
    have c2 : ∫ x in Ioi 0, x ^ 2 * oddExt (cY1 n u u1) x ^ 2 * gw a x =
        ∫ x in Ioi 0, x ^ 2 * cY1 n u u1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have c3 : ∫ x in Ioi 0, x ^ 2 * oddExt (cY1 n v v1) x ^ 2 * gw a x =
        ∫ x in Ioi 0, x ^ 2 * cY1 n v v1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have c4 : ∫ x in Ioi 0, (evenExt (cY n u) x ^ 2 + evenExt (cY n v) x ^ 2) * gw a x =
        ∫ x in Ioi 0, (cY n u x ^ 2 + cY n v x ^ 2) * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vE hx, vE hx]
    have c5 : ∫ x in Ioi 0, oddExt (cY1 n u u1) x ^ 2 * gw a x = ∫ x in Ioi 0, cY1 n u u1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have c6 : ∫ x in Ioi 0, oddExt (cY1 n v v1) x ^ 2 * gw a x = ∫ x in Ioi 0, cY1 n v v1 x ^ 2 * gw a x :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [vO hx]
    have hh1 := hHw (fun _ => 1) (fun _ _ => zero_le_one) continuousOn_const
      (by simpa only [one_mul] using i0) n
    have hh2 := hHw (fun x => x ^ 2) (fun _ _ => sq_nonneg _) (continuousOn_id.pow 2) i1 n
    rw [c4, c5, c6] at hA
    rw [c1, c2, c3, c4] at hB
    exact ⟨by linarith, by linarith⟩
  -- the limits
  have ccY : ∀ {y : ℝ → ℝ}, ContinuousOn y (Ici 0) → ∀ n, ContinuousOn (cY n y) (Ici 0) := fun hy n => by
    rw [hcY]; exact (ck0 n).continuousOn.mul hy
  have ccY1 : ∀ {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) → ∀ n,
      ContinuousOn (cY1 n y y1) (Ici 0) := fun hy hy1 n => by
    rw [hcY1]; exact ((ck1 n).continuousOn.mul hy).add ((ck0 n).continuousOn.mul hy1)
  have ecY : ∀ (y : ℝ → ℝ) n x, x ≤ R n → cY n y x = y x := fun y n x hx => by
    rw [hcY]; show k0 n x * y x = y x; rw [(in1 n x hx).1, one_mul]
  have ecY1 : ∀ (y y1 : ℝ → ℝ) n x, x ≤ R n → cY1 n y y1 x = y1 x := fun y y1 n x hx => by
    rw [hcY1]; show k1 n x * y x + k0 n x * y1 x = y1 x
    rw [(in1 n x hx).1, (in1 n x hx).2.1]; ring
  have scY : ∀ (y : ℝ → ℝ) n x, cY n y x ^ 2 ≤ y x ^ 2 := fun y n x => by rw [hcY]; exact k0sq n x (y x)
  have scY1 : ∀ (y y1 : ℝ → ℝ) n x, cY1 n y y1 x ^ 2 ≤ 2 * A ^ 2 * y x ^ 2 + 2 * y1 x ^ 2 := fun y y1 n x => by
    rw [hcY1]
    show (k1 n x * y x + k0 n x * y1 x) ^ 2 ≤ _
    have h1 : k1 n x ^ 2 ≤ A ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((bk1 n x).trans (div_le_self hA0 (hR1 n))) 2
    have h2 : (k1 n x * y x) ^ 2 ≤ A ^ 2 * y x ^ 2 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    nlinarith [sq_nonneg (k1 n x * y x - k0 n x * y1 x), k0sq n x (y1 x)]
  have t1 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), x ^ 2 * (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x)) := by
    refine tendsto_cut i1 (fun n => ((continuousOn_id.pow 2).mul (((ccY cu n).pow 2).add
      ((ccY cv n).pow 2))).mul cgwc) (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hgw x).le)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (scY u n x) (scY v n x))
        (sq_nonneg _)) (hgw x).le
    · filter_upwards [hevR x] with n hn
      rw [ecY u n x hn, ecY v n x hn]
  have iW2 : IntegrableOn (fun x => (2 * A ^ 2 + 2) * W x) (Ioi 0) := iW.const_mul _
  have t2 : ∀ {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) →
      (∀ x, y x ^ 2 + y1 x ^ 2 ≤ u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) →
      Tendsto (fun n => ∫ x in Ioi (0 : ℝ), x ^ 2 * cY1 n y y1 x ^ 2 * gw a x) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * y1 x ^ 2 * gw a x)) := by
    intro y y1 hy hy1 hle
    refine tendsto_cut iW2 (fun n => ((continuousOn_id.pow 2).mul ((ccY1 hy hy1 n).pow 2)).mul cgwc)
      (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hgw x).le), hW]
      have h1 := scY1 y y1 n x
      have h2 : 2 * A ^ 2 * y x ^ 2 + 2 * y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (y x ^ 2 + y1 x ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (y1 x)), sq_nonneg (y x)]
      have h3 : cY1 n y y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hle x) (by positivity)))
      have h4 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx.le (by linarith) 2
      have h5 := mul_le_mul h4 h3 (sq_nonneg _) (sq_nonneg _)
      calc _ ≤ (1 + x) ^ 2 * ((2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2))) * gw a x :=
            mul_le_mul_of_nonneg_right h5 (hgw x).le
        _ = _ := by ring
    · filter_upwards [hevR x] with n hn
      rw [ecY1 y y1 n x hn]
  have t2u := t2 cu cu1 fun x => by nlinarith [sq_nonneg (v x), sq_nonneg (v1 x)]
  have t2v := t2 cv cv1 fun x => by nlinarith [sq_nonneg (u x), sq_nonneg (u1 x)]
  have t3 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x)) := by
    refine tendsto_cut iB cG (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (Gnn n x)]; exact Gbd n x hx
    · filter_upwards [hevR x] with n hn
      obtain ⟨z0, z1, z2⟩ := in1 n x hn
      have e1 : GU n x = gu x := by
        rw [hGU, hcR]
        show k0 n x * gu x + (-(ν * (2 * k1 n x * u1 x + k2 n x * u x)) + a * x * k1 n x * u x) = gu x
        rw [z0, z1, z2]; ring
      have e2 : GV n x = gv x := by
        rw [hGV, hcR]
        show k0 n x * gv x + (-(1 * (2 * k1 n x * v1 x + k2 n x * v x)) + a * x * k1 n x * v x) = gv x
        rw [z0, z1, z2]; ring
      rw [e1, e2]
  have t4 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), (cY n u x ^ 2 + cY n v x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (u x ^ 2 + v x ^ 2) * gw a x)) := by
    refine tendsto_cut i0 (fun n => (((ccY cu n).pow 2).add ((ccY cv n).pow 2)).mul cgwc) (fun n x hx => ?_)
      fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (by positivity) (hgw x).le)]
      exact mul_le_mul_of_nonneg_right (add_le_add (scY u n x) (scY v n x)) (hgw x).le
    · filter_upwards [hevR x] with n hn
      rw [ecY u n x hn, ecY v n x hn]
  have t5 : ∀ {y y1 : ℝ → ℝ}, ContinuousOn y (Ici 0) → ContinuousOn y1 (Ici 0) →
      (∀ x, y x ^ 2 + y1 x ^ 2 ≤ u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) →
      Tendsto (fun n => ∫ x in Ioi (0 : ℝ), cY1 n y y1 x ^ 2 * gw a x) atTop
        (𝓝 (∫ x in Ioi (0 : ℝ), y1 x ^ 2 * gw a x)) := by
    intro y y1 hy hy1 hle
    refine tendsto_cut iW2 (fun n => ((ccY1 hy hy1 n).pow 2).mul cgwc) (fun n x hx => ?_) fun x hx => ?_
    · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hgw x).le), hW]
      have h1 := scY1 y y1 n x
      have h2 : 2 * A ^ 2 * y x ^ 2 + 2 * y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (y x ^ 2 + y1 x ^ 2) := by
        nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg (y1 x)), sq_nonneg (y x)]
      have h3 : cY1 n y y1 x ^ 2 ≤ (2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2)) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left (hle x) (by positivity)))
      have h4 : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
      have h5 := mul_le_mul h4 h3 (sq_nonneg _) (sq_nonneg _)
      rw [one_mul] at h5
      calc _ ≤ (1 + x) ^ 2 * ((2 * A ^ 2 + 2) * (u x ^ 2 + v x ^ 2 + (u1 x ^ 2 + v1 x ^ 2))) * gw a x :=
            mul_le_mul_of_nonneg_right h5 (hgw x).le
        _ = _ := by ring
    · filter_upwards [hevR x] with n hn
      rw [ecY1 y y1 n x hn]
  have t5u := t5 cu cu1 fun x => by nlinarith [sq_nonneg (v x), sq_nonneg (v1 x)]
  have t5v := t5 cv cv1 fun x => by nlinarith [sq_nonneg (u x), sq_nonneg (u1 x)]
  have eG : ∀ n x, x ≤ R n → GU n x = gu x ∧ GV n x = gv x := fun n x hn => by
    obtain ⟨z0, z1, z2⟩ := in1 n x hn
    constructor
    · rw [hGU, hcR]
      show k0 n x * gu x + (-(ν * (2 * k1 n x * u1 x + k2 n x * u x)) + a * x * k1 n x * u x) = gu x
      rw [z0, z1, z2]; ring
    · rw [hGV, hcR]
      show k0 n x * gv x + (-(1 * (2 * k1 n x * v1 x + k2 n x * v x)) + a * x * k1 n x * v x) = gv x
      rw [z0, z1, z2]; ring
  have t6 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), (GU n x ^ 2 + GV n x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), (gu x ^ 2 + gv x ^ 2) * gw a x)) := by
    refine tendsto_cut iB (fun n => (((cGU n).pow 2).add ((cGV n).pow 2)).mul cgwc) (fun n x hx => ?_)
      fun x hx => ?_
    · have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
      rw [abs_of_nonneg (mul_nonneg h0 (hgw x).le)]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (hgw x).le) (Gbd n x hx)
      exact le_mul_of_one_le_left h0 (one_le_pow₀ (by linarith))
    · filter_upwards [hevR x] with n hn
      rw [(eG n x hn).1, (eG n x hn).2]
  have t7 : Tendsto (fun n => ∫ x in Ioi (0 : ℝ), x ^ 2 * (GU n x ^ 2 + GV n x ^ 2) * gw a x) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x)) := by
    refine tendsto_cut iB (fun n => ((continuousOn_id.pow 2).mul (((cGU n).pow 2).add ((cGV n).pow 2))).mul cgwc)
      (fun n x hx => ?_) fun x hx => ?_
    · have h0 : 0 ≤ GU n x ^ 2 + GV n x ^ 2 := by positivity
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h0) (hgw x).le)]
      refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ h0) (hgw x).le) (Gbd n x hx)
      exact pow_le_pow_left₀ hx.le (by linarith) 2
    · filter_upwards [hevR x] with n hn
      rw [(eG n x hn).1, (eG n x hn).2]
  exact ⟨le_of_tendsto_of_tendsto' ((t4.const_mul _).add ((t5u.add t5v).const_mul _))
      ((t6.sqrt.mul t4.sqrt).add_const _) fun n => (key n).1,
    le_of_tendsto_of_tendsto' ((t1.const_mul _).add ((t2u.add t2v).const_mul _))
      (((t7.sqrt.mul t1.sqrt).add t4).add_const _) fun n => (key n).2⟩


end ThermoBlowup.EnergyDom
