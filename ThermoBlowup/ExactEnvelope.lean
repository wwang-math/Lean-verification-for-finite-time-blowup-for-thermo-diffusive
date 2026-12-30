/-
Copyright (c) 2026. All rights reserved.

# Locally uniform envelopes along the chart

* `norm_toLpOU_le_env`: a polynomial envelope controls the norm in a Gaussian space;
* `prof_env`: locally uniform envelopes of `f`, `f'`, `w₀'`, `e^{w₀}` in the parameter;
* `Fa_env`: locally uniform envelopes of `F_a`, `F_a'`, `F_a''`, `Ḟ_a`;
* **`aug_env`**: near every interior time the field `U = V + bF_a` consists of classical Neumann functions with
  a common polynomial envelope for `U`, `U_x`, `U_xx`, `U_t`.
-/
import ThermoBlowup.ExactPplus

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

/-! ### Norms from envelopes -/

/-- A polynomial envelope controls the norm in a Gaussian space. -/
lemma norm_toLpOU_le_env {b : ℝ} (hb : 0 < b) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (g : ℝ → ℝ), 0 ≤ C →
    (∀ x, 0 < x → |g x| ≤ C * (1 + x) ^ n) → ‖R10.toLpOU b (fun x => (g x : ℂ))‖ ≤ C * M := by
  have h1 : MemLp (fun x : ℝ => (((1 + x) ^ n : ℝ) : ℂ)) 2 (ouMeasure b) :=
    memLp_poly hb (A := 1) (k := n) (by fun_prop) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul]
  refine ⟨‖h1.toLp _‖, norm_nonneg _, fun C g hC hg => ?_⟩
  by_cases hm : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure b)
  · rw [R10.toLpOU_eq_of_memLp hm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [hm.coeFn_toLp, h1.coeFn_toLp, ae_pos_ouMeasure b] with x e1 e2 hx
    rw [e1, e2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 + x) ^ n)]
    exact hg x hx
  · have e : R10.toLpOU b (fun x => (g x : ℂ)) = 0 := by unfold R10.toLpOU; rw [dite_eq_right hm]
    rw [e, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)

lemma norm_toX2_le_env {b : ℝ} (hb : 0 < b) (n : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ (C : ℝ) (u v : ℝ → ℝ), 0 ≤ C →
    (∀ x, 0 < x → |u x| ≤ C * (1 + x) ^ n ∧ |v x| ≤ C * (1 + x) ^ n) → ‖toX2 b u v‖ ≤ C * M := by
  obtain ⟨M, hM, h⟩ := norm_toLpOU_le_env hb n
  refine ⟨M, hM, fun C u v hC huv => ?_⟩
  show ‖(R10.toLpOU b (fun x => (u x : ℂ)), R10.toLpOU b (fun x => (v x : ℂ)))‖ ≤ _
  rw [Prod.norm_def]
  exact max_le (h C u hC fun x hx => (huv x hx).1) (h C v hC fun x hx => (huv x hx).2)

/-! ### The profile -/

/-- **Locally uniform envelopes of the profile** in the parameter. -/
theorem prof_env {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀, β₁ < β₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ β in 𝓝 β₀, |refA ν β| ≤ C ∧ |refMu ν β| ≤ C ∧ ∀ x, 0 ≤ x →
      |Dyn.profF ν β x| ≤ C * (1 + x) ^ 2 ∧ |Dyn.profF' ν β x| ≤ C * (1 + x) ∧
      |Dyn.profW' ν β x| ≤ C * (1 + x) ∧ Real.exp (Dyn.profW ν β x) ≤ C := by
  obtain ⟨β₁, -, hf', -, hw'⟩ := profile_joint hν
  obtain ⟨β₂, ⟨hA, hM, hP⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨CF₀, -, β₃, h3⟩ := Fa_family canonColdFamily
  obtain ⟨β₄, h4⟩ := F0_pointwise_bounds canonColdFamily
  obtain ⟨β₅, h5⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β₀ hβ₀ => ?_⟩
  have hev : ∀ᶠ β in 𝓝 β₀, max (max β₁ β₂) (max β₃ (max β₄ β₅)) < β := lt_mem_nhds hβ₀
  simp only [max_lt_iff] at hβ₀ hev
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ₀
  have cA : ContinuousAt (refA ν) β₀ := (hA.contDiffAt (Ici_mem_nhds b2)).continuousAt
  have cM : ContinuousAt (refMu ν) β₀ := (hM.contDiffAt (Ici_mem_nhds b2)).continuousAt
  have cP : ContinuousAt (Dyn.refP ν) β₀ := (hP.contDiffAt (Ici_mem_nhds b2)).continuousAt
  have bdd : ∀ {g : ℝ → ℝ}, ContinuousAt g β₀ → ∀ᶠ β in 𝓝 β₀, |g β| ≤ |g β₀| + 1 := fun hg => by
    filter_upwards [hg.abs.eventually (gt_mem_nhds (show |_| < |_| + 1 by linarith))] with β hβ
    exact hβ.le
  -- the compact part
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, closedBall β₀ δ ⊆ Ioi β₁ := by
    obtain ⟨δ, h0, h1⟩ := Metric.isOpen_iff.mp isOpen_Ioi β₀ b1
    exact ⟨δ / 2, by linarith, (closedBall_subset_ball (by linarith)).trans h1⟩
  have hK : IsCompact (closedBall β₀ δ ×ˢ Icc (0 : ℝ) 1) := (isCompact_closedBall β₀ δ).prod isCompact_Icc
  have hKs : closedBall β₀ δ ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi β₁ ×ˢ Ici 0 := prod_mono hδ' fun x hx => hx.1
  obtain ⟨A₁, hA₁⟩ := hK.exists_bound_of_continuousOn (hf'.1.mono hKs)
  obtain ⟨A₂, hA₂⟩ := hK.exists_bound_of_continuousOn (hw'.1.mono hKs)
  obtain ⟨Pm, hPm⟩ : ∃ Pm, Pm = |Dyn.refP ν β₀| + 1 := ⟨_, rfl⟩
  have hPm0 : 0 ≤ Pm := by rw [hPm]; positivity
  refine ⟨1 + (|refA ν β₀| + 1) + (|refMu ν β₀| + 1) + (|A₁| + |A₂|) + 80 * Pm + 2 * Pm ^ 2 + 4, ?_, ?_⟩
  · have z1 := abs_nonneg (refA ν β₀)
    have z2 := abs_nonneg (refMu ν β₀)
    have z3 := abs_nonneg A₁
    have z4 := abs_nonneg A₂
    have z5 := sq_nonneg Pm
    linarith
  filter_upwards [hev, bdd cA, bdd cM, bdd cP, closedBall_mem_nhds β₀ hδ] with β q1 q2 q3 q4 q5
  obtain ⟨-, d3, d4, d5⟩ := q1
  rw [← hPm] at q4
  have hfac := h5 β d5.le ν hν
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 ≤ Dyn.refP ν β := by linarith
  rw [abs_of_nonneg hP0] at q4
  obtain ⟨k1, -, -⟩ := h3 β d3.le ν hν
  obtain ⟨-, k2⟩ := h4 β d4.le ν hν
  have z1 := abs_nonneg (refA ν β₀)
  have z2 := abs_nonneg (refMu ν β₀)
  have z3 := abs_nonneg A₁
  have z4 := abs_nonneg A₂
  have z5 := sq_nonneg Pm
  refine ⟨by linarith, by linarith, fun x hx => ?_⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + (|refA ν β₀| + 1) + (|refMu ν β₀| + 1) + (|A₁| + |A₂|) + 80 * Pm +
    2 * Pm ^ 2 + 4 := ⟨_, rfl⟩
  rw [← hC]
  have hx1 : 1 ≤ 1 + x := by linarith
  have e1 : Dyn.profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF'; simp only [hx, ↓reduceIte]
  have e2 : Dyn.profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profW'; simp only [hx, ↓reduceIte]
  have e3 : Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF; rw [abs_of_nonneg hx]
  obtain ⟨j1, j2⟩ := k1 x hx
  obtain ⟨j3, j4, -⟩ := k2 x hx
  have hPe : Pstar (mZero canonK canonK' β ν).2.2.2.1 = Dyn.refP ν β := rfl
  rw [hPe] at j1 j2 j4
  rw [← e1] at j1
  rw [← e2] at j2
  rw [← e3] at j3 j4
  have hsq : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ hx1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos j3]
    calc _ ≤ 4 * Dyn.refP ν β * (1 + x) ^ 2 := j4
      _ ≤ C * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
  · rcases le_or_gt x 1 with h1 | h1
    · have h2 := (hA₁ (β, x) ⟨q5, hx, h1⟩).trans (le_abs_self A₁)
      rw [Real.norm_eq_abs] at h2
      calc _ ≤ C * 1 := by rw [mul_one, hC]; linarith
        _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hx1 (by rw [hC]; linarith)
    · have h2 : |Dyn.profF' ν β x| ≤ |x * Dyn.profF' ν β x| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
        exact le_mul_of_one_le_left (abs_nonneg _) h1.le
      calc _ ≤ 30 * Dyn.refP ν β * (1 + x) := h2.trans j1
        _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by linarith)
  · rcases le_or_gt x 1 with h1 | h1
    · have h2 := (hA₂ (β, x) ⟨q5, hx, h1⟩).trans (le_abs_self A₂)
      rw [Real.norm_eq_abs] at h2
      calc _ ≤ C * 1 := by rw [mul_one, hC]; linarith
        _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_left hx1 (by rw [hC]; linarith)
    · have h2 : |Dyn.profW' ν β x| ≤ |x * Dyn.profW' ν β x| := by
        rw [abs_mul, abs_of_pos (by linarith : 0 < x)]
        exact le_mul_of_one_le_left (abs_nonneg _) h1.le
      have h3 : |x * Dyn.profW' ν β x| ≤ |x * Dyn.profW' ν β x + 2| + 2 := by
        have := abs_sub (x * Dyn.profW' ν β x + 2) 2
        rw [add_sub_cancel_right, abs_two] at this
        exact this
      calc _ ≤ 30 * Dyn.refP ν β * (1 + x) + 2 * (1 + x) := by linarith
        _ = (30 * Dyn.refP ν β + 2) * (1 + x) := by ring
        _ ≤ C * (1 + x) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by linarith)
  · have h1 : Dyn.profW ν β x ≤ refWmax canonK canonK' ν β := by
      have := hfac.hd0 x
      have e : refW canonK canonK' ν β x = Dyn.profW ν β x := rfl
      linarith
    calc _ ≤ Real.exp (refWmax canonK canonK' ν β) := Real.exp_le_exp.mpr h1
      _ ≤ 2 * Dyn.refP ν β ^ 2 := hfac.hEmax
      _ ≤ 2 * Pm ^ 2 := by
          have := pow_le_pow_left₀ hP0 q4 2
          linarith
      _ ≤ C := by rw [hC]; linarith

/-! ### The scaling column -/

lemma amul {x y X Y : ℝ} (h1 : |x| ≤ X) (h2 : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

/-- The elementary bounds of the derivatives of the scaling column. -/
lemma column_poly {ν a μ E φ φ' ω x C t f2 w2 f3 w3 D : ℝ} (hν : 1 / 2 ≤ ν) (hC : 1 ≤ C) (hx : 0 ≤ x)
    (ht : t = 1 + x) (ha : |a| ≤ C) (hμ : |μ| ≤ C) (hE0 : 0 ≤ E) (hE : E ≤ C) (hφ : |φ| ≤ C * t ^ 2)
    (hφ' : |φ'| ≤ C * t) (hω : |ω| ≤ C * t) (h2 : f2 = (a * x * φ' - (μ - E) * φ) / ν)
    (k2 : w2 = a * x * ω - 1 / ν * E * φ + 2 * a)
    (h3 : f3 = (a * φ' + a * x * f2 + E * ω * φ - (μ - E) * φ') / ν)
    (k3 : w3 = a * ω + a * x * w2 - 1 / ν * (E * ω * φ + E * φ')) (hD : D = C ^ 3 * t ^ 4) :
    |x * φ'| ≤ 40 * D ∧ |φ' + x * f2| ≤ 40 * D ∧ |2 * f2 + x * f3| ≤ 40 * D ∧ |x * ω| + 2 ≤ 40 * D ∧
      |ω + x * w2| ≤ 40 * D ∧ |2 * w2 + x * w3| ≤ 40 * D ∧ |φ| ≤ 40 * D := by
  have ht1 : 1 ≤ t := by linarith
  have hν0 : 0 < ν := by linarith
  have hνi : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith
  have hνi0 : 0 ≤ 1 / ν := by positivity
  have hxt : |x| ≤ t := by rw [abs_of_nonneg hx]; linarith
  have hEa : |E| ≤ C := by rw [abs_of_nonneg hE0]; exact hE
  have hμE : |μ - E| ≤ 2 * C := by
    have := abs_sub μ E
    linarith
  have hC0 : 0 ≤ C := by linarith
  have ht0 : 0 ≤ t := by linarith
  have m : ∀ i j : ℕ, i ≤ 3 → j ≤ 4 → C ^ i * t ^ j ≤ D := fun i j hi hj => by
    rw [hD]
    exact mul_le_mul (pow_le_pow_right₀ hC hi) (pow_le_pow_right₀ ht1 hj) (by positivity) (by positivity)
  have dv : ∀ {z Z : ℝ}, |z| ≤ Z → |z / ν| ≤ 2 * Z := fun {z Z} hz => by
    rw [abs_div, abs_of_pos hν0, div_eq_mul_one_div, mul_comm]
    exact mul_le_mul hνi hz (abs_nonneg _) (by norm_num)
  have dv' : ∀ {z Z : ℝ}, |z| ≤ Z → |1 / ν * z| ≤ 2 * Z := fun {z Z} hz => by
    rw [abs_mul, abs_of_nonneg hνi0]
    exact mul_le_mul hνi hz (abs_nonneg _) (by norm_num)
  -- the second derivatives
  have b2 : |f2| ≤ 6 * (C ^ 2 * t ^ 2) := by
    rw [h2]
    have p1 := amul (amul ha hxt) hφ'
    have p2 := amul hμE hφ
    have p3 := abs_sub (a * x * φ') ((μ - E) * φ)
    refine (dv (Z := 3 * (C ^ 2 * t ^ 2)) ?_).trans (le_of_eq (by ring))
    calc _ ≤ _ := p3
      _ ≤ C * t * (C * t) + 2 * C * (C * t ^ 2) := add_le_add p1 p2
      _ = 3 * (C ^ 2 * t ^ 2) := by ring
  have b2' : |w2| ≤ 5 * (C ^ 2 * t ^ 2) := by
    rw [k2]
    have p1 := amul (amul ha hxt) hω
    have p2 := dv' (amul hEa hφ)
    have e1 : 1 / ν * (E * φ) = 1 / ν * E * φ := by ring
    rw [e1] at p2
    have p3 := abs_sub (a * x * ω) (1 / ν * E * φ)
    have p4 := abs_add_le (a * x * ω - 1 / ν * E * φ) (2 * a)
    have p5 : |2 * a| ≤ 2 * C := by rw [abs_mul, abs_two]; linarith
    have p6 : C ≤ C ^ 2 * t ^ 2 := by
      calc C = C * 1 := (mul_one C).symm
        _ ≤ C * (C * t ^ 2) := mul_le_mul_of_nonneg_left
            (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ht1)) hC0
        _ = _ := by ring
    calc _ ≤ C * t * (C * t) + 2 * (C * (C * t ^ 2)) + 2 * C := by linarith
      _ ≤ _ := by linarith [show C * t * (C * t) + 2 * (C * (C * t ^ 2)) = 3 * (C ^ 2 * t ^ 2) by ring]
  -- the third derivatives
  have c1 : C ^ 2 * t ≤ C ^ 3 * t ^ 3 := by
    calc C ^ 2 * t = C ^ 2 * t ^ 1 := by rw [pow_one]
      _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hC (by norm_num)) (pow_le_pow_right₀ ht1 (by norm_num))
          (by positivity) (by positivity)
  have b3 : |f3| ≤ 20 * (C ^ 3 * t ^ 3) := by
    rw [h3]
    have p1 := amul ha hφ'
    have p2 := amul (amul ha hxt) b2
    have p3 := amul (amul hEa hω) hφ
    have p4 := amul hμE hφ'
    have q1 := abs_add_le (a * φ') (a * x * f2)
    have q2 := abs_add_le (a * φ' + a * x * f2) (E * ω * φ)
    have q3 := abs_sub (a * φ' + a * x * f2 + E * ω * φ) ((μ - E) * φ')
    refine (dv (Z := 10 * (C ^ 3 * t ^ 3)) ?_).trans (le_of_eq (by ring))
    have e1 : C * (C * t) = C ^ 2 * t := by ring
    have e2 : C * t * (6 * (C ^ 2 * t ^ 2)) = 6 * (C ^ 3 * t ^ 3) := by ring
    have e3 : C * (C * t) * (C * t ^ 2) = C ^ 3 * t ^ 3 := by ring
    have e4 : 2 * C * (C * t) = 2 * (C ^ 2 * t) := by ring
    rw [e1] at p1
    rw [e2] at p2
    rw [e3] at p3
    rw [e4] at p4
    linarith
  have b3' : |w3| ≤ 10 * (C ^ 3 * t ^ 3) := by
    rw [k3]
    have p1 := amul ha hω
    have p2 := amul (amul ha hxt) b2'
    have p3 := amul (amul hEa hω) hφ
    have p4 := amul hEa hφ'
    have q0 := abs_add_le (E * ω * φ) (E * φ')
    have q1 := abs_add_le (a * ω) (a * x * w2)
    have e1 : C * (C * t) = C ^ 2 * t := by ring
    have e2 : C * t * (5 * (C ^ 2 * t ^ 2)) = 5 * (C ^ 3 * t ^ 3) := by ring
    have e3 : C * (C * t) * (C * t ^ 2) = C ^ 3 * t ^ 3 := by ring
    rw [e1] at p1 p4
    rw [e2] at p2
    rw [e3] at p3
    have q2 := dv' (z := E * ω * φ + E * φ') (Z := 2 * (C ^ 3 * t ^ 3)) (by linarith)
    have q3 := abs_sub (a * ω + a * x * w2) (1 / ν * (E * ω * φ + E * φ'))
    linarith
  have n1 := m 1 2 (by norm_num) (by norm_num)
  have n2 := m 1 1 (by norm_num) (by norm_num)
  have n3 := m 2 3 (by norm_num) (by norm_num)
  have n4 := m 2 2 (by norm_num) (by norm_num)
  have n5 := m 3 4 (by norm_num) (by norm_num)
  have n6 := m 0 0 (by norm_num) (by norm_num)
  rw [pow_one] at n1 n2
  rw [pow_one] at n2
  rw [pow_zero, pow_zero, mul_one] at n6
  have r1 := amul hxt hφ'
  have r2 := amul hxt b2
  have r3 := amul hxt b3
  have r4 := amul hxt hω
  have r5 := amul hxt b2'
  have r6 := amul hxt b3'
  have e1 : t * (C * t) = C * t ^ 2 := by ring
  have e2 : t * (6 * (C ^ 2 * t ^ 2)) = 6 * (C ^ 2 * t ^ 3) := by ring
  have e3 : t * (20 * (C ^ 3 * t ^ 3)) = 20 * (C ^ 3 * t ^ 4) := by ring
  have e4 : t * (5 * (C ^ 2 * t ^ 2)) = 5 * (C ^ 2 * t ^ 3) := by ring
  have e5 : t * (10 * (C ^ 3 * t ^ 3)) = 10 * (C ^ 3 * t ^ 4) := by ring
  rw [e1] at r1 r4
  rw [e2] at r2
  rw [e3] at r3
  rw [e4] at r5
  rw [e5] at r6
  have w1 := abs_add_le φ' (x * f2)
  have w2' := abs_add_le (2 * f2) (x * f3)
  have w3' := abs_add_le ω (x * w2)
  have w4 := abs_add_le (2 * w2) (x * w3)
  rw [abs_mul 2 f2, abs_two] at w2'
  rw [abs_mul 2 w2, abs_two] at w4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Locally uniform envelopes of the scaling column**, its two `x`-derivatives and its parameter
derivative. -/
theorem Fa_env {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ, ∀ β₀, β₁ < β₀ → ∃ C : ℝ, 1 ≤ C ∧
    ∀ᶠ β in 𝓝 β₀, ∃ u₁ u₂ v₁ v₂ : ℝ → ℝ, ClassicalNeumann (refFaU ν β) u₁ u₂ ∧
      ClassicalNeumann (refFaV ν β) v₁ v₂ ∧ ∀ x, 0 ≤ x →
        (|refFaU ν β x| ≤ C * (1 + x) ^ 4 ∧ |u₁ x| ≤ C * (1 + x) ^ 4 ∧ |u₂ x| ≤ C * (1 + x) ^ 4) ∧
        (|refFaV ν β x| ≤ C * (1 + x) ^ 4 ∧ |v₁ x| ≤ C * (1 + x) ^ 4 ∧ |v₂ x| ≤ C * (1 + x) ^ 4) ∧
        (|refFaDotU ν β x| ≤ C * (1 + x) ^ 4 ∧ |refFaDotV ν β x| ≤ C * (1 + x) ^ 4) ∧
        |refF0U ν β x| ≤ C * (1 + x) ^ 4 := by
  obtain ⟨β₁, h1⟩ := prof_env hν
  obtain ⟨β₂, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨CF, β₃, hCF, h3, -⟩ := scaling_column_C1 hν
  obtain ⟨β₄, -, h4⟩ := scale_locally_bounded hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), fun β₀ hβ₀ => ?_⟩
  have hev : ∀ᶠ β in 𝓝 β₀, max (max β₁ β₂) (max β₃ β₄) < β := lt_mem_nhds hβ₀
  simp only [max_lt_iff] at hβ₀ hev
  obtain ⟨C, hC, hp⟩ := h1 β₀ hβ₀.1.1
  obtain ⟨A, hA0, hA⟩ := h4 β₀ hβ₀.2.2 CF 7 3
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  refine ⟨40 * C ^ 3 + A, by linarith, ?_⟩
  filter_upwards [hev, hp, hA] with β q1 q2 q3
  obtain ⟨qa, qμ, q⟩ := q2
  have hSt := hS β q1.1.2.le ν hν
  have eF : ∀ x, 0 ≤ x → refFaU ν β x = -(x * asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x) :=
    fun x hx => by unfold refFaU Dyn.profF'; simp only [hx, ↓reduceIte]
  have eW : ∀ x, 0 ≤ x → refFaV ν β x =
      -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2 :=
    fun x hx => by unfold refFaV Dyn.profW'; simp only [hx, ↓reduceIte]
  refine ⟨_, _, _, _, ClassicalNeumann.congr hSt.cnFaU eF, ClassicalNeumann.congr hSt.cnFaV eW,
    fun x hx => ?_⟩
  obtain ⟨p1, p2, p3, p4⟩ := q x hx
  have e1 : Dyn.profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF'; simp only [hx, ↓reduceIte]
  have e2 : Dyn.profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profW'; simp only [hx, ↓reduceIte]
  have e3 : Dyn.profF ν β x = asmF canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profF; rw [abs_of_nonneg hx]
  have e4 : Dyn.profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    unfold Dyn.profW; rw [abs_of_nonneg hx]
  rw [e1] at p2
  rw [e2] at p3
  rw [e3] at p1
  rw [e4] at p4
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := column_poly hν.1 hC hx rfl qa qμ (Real.exp_pos _).le p4 p1 p2 p3
    rfl rfl rfl rfl rfl
  have hD : 40 * (C ^ 3 * (1 + x) ^ 4) ≤ (40 * C ^ 3 + A) * (1 + x) ^ 4 := by
    have : 0 ≤ A * (1 + x) ^ 4 := by positivity
    linarith [show (40 * C ^ 3 + A) * (1 + x) ^ 4 = 40 * (C ^ 3 * (1 + x) ^ 4) + A * (1 + x) ^ 4 by ring]
  have hd := h3 β q1.2.1 x hx
  have n1 := abs_nonneg (refFaU ν β x)
  have n2 := abs_nonneg (refFaV ν β x)
  have n3 := abs_nonneg (refFaDotU ν β x)
  have n4 := abs_nonneg (refFaDotV ν β x)
  have hx1 : 1 ≤ 1 + x := by linarith
  have hd2 : CF * refA ν β ^ 7 * Dyn.refP ν β ^ 3 * (1 + x) ^ 3 ≤ (40 * C ^ 3 + A) * (1 + x) ^ 4 :=
    mul_le_mul (by linarith) (pow_le_pow_right₀ hx1 (by norm_num)) (by positivity) (by positivity)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨by linarith, by linarith⟩, ?_⟩
  · rw [eF x hx, abs_neg]; exact r1.trans hD
  · rw [abs_neg]; exact r2.trans hD
  · rw [abs_neg]; exact r3.trans hD
  · rw [eW x hx]
    refine le_trans ?_ (r4.trans hD)
    have := abs_sub (-(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x)) 2
    rw [abs_neg, abs_two] at this
    exact this
  · rw [abs_neg]; exact r5.trans hD
  · rw [abs_neg]; exact r6.trans hD
  · show |Dyn.profF ν β x| ≤ _
    rw [e3]; exact r7.trans hD

/-! ### The cut field -/

/-- The first two `x`-derivatives of `χ(lx)(cG(lx) + k − p(x))`. -/
lemma cut_two_derivs {χ G G₁ G₂ p p₁ p₂ : ℝ → ℝ} (hχ : ContDiff ℝ 2 χ) (hG : ∀ z, HasDerivAt G (G₁ z) z)
    (hG' : ∀ z, HasDerivAt G₁ (G₂ z) z) (hp : ∀ z, HasDerivAt p (p₁ z) z)
    (hp' : ∀ z, HasDerivAt p₁ (p₂ z) z) (l c k : ℝ) :
    deriv (fun x => χ (l * x) * (c * G (l * x) + k - p x)) = (fun x =>
        l * deriv χ (l * x) * (c * G (l * x) + k - p x) + χ (l * x) * (c * (l * G₁ (l * x)) - p₁ x)) ∧
      deriv (deriv (fun x => χ (l * x) * (c * G (l * x) + k - p x))) = fun x =>
        l ^ 2 * deriv (deriv χ) (l * x) * (c * G (l * x) + k - p x) +
          2 * l * deriv χ (l * x) * (c * (l * G₁ (l * x)) - p₁ x) +
          χ (l * x) * (c * (l ^ 2 * G₂ (l * x)) - p₂ x) := by
  have dl : ∀ x, HasDerivAt (fun x => l * x) l x := fun x =>
    ((hasDerivAt_id' x).const_mul l).congr_deriv (mul_one l)
  have dχ : ∀ z, HasDerivAt χ (deriv χ z) z := fun z =>
    (hχ.differentiable (by norm_num) z).hasDerivAt
  have hχ1 : ContDiff ℝ 1 (deriv χ) := by
    have : ContDiff ℝ (1 + 1) χ := by exact_mod_cast hχ
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have dχ' : ∀ z, HasDerivAt (deriv χ) (deriv (deriv χ) z) z := fun z =>
    (hχ1.differentiable (by norm_num) z).hasDerivAt
  have cl : ∀ {f f' : ℝ → ℝ}, (∀ z, HasDerivAt f (f' z) z) → ∀ x,
      HasDerivAt (fun x => f (l * x)) (f' (l * x) * l) x := fun h x => (h (l * x)).comp x (dl x)
  have d0 : ∀ x, HasDerivAt (fun x => c * G (l * x) + k - p x) (c * (l * G₁ (l * x)) - p₁ x) x := fun x =>
    (((cl hG x).const_mul c).add_const k |>.sub (hp x)).congr_deriv (by ring)
  have d0' : ∀ x, HasDerivAt (fun x => c * (l * G₁ (l * x)) - p₁ x) (c * (l ^ 2 * G₂ (l * x)) - p₂ x) x :=
    fun x => ((((cl hG' x).const_mul l).const_mul c).sub (hp' x)).congr_deriv (by ring)
  have d1 : ∀ x, HasDerivAt (fun x => χ (l * x) * (c * G (l * x) + k - p x))
      (l * deriv χ (l * x) * (c * G (l * x) + k - p x) + χ (l * x) * (c * (l * G₁ (l * x)) - p₁ x)) x :=
    fun x => ((cl dχ x).mul (d0 x)).congr_deriv (by ring)
  have e1 := funext fun x => (d1 x).deriv
  refine ⟨e1, ?_⟩
  rw [e1]
  funext x
  refine HasDerivAt.deriv ?_
  exact ((((cl dχ' x).const_mul l).mul (d0 x)).add ((cl dχ x).mul (d0' x))).congr_deriv (by ring)

/-- A jointly continuous function with locally uniform compact support is locally uniformly bounded. -/
lemma bdd_near {I : Set ℝ} (hI : IsOpen I) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (I ×ˢ Ici 0)) {s : ℝ} (hs : s ∈ I) {X₀ : ℝ}
    (h0 : ∀ᶠ t in 𝓝 s, ∀ x, X₀ < x → g t x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 s, ∀ x, 0 ≤ x → |g t x| ≤ C := by
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, closedBall s δ ⊆ I := by
    obtain ⟨δ, h0, h1⟩ := Metric.isOpen_iff.mp hI s hs
    exact ⟨δ / 2, by linarith, (closedBall_subset_ball (by linarith)).trans h1⟩
  have hK : IsCompact (closedBall s δ ×ˢ Icc (0 : ℝ) (max X₀ 0)) :=
    (isCompact_closedBall s δ).prod isCompact_Icc
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (hg.mono (prod_mono h1 fun x hx => hx.1))
  refine ⟨|A|, abs_nonneg A, ?_⟩
  filter_upwards [h0, closedBall_mem_nhds s hδ] with t q1 q2 x hx
  rcases le_or_gt x X₀ with h | h
  · exact (hA (t, x) ⟨q2, hx, h.trans (le_max_left _ _)⟩).trans (le_abs_self A)
  · rw [q1 x h, abs_zero]; exact abs_nonneg A

set_option maxHeartbeats 1600000 in
/-- **Joint continuity of the `x`-derivatives of the cut field** `V = χ(λx)Z`, with locally uniform compact
support. -/
theorem cut_space_cont {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∀ {F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj} {s₀ s₁ : ℝ},
      ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ → ContinuousOn (deriv y.h) (Ioo s₀ s₁) →
      (∀ t ∈ Ioo s₀ s₁, β₁ < y.β t ∧ 0 < y.K t ∧
        2 * calWdot (y.β t) ≤ pExp ρ * chartB ρ (y.β t) (y.K t)) →
      (ContinuousOn (fun p : ℝ × ℝ => deriv ((y.state p.1).cutVu ν ρ χ F) p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv ((y.state p.1).cutVu ν ρ χ F)) p.2)
          (Ioo s₀ s₁ ×ˢ Ici 0)) ∧
      (ContinuousOn (fun p : ℝ × ℝ => deriv ((y.state p.1).cutVv ν ρ χ T) p.2) (Ioo s₀ s₁ ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => deriv (deriv ((y.state p.1).cutVv ν ρ χ T)) p.2)
          (Ioo s₀ s₁ ×ˢ Ici 0)) := by
  obtain ⟨β₁, hβ₁, h1⟩ := chart_scalars_C1 hν hρ
  obtain ⟨β₂, hf, hf', hw, hw'⟩ := profile_joint hν
  obtain ⟨β₃, h3⟩ := profile_derivs
  obtain ⟨β₄, ⟨hA, hM, -⟩, -⟩ := scale_locally_bounded hν
  refine ⟨max (max β₁ β₂) (max β₃ β₄), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ hχ F₀ T₀ τmax F T y s₀ s₁ hctx hdh H
  have B : ∀ t ∈ Ioo s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t) ∧ β₃ < y.β t ∧ β₄ < y.β t := fun t ht => by
    have := (H t ht).1
    simp only [max_lt_iff] at this
    exact this
  obtain ⟨-, -, -, cl, ca, -, hd⟩ := h1 hctx hdh fun t ht => ⟨(B t ht).1.1, (H t ht).2⟩
  have sub := Ioo_subset_Icc_self (a := s₀) (b := s₁)
  obtain ⟨S, hS⟩ : ∃ S, S = Ioo s₀ s₁ ×ˢ Ici (0 : ℝ) := ⟨_, rfl⟩
  have fstS : MapsTo (Prod.fst : ℝ × ℝ → ℝ) S (Ioo s₀ s₁) := by rw [hS]; exact mapsFst _
  have tm : ∀ {r : ℝ → ℝ}, ContinuousOn r (Ioo s₀ s₁) → ContinuousOn (fun p : ℝ × ℝ => r p.1) S :=
    fun h => h.comp continuousOn_fst fstS
  have cβ := hctx.cont_β.mono sub
  have cq : ContinuousOn (fun t => (y.state t).q) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).1.continuousAt.continuousWithinAt
  have cΘ : ContinuousOn (fun t => (y.state t).Theta ρ) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).2.2.1.continuousAt.continuousWithinAt
  have cW : ContinuousOn (fun t => (y.state t).Wh) (Ioo s₀ s₁) := fun t ht =>
    (hd t ht).2.2.2.1.continuousAt.continuousWithinAt
  have cμ : ContinuousOn (fun t => refMu ν (y.β t)) (Ioo s₀ s₁) :=
    hM.continuousOn.comp cβ fun t ht => (B t ht).2.2.le
  have cX : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).lam ρ * p.2) S := (tm cl).mul continuousOn_snd
  -- profile functions
  have pr : ∀ {g : ℝ → ℝ → ℝ}, JointC1 β₂ g → ContinuousOn (fun p : ℝ × ℝ => g (y.β p.1) p.2) S := by
    intro g hg
    refine hg.1.comp ((tm cβ).prodMk continuousOn_snd) fun p hp => ?_
    rw [hS] at hp
    exact ⟨(B p.1 hp.1).1.2, hp.2⟩
  have cf := pr hf
  have cf' := pr hf'
  have cw := pr hw
  have cw' := pr hw'
  have cf2 : ContinuousOn (fun p : ℝ × ℝ => SteadyProfile.f2 (refA ν (y.β p.1)) (refMu ν (y.β p.1)) ν
      (Dyn.profF ν (y.β p.1)) (Dyn.profF' ν (y.β p.1)) (Dyn.profW ν (y.β p.1)) p.2) S := by
    unfold SteadyProfile.f2
    exact ((((tm ca).mul continuousOn_snd).mul cf').sub
      (((tm cμ).sub (Real.continuous_exp.comp_continuousOn cw)).mul cf)).div_const _
  have cw2 : ContinuousOn (fun p : ℝ × ℝ => SteadyProfile.w2 (refA ν (y.β p.1)) ν
      (Dyn.profF ν (y.β p.1)) (Dyn.profW ν (y.β p.1)) (Dyn.profW' ν (y.β p.1)) p.2) S := by
    unfold SteadyProfile.w2
    exact ((((tm ca).mul continuousOn_snd).mul cw').sub
      ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn cw)).mul cf)).add
      (continuousOn_const.mul (tm ca))
  -- the cutoff
  have cχ : ContDiff ℝ 2 χ := by exact_mod_cast contDiff_infty.mp hχ.1 2
  have cχ1 : ContDiff ℝ 1 (deriv χ) := by
    have : ContDiff ℝ (1 + 1) χ := by exact_mod_cast cχ
    exact (contDiff_succ_iff_deriv.mp this).2.2
  have x0 : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) S :=
    cχ.continuous.comp_continuousOn cX
  have x1 : ContinuousOn (fun p : ℝ × ℝ => deriv χ ((y.state p.1).lam ρ * p.2)) S :=
    cχ1.continuous.comp_continuousOn cX
  have x2 : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv χ) ((y.state p.1).lam ρ * p.2)) S :=
    (cχ1.continuous_deriv le_rfl).comp_continuousOn cX
  -- the solution
  have hτm : ∀ t ∈ Ioo s₀ s₁, y.τ t ∈ Ioo 0 τmax := fun t ht =>
    ⟨tau_pos hctx t ⟨ht.1, ht.2.le⟩, (hctx.τ_mem t (sub ht)).2⟩
  have cτX : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2)) S :=
    (tm (hctx.cont_τ.mono sub)).prodMk cX
  have sol := hctx.sol
  have so : ∀ {G : ℝ → ℝ → ℝ}, ContinuousOn (Function.uncurry G) (Ioo 0 τmax ×ˢ univ) →
      ContinuousOn (fun p : ℝ × ℝ => G (y.τ p.1) ((y.state p.1).lam ρ * p.2)) S := fun hG =>
    hG.comp cτX fun p hp => by rw [hS] at hp; exact ⟨hτm p.1 hp.1, mem_univ _⟩
  have sm : ∀ {G : ℝ → ℝ → ℝ}, (∀ τ ∈ Ioo 0 τmax, ContDiff ℝ 2 (G τ)) → ∀ t ∈ Ioo s₀ s₁, ∀ z,
      HasDerivAt (G (y.τ t)) (dSpace G (y.τ t) z) z ∧
        HasDerivAt (dSpace G (y.τ t)) (dSpace2 G (y.τ t) z) z := by
    intro G hG t ht z
    have h2 := hG _ (hτm t ht)
    have h2' : ContDiff ℝ 1 (deriv (G (y.τ t))) := by
      have : ContDiff ℝ (1 + 1) (G (y.τ t)) := by exact_mod_cast h2
      exact (contDiff_succ_iff_deriv.mp this).2.2
    exact ⟨(h2.differentiable (by norm_num) z).hasDerivAt, (h2'.differentiable (by norm_num) z).hasDerivAt⟩
  have g0 := so (sol.cont_F.mono (prod_mono Ioo_subset_Ico_self Subset.rfl))
  have g1 := so sol.contDeriv_F.2.1
  have g2 := so sol.contDeriv_F.2.2
  have t0 := so (sol.cont_T.mono (prod_mono Ioo_subset_Ico_self Subset.rfl))
  have t1 := so sol.contDeriv_T.2.1
  have t2 := so sol.contDeriv_T.2.2
  have eU : ∀ t ∈ Ioo s₀ s₁, (y.state t).cutVu ν ρ χ F = fun x => χ ((y.state t).lam ρ * x) *
      ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) + 0 - Dyn.profF ν (y.β t) x) := by
    intro t _; funext x
    show χ ((y.state t).lam ρ * x) * ((y.state t).q * ν * F (y.τ t) ((y.state t).lam ρ * x) -
      Dyn.profF ν (y.β t) x) = _
    rw [add_zero]
  have eV : ∀ t ∈ Ioo s₀ s₁, (y.state t).cutVv ν ρ χ T = fun x => χ ((y.state t).lam ρ * x) *
      ((y.state t).q * T (y.τ t) ((y.state t).lam ρ * x) +
        ((y.state t).Wh - (y.state t).q * (y.state t).Theta ρ) - Dyn.profW ν (y.β t) x) := by
    intro t _; funext x
    show χ ((y.state t).lam ρ * x) * ((y.state t).q * (T (y.τ t) ((y.state t).lam ρ * x) -
      (y.state t).Theta ρ) - Dyn.profW ν (y.β t) x + (y.state t).Wh) = _
    ring
  have dU : ∀ t ∈ Ioo s₀ s₁, _ := fun t ht =>
    cut_two_derivs cχ (fun z => (sm sol.contDiffSpace_F t ht z).1) (fun z => (sm sol.contDiffSpace_F t ht z).2)
      (fun z => (h3 (y.β t) (B t ht).2.1.le ν hν z).1) (fun z => (h3 (y.β t) (B t ht).2.1.le ν hν z).2.1)
      ((y.state t).lam ρ) ((y.state t).q * ν) 0
  have dV : ∀ t ∈ Ioo s₀ s₁, _ := fun t ht =>
    cut_two_derivs cχ (fun z => (sm sol.contDiffSpace_T t ht z).1) (fun z => (sm sol.contDiffSpace_T t ht z).2)
      (fun z => (h3 (y.β t) (B t ht).2.1.le ν hν z).2.2.1)
      (fun z => (h3 (y.β t) (B t ht).2.1.le ν hν z).2.2.2)
      ((y.state t).lam ρ) ((y.state t).q) ((y.state t).Wh - (y.state t).q * (y.state t).Theta ρ)
  have cl' := tm cl
  have cqν : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).q * ν) S := (tm cq).mul continuousOn_const
  have ck : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).Wh - (y.state p.1).q * (y.state p.1).Theta ρ) S :=
    (tm cW).sub ((tm cq).mul (tm cΘ))
  rw [← hS]
  have hmem : ∀ p ∈ S, p.1 ∈ Ioo s₀ s₁ := fun p hp => fstS hp
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · refine ContinuousOn.congr (((cl'.mul x1).mul (((cqν.mul g0).add (continuousOn_const (c := (0 : ℝ)))).sub
      cf)).add (x0.mul ((cqν.mul (cl'.mul g1)).sub cf'))) fun p hp => ?_
    have := congrFun (dU p.1 (hmem p hp)).1 p.2
    rw [← eU p.1 (hmem p hp)] at this
    exact this
  · refine ContinuousOn.congr ((((((cl'.pow 2).mul x2).mul (((cqν.mul g0).add
      (continuousOn_const (c := (0 : ℝ)))).sub cf)).add ((((continuousOn_const (c := (2 : ℝ))).mul cl').mul x1).mul
      ((cqν.mul (cl'.mul g1)).sub cf'))).add (x0.mul ((cqν.mul ((cl'.pow 2).mul g2)).sub cf2))))
      fun p hp => ?_
    have := congrFun (dU p.1 (hmem p hp)).2 p.2
    rw [← eU p.1 (hmem p hp)] at this
    exact this
  · refine ContinuousOn.congr (((cl'.mul x1).mul ((((tm cq).mul t0).add ck).sub cw)).add
      (x0.mul (((tm cq).mul (cl'.mul t1)).sub cw'))) fun p hp => ?_
    have := congrFun (dV p.1 (hmem p hp)).1 p.2
    rw [← eV p.1 (hmem p hp)] at this
    exact this
  · refine ContinuousOn.congr ((((((cl'.pow 2).mul x2).mul ((((tm cq).mul t0).add ck).sub cw)).add
      ((((continuousOn_const (c := (2 : ℝ))).mul cl').mul x1).mul (((tm cq).mul (cl'.mul t1)).sub cw'))).add
      (x0.mul (((tm cq).mul ((cl'.pow 2).mul t2)).sub cw2)))) fun p hp => ?_
    have := congrFun (dV p.1 (hmem p hp)).2 p.2
    rw [← eV p.1 (hmem p hp)] at this
    exact this

/-! ### The augmented field -/

set_option maxHeartbeats 1600000 in
/-- **A common envelope of `U`, `U_x`, `U_xx`, `U_t` near every interior time**, `U = V + bF_a`. -/
theorem aug_env {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ} {y : ChartTraj}
      {s₀ s₁ : ℝ}, ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y s₀ s₁ → ∀ s ∈ Ioo s₀ s₁, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ t in 𝓝 s, ∃ u₁ u₂ v₁ v₂ : ℝ → ℝ, ClassicalNeumann ((y.state t).augUu ν ρ χ F) u₁ u₂ ∧
        ClassicalNeumann ((y.state t).augUv ν ρ χ T) v₁ v₂ ∧ ∀ x, 0 ≤ x →
          (|(y.state t).augUu ν ρ χ F x| ≤ C * (1 + x) ^ 4 ∧ |u₁ x| ≤ C * (1 + x) ^ 4 ∧
            |u₂ x| ≤ C * (1 + x) ^ 4) ∧
          (|(y.state t).augUv ν ρ χ T x| ≤ C * (1 + x) ^ 4 ∧ |v₁ x| ≤ C * (1 + x) ^ 4 ∧
            |v₂ x| ≤ C * (1 + x) ^ 4) ∧
          |deriv (fun r => (y.state r).augUu ν ρ χ F x) t| ≤ C * (1 + x) ^ 4 ∧
          |deriv (fun r => (y.state r).augUv ν ρ χ T x) t| ≤ C * (1 + x) ^ 4 := by
  obtain ⟨β₁, hβ₁, h1⟩ := cut_field_JC1 hν hρ
  obtain ⟨β₂, -, h2⟩ := chart_scalars_C1 hν hρ
  obtain ⟨β₃, h3⟩ := Fa_env hν
  obtain ⟨β₄, -, h4⟩ := cut_space_cont hν hρ
  obtain ⟨β₅, h5⟩ := cut_classical
  obtain ⟨CF, β₆, -, -, c2, c3, -⟩ := scaling_column_C1 hν
  refine ⟨max (max β₁ (max β₂ β₃)) (max β₄ (max β₅ β₆)),
    lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₀ s₁ H s hs
  have B : ∀ t ∈ Ioo s₀ s₁, (β₁ < y.β t ∧ β₂ < y.β t ∧ β₃ < y.β t) ∧ β₄ < y.β t ∧ β₅ < y.β t ∧
      β₆ < y.β t := fun t ht => by
    have := (H.large t ht).1
    simp only [max_lt_iff] at this
    exact this
  obtain ⟨Vu, Vv, jU, jV, hsupp⟩ := h1 H.cut H.ctx H.dh fun t ht => ⟨(B t ht).1.1, (H.large t ht).2⟩
  obtain ⟨cE, -, -, -, -, -, hd⟩ := h2 H.ctx H.dh fun t ht => ⟨(B t ht).1.2.1, (H.large t ht).2⟩
  obtain ⟨⟨cU1, cU2⟩, cV1, cV2⟩ := h4 H.cut H.ctx H.dh fun t ht => ⟨(B t ht).2.1, (H.large t ht).2⟩
  have cβ := H.ctx.cont_β.mono (Ioo_subset_Icc_self (a := s₀) (b := s₁))
  have hnb : Ioo s₀ s₁ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  obtain ⟨X₀, hX₀⟩ := hsupp s hs
  -- the derivatives vanish beyond the support
  have far : ∀ {g : ℝ → ℝ}, (∀ x, X₀ < x → g x = 0) → ∀ x, X₀ < x → deriv g x = 0 ∧ deriv (deriv g) x = 0 := by
    intro g hg x hx
    have h0 : ∀ z, X₀ < z → deriv g z = 0 := fun z hz => by
      have : g =ᶠ[𝓝 z] fun _ => 0 := by filter_upwards [lt_mem_nhds hz] with r hr; exact hg r hr
      rw [this.deriv_eq, deriv_const]
    have : deriv g =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [lt_mem_nhds hx] with r hr; exact h0 r hr
    exact ⟨h0 x hx, by rw [this.deriv_eq, deriv_const]⟩
  obtain ⟨a1, a1', A1⟩ := bdd_near isOpen_Ioo jU.cont hs (hX₀.mono fun t ht x hx => (ht x hx).1.1)
  obtain ⟨a2, a2', A2⟩ := bdd_near isOpen_Ioo jU.contD hs (hX₀.mono fun t ht x hx => (ht x hx).1.2)
  obtain ⟨a3, a3', A3⟩ := bdd_near isOpen_Ioo jV.cont hs (hX₀.mono fun t ht x hx => (ht x hx).2.1)
  obtain ⟨a4, a4', A4⟩ := bdd_near isOpen_Ioo jV.contD hs (hX₀.mono fun t ht x hx => (ht x hx).2.2)
  obtain ⟨a5, a5', A5⟩ := bdd_near (g := fun t x => deriv ((y.state t).cutVu ν ρ χ F) x) isOpen_Ioo cU1 hs
    (hX₀.mono fun t ht x hx => (far (fun z hz => (ht z hz).1.1) x hx).1)
  obtain ⟨a6, a6', A6⟩ := bdd_near (g := fun t x => deriv (deriv ((y.state t).cutVu ν ρ χ F)) x)
    isOpen_Ioo cU2 hs (hX₀.mono fun t ht x hx => (far (fun z hz => (ht z hz).1.1) x hx).2)
  obtain ⟨a7, a7', A7⟩ := bdd_near (g := fun t x => deriv ((y.state t).cutVv ν ρ χ T) x) isOpen_Ioo cV1 hs
    (hX₀.mono fun t ht x hx => (far (fun z hz => (ht z hz).2.1) x hx).1)
  obtain ⟨a8, a8', A8⟩ := bdd_near (g := fun t x => deriv (deriv ((y.state t).cutVv ν ρ χ T)) x)
    isOpen_Ioo cV2 hs (hX₀.mono fun t ht x hx => (far (fun z hz => (ht z hz).2.1) x hx).2)
  -- the scaling column
  obtain ⟨Cf, hCf, hF⟩ := h3 (y.β s) (B s hs).1.2.2
  have hF' := (H.contβ hs).eventually hF
  have jFU := JC1.param c2 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul cE)
    fun t ht => (B t ht).2.2.2
  have jFV := JC1.param c3 (I := Ioo s₀ s₁) (fun t ht => (hd t ht).2.2.2.2.2) (cβ.mul cE)
    fun t ht => (B t ht).2.2.2
  -- the scalars
  have bdd : ∀ {g : ℝ → ℝ}, ContinuousAt g s → ∀ᶠ t in 𝓝 s, |g t| ≤ |g s| + 1 := fun hg => by
    filter_upwards [hg.abs.eventually (gt_mem_nhds (show |_| < |_| + 1 by linarith))] with β hβ
    exact hβ.le
  have cb : ContinuousAt (fun t => (y.state t).b) s := (hd s hs).2.2.2.2.1.continuousAt
  have ce : ContinuousAt (fun t => (y.state t).speedE ν ρ) s := cE.continuousAt hnb
  have cA : ContinuousAt (fun t => (y.state t).A * deriv y.h t) s := by
    refine ContinuousAt.mul ?_ (H.dh.continuousAt hnb)
    have ch : ContinuousAt y.h s := (H.ctx.dh s hs).continuousAt
    exact (Real.continuous_exp.continuousAt).comp (continuousAt_const.mul ch)
  obtain ⟨Bb, hBb⟩ : ∃ z, z = |(y.state s).b| + 1 := ⟨_, rfl⟩
  obtain ⟨Be, hBe⟩ : ∃ z, z = |(y.state s).speedE ν ρ| + 1 := ⟨_, rfl⟩
  obtain ⟨BA, hBA⟩ : ∃ z, z = |(y.state s).A * deriv y.h s| + 1 := ⟨_, rfl⟩
  have hBb0 : 0 ≤ Bb := by rw [hBb]; positivity
  have hBe0 : 0 ≤ Be := by rw [hBe]; positivity
  have hBA0 : 0 ≤ BA := by rw [hBA]; positivity
  have hCf0 : 0 ≤ Cf := by linarith
  obtain ⟨C, hC⟩ : ∃ C, C = (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8) + (Bb + BA + Bb * Be) * Cf := ⟨_, rfl⟩
  have z1 : 0 ≤ Bb * Cf := by positivity
  have z2 : 0 ≤ BA * Cf := by positivity
  have z3 : 0 ≤ Bb * Be * Cf := by positivity
  refine ⟨C, by rw [hC]; positivity, ?_⟩
  filter_upwards [hnb, A1, A2, A3, A4, A5, A6, A7, A8, hF', bdd cb, bdd ce, bdd cA] with t ht r1 r2 r3 r4 r5
    r6 r7 r8 hFt rb re rA
  rw [← hBb] at rb
  rw [← hBe] at re
  rw [← hBA] at rA
  obtain ⟨u₁, u₂, v₁, v₂, k1, k2, k⟩ := hFt
  obtain ⟨m1, m2⟩ := h5 ν hν H.cut H.ctx t ht (B t ht).2.2.1.le
  refine ⟨_, _, _, _, ClassicalNeumann.add_mul m1 k1 (y.state t).b,
    ClassicalNeumann.add_mul m2 k2 (y.state t).b, fun x hx => ?_⟩
  obtain ⟨⟨p1, p2, p3⟩, ⟨p4, p5, p6⟩, ⟨p7, p8⟩, -⟩ := k x hx
  have hx4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
  -- a term of the cut field plus `b` times a term of the column
  have two : ∀ {V G a : ℝ}, |V| ≤ a → 0 ≤ a → |G| ≤ Cf * (1 + x) ^ 4 →
      a ≤ a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 → |V + (y.state t).b * G| ≤ C * (1 + x) ^ 4 := by
    intro V G a hV ha hG hle
    have q1 := abs_add_le V ((y.state t).b * G)
    have q2 := amul rb hG
    have q3 : a * 1 ≤ a * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left hx4 ha
    calc _ ≤ a * (1 + x) ^ 4 + Bb * (Cf * (1 + x) ^ 4) := by linarith
      _ = (a + Bb * Cf) * (1 + x) ^ 4 := by ring
      _ ≤ C * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right (by
          rw [hC, add_mul, add_mul]; linarith) (by positivity)
  have three : ∀ {V G Gd a : ℝ}, |V| ≤ a → 0 ≤ a → |G| ≤ Cf * (1 + x) ^ 4 → |Gd| ≤ Cf * (1 + x) ^ 4 →
      a ≤ a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 →
      |(V + (y.state t).A * deriv y.h t * G) + ((y.state t).b * (y.state t).speedE ν ρ) * Gd| ≤
        C * (1 + x) ^ 4 := by
    intro V G Gd a hV ha hG hGd hle
    have q1 := abs_add_le (V + (y.state t).A * deriv y.h t * G)
      (((y.state t).b * (y.state t).speedE ν ρ) * Gd)
    have q1' := abs_add_le V ((y.state t).A * deriv y.h t * G)
    have q2 := amul rA hG
    have q2' := amul (amul rb re) hGd
    have q3 : a * 1 ≤ a * (1 + x) ^ 4 := mul_le_mul_of_nonneg_left hx4 ha
    calc _ ≤ a * (1 + x) ^ 4 + BA * (Cf * (1 + x) ^ 4) + Bb * Be * (Cf * (1 + x) ^ 4) := by linarith
      _ = (a + BA * Cf + Bb * Be * Cf) * (1 + x) ^ 4 := by ring
      _ ≤ C * (1 + x) ^ 4 := mul_le_mul_of_nonneg_right (by
          rw [hC, add_mul, add_mul]; linarith) (by positivity)
  have db := (hd t ht).2.2.2.2.1
  have pU : HasDerivAt (fun r => (y.state r).augUu ν ρ χ F x)
      ((Vu t x + (y.state t).A * deriv y.h t * refFaU ν (y.β t) x) +
        ((y.state t).b * (y.state t).speedE ν ρ) * refFaDotU ν (y.β t) x) t := by
    refine ((jU.der t ht x hx).add (db.mul (jFU.der t ht x hx))).congr_deriv ?_
    show _ = _ + ((y.state t).b * (y.state t).speedE ν ρ) * (y.β t * deriv (fun β' => refFaU ν β' x) (y.β t))
    ring
  have pV : HasDerivAt (fun r => (y.state r).augUv ν ρ χ T x)
      ((Vv t x + (y.state t).A * deriv y.h t * refFaV ν (y.β t) x) +
        ((y.state t).b * (y.state t).speedE ν ρ) * refFaDotV ν (y.β t) x) t := by
    refine ((jV.der t ht x hx).add (db.mul (jFV.der t ht x hx))).congr_deriv ?_
    show _ = _ + ((y.state t).b * (y.state t).speedE ν ρ) * (y.β t * deriv (fun β' => refFaV ν β' x) (y.β t))
    ring
  refine ⟨⟨two (r1 x hx) a1' p1 (by linarith), two (r5 x hx) a5' p2 (by linarith),
    two (r6 x hx) a6' p3 (by linarith)⟩, ⟨two (r3 x hx) a3' p4 (by linarith),
    two (r7 x hx) a7' p5 (by linarith), two (r8 x hx) a8' p6 (by linarith)⟩, ?_, ?_⟩
  · rw [pU.deriv]; exact three (r2 x hx) a2' p1 p7 (by linarith)
  · rw [pV.deriv]; exact three (r4 x hx) a4' p4 p8 (by linarith)

end ThermoBlowup.Exact
