/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# The physical flow: Lemma `rc9:physical`

* `DuhamelHyp.bound_of_data`, `stab_step`, `stability_const`: Lipschitz dependence of classical
  solutions on their data in the sup norm, with a constant depending only on a bound for the two
  solutions and on the length of the time interval.
* `IsMaxSol.lsc`: lower semicontinuity of the maximal existence time, with the Lipschitz estimate
  up to any earlier time.
* `maxSol_param`: for data depending continuously (in the sup norm) on a parameter, the set
  `{(τ, θ) : τ < τ*(θ)}` is open, the solutions converge uniformly on `[0, τ'] × ℝ`, and
  `(τ, X, θ) ↦ (F, T)` is continuous.
* `physical_flow`: existence, uniqueness, `0 ≤ F ≤ ‖F₀‖∞`, `T ≥ 0`, evenness for even data, and
  the blowup alternative for the temperature.
-/
import ThermoBlowup.NeumannExist

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-- **The Duhamel bound with data**: if `|u(0, ·)| ≤ A` and `|f| ≤ K`, then
`|u(t, x)| ≤ A + K t`. -/
theorem DuhamelHyp.bound_of_data {d t₁ M Mf A K : ℝ} {u f : ℝ → ℝ → ℝ}
    (H : DuhamelHyp d t₁ M Mf u f) (h0 : ∀ y, |u 0 y| ≤ A)
    (hK : ∀ s ∈ Ioo 0 t₁, ∀ y, |f s y| ≤ K) {t : ℝ} (ht0 : 0 < t) (ht : t ≤ t₁) (x : ℝ) :
    |u t x| ≤ A + K * t := by
  rw [duhamel_representation H ht0 ht x]
  have h1 : |∫ y, heatKernel (d * t) (x - y) * u 0 y| ≤ A :=
    abs_heatConv_le (mul_pos H.pos_d ht0)
      (DuhamelHyp.slice H.cont (⟨le_rfl, le_trans ht0.le ht⟩ : (0 : ℝ) ∈ Icc 0 t₁)).aestronglyMeasurable
      h0 x
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := K)
    (f := fun s => ∫ y, heatKernel (d * (t - s)) (x - y) * f s y) (fun s hs => by
      rw [uIoc_of_le ht0.le] at hs
      rw [Real.norm_eq_abs]
      rcases hs.2.lt_or_eq with h | h
      · have hs1 : s ∈ Ioo 0 t₁ := ⟨hs.1, lt_of_lt_of_le h ht⟩
        exact abs_heatConv_le (mul_pos H.pos_d (by linarith))
          (DuhamelHyp.slice H.fcont hs1).aestronglyMeasurable (hK s hs1) x
      · have hK0 : 0 ≤ K := le_trans (abs_nonneg _)
          (hK (t / 2) ⟨by linarith, by linarith⟩ 0)
        simp only [h, sub_self, mul_zero, heatKernel_zero_time, zero_mul, integral_zero,
          abs_zero]
        exact hK0)
  rw [sub_zero, abs_of_pos ht0, Real.norm_eq_abs] at hb
  calc _ ≤ |∫ y, heatKernel (d * t) (x - y) * u 0 y| +
        |∫ s in (0 : ℝ)..t, ∫ y, heatKernel (d * (t - s)) (x - y) * f s y| := abs_add_le _ _
    _ ≤ A + K * t := add_le_add h1 hb

section Stability

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ F₀' T₀' : ℝ → ℝ} {τ₁ τ₂ : ℝ} {F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ}

/-- **One stability step.** If two classical solutions differ by at most `δ` at time `a`, they
differ by at most `4δ` on `[a, min (a + h) τ']`, where `h = 1/(4L)` and `L` bounds the Lipschitz
constant of the reaction on `[0, τ']`. -/
theorem stab_step (h₁ : IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁)
    (h₂ : IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂) (hν : 0 < ν) (hgc : Continuous g)
    {τ' L : ℝ} (hτ'1 : τ' < τ₁) (hτ'2 : τ' < τ₂) (hL : 0 < L)
    (hreact : ∀ s ∈ Icc 0 τ', ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤
      L * (|F₁ s Y - F₂ s Y| + |T₁ s Y - T₂ s Y|))
    (hM : ∃ M, ∀ s ∈ Icc 0 τ', ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M)
    {a δ : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ')
    (hdata : ∀ X, |F₁ a X - F₂ a X| ≤ δ ∧ |T₁ a X - T₂ a X| ≤ δ) :
    ∀ s ∈ Icc a (min (a + 1 / (4 * L)) τ'), ∀ X,
      |F₁ s X - F₂ s X| ≤ 4 * δ ∧ |T₁ s X - T₂ s X| ≤ 4 * δ := by
  obtain ⟨M, hM⟩ := hM
  set h := 1 / (4 * L) with hh
  have hh0 : 0 < h := by positivity
  set b := min (a + h) τ' with hb
  have hab : a ≤ b := le_min (by linarith) haτ
  have hbτ : b ≤ τ' := min_le_right _ _
  have hba : b - a ≤ h := by have := min_le_left (a + h) τ'; linarith
  set S : Set ℝ := {v | ∃ s ∈ Icc a b, ∃ X, v = |F₁ s X - F₂ s X| + |T₁ s X - T₂ s X|} with hS
  have hSbdd : BddAbove S := by
    refine ⟨4 * M, fun v hv => ?_⟩
    obtain ⟨s, hs, X, rfl⟩ := hv
    have hs' : s ∈ Icc 0 τ' := ⟨le_trans ha0 hs.1, le_trans hs.2 hbτ⟩
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs' X
    have := abs_sub (F₁ s X) (F₂ s X)
    have := abs_sub (T₁ s X) (T₂ s X)
    linarith
  have hSne : S.Nonempty := ⟨_, a, ⟨le_rfl, hab⟩, 0, rfl⟩
  set m := sSup S with hm
  have hle : ∀ s ∈ Icc a b, ∀ X, |F₁ s X - F₂ s X| + |T₁ s X - T₂ s X| ≤ m :=
    fun s hs X => le_csSup hSbdd ⟨s, hs, X, rfl⟩
  have hm0 : 0 ≤ m := le_trans (by positivity) (hle a ⟨le_rfl, hab⟩ 0)
  -- the Duhamel bounds on `(a, b]`
  have hbound : ∀ t ∈ Ioc a b, ∀ X, |T₁ t X - T₂ t X| ≤ δ + L * m * (t - a) ∧
      |F₁ t X - F₂ t X| ≤ δ + L * m * (t - a) := by
    intro t ht X
    have ht1 : t < τ₁ := lt_of_le_of_lt (le_trans ht.2 hbτ) hτ'1
    have ht2 : t < τ₂ := lt_of_le_of_lt (le_trans ht.2 hbτ) hτ'2
    have hreact' : ∀ s ∈ Ioo 0 (t - a), ∀ Y,
        |F₁ (a + s) Y * g (T₁ (a + s) Y) - F₂ (a + s) Y * g (T₂ (a + s) Y)| ≤ L * m := by
      intro s hs Y
      exact le_trans (hreact (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2, hbτ]⟩ Y)
        (mul_le_mul_of_nonneg_left
          (hle (a + s) ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩ Y) hL.le)
    constructor
    · obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_T hgc ha0 ht.1 ht1
      obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_T hgc ha0 ht.1 ht2
      have Hd := Ha.sub Hb
      have hres := Hd.bound_of_data (A := δ) (K := L * m)
        (fun y => by
          show |T₁ (a + 0) y - T₂ (a + 0) y| ≤ δ
          rw [add_zero]; exact (hdata y).2)
        (fun s hs Y => hreact' s hs Y) (by linarith [ht.1] : 0 < t - a) le_rfl X
      simp only [add_sub_cancel] at hres
      exact hres
    · obtain ⟨Ma, Mfa, Ha⟩ := h₁.duhamelHyp_F hν hgc ha0 ht.1 ht1
      obtain ⟨Mb, Mfb, Hb⟩ := h₂.duhamelHyp_F hν hgc ha0 ht.1 ht2
      have Hd := Ha.sub Hb
      have hres := Hd.bound_of_data (A := δ) (K := L * m)
        (fun y => by
          show |F₁ (a + 0) y - F₂ (a + 0) y| ≤ δ
          rw [add_zero]; exact (hdata y).1)
        (fun s hs Y => by
          have := hreact' s hs Y
          rw [show -(F₁ (a + s) Y * g (T₁ (a + s) Y)) - -(F₂ (a + s) Y * g (T₂ (a + s) Y)) =
            -(F₁ (a + s) Y * g (T₁ (a + s) Y) - F₂ (a + s) Y * g (T₂ (a + s) Y)) by ring,
            abs_neg]
          exact this)
        (by linarith [ht.1] : 0 < t - a) le_rfl X
      simp only [add_sub_cancel] at hres
      exact hres
  -- hence `m ≤ 2δ + m/2`
  have hmhalf : m ≤ 2 * δ + m / 2 := by
    refine csSup_le hSne fun v hv => ?_
    obtain ⟨s, hs, X, rfl⟩ := hv
    rcases hs.1.lt_or_eq with hlt | heq
    · obtain ⟨b1, b2⟩ := hbound s ⟨hlt, hs.2⟩ X
      have h3 : L * m * (s - a) ≤ L * m * h :=
        mul_le_mul_of_nonneg_left (by linarith [hs.2]) (by positivity)
      have h4 : L * m * h = m / 4 := by rw [hh]; field_simp
      linarith
    · rw [← heq]
      obtain ⟨d1, d2⟩ := hdata X
      linarith
  intro s hs X
  have := hle s hs X
  exact ⟨by linarith [abs_nonneg (T₁ s X - T₂ s X)], by linarith [abs_nonneg (F₁ s X - F₂ s X)]⟩

/-- **Lipschitz dependence on the data.** For a `C¹` rate, a bound `M` and a time `τ'` there is
a constant `C ≥ 1` such that any two classical solutions bounded by `M` on `[0, t]`, `t ≤ τ'`,
whose data differ by at most `δ`, differ by at most `Cδ` on `[0, t]`. -/
theorem stability_const (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (M τ' : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ τ' → ∀ (F₀ T₀ F₀' T₀' : ℝ → ℝ) (τ₁ τ₂ : ℝ)
      (F₁ T₁ F₂ T₂ : ℝ → ℝ → ℝ),
      IsClassicalSolution ν g F₀ T₀ τ₁ F₁ T₁ → IsClassicalSolution ν g F₀' T₀' τ₂ F₂ T₂ →
      t < τ₁ → t < τ₂ →
      (∀ s ∈ Icc 0 t, ∀ X, |F₁ s X| ≤ M ∧ |T₁ s X| ≤ M ∧ |F₂ s X| ≤ M ∧ |T₂ s X| ≤ M) →
      ∀ δ : ℝ, (∀ X, |F₀ X - F₀' X| ≤ δ ∧ |T₀ X - T₀' X| ≤ δ) →
      ∀ s ∈ Icc 0 t, ∀ X, |F₁ s X - F₂ s X| ≤ C * δ ∧ |T₁ s X - T₂ s X| ≤ C * δ := by
  have hgc := hg.continuous
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hgc M
  obtain ⟨Lg, hLg0, hLg⟩ := lipschitz_on_Icc_of_contDiff hg M
  set L := G + |M| * Lg + 1 with hL
  have hL0 : 0 < L := by positivity
  set h := 1 / (4 * L) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (τ' / h)
  refine ⟨4 ^ N, one_le_pow₀ (by norm_num), ?_⟩
  intro t ht0 htτ F₀ T₀ F₀' T₀' τ₁ τ₂ F₁ T₁ F₂ T₂ h₁ h₂ ht1 ht2 hM δ hδ
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hδ 0).1
  -- the reaction is Lipschitz on `[0, t]`
  have hreact : ∀ s ∈ Icc 0 t, ∀ Y, |F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y)| ≤
      L * (|F₁ s Y - F₂ s Y| + |T₁ s Y - T₂ s Y|) := by
    intro s hs Y
    obtain ⟨m1, m2, m3, m4⟩ := hM s hs Y
    have e : F₁ s Y * g (T₁ s Y) - F₂ s Y * g (T₂ s Y) =
        (F₁ s Y - F₂ s Y) * g (T₁ s Y) + F₂ s Y * (g (T₁ s Y) - g (T₂ s Y)) := by ring
    rw [e]
    have k1 : |(F₁ s Y - F₂ s Y) * g (T₁ s Y)| ≤ |F₁ s Y - F₂ s Y| * G := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hG _ m2) (abs_nonneg _)
    have k2 : |F₂ s Y * (g (T₁ s Y) - g (T₂ s Y))| ≤ |M| * (Lg * |T₁ s Y - T₂ s Y|) := by
      rw [abs_mul]
      exact mul_le_mul (le_trans m3 (le_abs_self M)) (hLg _ _ m2 m4) (abs_nonneg _)
        (abs_nonneg _)
    have a1 : |F₁ s Y - F₂ s Y| * G ≤ L * |F₁ s Y - F₂ s Y| := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg M]) (abs_nonneg _)
    have a2 : |M| * (Lg * |T₁ s Y - T₂ s Y|) ≤ L * |T₁ s Y - T₂ s Y| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    calc _ ≤ |(F₁ s Y - F₂ s Y) * g (T₁ s Y)| + |F₂ s Y * (g (T₁ s Y) - g (T₂ s Y))| :=
          abs_add_le _ _
      _ ≤ L * |F₁ s Y - F₂ s Y| + L * |T₁ s Y - T₂ s Y| := by linarith
      _ = L * (|F₁ s Y - F₂ s Y| + |T₁ s Y - T₂ s Y|) := by ring
  -- induction over steps of length `h`
  have hstep : ∀ k : ℕ, ∀ s ∈ Icc 0 (min (k * h) t), ∀ X,
      |F₁ s X - F₂ s X| ≤ 4 ^ k * δ ∧ |T₁ s X - T₂ s X| ≤ 4 ^ k * δ := by
    intro k
    induction k with
    | zero =>
      intro s hs X
      have hs0 : s = 0 := by
        have h2 := hs.2
        rw [Nat.cast_zero, zero_mul, min_eq_left ht0] at h2
        linarith [hs.1]
      rw [hs0, h₁.initial_F, h₂.initial_F, h₁.initial_T, h₂.initial_T, pow_zero, one_mul]
      exact hδ X
    | succ k ih =>
      intro s hs X
      set a := min (k * h) t with ha
      have ha0 : 0 ≤ a := le_min (by positivity) ht0
      have hat : a ≤ t := min_le_right _ _
      have hdata : ∀ X, |F₁ a X - F₂ a X| ≤ 4 ^ k * δ ∧ |T₁ a X - T₂ a X| ≤ 4 ^ k * δ :=
        fun X => ih a ⟨ha0, le_rfl⟩ X
      have hpow : 4 ^ k * δ ≤ 4 ^ (k + 1) * δ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) hδ0
      by_cases hsa : s ≤ a
      · obtain ⟨b1, b2⟩ := ih s ⟨hs.1, hsa⟩ X
        exact ⟨le_trans b1 hpow, le_trans b2 hpow⟩
      · push Not at hsa
        have hs2 := hs.2
        have hst : s ≤ t := le_trans hs2 (min_le_right _ _)
        have hak : a = k * h := by
          rcases min_choice (k * h) t with h' | h'
          · rw [ha, h']
          · exfalso
            rw [ha, h'] at hsa
            linarith
        have hs' : s ∈ Icc a (min (a + 1 / (4 * L)) t) := by
          refine ⟨hsa.le, le_min ?_ hst⟩
          have := le_trans hs2 (min_le_left _ _)
          rw [hak, ← hh]
          push_cast at this
          linarith
        have := stab_step h₁ h₂ hν hgc ht1 ht2 hL0 hreact ⟨M, hM⟩ ha0 hat hdata s hs' X
        rw [pow_succ]
        constructor <;> linarith [this.1, this.2]
  intro s hs X
  have hNt : min (N * h) t = t := by
    refine min_eq_right ?_
    have := (div_lt_iff₀ hh0).mp hN
    linarith
  exact hstep N s (by rw [hNt]; exact hs) X

end Stability

/-! ### Maximal solutions: lower semicontinuity of the existence time -/

section MaxSol

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {τs : EReal} {F T : ℝ → ℝ → ℝ}

/-- A maximal solution is classical beyond every time before `τ*`. -/
lemma IsMaxSol.exists_gt (h : IsMaxSol ν g F₀ T₀ τs F T) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : (t : EReal) < τs) : ∃ t₂ : ℝ, t < t₂ ∧ IsClassicalSolution ν g F₀ T₀ t₂ F T := by
  obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp ht
  have hx : t < x := EReal.coe_lt_coe_iff.mp h1
  exact ⟨x, hx, h.sol x (by linarith) h2.le⟩

/-- **Lower semicontinuity of the existence time and Lipschitz dependence on the data.** If
`τ' < τ*`, then data within `δ < δ₀` of the given ones have a maximal solution that exists past
`τ'` and stays within `Cδ` of the given one on `[0, τ'] × ℝ`. -/
theorem IsMaxSol.lsc (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (h : IsMaxSol ν g F₀ T₀ τs F T)
    {τ' : ℝ} (hτ'0 : 0 ≤ τ') (hτ' : (τ' : EReal) < τs) :
    ∃ δ₀ > 0, ∃ C > 0, ∀ (F₀' T₀' : ℝ → ℝ) (τs' : EReal) (F' T' : ℝ → ℝ → ℝ),
      IsMaxSol ν g F₀' T₀' τs' F' T' → ∀ δ : ℝ, δ < δ₀ →
      (∀ X, |F₀' X - F₀ X| ≤ δ ∧ |T₀' X - T₀ X| ≤ δ) →
      (τ' : EReal) < τs' ∧
        ∀ s ∈ Icc 0 τ', ∀ X, |F' s X - F s X| ≤ C * δ ∧ |T' s X - T s X| ≤ C * δ := by
  obtain ⟨τ₂, hτ₂, hsol⟩ := h.exists_gt hτ'0 hτ'
  obtain ⟨M₁, hM₁⟩ := hsol.bounded τ' ⟨hτ'0, hτ₂⟩
  have hM₁0 : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ 0 ⟨le_rfl, hτ'0⟩ 0).1
  obtain ⟨C, hC, hstab⟩ := stability_const hν hg (M₁ + 1) τ'
  obtain ⟨τ₀, hτ₀, hloc⟩ :=
    local_classical_exists (ν := ν) (g := g) hν hg (by linarith : (0 : ℝ) ≤ M₁ + 1 / 2)
  have hC0 : 0 < C := by linarith
  refine ⟨1 / (2 * C), by positivity, C, hC0, ?_⟩
  intro F₀' T₀' τs' F' T' h' δ hδ hdata
  have hCδ : C * δ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hδ hC0
    rwa [show C * (1 / (2 * C)) = 1 / 2 by field_simp] at this
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hdata 0).1
  have hδ1 : δ ≤ 1 / 2 := by nlinarith
  -- bounds by induction over steps of length `τ₀/2`
  have key : ∀ k : ℕ, ∀ s : ℝ, 0 ≤ s → s ≤ min (k * (τ₀ / 2)) τ' → (s : EReal) < τs' →
      ∀ X, |F' s X| ≤ M₁ + 1 ∧ |T' s X| ≤ M₁ + 1 := by
    intro k
    induction k with
    | zero =>
      intro s hs0 hs hsτ X
      have hs' : s = 0 := by
        rw [Nat.cast_zero, zero_mul, min_eq_left hτ'0] at hs
        linarith
      obtain ⟨t₂, ht₂, hs₂⟩ := h'.exists_gt le_rfl (by rw [← hs']; exact hsτ)
      rw [hs', hs₂.initial_F, hs₂.initial_T]
      obtain ⟨d1, d2⟩ := hdata X
      obtain ⟨b1, b2⟩ := hM₁ 0 ⟨le_rfl, hτ'0⟩ X
      rw [hsol.initial_F] at b1
      rw [hsol.initial_T] at b2
      have e1 := abs_sub_abs_le_abs_sub (F₀' X) (F₀ X)
      have e2 := abs_sub_abs_le_abs_sub (T₀' X) (T₀ X)
      constructor <;> linarith
    | succ k ih =>
      intro s hs0 hs hsτ X
      set a := min (k * (τ₀ / 2)) τ' with ha
      have ha0 : 0 ≤ a := le_min (by positivity) hτ'0
      have haτ' : a ≤ τ' := min_le_right _ _
      by_cases hsa : s ≤ a
      · exact ih s hs0 hsa hsτ X
      · push Not at hsa
        have hsτ'' : s ≤ τ' := le_trans hs (min_le_right _ _)
        have hak : a = k * (τ₀ / 2) := by
          rcases min_choice (k * (τ₀ / 2)) τ' with h' | h'
          · rw [ha, h']
          · exfalso
            rw [ha, h'] at hsa
            linarith
        have hsa' : s - a ≤ τ₀ / 2 := by
          have := le_trans hs (min_le_left _ _)
          push_cast at this
          rw [hak]; linarith
        have haτs : (a : EReal) < τs' := lt_trans (EReal.coe_lt_coe_iff.mpr hsa) hsτ
        -- the solution at time `a`
        obtain ⟨ta, hta, hsa₂⟩ := h'.exists_gt ha0 haτs
        have hbdA : ∀ s' ∈ Icc 0 a, ∀ X, |F' s' X| ≤ M₁ + 1 ∧ |T' s' X| ≤ M₁ + 1 ∧
            |F s' X| ≤ M₁ + 1 ∧ |T s' X| ≤ M₁ + 1 := by
          intro s' hs' X
          have hs'τ : (s' : EReal) < τs' :=
            lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs'.2) haτs
          obtain ⟨c1, c2⟩ := ih s' hs'.1 hs'.2 hs'τ X
          obtain ⟨c3, c4⟩ := hM₁ s' ⟨hs'.1, le_trans hs'.2 haτ'⟩ X
          exact ⟨c1, c2, by linarith, by linarith⟩
        have hstA := hstab a ha0 haτ' F₀' T₀' F₀ T₀ ta τ₂ F' T' F T hsa₂ hsol hta
          (lt_of_le_of_lt haτ' hτ₂) hbdA δ hdata
        have hbdA' : ∀ y, |F' a y| ≤ M₁ + 1 / 2 ∧ |T' a y| ≤ M₁ + 1 / 2 := by
          intro y
          obtain ⟨c1, c2⟩ := hstA a ⟨ha0, le_rfl⟩ y
          obtain ⟨c3, c4⟩ := hM₁ a ⟨ha0, haτ'⟩ y
          have e1 := abs_sub_abs_le_abs_sub (F' a y) (F a y)
          have e2 := abs_sub_abs_le_abs_sub (T' a y) (T a y)
          constructor <;> linarith
        -- restart from time `a`
        obtain ⟨A, B, Fx, Tx, c1F, c1T⟩ := h'.c1 a ha0 haτs
        obtain ⟨F₃, T₃, Fx₃, Tx₃, h₃, -, -, hb₃, -⟩ :=
          hloc B (F' a) Fx (T' a) Tx (c1F.rebound fun y => (hbdA' y).1)
            (c1T.rebound fun y => (hbdA' y).2)
        obtain ⟨t₂, ht₂, hs₂⟩ := h'.exists_gt hs0 hsτ
        have hshift := hs₂.shift (a := a) ⟨ha0, by linarith⟩
        have hu := IsClassicalSolution.unique hshift h₃ hν hg (τ := s - a) (by linarith)
          (by linarith) (by linarith) X
        simp only [add_sub_cancel] at hu
        rw [hu.1, hu.2]
        obtain ⟨b1, b2⟩ := hb₃ (s - a) X
        constructor <;> linarith
  -- the bound up to `τ'`
  obtain ⟨N, hN⟩ := exists_nat_gt (τ' / (τ₀ / 2))
  have hNτ : min (N * (τ₀ / 2)) τ' = τ' := by
    refine min_eq_right ?_
    have := (div_lt_iff₀ (by positivity : (0 : ℝ) < τ₀ / 2)).mp hN
    linarith
  have hbd : ∀ s : ℝ, 0 ≤ s → s ≤ τ' → (s : EReal) < τs' →
      ∀ X, |F' s X| ≤ M₁ + 1 ∧ |T' s X| ≤ M₁ + 1 :=
    fun s hs0 hs hsτ X => key N s hs0 (by rw [hNτ]; exact hs) hsτ X
  -- the existence time exceeds `τ'`
  have hlt : (τ' : EReal) < τs' := by
    by_contra hcon
    push Not at hcon
    have htop : τs' ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top τ') hcon
    obtain ⟨τ, h0, hτ, X, hX⟩ := h'.blowup htop (M₁ + 1)
    have hττ' : τ ≤ τ' := EReal.coe_le_coe_iff.mp (le_trans hτ.le hcon)
    obtain ⟨b1, b2⟩ := hbd τ h0 hττ' hτ X
    rcases hX with hX | hX <;> linarith
  refine ⟨hlt, fun s hs X => ?_⟩
  obtain ⟨t₂, ht₂, hs₂⟩ := h'.exists_gt hτ'0 hlt
  have hbd' : ∀ s' ∈ Icc 0 τ', ∀ X, |F' s' X| ≤ M₁ + 1 ∧ |T' s' X| ≤ M₁ + 1 ∧
      |F s' X| ≤ M₁ + 1 ∧ |T s' X| ≤ M₁ + 1 := by
    intro s' hs' X
    obtain ⟨c1, c2⟩ := hbd s' hs'.1 hs'.2
      (lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs'.2) hlt) X
    obtain ⟨c3, c4⟩ := hM₁ s' hs' X
    exact ⟨c1, c2, by linarith, by linarith⟩
  exact hstab τ' hτ'0 le_rfl F₀' T₀' F₀ T₀ t₂ τ₂ F' T' F T hs₂ hsol ht₂ hτ₂ hbd' δ hdata s hs X

end MaxSol

/-! ### Data depending on a parameter -/

/-- Joint continuity from uniform convergence in the parameter and continuity at a fixed
parameter. -/
lemma continuousWithinAt_of_unif {Q : Type*} [TopologicalSpace Q] {U : Q → ℝ → ℝ → ℝ}
    {S : Set (ℝ × ℝ × Q)} (hS : ∀ p ∈ S, 0 ≤ p.1) {τ₀ X₀ τ' τ₂ : ℝ} {θ₀ : Q}
    (h1 : τ₀ < τ') (h2 : τ' ≤ τ₂)
    (hunif : ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ s ∈ Icc 0 τ', ∀ X, |U θ s X - U θ₀ s X| ≤ ε)
    (hc : ContinuousWithinAt (Function.uncurry (U θ₀)) (Ico 0 τ₂ ×ˢ univ) (τ₀, X₀)) :
    ContinuousWithinAt (fun p : ℝ × ℝ × Q => U p.2.2 p.1 p.2.1) S (τ₀, X₀, θ₀) := by
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  have hfst : Tendsto (fun p : ℝ × ℝ × Q => p.1) (𝓝[S] (τ₀, X₀, θ₀)) (𝓝 τ₀) :=
    (continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : ℝ × ℝ × Q => p.2.2) (𝓝[S] (τ₀, X₀, θ₀)) (𝓝 θ₀) :=
    ((continuous_snd.comp continuous_snd).tendsto _).mono_left nhdsWithin_le_nhds
  have hlt : ∀ᶠ p in 𝓝[S] (τ₀, X₀, θ₀), p.1 < τ' := hfst.eventually (eventually_lt_nhds h1)
  have hmap : Tendsto (fun p : ℝ × ℝ × Q => ((p.1, p.2.1) : ℝ × ℝ)) (𝓝[S] (τ₀, X₀, θ₀))
      (𝓝[Ico 0 τ₂ ×ˢ univ] (τ₀, X₀)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [hlt, self_mem_nhdsWithin] with p hp1 hp2
      exact ⟨⟨hS p hp2, lt_of_lt_of_le hp1 h2⟩, mem_univ _⟩
  have e1 := (Metric.tendsto_nhds.mp (hc.tendsto.comp hmap)) (ε / 2) (by positivity)
  have e2 := hsnd.eventually (hunif (ε / 4) (by positivity))
  filter_upwards [e1, e2, hlt, self_mem_nhdsWithin] with p hp1 hp2 hp3 hp4
  have k := hp2 p.1 ⟨hS p hp4, hp3.le⟩ p.2.1
  simp only [Function.comp_apply, Function.uncurry_apply_pair] at hp1
  rw [Real.dist_eq] at hp1 ⊢
  calc |U p.2.2 p.1 p.2.1 - U θ₀ τ₀ X₀|
      ≤ |U p.2.2 p.1 p.2.1 - U θ₀ p.1 p.2.1| + |U θ₀ p.1 p.2.1 - U θ₀ τ₀ X₀| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

/-- **Continuous dependence on a parameter** (Lemma `rc9:physical`). Let the data depend on a
parameter `θ`, continuously in the sup norm, and let `(τ*(θ), F_θ, T_θ)` be maximal solutions.
Then `{(τ, θ) : τ < τ*(θ)}` is open, the solutions converge uniformly on `[0, τ'] × ℝ` for every
`τ' < τ*(θ₀)` as `θ → θ₀`, and `(τ, X, θ) ↦ (F_θ(τ, X), T_θ(τ, X))` is continuous on
`{0 ≤ τ < τ*(θ)}`. -/
theorem maxSol_param {Q : Type*} [TopologicalSpace Q] {ν : ℝ} {g : ℝ → ℝ} (hν : 0 < ν)
    (hg : ContDiff ℝ 1 g) {F₀ T₀ : Q → ℝ → ℝ} {τs : Q → EReal} {F T : Q → ℝ → ℝ → ℝ}
    (hmax : ∀ θ, IsMaxSol ν g (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ))
    (hcont : ∀ θ₀, ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀, ∀ X, |F₀ θ X - F₀ θ₀ X| ≤ ε ∧ |T₀ θ X - T₀ θ₀ X| ≤ ε) :
    IsOpen {p : ℝ × Q | (p.1 : EReal) < τs p.2} ∧
    (∀ θ₀, ∀ τ' : ℝ, 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      ∀ s ∈ Icc 0 τ', ∀ X, |F θ s X - F θ₀ s X| ≤ ε ∧ |T θ s X - T θ₀ s X| ≤ ε) ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => F p.2.2 p.1 p.2.1)
      {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2} ∧
    ContinuousOn (fun p : ℝ × ℝ × Q => T p.2.2 p.1 p.2.1)
      {p | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2} := by
  -- uniform convergence
  have hunif : ∀ θ₀, ∀ τ' : ℝ, 0 ≤ τ' → (τ' : EReal) < τs θ₀ → ∀ ε > 0, ∀ᶠ θ in 𝓝 θ₀,
      (τ' : EReal) < τs θ ∧
        ∀ s ∈ Icc 0 τ', ∀ X, |F θ s X - F θ₀ s X| ≤ ε ∧ |T θ s X - T θ₀ s X| ≤ ε := by
    intro θ₀ τ' hτ'0 hτ' ε hε
    obtain ⟨δ₀, hδ₀, C, hC, hlsc⟩ := (hmax θ₀).lsc hν hg hτ'0 hτ'
    set δ := min (δ₀ / 2) (ε / C) with hδ
    have hδpos : 0 < δ := lt_min (by positivity) (by positivity)
    filter_upwards [hcont θ₀ δ hδpos] with θ hθ
    obtain ⟨h1, h2⟩ := hlsc (F₀ θ) (T₀ θ) (τs θ) (F θ) (T θ) (hmax θ) δ
      (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hθ
    have hCδ : C * δ ≤ ε := by
      have := mul_le_mul_of_nonneg_left (min_le_right (δ₀ / 2) (ε / C)) hC.le
      rwa [mul_div_cancel₀ _ hC.ne'] at this
    exact ⟨h1, fun s hs X => ⟨le_trans (h2 s hs X).1 hCδ, le_trans (h2 s hs X).2 hCδ⟩⟩
  -- a time strictly between
  have hbtw : ∀ θ₀, ∀ τ : ℝ, (τ : EReal) < τs θ₀ → ∃ τ' : ℝ, τ < τ' ∧ (τ' : EReal) < τs θ₀ :=
    fun θ₀ τ hτ => by
      obtain ⟨x, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.mp hτ
      exact ⟨x, EReal.coe_lt_coe_iff.mp h1, h2⟩
  refine ⟨?_, fun θ₀ τ' hτ'0 hτ' ε hε => (hunif θ₀ τ' hτ'0 hτ' ε hε).mono fun θ hθ => hθ.2,
    ?_, ?_⟩
  · -- openness
    rw [isOpen_iff_mem_nhds]
    rintro ⟨τ, θ₀⟩ hp
    simp only [mem_setOf_eq] at hp
    obtain ⟨τ', hττ', hτ'⟩ := hbtw θ₀ τ hp
    rcases lt_or_ge τ' 0 with hneg | hnn
    · -- negative times always belong to the set
      have hU : {p : ℝ × Q | p.1 < 0} ∈ 𝓝 (τ, θ₀) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by simp; linarith)
      refine Filter.mem_of_superset hU fun p hp' => ?_
      simp only [mem_setOf_eq] at hp' ⊢
      exact lt_trans (EReal.coe_lt_coe_iff.mpr hp') (by simpa using (hmax p.2).pos)
    · have hev := hunif θ₀ τ' hnn hτ' 1 one_pos
      have hU : {p : ℝ × Q | p.1 < τ'} ∩ Prod.snd ⁻¹' {θ | (τ' : EReal) < τs θ} ∈ 𝓝 (τ, θ₀) :=
        Filter.inter_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds hττ')
          (continuous_snd.continuousAt.preimage_mem_nhds (hev.mono fun θ hθ => hθ.1))
      refine Filter.mem_of_superset hU fun p hp' => ?_
      exact lt_trans (EReal.coe_lt_coe_iff.mpr hp'.1) hp'.2
  -- joint continuity
  all_goals
    rintro ⟨τ₀, X₀, θ₀⟩ ⟨hτ0, hτs⟩
    obtain ⟨τ', hττ', hτ'⟩ := hbtw θ₀ τ₀ hτs
    obtain ⟨τ₂, hτ₂, hsol⟩ := (hmax θ₀).exists_gt (le_trans hτ0 hττ'.le) hτ'
  · exact continuousWithinAt_of_unif (S := {p : ℝ × ℝ × Q | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2})
      (fun p hp => hp.1) hττ' hτ₂.le
      (fun ε hε => (hunif θ₀ τ' (le_trans hτ0 hττ'.le) hτ' ε hε).mono
        fun θ hθ s hs X => (hθ.2 s hs X).1)
      (hsol.cont_F (τ₀, X₀) ⟨⟨hτ0, by linarith⟩, mem_univ _⟩)
  · exact continuousWithinAt_of_unif (S := {p : ℝ × ℝ × Q | 0 ≤ p.1 ∧ (p.1 : EReal) < τs p.2.2})
      (fun p hp => hp.1) hττ' hτ₂.le
      (fun ε hε => (hunif θ₀ τ' (le_trans hτ0 hττ'.le) hτ' ε hε).mono
        fun θ hθ s hs X => (hθ.2 s hs X).2)
      (hsol.cont_T (τ₀, X₀) ⟨⟨hτ0, by linarith⟩, mem_univ _⟩)

/-! ### Lemma `rc9:physical` -/

section Physical

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ}

/-- **Lemma `rc9:physical` (standard facts).** For a nonnegative `C¹` rate and nonnegative `C¹`
data with bounded derivatives there is a maximal solution `(F, T)` on `[0, τ*)`, `τ* ∈ (0, ∞]`.
Every classical solution with the same data lives on a shorter interval and agrees with it there.
On `[0, τ*)`, `0 ≤ F ≤ ‖F₀‖∞` and `T ≥ 0`; if `τ* < ∞` then `T` is unbounded above; and the
solution is even when the data are. -/
theorem physical_flow (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (hg0 : ∀ y, 0 ≤ g y) {M₀ M₁ : ℝ}
    {F₀' T₀' : ℝ → ℝ} (hF : C1Data M₀ M₁ F₀ F₀') (hT : C1Data M₀ M₁ T₀ T₀')
    (hF0 : ∀ X, 0 ≤ F₀ X) (hT0 : ∀ X, 0 ≤ T₀ X) :
    ∃ (τs : EReal) (F T : ℝ → ℝ → ℝ), IsMaxSol ν g F₀ T₀ τs F T ∧
      (∀ (τ : ℝ) (F' T' : ℝ → ℝ → ℝ), IsClassicalSolution ν g F₀ T₀ τ F' T' →
        (τ : EReal) ≤ τs ∧ ∀ t ∈ Ico 0 τ, ∀ X, F' t X = F t X ∧ T' t X = T t X) ∧
      (∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, 0 ≤ F t X ∧ F t X ≤ M₀ ∧ 0 ≤ T t X) ∧
      (τs ≠ ⊤ → ∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ (t : EReal) < τs ∧ ∃ X, M < T t X) ∧
      ((∀ X, F₀ (-X) = F₀ X) → (∀ X, T₀ (-X) = T₀ X) →
        ∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, F t (-X) = F t X ∧ T t (-X) = T t X) := by
  obtain ⟨τs, F, T, h⟩ := exists_maxSol hν hg hF hT
  -- the bounds of the maximum principle
  have hbnd : ∀ t : ℝ, 0 ≤ t → (t : EReal) < τs → ∀ X, 0 ≤ F t X ∧ F t X ≤ M₀ ∧ 0 ≤ T t X := by
    intro t ht0 ht X
    obtain ⟨t₂, ht₂, hs⟩ := h.exists_gt ht0 ht
    exact ⟨hs.fuel_nonneg hν.le hg0 hF0 t ⟨ht0, ht₂⟩ X,
      hs.fuel_le hν.le hg0 hF0 (fun x => le_trans (le_abs_self _) (hF.bdd x)) t ⟨ht0, ht₂⟩ X,
      hs.temp_nonneg hν.le hg0 hF0 hT0 t ⟨ht0, ht₂⟩ X⟩
  refine ⟨τs, F, T, h, fun τ F' T' h' => ?_, hbnd, fun htop M => ?_, fun hFe hTe t ht0 ht X => ?_⟩
  · -- uniqueness and maximality
    have hagree : ∀ t ∈ Ico 0 τ, (t : EReal) < τs → ∀ X, F' t X = F t X ∧ T' t X = T t X := by
      intro t ht htτ X
      obtain ⟨t₂, ht₂, hs⟩ := h.exists_gt ht.1 htτ
      exact IsClassicalSolution.unique h' hs hν hg ht.1 ht.2 ht₂ X
    have hle : (τ : EReal) ≤ τs := by
      by_contra hcon
      push Not at hcon
      have htop : τs ≠ ⊤ := ne_top_of_lt hcon
      have hbot : τs ≠ ⊥ := ne_bot_of_gt h.pos
      set r := τs.toReal with hr
      have hreq : ((r : ℝ) : EReal) = τs := EReal.coe_toReal htop hbot
      have hrτ : r < τ := by rw [← hreq] at hcon; exact EReal.coe_lt_coe_iff.mp hcon
      have hr0 : 0 < r := by rw [← hreq] at h; exact EReal.coe_pos.mp h.pos
      obtain ⟨M, hM⟩ := h'.bounded r ⟨hr0.le, hrτ⟩
      obtain ⟨t, h0, ht, X, hX⟩ := h.blowup htop M
      rw [← hreq] at ht
      have htr : t < r := EReal.coe_lt_coe_iff.mp ht
      have e := hagree t ⟨h0, lt_trans htr hrτ⟩ (by rw [← hreq]; exact ht) X
      have b := hM t ⟨h0, htr.le⟩ X
      rw [e.1, e.2] at b
      rcases hX with hX | hX <;> linarith [b.1, b.2]
    refine ⟨hle, fun t ht X => hagree t ht ?_ X⟩
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ht.2) hle
  · -- the blowup alternative for the temperature
    obtain ⟨t, h0, ht, X, hX⟩ := h.blowup htop (max M M₀)
    obtain ⟨b1, b2, b3⟩ := hbnd t h0 ht X
    refine ⟨t, h0, ht, X, ?_⟩
    rcases hX with hX | hX
    · rw [abs_of_nonneg b1] at hX
      linarith [le_max_right M M₀]
    · rw [abs_of_nonneg b3] at hX
      linarith [le_max_left M M₀]
  · -- evenness by uniqueness
    obtain ⟨t₂, ht₂, hs⟩ := h.exists_gt ht0 ht
    have hr := (hs.reflect 0).congr_data (F₀' := F₀) (T₀' := T₀)
      (fun x => by simp only [zero_sub]; exact hFe x) (fun x => by simp only [zero_sub]; exact hTe x)
    have hu := IsClassicalSolution.unique hr hs hν hg ht0 ht₂ ht₂ X
    simp only [zero_sub] at hu
    exact hu

end Physical

end ThermoBlowup
