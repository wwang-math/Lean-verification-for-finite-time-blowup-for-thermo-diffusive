/-
# Lemma `uc8:strip` (a) and Lemma `rc9:apriori`

Two more elementary tools from Part IV of the paper.

* `strip_deriv_bound` and `strip_deriv_bound_cG` — Lemma `uc8:strip` (a), the interior
  derivative estimate `|y'(η₀)| ≤ e^{2b₀}[(2 + c₀) sup|y| + sup|G|]` for
  `y'' = b y' + c y + G` with `|b| ≤ b₀`, `|c| ≤ c₀`. The paper states it for vector-valued `Y`
  with a diagonal drift `b`. That version follows from this scalar one componentwise, using the
  sup norm on `ℝⁿ` and the induced norm of `c`. Only the left half `[η₀ - 1, η₀]` of the paper's
  interval is used.
* `apriori_growth` — Lemma `rc9:apriori`. If `y, y' ∈ L²((0,∞), m dx)` with
  `m = e^{-a x²/2}`, then `|y(x)| ≤ √2 (‖y‖_X + ‖y'‖_X) e^{a(x+1)²/4}`.

The paper proves (a) with an integrating factor and a double integral. Here the integrating
factor is combined with the mean value theorem, so no double integral is needed.
-/
import ThermoBlowup.ElementaryTools
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Real Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `uc8:strip` (a) -/

/-- One-sided form of the interior derivative estimate. -/
lemma strip_deriv_upper {η₀ b₀ M Fs : ℝ} {y y' y'' b F : ℝ → ℝ} (hb : Continuous b)
    (hb0 : ∀ η ∈ Icc (η₀ - 1) η₀, |b η| ≤ b₀)
    (hyc : ContinuousOn y (Icc (η₀ - 1) η₀))
    (hy : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y (y' η) η)
    (hy' : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y' (y'' η) η)
    (hode : ∀ η ∈ Ioc (η₀ - 1) η₀, y'' η = b η * y' η + F η)
    (hM : ∀ η ∈ Icc (η₀ - 1) η₀, |y η| ≤ M) (hF : ∀ η ∈ Icc (η₀ - 1) η₀, |F η| ≤ Fs) :
    y' η₀ ≤ exp (2 * b₀) * (2 * M + Fs) := by
  have hη₀ : η₀ ∈ Icc (η₀ - 1) η₀ := ⟨by linarith, le_rfl⟩
  have hb₀ : 0 ≤ b₀ := le_trans (abs_nonneg _) (hb0 η₀ hη₀)
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM η₀ hη₀)
  have hF0 : 0 ≤ Fs := le_trans (abs_nonneg _) (hF η₀ hη₀)
  -- an antiderivative of the drift
  set B : ℝ → ℝ := fun η => ∫ s in η₀..η, b s with hB
  have hBd : ∀ η, HasDerivAt B (b η) η := fun η =>
    (hb.integral_hasStrictDerivAt η₀ η).hasDerivAt
  have hB0 : B η₀ = 0 := by simp [hB]
  have hBb : ∀ η ∈ Icc (η₀ - 1) η₀, |B η| ≤ b₀ := by
    intro η hη
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := η₀) (b := η) (C := b₀)
      (f := b) (fun s hs => by
        rw [Real.norm_eq_abs]
        rw [Set.uIoc_of_ge hη.2] at hs
        exact hb0 s ⟨by linarith [hs.1, hη.1], hs.2⟩)
    rw [Real.norm_eq_abs] at h
    calc |B η| = |∫ s in η₀..η, b s| := rfl
      _ ≤ b₀ * |η - η₀| := h
      _ ≤ b₀ * 1 := mul_le_mul_of_nonneg_left
          (by rw [abs_le]; constructor <;> linarith [hη.1, hη.2]) hb₀
      _ = b₀ := mul_one _
  by_contra hcon
  push Not at hcon
  set K := exp (2 * b₀) * (2 * M + Fs) with hK
  -- the integrating factor
  set z : ℝ → ℝ := fun η => y' η * exp (-B η) with hz
  have hzd : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt z (exp (-B η) * F η) η := by
    intro η hη
    have h1 := (hy' η hη).mul ((hBd η).fun_neg.exp)
    convert h1 using 1
    rw [hode η hη]; ring
  have hz0 : z η₀ = y' η₀ := by simp [hz, hB0]
  have he1 : 1 ≤ exp b₀ := one_le_exp hb₀
  -- `z` stays above `K - e^{b₀} Fs` on `(η₀ - 1, η₀]`
  have hzlow : ∀ η ∈ Ioc (η₀ - 1) η₀, K - exp b₀ * Fs < z η := by
    intro η hη
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := η) (b := η₀) (f := z)
      (C := exp b₀ * Fs)
      (fun t ht => (hzd t ⟨by linarith [hη.1, ht.1], ht.2⟩).hasDerivWithinAt)
      (fun t ht => by
        have htI : t ∈ Icc (η₀ - 1) η₀ := ⟨by linarith [hη.1, ht.1], ht.2.le⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        exact mul_le_mul (exp_le_exp.mpr (by linarith [neg_abs_le (B t), hBb t htI]))
          (hF t htI) (abs_nonneg _) (exp_pos _).le)
      η₀ ⟨hη.2, le_rfl⟩
    rw [Real.norm_eq_abs, abs_le, hz0] at hseg
    have h1 : exp b₀ * Fs * (η₀ - η) ≤ exp b₀ * Fs := by
      have : η₀ - η ≤ 1 := by linarith [hη.1]
      nlinarith [mul_nonneg (exp_pos b₀).le hF0]
    linarith [hseg.1]
  -- hence `y' > 2M` on `(η₀ - 1, η₀]`
  have hy'big : ∀ η ∈ Ioc (η₀ - 1) η₀, 2 * M < y' η := by
    intro η hη
    have hηI : η ∈ Icc (η₀ - 1) η₀ := ⟨hη.1.le, hη.2⟩
    have h1 := hzlow η hη
    have hKe : K - exp b₀ * Fs = exp b₀ * (exp b₀ * (2 * M + Fs) - Fs) := by
      rw [hK, show (2 : ℝ) * b₀ = b₀ + b₀ by ring, exp_add]; ring
    have hnn : 0 ≤ exp b₀ * (2 * M + Fs) - Fs := by nlinarith
    have hpos : 0 < z η := by
      have : 0 ≤ exp b₀ * (exp b₀ * (2 * M + Fs) - Fs) := mul_nonneg (exp_pos _).le hnn
      linarith
    have hy'z : y' η = z η * exp (B η) := by
      simp only [hz]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    have hexpB : exp (-b₀) ≤ exp (B η) :=
      exp_le_exp.mpr (by linarith [neg_abs_le (B η), hBb η hηI])
    have hKe' : (K - exp b₀ * Fs) * exp (-b₀) = exp b₀ * (2 * M + Fs) - Fs := by
      rw [hKe, mul_comm, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    calc 2 * M ≤ exp b₀ * (2 * M + Fs) - Fs := by nlinarith
      _ = (K - exp b₀ * Fs) * exp (-b₀) := hKe'.symm
      _ < z η * exp (-b₀) := mul_lt_mul_of_pos_right h1 (exp_pos _)
      _ ≤ z η * exp (B η) := mul_le_mul_of_nonneg_left hexpB hpos.le
      _ = y' η := hy'z.symm
  -- contradiction with the mean value theorem on `[η₀ - 1, η₀]`
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope y y' (by linarith : η₀ - 1 < η₀) hyc
    (fun t ht => hy t ⟨ht.1, ht.2.le⟩)
  rw [show η₀ - (η₀ - 1) = 1 by ring, div_one] at hξeq
  have h1 := hy'big ξ ⟨hξ.1, hξ.2.le⟩
  have h2 := hM η₀ hη₀
  have h3 := hM (η₀ - 1) ⟨le_rfl, by linarith⟩
  rw [abs_le] at h2 h3
  linarith

/-- **Lemma `uc8:strip` (a), with a general forcing.** If `y'' = b y' + F` on `[η₀ - 1, η₀]`
with `|b| ≤ b₀`, then `|y'(η₀)| ≤ e^{2b₀}(2 sup|y| + sup|F|)`. -/
theorem strip_deriv_bound {η₀ b₀ M Fs : ℝ} {y y' y'' b F : ℝ → ℝ} (hb : Continuous b)
    (hb0 : ∀ η ∈ Icc (η₀ - 1) η₀, |b η| ≤ b₀)
    (hyc : ContinuousOn y (Icc (η₀ - 1) η₀))
    (hy : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y (y' η) η)
    (hy' : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y' (y'' η) η)
    (hode : ∀ η ∈ Ioc (η₀ - 1) η₀, y'' η = b η * y' η + F η)
    (hM : ∀ η ∈ Icc (η₀ - 1) η₀, |y η| ≤ M) (hF : ∀ η ∈ Icc (η₀ - 1) η₀, |F η| ≤ Fs) :
    |y' η₀| ≤ exp (2 * b₀) * (2 * M + Fs) := by
  rw [abs_le]
  refine ⟨?_, strip_deriv_upper hb hb0 hyc hy hy' hode hM hF⟩
  have h := strip_deriv_upper (y := fun η => -y η) (y' := fun η => -y' η)
    (y'' := fun η => -y'' η) (F := fun η => -F η) hb hb0 hyc.neg
    (fun η hη => (hy η hη).neg) (fun η hη => (hy' η hη).neg)
    (fun η hη => by rw [hode η hη]; ring) (fun η hη => by rw [abs_neg]; exact hM η hη)
    (fun η hη => by rw [abs_neg]; exact hF η hη)
  linarith

/-- **Lemma `uc8:strip` (a) (interior derivative estimate).** If `y'' = b y' + c y + G` on
`[η₀ - 1, η₀]` with `|b| ≤ b₀` and `|c| ≤ c₀`, then
`|y'(η₀)| ≤ e^{2b₀}[(2 + c₀) sup|y| + sup|G|]`. -/
theorem strip_deriv_bound_cG {η₀ b₀ c₀ M Gs : ℝ} {y y' y'' b c G : ℝ → ℝ} (hb : Continuous b)
    (hb0 : ∀ η ∈ Icc (η₀ - 1) η₀, |b η| ≤ b₀) (hc0 : ∀ η ∈ Icc (η₀ - 1) η₀, |c η| ≤ c₀)
    (hyc : ContinuousOn y (Icc (η₀ - 1) η₀))
    (hy : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y (y' η) η)
    (hy' : ∀ η ∈ Ioc (η₀ - 1) η₀, HasDerivAt y' (y'' η) η)
    (hode : ∀ η ∈ Ioc (η₀ - 1) η₀, y'' η = b η * y' η + c η * y η + G η)
    (hM : ∀ η ∈ Icc (η₀ - 1) η₀, |y η| ≤ M) (hG : ∀ η ∈ Icc (η₀ - 1) η₀, |G η| ≤ Gs) :
    |y' η₀| ≤ exp (2 * b₀) * ((2 + c₀) * M + Gs) := by
  have hη₀ : η₀ ∈ Icc (η₀ - 1) η₀ := ⟨by linarith, le_rfl⟩
  have hc₀ : 0 ≤ c₀ := le_trans (abs_nonneg _) (hc0 η₀ hη₀)
  have h := strip_deriv_bound (F := fun η => c η * y η + G η) (Fs := c₀ * M + Gs) hb hb0 hyc
    hy hy' (fun η hη => by rw [hode η hη]; ring) hM (fun η hη => by
      calc |c η * y η + G η| ≤ |c η| * |y η| + |G η| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ c₀ * M + Gs := add_le_add (mul_le_mul (hc0 η hη) (hM η hη) (abs_nonneg _) hc₀)
            (hG η hη))
  calc |y' η₀| ≤ exp (2 * b₀) * (2 * M + (c₀ * M + Gs)) := h
    _ = exp (2 * b₀) * ((2 + c₀) * M + Gs) := by ring

/-! ### Lemma `rc9:apriori` -/

/-- `√(e^z) = e^{z/2}`. -/
lemma sqrt_exp_eq (z : ℝ) : √(exp z) = exp (z / 2) := by
  rw [show exp z = exp (z / 2) ^ 2 by rw [← exp_nat_mul]; congr 1; push_cast; ring,
    Real.sqrt_sq (exp_pos _).le]

/-- If `|u| ≤ λ A + E/(2λ)` for every `λ > 0`, with `A ≤ T²`, `T ≥ 0` and `E > 0`, then
`|u| ≤ √2 T √E`. -/
lemma le_of_forall_lambda {u A T E : ℝ} (hT : 0 ≤ T) (hA : A ≤ T ^ 2) (hE : 0 < E)
    (h : ∀ lam : ℝ, 0 < lam → u ≤ lam * A + E / (2 * lam)) : u ≤ √2 * T * √E := by
  have hsE : 0 < √E := Real.sqrt_pos.mpr hE
  have hs2 : 0 < √2 := by positivity
  rcases hT.lt_or_eq with hT0 | hT0
  · set lam := √E / (√2 * T) with hlam
    have hlam0 : 0 < lam := by positivity
    have h1 := h lam hlam0
    have h2 : lam * A ≤ lam * T ^ 2 := mul_le_mul_of_nonneg_left hA hlam0.le
    have hEE : √E * √E = E := Real.mul_self_sqrt hE.le
    have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h3 : lam * T ^ 2 + E / (2 * lam) = √2 * T * √E := by
      rw [hlam]; field_simp; nlinarith [hEE, h22]
    linarith
  · subst hT0
    have hA0 : A ≤ 0 := by simpa using hA
    by_contra hcon
    push Not at hcon
    have hu : 0 < u := by simpa using hcon
    have h1 := h (E / u) (div_pos hE hu)
    have h2 : E / (2 * (E / u)) = u / 2 := by field_simp
    have h3 : E / u * A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (div_pos hE hu).le hA0
    linarith

/-- **Lemma `rc9:apriori` (a priori growth).** Let `m(x) = e^{-a x²/2}` with `a ≥ 0`, and let
`y` be `C¹` on `[0, ∞)` with `y, y' ∈ L²((0, ∞), m dx)`. Then for `x ≥ 0`,
`|y(x)| ≤ √2 (‖y‖_X + ‖y'‖_X) e^{a(x+1)²/4}`. -/
theorem apriori_growth {a : ℝ} (ha : 0 ≤ a) {y y' : ℝ → ℝ}
    (hy : ∀ t, 0 ≤ t → HasDerivAt y (y' t) t) (hy'c : Continuous y')
    (hiy : IntegrableOn (fun t => y t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0))
    (hiy' : IntegrableOn (fun t => y' t ^ 2 * exp (-(a * t ^ 2) / 2)) (Ioi 0))
    {x : ℝ} (hx : 0 ≤ x) :
    |y x| ≤ √2 * (√(∫ t in Ioi 0, y t ^ 2 * exp (-(a * t ^ 2) / 2)) +
      √(∫ t in Ioi 0, y' t ^ 2 * exp (-(a * t ^ 2) / 2))) * exp (a * (x + 1) ^ 2 / 4) := by
  set m : ℝ → ℝ := fun t => exp (-(a * t ^ 2) / 2) with hm
  set N1 := ∫ t in Ioi 0, y t ^ 2 * m t with hN1
  set N2 := ∫ t in Ioi 0, y' t ^ 2 * m t with hN2
  have hN1 : 0 ≤ N1 := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hN2 : 0 ≤ N2 := setIntegral_nonneg measurableSet_Ioi fun t _ => by positivity
  have hx1 : x ≤ x + 1 := by linarith
  have hyc : ContinuousOn y (Icc x (x + 1)) := fun t ht =>
    (hy t (le_trans hx ht.1)).continuousAt.continuousWithinAt
  have hy'c' : ContinuousOn y' (Icc x (x + 1)) := hy'c.continuousOn
  have hmc : Continuous m := by simp only [hm]; fun_prop
  have hII : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc x (x + 1)) →
      IntervalIntegrable g volume x (x + 1) := fun hg =>
    (hg.mono (by rw [uIcc_of_le hx1])).intervalIntegrable
  -- Step 1: `|y(x)| ≤ ∫ₓ^{x+1} (|y| + |y'|)`
  set I' := ∫ t in x..(x + 1), |y' t| with hI'
  have hpt : ∀ t ∈ Icc x (x + 1), |y x| ≤ |y t| + I' := by
    intro t ht
    have hftc : ∫ s in x..t, y' s = y t - y x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hy s (by rw [uIcc_of_le ht.1] at hs; linarith [hs.1]))
        (hy'c.continuousOn.intervalIntegrable)
    have h1 : |∫ s in x..t, y' s| ≤ ∫ s in x..t, |y' s| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    have h2 : ∫ s in x..t, |y' s| ≤ I' :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun s => abs_nonneg _) (hII (continuous_abs.comp_continuousOn hy'c'))
    have h3 : |y x| ≤ |y t| + |y t - y x| := by
      have := abs_sub_abs_le_abs_sub (y x) (y t)
      rw [abs_sub_comm (y x) (y t)] at this
      linarith
    rw [← hftc] at h3
    linarith
  have hIy : IntervalIntegrable (fun t => |y t|) volume x (x + 1) :=
    hII (continuous_abs.comp_continuousOn hyc)
  have hIy' : IntervalIntegrable (fun t => |y' t|) volume x (x + 1) :=
    hII (continuous_abs.comp_continuousOn hy'c')
  have hstep1 : |y x| ≤ ∫ t in x..(x + 1), (|y t| + |y' t|) := by
    have h1 : ∫ t in x..(x + 1), |y x| ≤ ∫ t in x..(x + 1), (|y t| + I') :=
      intervalIntegral.integral_mono_on hx1 intervalIntegrable_const
        (hIy.add intervalIntegrable_const) hpt
    rw [intervalIntegral.integral_const, intervalIntegral.integral_add hIy intervalIntegrable_const,
      intervalIntegral.integral_const] at h1
    rw [intervalIntegral.integral_add hIy hIy']
    simp only [show x + 1 - x = 1 by ring, one_smul] at h1
    linarith
  -- Step 2: the weighted bounds on `[x, x + 1]`
  set E := exp (a * (x + 1) ^ 2 / 2) with hE
  have hEpos : 0 < E := exp_pos _
  have hminv : ∫ t in x..(x + 1), (m t)⁻¹ ≤ E := by
    have h1 : ∫ t in x..(x + 1), (m t)⁻¹ ≤ ∫ t in x..(x + 1), E :=
      intervalIntegral.integral_mono_on hx1 (hII (hmc.continuousOn.inv₀ fun t _ => (exp_pos _).ne'))
        intervalIntegrable_const (fun t ht => by
          simp only [hm]
          rw [← exp_neg, hE, exp_le_exp]
          have h0 : 0 ≤ t := le_trans hx ht.1
          have : t ^ 2 ≤ (x + 1) ^ 2 := pow_le_pow_left₀ h0 ht.2 2
          nlinarith)
    rw [intervalIntegral.integral_const] at h1
    simpa [show x + 1 - x = 1 by ring] using h1
  have hφ2 : ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤ 2 * (N1 + N2) := by
    have hc1 : ContinuousOn (fun t => y t ^ 2 * m t) (Icc x (x + 1)) :=
      (hyc.pow 2).mul hmc.continuousOn
    have hc2 : ContinuousOn (fun t => y' t ^ 2 * m t) (Icc x (x + 1)) :=
      (hy'c'.pow 2).mul hmc.continuousOn
    have h1 : ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤
        ∫ t in x..(x + 1), 2 * (y t ^ 2 * m t + y' t ^ 2 * m t) :=
      intervalIntegral.integral_mono_on hx1
        (hII ((((continuous_abs.comp_continuousOn hyc).add
          (continuous_abs.comp_continuousOn hy'c')).pow 2).mul hmc.continuousOn))
        (hII (continuousOn_const.mul (hc1.add hc2))) (fun t _ => by
          have hmt : 0 < m t := exp_pos _
          have : (|y t| + |y' t|) ^ 2 ≤ 2 * (y t ^ 2 + y' t ^ 2) := by
            nlinarith [sq_abs (y t), sq_abs (y' t), sq_nonneg (|y t| - |y' t|)]
          nlinarith)
    have h2 : ∫ t in x..(x + 1), y t ^ 2 * m t ≤ N1 := by
      rw [intervalIntegral.integral_of_le hx1]
      exact setIntegral_mono_set hiy (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => by positivity)
        (Eventually.of_forall fun t ht => (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)) ht)
    have h3 : ∫ t in x..(x + 1), y' t ^ 2 * m t ≤ N2 := by
      rw [intervalIntegral.integral_of_le hx1]
      exact setIntegral_mono_set hiy' (ae_restrict_of_forall_mem measurableSet_Ioi
        fun t _ => by positivity)
        (Eventually.of_forall fun t ht => (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hx)) ht)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hII hc1) (hII hc2)]
      at h1
    linarith
  -- Step 3: AM–GM with a free parameter, then optimize
  have hlam : ∀ lam : ℝ, 0 < lam → |y x| ≤ lam * (N1 + N2) + E / (2 * lam) := by
    intro lam hlam
    have hcφ : ContinuousOn (fun t => |y t| + |y' t|) (Icc x (x + 1)) :=
      (continuous_abs.comp_continuousOn hyc).add (continuous_abs.comp_continuousOn hy'c')
    have h1 : ∫ t in x..(x + 1), (|y t| + |y' t|) ≤
        ∫ t in x..(x + 1), (lam / 2 * ((|y t| + |y' t|) ^ 2 * m t) + 1 / (2 * lam) * (m t)⁻¹) :=
      intervalIntegral.integral_mono_on hx1 (hII hcφ)
        (hII ((continuousOn_const.mul ((hcφ.pow 2).mul hmc.continuousOn)).add
          (continuousOn_const.mul (hmc.continuousOn.inv₀ fun t _ => (exp_pos _).ne'))))
        (fun t _ => by
          have hmt : 0 < m t := exp_pos _
          set φ := |y t| + |y' t|
          have key : 0 ≤ (lam * φ * m t - 1) ^ 2 / (2 * lam * m t) := by positivity
          have e : (lam * φ * m t - 1) ^ 2 / (2 * lam * m t) =
              lam / 2 * (φ ^ 2 * m t) + 1 / (2 * lam) * (m t)⁻¹ - φ := by
            field_simp; ring
          linarith)
    have hIA : IntervalIntegrable (fun t => lam / 2 * ((|y t| + |y' t|) ^ 2 * m t)) volume x
        (x + 1) := hII (continuousOn_const.mul ((hcφ.pow 2).mul hmc.continuousOn))
    have hIB : IntervalIntegrable (fun t => 1 / (2 * lam) * (m t)⁻¹) volume x (x + 1) :=
      hII (continuousOn_const.mul (hmc.continuousOn.inv₀ fun t _ => (exp_pos _).ne'))
    rw [intervalIntegral.integral_add hIA hIB, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h1
    have h2 : lam / 2 * ∫ t in x..(x + 1), (|y t| + |y' t|) ^ 2 * m t ≤ lam / 2 * (2 * (N1 + N2)) :=
      mul_le_mul_of_nonneg_left hφ2 (by positivity)
    have h3 : 1 / (2 * lam) * ∫ t in x..(x + 1), (m t)⁻¹ ≤ 1 / (2 * lam) * E :=
      mul_le_mul_of_nonneg_left hminv (by positivity)
    have h4 : 1 / (2 * lam) * E = E / (2 * lam) := by ring
    nlinarith
  have hT : N1 + N2 ≤ (√N1 + √N2) ^ 2 := by
    have := Real.sq_sqrt hN1
    have := Real.sq_sqrt hN2
    nlinarith [Real.sqrt_nonneg N1, Real.sqrt_nonneg N2, mul_nonneg (Real.sqrt_nonneg N1)
      (Real.sqrt_nonneg N2)]
  have hfinal := le_of_forall_lambda (add_nonneg (Real.sqrt_nonneg N1) (Real.sqrt_nonneg N2)) hT
    hEpos hlam
  have hsqrtE : √E = exp (a * (x + 1) ^ 2 / 4) := by
    rw [hE, sqrt_exp_eq]; congr 1; ring
  rw [hsqrtE] at hfinal
  exact hfinal

end ThermoBlowup
