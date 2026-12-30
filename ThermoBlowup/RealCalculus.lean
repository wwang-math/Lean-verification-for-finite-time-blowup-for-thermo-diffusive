/-
# Real-variable calculus helpers

Comparison of increments and tails through derivatives, Gaussian tail bounds for
`t^q e^{-ct²/2}`, monotone convergence on `[R, ∞)`, and the fact that a function of polynomial
growth cannot have a derivative of Gaussian size. These are used in `HotTailAsymptotics.lean`
and `RiccatiBounds.lean`.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.MonotoneConvergence

open Real Set Filter Topology

namespace ThermoBlowup

/-- Derivative of `t^s e^{-ct²/2}`. -/
lemma hasDerivAt_rpow_gauss (s c : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => t ^ s * exp (-(c * t ^ 2) / 2))
      ((s * t ^ (s - 1) - c * t ^ (s + 1)) * exp (-(c * t ^ 2) / 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ s) (s * t ^ (s - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun t : ℝ => exp (-(c * t ^ 2) / 2))
      (exp (-(c * t ^ 2) / 2) * (-(c * t))) t := by
    have h3 : HasDerivAt (fun t : ℝ => -(c * t ^ 2) / 2) (-(c * t)) t := by
      have := (((hasDerivAt_pow 2 t).const_mul c).fun_neg).div_const 2
      convert this using 1
      norm_num
      ring
    exact h3.exp
  have h := h1.mul h2
  convert h using 1
  rw [rpow_add_one ht.ne']
  ring

/-- `t^s e^{-ct²/2} → 0` as `t → ∞`. -/
lemma tendsto_rpow_gauss (s : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => t ^ s * exp (-(c * t ^ 2) / 2)) atTop (𝓝 0) := by
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (c / 2) (by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (rpow_pos_of_pos ht s).le (exp_pos _).le
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : 0 < t := by linarith
    apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos ht0 s).le
    apply exp_le_exp.mpr
    have : t ≤ t ^ 2 := by nlinarith
    nlinarith

/-- Comparison of increments through derivatives. -/
lemma sub_le_sub_of_hasDerivAt_le {φ ψ φ' ψ' : ℝ → ℝ} {x X : ℝ} (hxX : x ≤ X)
    (hφ : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t) (hψ : ∀ t ∈ Icc x X, HasDerivAt ψ (ψ' t) t)
    (hle : ∀ t ∈ Icc x X, φ' t ≤ ψ' t) : φ X - φ x ≤ ψ X - ψ x := by
  have hmono : MonotoneOn (fun t => ψ t - φ t) (Icc x X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x X) ?_ ?_ ?_
    · intro t ht
      exact ((hψ t ht).fun_sub (hφ t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hψ t (Ioo_subset_Icc_self ht)).fun_sub
        (hφ t (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [((hψ t (Ioo_subset_Icc_self ht)).fun_sub (hφ t (Ioo_subset_Icc_self ht))).deriv]
      linarith [hle t (Ioo_subset_Icc_self ht)]
  have := hmono (left_mem_Icc.mpr hxX) (right_mem_Icc.mpr hxX) hxX
  simp only at this
  linarith

/-- Comparison of the tails `l - φ(x) = ∫_x^∞ φ'` through derivatives. -/
lemma le_of_tail_deriv_le {φ ψ φ' ψ' : ℝ → ℝ} {x l₁ l₂ : ℝ}
    (hφ : ∀ t ≥ x, HasDerivAt φ (φ' t) t) (hψ : ∀ t ≥ x, HasDerivAt ψ (ψ' t) t)
    (hle : ∀ t ≥ x, φ' t ≤ ψ' t) (hφl : Tendsto φ atTop (𝓝 l₁))
    (hψl : Tendsto ψ atTop (𝓝 l₂)) : l₁ - φ x ≤ l₂ - ψ x := by
  have h : ∀ X ≥ x, φ X - φ x ≤ ψ X - ψ x := fun X hX =>
    sub_le_sub_of_hasDerivAt_le hX (fun t ht => hφ t ht.1) (fun t ht => hψ t ht.1)
      (fun t ht => hle t ht.1)
  exact le_of_tendsto_of_tendsto (hφl.sub_const _) (hψl.sub_const _)
    (eventually_atTop.mpr ⟨x, h⟩)

/-- Gaussian increment bound: if `φ' ≤ M t^q e^{-ct²/2}` on `[x, X]` with `q ≤ 1`, then
`φ(X) - φ(x) ≤ (M/c) x^{q-1} e^{-cx²/2}`. -/
lemma gauss_increment_bound {φ φ' : ℝ → ℝ} {x X M q c : ℝ} (hx : 0 < x) (hxX : x ≤ X)
    (hc : 0 < c) (hq : q ≤ 1) (hM : 0 ≤ M) (hd : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t)
    (hle : ∀ t ∈ Icc x X, φ' t ≤ M * (t ^ q * exp (-(c * t ^ 2) / 2))) :
    φ X - φ x ≤ M / c * (x ^ (q - 1) * exp (-(c * x ^ 2) / 2)) := by
  have hc' : c ≠ 0 := hc.ne'
  have hψd : ∀ t ∈ Icc x X, HasDerivAt (fun t => -(M / c) * (t ^ (q - 1) * exp (-(c * t ^ 2) / 2)))
      (-(M / c) * (((q - 1) * t ^ (q - 1 - 1) - c * t ^ (q - 1 + 1)) *
        exp (-(c * t ^ 2) / 2))) t :=
    fun t ht => (hasDerivAt_rpow_gauss (q - 1) c (lt_of_lt_of_le hx ht.1)).const_mul _
  have hle' : ∀ t ∈ Icc x X, φ' t ≤ -(M / c) * (((q - 1) * t ^ (q - 1 - 1) -
      c * t ^ (q - 1 + 1)) * exp (-(c * t ^ 2) / 2)) := by
    intro t ht
    rw [sub_add_cancel]
    have h1 := hle t ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have h2 : 0 ≤ M / c * ((1 - q) * t ^ (q - 1 - 1) * exp (-(c * t ^ 2) / 2)) := by
      have : 0 ≤ 1 - q := by linarith
      have : 0 ≤ t ^ (q - 1 - 1) := (rpow_pos_of_pos ht0 _).le
      have : 0 ≤ M / c := div_nonneg hM hc.le
      positivity
    have e2 : -(M / c) * (((q - 1) * t ^ (q - 1 - 1) - c * t ^ q) * exp (-(c * t ^ 2) / 2)) =
        M * (t ^ q * exp (-(c * t ^ 2) / 2)) +
          M / c * ((1 - q) * t ^ (q - 1 - 1) * exp (-(c * t ^ 2) / 2)) := by
      field_simp
      ring
    rw [e2]
    linarith
  have h := sub_le_sub_of_hasDerivAt_le hxX hd hψd hle'
  have hX0 : 0 ≤ M / c * (X ^ (q - 1) * exp (-(c * X ^ 2) / 2)) := by
    have : 0 < X ^ (q - 1) := rpow_pos_of_pos (lt_of_lt_of_le hx hxX) _
    have : 0 ≤ M / c := div_nonneg hM hc.le
    positivity
  linarith

/-- Gaussian tail bound: if `φ → 0` and `φ' ≤ M t^q e^{-ct²/2}` with `q ≤ 1`, then
`-φ(x) ≤ (M/c) x^{q-1} e^{-cx²/2}`. -/
lemma gauss_tail_bound {φ φ' : ℝ → ℝ} {x M q c : ℝ} (hx : 0 < x) (hc : 0 < c) (hq : q ≤ 1)
    (hM : 0 ≤ M) (hd : ∀ t ≥ x, HasDerivAt φ (φ' t) t)
    (hle : ∀ t ≥ x, φ' t ≤ M * (t ^ q * exp (-(c * t ^ 2) / 2)))
    (hlim : Tendsto φ atTop (𝓝 0)) :
    -φ x ≤ M / c * (x ^ (q - 1) * exp (-(c * x ^ 2) / 2)) := by
  have h : ∀ X ≥ x, φ X - φ x ≤ M / c * (x ^ (q - 1) * exp (-(c * x ^ 2) / 2)) :=
    fun X hX => gauss_increment_bound hx hX hc hq hM (fun t ht => hd t ht.1)
      (fun t ht => hle t ht.1)
  have h1 : Tendsto (fun X => φ X - φ x) atTop (𝓝 (0 - φ x)) := hlim.sub_const _
  have := le_of_tendsto h1 (eventually_atTop.mpr ⟨x, h⟩)
  linarith

/-- A function monotone on `[R, ∞)` and bounded above converges. -/
lemma exists_tendsto_of_monotoneOn_Ici {g : ℝ → ℝ} {R M : ℝ} (hmono : MonotoneOn g (Ici R))
    (hbdd : ∀ x ≥ R, g x ≤ M) : ∃ l, Tendsto g atTop (𝓝 l) ∧ ∀ x ≥ R, g x ≤ l := by
  set h : ℝ → ℝ := fun x => g (max x R) with hh
  have hm : Monotone h := fun x y hxy =>
    hmono (show R ≤ max x R from le_max_right x R) (show R ≤ max y R from le_max_right y R)
      (max_le_max hxy le_rfl)
  have hb : BddAbove (range h) := ⟨M, by rintro _ ⟨x, rfl⟩; exact hbdd _ (le_max_right _ _)⟩
  refine ⟨⨆ x, h x, ?_, fun x hx => ?_⟩
  · refine (tendsto_atTop_ciSup hm hb).congr' ?_
    filter_upwards [eventually_ge_atTop R] with x hx
    simp [hh, max_eq_left hx]
  · have := le_ciSup hb x
    simpa [hh, max_eq_left hx] using this

/-- A function antitone on `[R, ∞)` and bounded below converges. -/
lemma exists_tendsto_of_antitoneOn_Ici {g : ℝ → ℝ} {R m : ℝ} (hanti : AntitoneOn g (Ici R))
    (hbdd : ∀ x ≥ R, m ≤ g x) : ∃ l, Tendsto g atTop (𝓝 l) ∧ ∀ x ≥ R, l ≤ g x := by
  obtain ⟨l, hl, hle⟩ := exists_tendsto_of_monotoneOn_Ici (g := fun x => -g x) (M := -m)
    (fun x hx y hy hxy => neg_le_neg (hanti hx hy hxy)) (fun x hx => neg_le_neg (hbdd x hx))
  refine ⟨-l, ?_, fun x hx => ?_⟩
  · simpa using hl.neg
  · have := hle x hx; linarith

/-- A function with at most polynomial growth cannot have derivative `≥ δ e^{cx²}`. -/
lemma false_of_deriv_ge_gauss {g g' : ℝ → ℝ} {x₀ δ c C : ℝ} {N : ℕ} (hδ : 0 < δ) (hc : 0 < c)
    (hd : ∀ x ≥ x₀, HasDerivAt g (g' x) x) (hge : ∀ x ≥ x₀, δ * exp (c * x ^ 2) ≤ g' x)
    (hpoly : ∀ x ≥ x₀, |g x| ≤ C * (1 + x) ^ N) : False := by
  set x₁ := max x₀ 1 with hx₁
  have hC : 0 ≤ C := by
    have h := hpoly x₁ (le_max_left _ _)
    have h1 : (0 : ℝ) < (1 + x₁) ^ N := pow_pos (by linarith [le_max_right x₀ 1]) N
    by_contra hC0; push Not at hC0
    have : C * (1 + x₁) ^ N < 0 := mul_neg_of_neg_of_pos hC0 h1
    linarith [abs_nonneg (g x₁)]
  -- `δ x e^{cx} ≤ 2 C 3^N x^N` for `x ≥ x₁`
  have key : ∀ x ≥ x₁, δ * x * exp (c * x) ≤ 2 * C * 3 ^ N * x ^ N := by
    intro x hx
    have hx0 : x₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope g g' (show x < 2 * x by linarith)
      (fun y hy => (hd y (by linarith [hy.1])).continuousAt.continuousWithinAt)
      (fun y hy => hd y (by linarith [hy.1]))
    have h1 : δ * exp (c * x) ≤ g' ξ := by
      have h3 := hge ξ (by linarith [hξ.1])
      have h4 : exp (c * x) ≤ exp (c * ξ ^ 2) := by
        apply exp_le_exp.mpr
        have : x ≤ ξ ^ 2 := by nlinarith [hξ.1]
        nlinarith
      nlinarith
    rw [hξeq, show 2 * x - x = x by ring, le_div_iff₀ (by linarith)] at h1
    have h2 : g (2 * x) - g x ≤ 2 * C * (3 * x) ^ N := by
      have a1 := hpoly (2 * x) (by linarith)
      have a2 := hpoly x hx0
      have a3 : C * (1 + 2 * x) ^ N ≤ C * (3 * x) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) N) hC
      have a4 : C * (1 + x) ^ N ≤ C * (3 * x) ^ N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) N) hC
      have := le_abs_self (g (2 * x))
      have := neg_abs_le (g x)
      linarith
    rw [mul_pow] at h2
    nlinarith
  -- `x^N e^{-cx} → 0`
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (N : ℝ) c hc
  have hK : 0 < δ / (2 * C * 3 ^ N + 1) := by positivity
  obtain ⟨x₂, hx₂⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hK))
  set x := max x₁ x₂ with hx
  have hxx₁ : x₁ ≤ x := le_max_left _ _
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxx₁
  have h1 := key x hxx₁
  have h2 := hx₂ x (le_max_right _ _)
  rw [rpow_natCast, lt_div_iff₀ (by positivity)] at h2
  have hemul : exp (c * x) * exp (-c * x) = 1 := by
    rw [← exp_add]; ring_nf; exact exp_zero
  have h3 : δ * x ≤ 2 * C * 3 ^ N * (x ^ N * exp (-c * x)) := by
    have := mul_le_mul_of_nonneg_right h1 (exp_pos (-c * x)).le
    calc δ * x = δ * x * (exp (c * x) * exp (-c * x)) := by rw [hemul, mul_one]
      _ = δ * x * exp (c * x) * exp (-c * x) := by ring
      _ ≤ 2 * C * 3 ^ N * x ^ N * exp (-c * x) := this
      _ = 2 * C * 3 ^ N * (x ^ N * exp (-c * x)) := by ring
  have h4 : 0 ≤ x ^ N * exp (-c * x) := by positivity
  have h5 : 0 ≤ 2 * C * 3 ^ N := by positivity
  nlinarith

/-- Derivative zero on `[x, X]` forces `f X = f x`. -/
lemma eq_of_hasDerivAt_zero {f : ℝ → ℝ} {x X : ℝ} (hxX : x ≤ X)
    (h : ∀ t ∈ Icc x X, HasDerivAt f 0 t) : f X = f x := by
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := f) (φ' := fun _ => 0) (ψ := fun _ => (0 : ℝ))
    (ψ' := fun _ => 0) hxX h (fun t _ => hasDerivAt_const t 0) (fun _ _ => le_rfl)
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun _ => (0 : ℝ)) (φ' := fun _ => 0) (ψ := f)
    (ψ' := fun _ => 0) hxX (fun t _ => hasDerivAt_const t 0) h (fun _ _ => le_rfl)
  simp only [sub_self] at h1 h2
  linarith

/-- `|e^x - e^y| ≤ e^{max x y} |x - y|`. -/
lemma abs_exp_sub_exp_le (x y : ℝ) : |exp x - exp y| ≤ exp (max x y) * |x - y| := by
  rcases le_total y x with hxy | hxy
  · rw [max_eq_left hxy, abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    have h1 := add_one_le_exp (y - x)
    have h2 : exp y = exp x * exp (y - x) := by rw [← exp_add]; ring_nf
    rw [h2]
    have := exp_pos x
    nlinarith
  · rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h1 := add_one_le_exp (x - y)
    have h2 : exp x = exp y * exp (x - y) := by rw [← exp_add]; ring_nf
    rw [h2]
    have := exp_pos y
    nlinarith

end ThermoBlowup
