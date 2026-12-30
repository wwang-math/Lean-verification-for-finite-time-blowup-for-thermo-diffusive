import ThermoBlowup.OuterHolomorphy
import ThermoBlowup.OuterScale
import ThermoBlowup.TransitionParameter

/-!
# Theorem `outv4:theorem`, Corollary `outv4:scale` and Lemma `sectorcoupledv4:outer` in the form of the paper

The estimates are proved in `OuterNumerator.lean` and `OuterRecessive.lean` for the recessive solution that
`RecessiveConstruct.lean` constructs. The paper states the theorem for every nonzero solution `Y` of `Y″ − axY′ = zY` with the
polynomial branch at infinity. Here the two are identified:

* `dec_of_poly`: if `Y` has polynomial growth, `g₋ = e^{−ax²/2}Y` and `g₋′` have Gaussian decay;
* `eq_zero_of_flux`: a solution of `g″ + axg′ = λg` on `[1, ∞)` with Gaussian decay and `g(1) = 0` vanishes, for
  `λ ∉ (−∞, 0]` (the energy identity);
* `poly_branch_eq`: `g₋` is a nonzero multiple of the constructed solution;
* `outv4_theorem_stated`: the theorem with all its assertions;
* `outv4_scale_stated`: Corollary `outv4:scale` with all its assertions;
* `sectorcoupledv4_outer_stated`: the lemma on the wider sector with all its assertions.
-/

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate

namespace ThermoBlowup.OuterStated

/-- Gaussian decay of a function and its derivative: `|g| + |g₁| = O(e^{−ax²/2 + 2x})`. -/
def Dec (a : ℝ) (g g1 : ℝ → ℂ) : Prop :=
  ∃ C X : ℝ, 0 ≤ C ∧ 1 ≤ X ∧ ∀ x ≥ X, ‖g x‖ ≤ C * exp (-(a * x ^ 2 / 2) + 2 * x) ∧
    ‖g1 x‖ ≤ C * exp (-(a * x ^ 2 / 2) + 2 * x)

lemma Dec.sub_mul {a : ℝ} {g g1 k k1 : ℝ → ℂ} (h : Dec a g g1) (h' : Dec a k k1) (c : ℂ) :
    Dec a (fun x => g x - c * k x) (fun x => g1 x - c * k1 x) := by
  obtain ⟨C, X, hC, hX, h1⟩ := h
  obtain ⟨C', X', hC', -, h2⟩ := h'
  refine ⟨C + ‖c‖ * C', max X X', by positivity, hX.trans (le_max_left _ _), fun x hx => ?_⟩
  obtain ⟨a1, a2⟩ := h1 x ((le_max_left _ _).trans hx)
  obtain ⟨b1, b2⟩ := h2 x ((le_max_right _ _).trans hx)
  have hc := norm_nonneg c
  constructor
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul, mul_assoc]
    exact add_le_add a1 (mul_le_mul_of_nonneg_left b1 hc)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul, mul_assoc]
    exact add_le_add a2 (mul_le_mul_of_nonneg_left b2 hc)

/-- The flux `e^{ax²/2}|g₁||g|` tends to zero. -/
lemma Dec.flux {a : ℝ} {g g1 : ℝ → ℂ} (ha : 0 < a) (h : Dec a g g1) :
    Tendsto (fun x => exp (a * x ^ 2 / 2) * (‖g1 x‖ * ‖g x‖)) atTop (𝓝 0) := by
  obtain ⟨C, X, hC, -, h1⟩ := h
  have hlin : Tendsto (fun x : ℝ => x * (-(a / 2) * x + 4)) atTop atBot :=
    tendsto_id.atTop_mul_atBot₀ (tendsto_atBot_add_const_right _ _
      (tendsto_id.const_mul_atTop_of_neg (by linarith)))
  have hexp : Tendsto (fun x : ℝ => C ^ 2 * exp (x * (-(a / 2) * x + 4))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp hlin).const_mul (C ^ 2)
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ hexp
  filter_upwards [eventually_ge_atTop X] with x hx
  obtain ⟨a1, a2⟩ := h1 x hx
  calc exp (a * x ^ 2 / 2) * (‖g1 x‖ * ‖g x‖)
      ≤ exp (a * x ^ 2 / 2) * ((C * exp (-(a * x ^ 2 / 2) + 2 * x)) * (C * exp (-(a * x ^ 2 / 2) + 2 * x))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul a2 a1 (norm_nonneg _) (by positivity)) (exp_pos _).le
    _ = C ^ 2 * (exp (a * x ^ 2 / 2) * exp (-(a * x ^ 2 / 2) + 2 * x) * exp (-(a * x ^ 2 / 2) + 2 * x)) := by ring
    _ = C ^ 2 * exp (x * (-(a / 2) * x + 4)) := by rw [← exp_add, ← exp_add]; congr 2; ring

/-- A function with nonnegative derivative on `[r, ∞)` that vanishes at `r` and at infinity has derivative zero. -/
lemma zero_of_mono {ϕ p : ℝ → ℝ} {r : ℝ} (h : ∀ x ≥ r, HasDerivAt ϕ (p x) x) (hp : ∀ x ≥ r, 0 ≤ p x) (h1 : ϕ r = 0)
    (hlim : Tendsto ϕ atTop (𝓝 0)) : ∀ x > r, p x = 0 := by
  have hmono : MonotoneOn ϕ (Ici r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici r) (fun x hx => (h x hx).continuousAt.continuousWithinAt) ?_ ?_
    · intro x hx
      rw [interior_Ici] at hx
      exact (h x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(h x (le_of_lt hx)).deriv]
      exact hp x (le_of_lt hx)
  have hz : ∀ x ≥ r, ϕ x = 0 := by
    intro x hx
    refine le_antisymm ?_ (by rw [← h1]; exact hmono (mem_Ici.mpr le_rfl) hx hx)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hmono hx (mem_Ici.mpr (hx.trans hy)) hy
  intro x hx
  have h2 : ϕ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact hz y (le_of_lt hy)
  exact (h x hx.le).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h2)

/-- **The energy identity**: a solution of `g″ + axg′ = λg` on `[r, ∞)` with Gaussian decay and `g(r) = 0` vanishes on `[r, ∞)`
if `λ ∉ (−∞, 0]`. -/
theorem eq_zero_of_flux {g g1 : ℝ → ℂ} {a r : ℝ} {lam : ℂ} (ha : 0 < a) (hlam : lam.im ≠ 0 ∨ 0 < lam.re)
    (hg : ∀ x ≥ r, HasDerivAt g (g1 x) x) (hg1 : ∀ x ≥ r, HasDerivAt g1 (lam * g x - (a * x : ℝ) * g1 x) x)
    (h1 : g r = 0) (hd : Dec a g g1) : ∀ x ≥ r, g x = 0 := by
  have hw : ∀ y, HasDerivAt (fun y => Real.exp (a * y ^ 2 / 2)) (Real.exp (a * y ^ 2 / 2) * (a * y)) y := by
    intro y
    have k := (((hasDerivAt_pow 2 y).const_mul a).div_const 2).exp
    refine k.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hΦ : ∀ y ≥ r, HasDerivAt (fun y => ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y)))
      (((Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 : ℝ) : ℂ) + lam * ((Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2 : ℝ) : ℂ)) y := by
    intro y hy
    have hconj : HasDerivAt (fun y => conj (g y)) (conj (g1 y)) y := by
      have := (hg y hy).star; simpa [Complex.star_def] using this
    have k := (hw y).ofReal_comp.mul ((hg1 y hy).fun_mul hconj)
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have e1 : g1 y * conj (g1 y) = ((‖g1 y‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : g y * conj (g y) = ((‖g y‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow] at e1 e2 ⊢
    linear_combination ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * e1 + (((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * lam) * e2
  have hflux : Tendsto (fun y => ((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (hd.flux ha).congr fun y => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), RCLike.norm_conj]
  have h0 : ((Real.exp (a * r ^ 2 / 2) : ℝ) : ℂ) * (g1 r * conj (g r)) = 0 := by rw [h1]; simp
  -- it suffices to find a positive multiple of `|g|²` below the derivative of a real function of the flux
  have hfin : ∀ x > r, g x = 0 := by
    rcases hlam with him | hre
    · obtain ⟨σ, hσ, hσ2⟩ : ∃ σ : ℝ, σ * lam.im = |lam.im| ∧ σ ≠ 0 := by
        rcases le_or_gt 0 lam.im with h | h
        · exact ⟨1, by rw [one_mul, abs_of_nonneg h], one_ne_zero⟩
        · exact ⟨-1, by rw [abs_of_neg h]; ring, by norm_num⟩
      have k := zero_of_mono (ϕ := fun y => σ * (((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y))).im)
        (p := fun y => |lam.im| * (Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2)) (fun y hy => ?_) (fun y _ => by positivity)
        (by rw [h0]; simp) (by
          have := ((Complex.continuous_im.tendsto _).comp hflux).const_mul σ
          simpa using this)
      · intro x hx
        have h2 := k x hx
        rcases mul_eq_zero.mp h2 with h3 | h3
        · exact absurd (abs_eq_zero.mp h3) him
        · rcases mul_eq_zero.mp h3 with h4 | h4
          · exact absurd h4 (exp_pos _).ne'
          · exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h4)
      · have h2 := ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hΦ y hy))).const_mul σ
        refine h2.congr_deriv ?_
        rw [← hσ]
        simp only [Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
          zero_add]
        ring
    · have k := zero_of_mono (ϕ := fun y => (((Real.exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (g1 y * conj (g y))).re)
        (p := fun y => Real.exp (a * y ^ 2 / 2) * ‖g1 y‖ ^ 2 + lam.re * (Real.exp (a * y ^ 2 / 2) * ‖g y‖ ^ 2))
        (fun y hy => ?_) (fun y _ => by positivity) (by rw [h0]; simp) (by
          have := (Complex.continuous_re.tendsto 0).comp hflux
          rw [Complex.zero_re] at this
          exact this)
      · intro x hx
        have h2 := k x hx
        have h3 : 0 ≤ Real.exp (a * x ^ 2 / 2) * ‖g1 x‖ ^ 2 := by positivity
        have h4 : 0 ≤ lam.re * (Real.exp (a * x ^ 2 / 2) * ‖g x‖ ^ 2) := by positivity
        have h5 : lam.re * (Real.exp (a * x ^ 2 / 2) * ‖g x‖ ^ 2) = 0 := by
          have h2' : Real.exp (a * x ^ 2 / 2) * ‖g1 x‖ ^ 2 + lam.re * (Real.exp (a * x ^ 2 / 2) * ‖g x‖ ^ 2) = 0 := h2
          linarith
        rcases mul_eq_zero.mp h5 with h6 | h6
        · exact absurd h6 hre.ne'
        · rcases mul_eq_zero.mp h6 with h7 | h7
          · exact absurd h7 (exp_pos _).ne'
          · exact norm_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp h7)
      · have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hΦ y hy)
        refine h2.congr_deriv ?_
        simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
          sub_zero]
  intro x hx
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h]; exact h1
  · exact hfin x h

/-- `(1 + x)^N ≤ κe^x` for `x ≥ 0`. -/
lemma pow_le_exp (N : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ N ≤ κ * exp x := by
  refine ⟨N.factorial * exp 1, by positivity, fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp (1 + x) (by linarith) N
  rw [div_le_iff₀ (by positivity), exp_add] at h
  linarith

set_option maxHeartbeats 1600000 in
/-- **Polynomial growth gives Gaussian decay**: if `Y″ − axY′ = zY` on `[1, ∞)` and `|Y| ≤ K(1 + x)^N`, then `g₋ = e^{−ax²/2}Y`
and `g₋′ = e^{−ax²/2}(Y′ − axY)` have Gaussian decay. Only `Y` is assumed to have polynomial growth. -/
theorem dec_of_poly {a : ℝ} {z : ℂ} {Y Y1 : ℝ → ℂ} (ha : 4 ≤ a) (hY : ∀ x ≥ 1, HasDerivAt Y (Y1 x) x)
    (hY1 : ∀ x ≥ 1, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x)
    (hpoly : ∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) :
    Dec a (fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x)
      (fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x)) := by
  obtain ⟨K, N, hK⟩ := hpoly
  obtain ⟨κ, hκ, hκ'⟩ := pow_le_exp N
  have hK0 : 0 ≤ K := by
    have h := (norm_nonneg _).trans (hK 1 le_rfl)
    exact nonneg_of_mul_nonneg_left h (by positivity)
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = K * κ := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hYb : ∀ x ≥ 1, ‖Y x‖ ≤ K₀ * exp x := fun x hx => by
    refine (hK x hx).trans ?_
    rw [hK₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hκ' x (by linarith)) hK0
  -- `Z = e^{−ax²/2}Y′`, `Z′ = ze^{−ax²/2}Y`
  have hE : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-(a * y ^ 2 / 2))) (Real.exp (-(a * y ^ 2 / 2)) * (-(a * y))) y := by
    intro y
    have k := ((((hasDerivAt_pow 2 y).const_mul a).div_const 2).neg).exp
    refine k.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.neg_apply]
    ring
  have hZ : ∀ y ≥ 1, HasDerivAt (fun y => ((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y)
      (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * (z * Y y)) y := by
    intro y hy
    have k := (hE y).ofReal_comp.fun_mul (hY1 y hy)
    refine k.congr_deriv ?_
    push_cast
    ring
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = ‖z‖ * K₀ := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  have hexp : ∀ y : ℝ, exp (-(a * y ^ 2 / 2)) * exp y = exp (-(a * y ^ 2 / 2) + y) := fun y => (exp_add _ _).symm
  have hZb : ∀ y ≥ 1, ‖((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * (z * Y y)‖ ≤ K₁ * exp (-(a * y ^ 2 / 2) + y) := by
    intro y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), norm_mul, ← hexp, hK₁]
    calc _ ≤ exp (-(a * y ^ 2 / 2)) * (‖z‖ * (K₀ * exp y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hYb y hy) (norm_nonneg _)) (exp_pos _).le
      _ = _ := by ring
  have hψ : ∀ y : ℝ, HasDerivAt (fun y => exp (-(a * y ^ 2 / 2) + y)) (exp (-(a * y ^ 2 / 2) + y) * (-(a * y) + 1)) y := by
    intro y
    have k := (((((hasDerivAt_pow 2 y).const_mul a).div_const 2).neg).add (hasDerivAt_id' y)).exp
    refine (k.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    simp only [Nat.cast_ofNat, Pi.add_apply, Pi.neg_apply]
    ring
  -- increments of `Z`
  have hinc : ∀ x₀ ≥ 1, ∀ y ≥ x₀, ‖((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y -
      ((exp (-(a * x₀ ^ 2 / 2)) : ℝ) : ℂ) * Y1 x₀‖ ≤ K₁ * exp (-(a * x₀ ^ 2 / 2) + x₀) := by
    intro x₀ hx₀ y hy
    have k := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := x₀) (b := y)
      (f := fun t => ((exp (-(a * t ^ 2 / 2)) : ℝ) : ℂ) * Y1 t - ((exp (-(a * x₀ ^ 2 / 2)) : ℝ) : ℂ) * Y1 x₀)
      (f' := fun t => ((exp (-(a * t ^ 2 / 2)) : ℝ) : ℂ) * (z * Y t))
      (B := fun t => K₁ * (exp (-(a * x₀ ^ 2 / 2) + x₀) - exp (-(a * t ^ 2 / 2) + t)))
      (B' := fun t => K₁ * -(exp (-(a * t ^ 2 / 2) + t) * (-(a * t) + 1)))
      (fun t ht => ((hZ t (hx₀.trans ht.1)).sub_const _).continuousAt.continuousWithinAt)
      (fun t ht => ((hZ t (hx₀.trans ht.1)).sub_const _).hasDerivWithinAt)
      (by simp) (fun t _ => ((((hψ t).const_sub _).const_mul _).continuousAt).continuousWithinAt)
      (fun t _ => (((hψ t).const_sub _).const_mul _).hasDerivWithinAt)
      (fun t ht => by
        refine (hZb t (hx₀.trans ht.1)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hK₁0
        have h1 : 1 ≤ t := hx₀.trans ht.1
        have h2 := exp_pos (-(a * t ^ 2 / 2) + t)
        have h3 : 2 ≤ a * t := by nlinarith
        nlinarith)
    refine (k (right_mem_Icc.mpr hy)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hK₁0
    linarith [exp_pos (-(a * y ^ 2 / 2) + y)]
  -- `|Z(x)| ≤ K₁e^{−ax²/2 + x}`; otherwise `Y` grows faster than a polynomial
  have hZbd : ∀ x₀ ≥ 1, ‖((exp (-(a * x₀ ^ 2 / 2)) : ℝ) : ℂ) * Y1 x₀‖ ≤ K₁ * exp (-(a * x₀ ^ 2 / 2) + x₀) := by
    intro x₀ hx₀
    by_contra hcon
    push Not at hcon
    obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = ((exp (-(a * x₀ ^ 2 / 2)) : ℝ) : ℂ) * Y1 x₀ := ⟨_, rfl⟩
    rw [← hζ] at hcon
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖ζ‖ - K₁ * exp (-(a * x₀ ^ 2 / 2) + x₀) := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hζ0 : 0 < ‖ζ‖ := lt_of_le_of_lt (by positivity) hcon
    have hre : ∀ y ≥ x₀, ‖ζ‖ * δ ≤ (conj ζ * (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y)).re := by
      intro y hy
      have k := hinc x₀ hx₀ y hy
      rw [← hζ] at k
      have e1 : (conj ζ * (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y)).re =
          ‖ζ‖ ^ 2 + (conj ζ * (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y - ζ)).re := by
        have e2 : (conj ζ * ζ).re = ‖ζ‖ ^ 2 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [← e2, ← Complex.add_re]; congr 1; ring
      have e3 := (abs_le.mp (Complex.abs_re_le_norm (conj ζ * (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y - ζ)))).1
      rw [norm_mul, RCLike.norm_conj] at e3
      have e4 := mul_le_mul_of_nonneg_left k hζ0.le
      rw [e1, hδ]
      nlinarith
    -- the real function `F = Re(ζ̄Y)`
    have hF : ∀ y ≥ x₀, HasDerivAt (fun y => (conj ζ * Y y).re) ((conj ζ * Y1 y).re) y := by
      intro y hy
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((hY y (hx₀.trans hy)).const_mul (conj ζ))
    have hF' : ∀ y ≥ x₀, ‖ζ‖ * δ * exp (2 * y) ≤ (conj ζ * Y1 y).re := by
      intro y hy
      have h1 : 1 ≤ y := hx₀.trans hy
      have e1 : conj ζ * Y1 y = ((exp (a * y ^ 2 / 2) : ℝ) : ℂ) * (conj ζ * (((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) * Y1 y)) := by
        have e2 : ((exp (a * y ^ 2 / 2) : ℝ) : ℂ) * ((exp (-(a * y ^ 2 / 2)) : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, ← exp_add]; simp
        linear_combination (-(conj ζ * Y1 y)) * e2
      rw [e1, Complex.re_ofReal_mul]
      have h2 : exp (2 * y) ≤ exp (a * y ^ 2 / 2) := exp_le_exp.mpr (by nlinarith)
      have h3 := hre y hy
      have h4 : 0 ≤ ‖ζ‖ * δ := by positivity
      calc _ = exp (2 * y) * (‖ζ‖ * δ) := by ring
        _ ≤ _ := mul_le_mul h2 h3 h4 (exp_pos _).le
    have hlow : ∀ y ≥ x₀, ‖ζ‖ * δ * (exp (2 * y) - exp (2 * x₀)) / 2 ≤ (conj ζ * Y y).re - (conj ζ * Y x₀).re := by
      intro y hy
      have k : MonotoneOn (fun t => (conj ζ * Y t).re - ‖ζ‖ * δ * exp (2 * t) / 2) (Ici x₀) := by
        have hd : ∀ t ≥ x₀, HasDerivAt (fun t => (conj ζ * Y t).re - ‖ζ‖ * δ * exp (2 * t) / 2)
            ((conj ζ * Y1 t).re - ‖ζ‖ * δ * exp (2 * t)) t := by
          intro t ht
          have k1 := ((((hasDerivAt_id' t).const_mul 2).exp).const_mul (‖ζ‖ * δ)).div_const 2
          exact ((hF t ht).fun_sub k1).congr_deriv (by ring)
        refine monotoneOn_of_deriv_nonneg (convex_Ici x₀) (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
        · intro t ht
          rw [interior_Ici] at ht
          exact (hd t (le_of_lt ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          rw [(hd t (le_of_lt ht)).deriv]
          linarith [hF' t (le_of_lt ht)]
      have k2 := k (mem_Ici.mpr le_rfl) (mem_Ici.mpr hy) hy
      simp only at k2
      linarith
    -- contradiction for large `y`
    have hup : ∀ y ≥ x₀, (conj ζ * Y y).re - (conj ζ * Y x₀).re ≤ ‖ζ‖ * (K₀ * exp y) + ‖ζ‖ * ‖Y x₀‖ := by
      intro y hy
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (conj ζ * Y y))).2
      have h2 := (abs_le.mp (Complex.abs_re_le_norm (conj ζ * Y x₀))).1
      rw [norm_mul, RCLike.norm_conj] at h1 h2
      have h3 := mul_le_mul_of_nonneg_left (hYb y (hx₀.trans hy)) hζ0.le
      linarith
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = ‖Y x₀‖ + δ * exp (2 * x₀) / 2 := ⟨_, rfl⟩
    have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
    have hall : ∀ y ≥ x₀, δ * exp y ^ 2 / 2 ≤ K₀ * exp y + c₀ := by
      intro y hy
      have h1 := (hlow y hy).trans (hup y hy)
      have h2 : exp (2 * y) = exp y ^ 2 := by rw [← exp_nat_mul]; norm_num
      rw [h2] at h1
      have h3 : ‖ζ‖ * (δ * exp y ^ 2 / 2) ≤ ‖ζ‖ * (K₀ * exp y + c₀) := by rw [hc₀]; linarith
      exact le_of_mul_le_mul_left h3 hζ0
    obtain ⟨t, ht⟩ : ∃ t, t = 2 * (K₀ + c₀ + 1) / δ + exp x₀ + 1 := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by rw [ht]; have : 0 ≤ 2 * (K₀ + c₀ + 1) / δ := by positivity
                           linarith [exp_pos x₀]
    have htx : exp x₀ ≤ t := by rw [ht]; have : 0 ≤ 2 * (K₀ + c₀ + 1) / δ := by positivity
                                linarith
    have htδ : 2 * (K₀ + c₀ + 1) ≤ δ * t := by
      have h1 : 2 * (K₀ + c₀ + 1) / δ ≤ t := by rw [ht]; linarith [exp_pos x₀]
      rw [div_le_iff₀ hδ0] at h1
      linarith
    have h1 := hall (log t) (by rw [ge_iff_le, Real.le_log_iff_exp_le (by linarith)]; exact htx)
    rw [exp_log (by linarith)] at h1
    nlinarith
  refine ⟨K₁ + a * K₀, 1, by positivity, le_rfl, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
  have h1e : 1 ≤ exp x := one_le_exp hx0.le
  have h2x : exp (-(a * x ^ 2 / 2) + 2 * x) = exp (-(a * x ^ 2 / 2) + x) * exp x := by rw [← exp_add]; congr 1; ring
  have hψ0 := exp_pos (-(a * x ^ 2 / 2) + x)
  have hEY : ‖((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x‖ ≤ K₀ * exp (-(a * x ^ 2 / 2) + x) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← hexp]
    calc _ ≤ exp (-(a * x ^ 2 / 2)) * (K₀ * exp x) := mul_le_mul_of_nonneg_left (hYb x hx) (exp_pos _).le
      _ = _ := by ring
  constructor
  · refine hEY.trans ?_
    rw [h2x]
    calc K₀ * exp (-(a * x ^ 2 / 2) + x) = K₀ * (exp (-(a * x ^ 2 / 2) + x) * 1) := by ring
      _ ≤ (K₁ + a * K₀) * (exp (-(a * x ^ 2 / 2) + x) * exp x) := by
        refine mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left h1e hψ0.le) (by positivity) (by positivity)
  · have e1 : ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x) =
        ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y1 x - (a * x : ℝ) * (((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x) := by ring
    beta_reduce
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul ((a * x : ℝ) : ℂ), Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a * x)]
    have h3 := hZbd x hx
    have h4 := mul_le_mul_of_nonneg_left hEY (by positivity : 0 ≤ a * x)
    rw [h2x]
    have h5 : K₁ * exp (-(a * x ^ 2 / 2) + x) ≤ K₁ * (exp (-(a * x ^ 2 / 2) + x) * exp x) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hψ0.le h1e) hK₁0
    have h6 : a * x * (K₀ * exp (-(a * x ^ 2 / 2) + x)) ≤ a * K₀ * (exp (-(a * x ^ 2 / 2) + x) * exp x) := by
      calc _ = a * K₀ * (exp (-(a * x ^ 2 / 2) + x) * x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxe hψ0.le) (by positivity)
    linarith

set_option maxHeartbeats 1600000 in
/-- The constructed recessive solution has Gaussian decay. -/
theorem dec_of_recessive {a : ℝ} {lam : ℂ} {gm gm1 : ℝ → ℂ} (ha : 0 < a) (hsec : -(1 / 48 * ‖lam‖) ≤ lam.re)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hnz : ∀ x, gm x ≠ 0)
    (hlim : Tendsto (fun x => gm1 x / gm x - rootVm a lam x) atTop (𝓝 0)) : Dec a gm gm1 := by
  -- far out, `|Q − ax| ≤ 1` and `|g′/g − v₋| ≤ 1/2`
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, ∀ x ≥ X₁, ‖gm1 x / gm x - rootVm a lam x‖ ≤ 1 / 2 := by
    have h := (tendsto_zero_iff_norm_tendsto_zero.mp hlim)
    obtain ⟨X₁, h1⟩ := eventually_atTop.mp ((tendsto_order.1 h).2 (1 / 2) (by norm_num))
    exact ⟨X₁, fun x hx => (h1 x hx).le⟩
  obtain ⟨X, hX⟩ : ∃ X, X = max (max X₁ 1) (4 * ‖lam‖ / a) := ⟨_, rfl⟩
  have hX1 : 1 ≤ X := by rw [hX]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hq : ∀ x ≥ X, (gm1 x / gm x).re ≤ -(a * x) + 1 ∧ ‖gm1 x / gm x‖ ≤ a * x + 1 := by
    intro x hx
    have hx1 : 1 ≤ x := hX1.trans hx
    have hx0 : 0 < x := by linarith
    have hax : 0 < a * x := by positivity
    have h1 := hX₁ x (((le_max_left _ _).trans (le_max_left _ _)).trans (by rw [← hX]; exact hx))
    have h2 : 4 * ‖lam‖ ≤ a * x := by
      have h3 : 4 * ‖lam‖ / a ≤ x := (le_max_right _ _).trans (by rw [← hX]; exact hx)
      rw [div_le_iff₀ ha] at h3; linarith
    obtain ⟨hsq, -, hre⟩ := rootQ_facts (a := a) one_pos (by norm_num) (by norm_num) hsec x
    have hQre : 0 ≤ (rootQ a 1 lam x).re := le_trans (by positivity) hre
    have hprod : (rootQ a 1 lam x - (a * x : ℝ)) * (rootQ a 1 lam x + (a * x : ℝ)) = 4 * lam := by
      unfold rootW at hsq
      push_cast at hsq ⊢
      linear_combination hsq
    have hsum : a * x ≤ ‖rootQ a 1 lam x + (a * x : ℝ)‖ := by
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.ofReal_re]; linarith
    have hdiff : ‖rootQ a 1 lam x - (a * x : ℝ)‖ ≤ 1 := by
      have h3 : ‖rootQ a 1 lam x - (a * x : ℝ)‖ * ‖rootQ a 1 lam x + (a * x : ℝ)‖ = 4 * ‖lam‖ := by
        rw [← norm_mul, hprod, norm_mul]; norm_num
      have h4 := mul_le_mul_of_nonneg_left hsum (norm_nonneg (rootQ a 1 lam x - (a * x : ℝ)))
      by_contra hcon
      push Not at hcon
      nlinarith
    have hv : rootVm a lam x = -((a * x : ℝ) : ℂ) - (rootQ a 1 lam x - (a * x : ℝ)) / 2 := by unfold rootVm; ring
    have hhalf : ‖(rootQ a 1 lam x - (a * x : ℝ)) / 2‖ ≤ 1 / 2 := by
      rw [norm_div, show ‖(2 : ℂ)‖ = 2 by simp]; linarith
    have e1 : gm1 x / gm x = -((a * x : ℝ) : ℂ) + ((gm1 x / gm x - rootVm a lam x) - (rootQ a 1 lam x - (a * x : ℝ)) / 2) := by
      rw [hv]; ring
    have h5 : ‖(gm1 x / gm x - rootVm a lam x) - (rootQ a 1 lam x - (a * x : ℝ)) / 2‖ ≤ 1 :=
      (norm_sub_le _ _).trans (by linarith)
    constructor
    · rw [e1, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
      have := Complex.re_le_norm ((gm1 x / gm x - rootVm a lam x) - (rootQ a 1 lam x - (a * x : ℝ)) / 2)
      linarith
    · rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hax]
      linarith
  -- `|g|²e^{ax² − 2x}` decreases
  have hφ : ∀ x, HasDerivAt (fun x => ‖gm x‖ ^ 2 * exp (a * x ^ 2 - 2 * x))
      ((2 * (gm1 x / gm x).re + (2 * a * x - 2)) * (‖gm x‖ ^ 2 * exp (a * x ^ 2 - 2 * x))) x := by
    intro x
    have h1 := (hm x).norm_sq
    have h2 := ((((hasDerivAt_pow 2 x).const_mul a).fun_sub ((hasDerivAt_id' x).const_mul 2))).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    have h3 : inner ℝ (gm x) (gm1 x) = ‖gm x‖ ^ 2 * (gm1 x / gm x).re := by
      have h4 : gm1 x = (gm1 x / gm x) * gm x := (div_mul_cancel₀ _ (hnz x)).symm
      rw [Complex.inner]
      conv_lhs => rw [h4]
      have h5 : gm1 x / gm x * gm x * (starRingEnd ℂ) (gm x) = ((‖gm x‖ ^ 2 : ℝ) : ℂ) * (gm1 x / gm x) := by
        have h6 : gm x * conj (gm x) = ((‖gm x‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [← h6]; ring
      rw [h5, Complex.re_ofReal_mul]
    rw [h3]
    simp only [Nat.cast_ofNat]
    ring
  have hanti : AntitoneOn (fun x => ‖gm x‖ ^ 2 * exp (a * x ^ 2 - 2 * x)) (Ici X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici X) (fun x _ => (hφ x).continuousAt.continuousWithinAt)
      (fun x _ => (hφ x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hφ x).deriv]
    have h1 := (hq x (le_of_lt hx)).1
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = √(‖gm X‖ ^ 2 * exp (a * X ^ 2 - 2 * X)) := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; exact Real.sqrt_nonneg _
  refine ⟨(a + 1) * B, X, by positivity, hX1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hX1.trans hx
  have hgb : ‖gm x‖ ≤ B * exp (-(a * x ^ 2 / 2) + x) := by
    have h1 := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
    simp only at h1
    have h2 : (‖gm x‖ * exp (a * x ^ 2 / 2 - x)) ^ 2 ≤ B ^ 2 := by
      rw [hB, Real.sq_sqrt (by positivity), mul_pow, ← exp_nat_mul]
      have e : ((2 : ℕ) : ℝ) * (a * x ^ 2 / 2 - x) = a * x ^ 2 - 2 * x := by push_cast; ring
      rw [e]; exact h1
    have h3 := (sq_le_sq₀ (by positivity) hB0).mp h2
    have h4 : exp (a * x ^ 2 / 2 - x) * exp (-(a * x ^ 2 / 2) + x) = 1 := by rw [← exp_add]; simp
    calc ‖gm x‖ = ‖gm x‖ * exp (a * x ^ 2 / 2 - x) * exp (-(a * x ^ 2 / 2) + x) := by rw [mul_assoc, h4, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (exp_pos _).le
  have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
  have h1e : 1 ≤ exp x := one_le_exp (by linarith)
  have h2x : exp (-(a * x ^ 2 / 2) + 2 * x) = exp (-(a * x ^ 2 / 2) + x) * exp x := by rw [← exp_add]; congr 1; ring
  have hψ0 := exp_pos (-(a * x ^ 2 / 2) + x)
  constructor
  · refine hgb.trans ?_
    rw [h2x]
    calc B * exp (-(a * x ^ 2 / 2) + x) = B * (exp (-(a * x ^ 2 / 2) + x) * 1) := by ring
      _ ≤ (a + 1) * B * (exp (-(a * x ^ 2 / 2) + x) * exp x) :=
        mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_left h1e hψ0.le) (by positivity) (by positivity)
  · have h1 : ‖gm1 x‖ = ‖gm1 x / gm x‖ * ‖gm x‖ := by rw [← norm_mul, div_mul_cancel₀ _ (hnz x)]
    rw [h1, h2x]
    have h2 := (hq x hx).2
    have h3 : a * x + 1 ≤ (a + 1) * exp x := by nlinarith
    calc _ ≤ ((a + 1) * exp x) * (B * exp (-(a * x ^ 2 / 2) + x)) :=
          mul_le_mul (h2.trans h3) hgb (norm_nonneg _) (by positivity)
      _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- **The polynomial branch is unique up to a factor**: `g₋ = e^{−ax²/2}Y = c·g₀` and `g₋′ = c·g₀′` on `[r, ∞)` with `c ≠ 0`, for
the constructed recessive solution `g₀` (`r ≤ 1`). -/
theorem poly_branch_eq {a r : ℝ} {z : ℂ} {Y Y1 gm gm1 gm2 : ℝ → ℂ} (ha : 4 ≤ a) (hr : r ≤ 1)
    (hsec : -(1 / 48 * ‖z - a‖) ≤ (z - a).re) (hlam : (z - a).im ≠ 0 ∨ 0 < (z - a).re)
    (hm : ∀ x, HasDerivAt gm (gm1 x) x) (hm1 : ∀ x, HasDerivAt gm1 (gm2 x) x)
    (hodem : ∀ x, r ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x) (hnz : ∀ x, gm x ≠ 0)
    (hlim : Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0))
    (hY : ∀ x ≥ r, HasDerivAt Y (Y1 x) x) (hY1 : ∀ x ≥ r, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x)
    (hY0 : ∃ x ≥ r, Y x ≠ 0) (hpoly : ∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x ≥ r, ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x = c * gm x ∧
      ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x) = c * gm1 x := by
  have ha0 : 0 < a := by linarith
  have hE : ∀ y : ℝ, HasDerivAt (fun y => Real.exp (-(a * y ^ 2 / 2))) (Real.exp (-(a * y ^ 2 / 2)) * (-(a * y))) y := by
    intro y
    have k := ((((hasDerivAt_pow 2 y).const_mul a).div_const 2).neg).exp
    refine k.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.neg_apply]
    ring
  have hg : ∀ x ≥ r, HasDerivAt (fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x)
      (((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x)) x := by
    intro x hx
    have k := (hE x).ofReal_comp.fun_mul (hY x hx)
    refine k.congr_deriv ?_
    push_cast
    ring
  have hg1 : ∀ x ≥ r, HasDerivAt (fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x))
      ((z - a) * (((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x) -
        (a * x : ℝ) * (((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x))) x := by
    intro x hx
    have hlin : HasDerivAt (fun x : ℝ => (((a * x : ℝ)) : ℂ)) (a : ℂ) x := by
      have := ((hasDerivAt_id' x).const_mul a).ofReal_comp
      refine this.congr_deriv ?_
      simp
    have k := (hE x).ofReal_comp.fun_mul ((hY1 x hx).fun_sub (hlin.fun_mul (hY x hx)))
    refine k.congr_deriv ?_
    push_cast
    ring
  have hd1 := dec_of_poly ha (fun x hx => hY x (hr.trans hx)) (fun x hx => hY1 x (hr.trans hx)) hpoly
  have hd2 := dec_of_recessive ha0 hsec hm hnz hlim
  obtain ⟨c, hc⟩ : ∃ c, c = ((exp (-(a * r ^ 2 / 2)) : ℝ) : ℂ) * Y r / gm r := ⟨_, rfl⟩
  have hzero := eq_zero_of_flux ha0 hlam (g := fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x - c * gm x)
    (g1 := fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x) - c * gm1 x)
    (fun x hx => (hg x hx).fun_sub ((hm x).const_mul c))
    (fun x hx => ((hg1 x hx).fun_sub ((hm1 x).const_mul c)).congr_deriv (by
      have h1 := hodem x hx
      linear_combination (-c) * h1))
    (by
      show ((exp (-(a * r ^ 2 / 2)) : ℝ) : ℂ) * Y r - c * gm r = 0
      rw [hc, div_mul_cancel₀ _ (hnz r), sub_self])
    (hd1.sub_mul hd2 c)
  have hzero' : ∀ x ≥ r, ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * (Y1 x - (a * x : ℝ) * Y x) - c * gm1 x = 0 := by
    intro x hx
    have h1 := ((hg x hx).fun_sub ((hm x).const_mul c)).hasDerivWithinAt (s := Ici x)
    have h2 : HasDerivWithinAt (fun x => ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x - c * gm x) 0 (Ici x) x :=
      (hasDerivWithinAt_const x (Ici x) (0 : ℂ)).congr (fun y hy => hzero y (hx.trans hy)) (hzero x hx)
    exact (uniqueDiffWithinAt_Ici x).eq_deriv _ h1 h2
  refine ⟨c, ?_, fun x hx => ⟨sub_eq_zero.mp (hzero x hx), sub_eq_zero.mp (hzero' x hx)⟩⟩
  intro hc0
  obtain ⟨x, hx, hYx⟩ := hY0
  have h1 : ((exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x - c * gm x = 0 := hzero x hx
  rw [hc0, zero_mul, sub_zero] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact absurd (Complex.ofReal_eq_zero.mp h2) (exp_pos _).ne'
  · exact hYx h2

set_option maxHeartbeats 3200000 in
/-- **Theorem `outv4:theorem` (quantitative scalar transition exclusion), as stated.** Fix `ν ∈ [1/2, 1)` and the strip constant
`c_strip ≤ 1`. There are `M > 1`, `a₀ > 1` and `C ≥ 1` such that for `a ≥ a₀`, `0 ≤ μ ≤ 1`, `Re z ≥ −c_strip a` and
`|λ| ≥ Ma`, `λ = z − a`, the following holds. Let `g₁, g_ν` be the solutions of `dg″ + axg′ = λ_dg`, `g(0) = 1`, `g′(0) = 0`
(`λ_1 = λ`, `λ_ν = λ − μ`), and let `Y` be a nonzero solution of `Y″ − axY′ = zY` on `[1, ∞)` with polynomial growth,
`g₋ = e^{−ax²/2}Y`. Then `g₁, g_ν` have no zero on `[0, 1]`, `g₋` has no zero on `[1, ∞)`, the denominator `V₁(1) − U(1)` is
not zero, and `c_out = (V_ν(1) − V₁(1))/(V₁(1) − U(1))` satisfies `(outv4:bound)`; in particular `|c_out|^{−1} ≤ Ca²`. With the
principal roots `Q_d = (a² + 4dλ)^{1/2}` and `Δ = (Q_ν − a)/(2ν) − (Q₁ − a)/2`, the identity `(outv4:Delta)` and the estimates
`(outv4:num)`, `(outv4:den)` hold. -/
theorem outv4_theorem_stated {ν cs : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hcs : cs ≤ 1) :
    ∃ M a₀ C : ℝ, 1 < M ∧ 1 < a₀ ∧ 1 ≤ C ∧ ∀ (a μ : ℝ) (z : ℂ), a₀ ≤ a → 0 ≤ μ → μ ≤ 1 → -(cs * a) ≤ z.re →
      M * a ≤ ‖z - a‖ → ∀ g g1 h h1 Y Y1 : ℝ → ℂ,
      (∀ x, HasDerivAt g (g1 x) x) → (∀ x, HasDerivAt g1 ((z - a) * g x - (a * x : ℝ) * g1 x) x) → g 0 = 1 → g1 0 = 0 →
      (∀ x, HasDerivAt h (h1 x) x) → (∀ x, HasDerivAt h1 (((z - a - μ) * h x - (a * x : ℝ) * h1 x) / ν) x) → h 0 = 1 →
      h1 0 = 0 →
      (∀ x ≥ 1, HasDerivAt Y (Y1 x) x) → (∀ x ≥ 1, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x) →
      (∃ x ≥ 1, Y x ≠ 0) → (∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) →
      let lam : ℂ := z - a
      let gm : ℝ → ℂ := fun x => ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x
      let V1 := g1 1 / g 1
      let Vν := h1 1 / h 1
      let U := deriv gm 1 / gm 1
      let cout := (Vν - V1) / (V1 - U)
      let Q : ℝ → ℂ := fun d => ((a : ℂ) ^ 2 + 4 * d * lam) ^ (2⁻¹ : ℂ)
      let Δ := (Q ν - a) / (2 * ν) - (Q 1 - a) / 2
      (∀ x ∈ Icc (0 : ℝ) 1, g x ≠ 0) ∧ (∀ x ∈ Icc (0 : ℝ) 1, h x ≠ 0) ∧ (∀ x ≥ 1, gm x ≠ 0) ∧ V1 - U ≠ 0 ∧
      C⁻¹ * (‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2) ≤ ‖cout‖ ∧ ‖cout‖ ≤ C * (‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2) ∧
      cout ≠ 0 ∧ ‖cout‖⁻¹ ≤ C * a ^ 2 ∧
      Δ = 8 * (1 - ν) * lam ^ 2 / ((Q 1 + Q ν) * (a + Q ν) * (a + Q 1)) ∧
      ‖Vν - V1 - Δ‖ ≤ 1 / 2 * ‖Δ‖ ∧ ‖V1 - U - Q 1‖ ≤ C := by
  have hνpos : 0 < 1 - ν := by linarith
  have hν : 0 < ν := by linarith
  refine ⟨248832 / (1 - ν), 200, 2000 / (1 - ν), ?_, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ hνpos]; linarith
  · rw [le_div_iff₀ hνpos]; linarith
  intro a μ z ha hμ0 hμ1 hz hMz g g1 h h1 Y Y1 hg hg1 hg0 hneug hh hh1 hh0 hneuh hY hY1 hY0 hpoly lam gm V1 Vν U cout Q Δ
  have ha0 : 0 < a := by linarith
  have hM : 248832 * a ≤ (1 - ν) * ‖lam‖ := by
    have h2 : 248832 / (1 - ν) * a ≤ ‖lam‖ := hMz
    rw [div_mul_eq_mul_div, div_le_iff₀ hνpos] at h2
    linarith
  have hlamn : 0 ≤ ‖lam‖ := norm_nonneg _
  have hbig : 248832 * a ≤ ‖lam‖ := by nlinarith
  have hlam0 : lam ≠ 0 := by rw [← norm_pos_iff]; linarith
  have hre : -(2 * a) ≤ lam.re := by
    have : lam.re = z.re - a := by simp [lam]
    rw [this]; nlinarith
  have hsec : -(1 / 48 * ‖lam‖) ≤ lam.re := by linarith
  have hslit : lam.im ≠ 0 ∨ 0 < lam.re := sector_not_nonpos (s := 1 / 48) (by norm_num) hlam0 hsec
  have hslit' : (lam - μ).im ≠ 0 ∨ 0 < (lam - μ).re := by
    rcases hslit with h2 | h2
    · left; simpa using h2
    · by_cases h3 : lam.im = 0
      · right
        have h4 : ‖lam‖ = |lam.re| := by
          have := Complex.sq_norm lam
          rw [Complex.normSq_apply, h3] at this
          rw [← Real.sqrt_sq hlamn, this, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
        rw [abs_of_pos h2] at h4
        rw [Complex.sub_re, Complex.ofReal_re]; linarith
      · left; simpa using h3
  -- the constructed recessive solution and its identification with `Y`
  obtain ⟨g₀, g₀1, g₀2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 1) (lam := lam) ha0 one_pos (by linarith) hsec hlam0
  obtain ⟨c, hc0, hc⟩ := poly_branch_eq (a := a) (r := 1) (z := z) (by linarith) le_rfl hsec hslit hm hm1 hodem hmnz hmlim hY hY1 hY0 hpoly
  have hgmnz : ∀ x ≥ 1, gm x ≠ 0 := fun x hx => by
    show ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x ≠ 0
    rw [(hc x hx).1]; exact mul_ne_zero hc0 (hmnz x)
  have hgmd : deriv gm 1 = c * g₀1 1 := by
    have hE : HasDerivAt (fun y => Real.exp (-(a * y ^ 2 / 2))) (Real.exp (-(a * (1 : ℝ) ^ 2 / 2)) * (-(a * 1))) (1 : ℝ) := by
      have k := ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul a).div_const 2).neg).exp
      refine k.congr_deriv ?_
      simp only [Nat.cast_ofNat, Pi.neg_apply]
      ring
    have k := hE.ofReal_comp.fun_mul (hY 1 le_rfl)
    have k2 : deriv gm 1 = _ := k.deriv
    rw [k2, ← (hc 1 le_rfl).2]
    push_cast
    ring
  have hU : U = g₀1 1 / g₀ 1 := by
    show deriv gm 1 / gm 1 = _
    have h2 : gm 1 = c * g₀ 1 := (hc 1 le_rfl).1
    rw [hgmd, h2, mul_div_mul_left _ _ hc0]
  -- the equations in the form of the earlier modules
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have hh1c : Continuous h1 := continuous_iff_continuousAt.mpr fun x => (hh1 x).continuousAt
  have hodeg : ∀ x ∈ Icc (0 : ℝ) 1, (lam * g x - (a * x : ℝ) * g1 x) + (a * x : ℝ) * g1 x = lam * g x := fun x _ => by ring
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  have hodeh : ∀ x ∈ Icc (0 : ℝ) 1,
      (ν : ℂ) * (((lam - μ) * h x - (a * x : ℝ) * h1 x) / ν) + (a * x : ℝ) * h1 x = (lam - μ) * h x := fun x _ => by
    rw [mul_div_cancel₀ _ hνC]; ring
  obtain ⟨hD, hlo, hup⟩ := outer_cout_bounds ha hν0 hν1 hμ0 hμ1 hre hM hg hg1 hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh
    hneuh hh0 hm hm1 hmc hm1c hodem (fun x _ => hmnz x) hmlim
  obtain ⟨-, -, hnum⟩ := outer_numerator_error (a := a) (by linarith) hν0 hν1 hμ0 hμ1 hre hM hg hg1 hgc hg1c hodeg hneug hg0
    hh hh1 hhc hh1c hodeh hneuh hh0
  have hden := outer_denominator_error ha hsec (by linarith) hg hg1 hgc hg1c hodeg hneug hg0 hm hm1 hmc hm1c hodem
    (fun x _ => hmnz x) hmlim
  have hzg := (outer_even_nonvanishing (d := 1) (a := a) (X := 1) (lam := lam) one_pos hg hg1 hgc hg1c
    (fun x hx => by have := hodeg x hx; rw [Complex.ofReal_one, one_mul]; exact this) hneug hg0 hslit).1
  have hzh := (outer_even_nonvanishing (d := ν) (a := a) (X := 1) (lam := lam - μ) hν hh hh1 hhc hh1c hodeh hneuh hh0 hslit').1
  -- the roots
  have hQ : ∀ d : ℝ, Q d = rootQ a d lam 1 := fun d => by
    show ((a : ℂ) ^ 2 + 4 * d * lam) ^ (2⁻¹ : ℂ) = _
    unfold rootQ rootW
    rw [mul_one]; push_cast; rfl
  have hΔ : Δ = rootV a ν lam 1 - rootV a 1 lam 1 := by
    show (Q ν - a) / (2 * ν) - (Q 1 - a) / 2 = _
    rw [hQ, hQ]; unfold rootV
    push_cast
    ring
  have hr0 : 0 < ‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2 := by
    have : 0 < ‖lam‖ := by linarith
    positivity
  obtain ⟨r, hr⟩ : ∃ r, r = ‖lam‖ ^ 2 / (a ^ 2 + ‖lam‖) ^ 2 := ⟨_, rfl⟩
  have hcout : cout = (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - g₀1 1 / g₀ 1) := by
    show (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - U) = _
    rw [hU]
  have hlo' : (1 - ν) / 108 * r ≤ ‖cout‖ := by
    rw [hcout, hr]
    refine le_trans (le_of_eq ?_) hlo
    field_simp
  have hup' : ‖cout‖ ≤ 1536 * (1 - ν) * r := by
    rw [hcout, hr]
    refine hup.trans (le_of_eq ?_)
    ring
  rw [← hr] at hr0 ⊢
  have hcpos : 0 < ‖cout‖ := lt_of_lt_of_le (by positivity) hlo'
  have hrlow : 1 ≤ 4 * a ^ 2 * r := by
    have h2 : a ≤ ‖lam‖ := by linarith
    have h3 : a ^ 2 + ‖lam‖ ≤ 2 * a * ‖lam‖ := by nlinarith
    have h4 : (a ^ 2 + ‖lam‖) ^ 2 ≤ (2 * a * ‖lam‖) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    rw [hr, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc 1 * (a ^ 2 + ‖lam‖) ^ 2 ≤ (2 * a * ‖lam‖) ^ 2 := by rw [one_mul]; exact h4
      _ = _ := by ring
  refine ⟨hzg, hzh, hgmnz, ?_, ?_, ?_, norm_pos_iff.mp hcpos, ?_, ?_, ?_, ?_⟩
  · show g1 1 / g 1 - U ≠ 0
    rw [hU]; exact hD
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ hr0.le) hlo'
    rw [inv_div]
    exact div_le_div_of_nonneg_left hνpos.le (by norm_num) (by norm_num)
  · refine hup'.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    rw [le_div_iff₀ hνpos]
    nlinarith
  · rw [inv_le_comm₀ hcpos (by positivity)]
    refine le_trans ?_ hlo'
    rw [mul_inv, inv_div]
    have h2 : (a ^ 2)⁻¹ ≤ 4 * r := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      calc 1 ≤ 4 * a ^ 2 * r := hrlow
        _ = 4 * r * a ^ 2 := by ring
    calc (1 - ν) / 2000 * (a ^ 2)⁻¹ ≤ (1 - ν) / 2000 * (4 * r) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (1 - ν) / 108 * r := by nlinarith
  · -- `(outv4:Delta)`
    have h48 : (0 : ℝ) ≤ 1 / 48 := by norm_num
    have h482 : (1 / 48 : ℝ) ≤ 1 / 2 := by norm_num
    obtain ⟨hsq1, -, hre1⟩ := rootQ_facts (a := a) one_pos h48 h482 hsec 1
    obtain ⟨hsqν, -, hreν⟩ := rootQ_facts (a := a) hν h48 h482 hsec 1
    have hp1 : 0 < (rootQ a 1 lam 1).re := by
      have := norm_pos_iff.mpr (rootQ_ne_zero (a := a) one_pos h48 h482 hsec hlam0 1)
      linarith
    have hpν : 0 < (rootQ a ν lam 1).re := by
      have := norm_pos_iff.mpr (rootQ_ne_zero (a := a) hν h48 h482 hsec hlam0 1)
      linarith
    have hne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h0 => by rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
    have k := Delta_identity (Q1 := rootQ a 1 lam 1) (Qν := rootQ a ν lam 1) (a := (a : ℂ)) (ν := (ν : ℂ)) (lam := lam)
      (by rw [hsq1]; unfold rootW; push_cast; ring) (by rw [hsqν]; unfold rootW; push_cast; ring) hνC
      (hne _ (by rw [Complex.add_re, Complex.ofReal_re]; linarith)) (hne _ (by rw [Complex.add_re, Complex.ofReal_re]; linarith))
      (hne _ (by rw [Complex.add_re]; linarith))
    show (Q ν - a) / (2 * ν) - (Q 1 - a) / 2 = _
    rw [hQ, hQ, ← k]
    ring
  · rw [hΔ]
    refine hnum.trans (le_of_eq ?_)
    ring
  · show ‖g1 1 / g 1 - U - Q 1‖ ≤ _
    rw [hU, hQ]
    refine hden.trans ?_
    rw [le_div_iff₀ hνpos]
    linarith

set_option maxHeartbeats 3200000 in
/-- **Lemma `sectorcoupledv4:outer` (outer coefficient in the wider sector), as stated.** Fix `ν ∈ [1/2, 1)` and the sector
`Re z ≥ −σ|z|`, `σ ≤ 1/192`. There are `A₀, a₀, c, C > 0` such that for `a ≥ a₀` and `0 ≤ μ ≤ 1`: the outer coefficient
`c_out` (`cOut a ν μ`) is holomorphic for `Re z > −σ|z|`, `|z| > A₀a²`; and for `Re z ≥ −σ|z|`, `|z| ≥ A₀a²`, and for every
choice of the solutions of Theorem `outv4:theorem` — the even solutions `g₁, g_ν` and a nonzero solution `Y` of
`Y″ − axY′ = zY` on `[3/4, ∞)` with polynomial growth, `g₋ = e^{−ax²/2}Y` — the defining quotient has a nonzero denominator and
equals `c_out(z)`, `c ≤ |c_out(z)| ≤ C`, on `[3/4, 5/4]`: `|V₁| + |V_ν| + |U| ≤ C|z|^{1/2}` and `|V₁ − U| ≥ c|z|^{1/2}`, and
`|U(x)| ≤ C(ax + |z|^{1/2} + x^{−1})` for all `x ≥ 3/4`. -/
theorem sectorcoupledv4_outer_stated {ν σ : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) (hσ : σ ≤ 1 / 192) :
    ∃ A₀ a₀ c C : ℝ, 0 < A₀ ∧ 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ ∀ a μ : ℝ, a₀ ≤ a → 0 ≤ μ → μ ≤ 1 →
      DifferentiableOn ℂ (cOut a ν μ) {z : ℂ | -(σ * ‖z‖) < z.re ∧ A₀ * a ^ 2 < ‖z‖} ∧
      ∀ z : ℂ, -(σ * ‖z‖) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ → ∀ g g1 h h1 Y Y1 : ℝ → ℂ,
        (∀ x, HasDerivAt g (g1 x) x) → (∀ x, HasDerivAt g1 ((z - a) * g x - (a * x : ℝ) * g1 x) x) → g 0 = 1 → g1 0 = 0 →
        (∀ x, HasDerivAt h (h1 x) x) → (∀ x, HasDerivAt h1 (((z - a - μ) * h x - (a * x : ℝ) * h1 x) / ν) x) → h 0 = 1 →
        h1 0 = 0 →
        (∀ x ≥ 3 / 4, HasDerivAt Y (Y1 x) x) → (∀ x ≥ 3 / 4, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x) →
        (∃ x ≥ 3 / 4, Y x ≠ 0) → (∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) →
        let gm : ℝ → ℂ := fun x => ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x
        let V1 : ℝ → ℂ := fun x => g1 x / g x
        let Vν : ℝ → ℂ := fun x => h1 x / h x
        let U : ℝ → ℂ := fun x => deriv gm x / gm x
        (∀ x ≥ 3 / 4, gm x ≠ 0) ∧ V1 1 - U 1 ≠ 0 ∧ cOut a ν μ z = (Vν 1 - V1 1) / (V1 1 - U 1) ∧
        c ≤ ‖cOut a ν μ z‖ ∧ ‖cOut a ν μ z‖ ≤ C ∧
        (∀ x ∈ Icc (3 / 4 : ℝ) (5 / 4), ‖V1 x‖ + ‖Vν x‖ + ‖U x‖ ≤ C * √‖z‖ ∧ c * √‖z‖ ≤ ‖V1 x - U x‖) ∧
        ∀ x ≥ 3 / 4, ‖U x‖ ≤ C * (a * x + √‖z‖ + x⁻¹) := by
  have hνpos : 0 < 1 - ν := by linarith
  have hν : 0 < ν := by linarith
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  refine ⟨497664 / (1 - ν), 400, (1 - ν) / 432, 1536, by positivity, by norm_num, by positivity, by norm_num,
    fun a μ ha hμ0 hμ1 => ?_⟩
  have ha0 : 0 < a := by linarith
  have hA : ∀ z : ℂ, 497664 / (1 - ν) * a ^ 2 ≤ ‖z‖ ↔ 497664 * a ^ 2 ≤ (1 - ν) * ‖z‖ := fun z => by
    rw [div_mul_eq_mul_div, div_le_iff₀ hνpos, mul_comm ‖z‖]
  have hA' : ∀ z : ℂ, 497664 / (1 - ν) * a ^ 2 < ‖z‖ ↔ 497664 * a ^ 2 < (1 - ν) * ‖z‖ := fun z => by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hνpos, mul_comm ‖z‖]
  obtain ⟨hhol, hbd⟩ := sector_cout_holomorphic (a := a) (ν := ν) (μ := μ) (σ := σ) (by linarith) hν0 hν1 hμ0 hμ1 hσ
  refine ⟨hhol.mono fun z hz => ⟨hz.1, (hA' z).mp hz.2⟩, ?_⟩
  intro z hz hR g g1 h h1 Y Y1 hg hg1 hg0 hneug hh hh1 hh0 hneuh hY hY1 hY0 hpoly gm V1 Vν U
  have hR' := (hA z).mp hR
  have hzn : 0 ≤ ‖z‖ := norm_nonneg z
  have hR400 : 400 * a ^ 2 ≤ ‖z‖ := by nlinarith [sq_nonneg a]
  obtain ⟨hl1, -, hsec96⟩ := sector_lam_facts (a := a) (μ := 0) (by linarith) le_rfl zero_le_one hσ hz
    (by nlinarith [sq_nonneg a])
  simp only [Complex.ofReal_zero, sub_zero] at hl1 hsec96
  have hlam0 : z - (a : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hl1
    have : 0 < a ^ 2 := by positivity
    linarith
  have hsec : -(1 / 48 * ‖z - (a : ℂ)‖) ≤ (z - (a : ℂ)).re := by linarith [norm_nonneg (z - (a : ℂ))]
  have hslit : (z - (a : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ)).re := sector_not_nonpos (s := 1 / 48) (by norm_num) hlam0 hsec
  obtain ⟨g₀, g₀1, g₀2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 3 / 4) (lam := z - a) ha0 (by norm_num) (by nlinarith) hsec hlam0
  obtain ⟨c, hc0, hc⟩ := poly_branch_eq (a := a) (r := 3 / 4) (z := z) (by linarith) (by norm_num) hsec hslit hm hm1 hodem
    hmnz hmlim hY hY1 hY0 hpoly
  have hgmnz : ∀ x ≥ 3 / 4, gm x ≠ 0 := fun x hx => by
    show ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x ≠ 0
    rw [(hc x hx).1]; exact mul_ne_zero hc0 (hmnz x)
  have hU : ∀ x ≥ 3 / 4, U x = g₀1 x / g₀ x := fun x hx => by
    have hE : HasDerivAt (fun y => Real.exp (-(a * y ^ 2 / 2))) (Real.exp (-(a * x ^ 2 / 2)) * (-(a * x))) x := by
      have k := ((((hasDerivAt_pow 2 x).const_mul a).div_const 2).neg).exp
      refine k.congr_deriv ?_
      simp only [Nat.cast_ofNat, Pi.neg_apply]
      ring
    have k := hE.ofReal_comp.fun_mul (hY x hx)
    have k2 : deriv gm x = _ := k.deriv
    have k3 : deriv gm x = c * g₀1 x := by
      rw [k2, ← (hc x hx).2]
      push_cast
      ring
    show deriv gm x / gm x = _
    have k4 : gm x = c * g₀ x := (hc x hx).1
    rw [k3, k4, mul_div_mul_left _ _ hc0]
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
  have hg1c : Continuous g1 := continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt
  have hhc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
  have hh1c : Continuous h1 := continuous_iff_continuousAt.mpr fun x => (hh1 x).continuousAt
  have hodeg : ∀ x : ℝ, ((z - a) * g x - (a * x : ℝ) * g1 x) + (a * x : ℝ) * g1 x = (z - a) * g x := fun x => by ring
  have hodeh : ∀ x : ℝ, (ν : ℂ) * (((z - a - μ) * h x - (a * x : ℝ) * h1 x) / ν) + (a * x : ℝ) * h1 x = (z - a - μ) * h x :=
    fun x => by rw [mul_div_cancel₀ _ hνC]; ring
  have hodem' : ∀ x, 1 ≤ x → g₀2 x + (a * x : ℝ) * g₀1 x = (z - a) * g₀ x := fun x hx => hodem x (by linarith)
  have hD := (sector_cout_bounds (by linarith) hν0 hν1 hμ0 hμ1 hσ hz hR' hg hg1 hgc hg1c (fun x _ => hodeg x) hneug hg0 hh hh1
    hhc hh1c (fun x _ => hodeh x) hneuh hh0 hm hm1 hmc hm1c hodem' (fun x _ => hmnz x) hmlim).1
  have hco := cOut_eq (by linarith) hν0 hν1 hμ0 hμ1 hσ hz hR400 hg hg1 hgc hg1c (fun x _ => hodeg x) hneug hg0 hh hh1
    hhc hh1c (fun x _ => hodeh x) hneuh hh0 hm hm1 hmc hm1c hodem' (fun x _ => hmnz x) hmlim
  obtain ⟨k1, k2⟩ := sector_outer_logderivs ha hν0 hν1.le hμ0 hμ1 hσ hz hR400 hg hg1 hgc hg1c (fun x _ => hodeg x) hneug hg0
    hh hh1 hhc hh1c (fun x _ => hodeh x) hneuh hh0 hm hm1 hmc hm1c hodem (fun x _ => hmnz x) hmlim
  obtain ⟨-, b1, b2⟩ := hbd z hz hR'
  have hs := Real.sqrt_nonneg ‖z‖
  refine ⟨hgmnz, ?_, ?_, b1, b2.trans (by nlinarith), fun x hx => ?_, fun x hx => ?_⟩
  · show g1 1 / g 1 - U 1 ≠ 0
    rw [hU 1 (by norm_num)]; exact hD
  · show _ = (h1 1 / h 1 - g1 1 / g 1) / (g1 1 / g 1 - U 1)
    rw [hU 1 (by norm_num)]; exact hco.symm
  · obtain ⟨k3, k4⟩ := k1 x hx
    show ‖g1 x / g x‖ + ‖h1 x / h x‖ + ‖U x‖ ≤ _ ∧ _ ≤ ‖g1 x / g x - U x‖
    rw [hU x hx.1]
    exact ⟨k3.trans (by nlinarith), le_trans (by nlinarith) k4⟩
  · rw [hU x hx]
    have hx0 : 0 < x := by linarith
    have h2 := inv_pos.mpr hx0
    have h3 := k2 x hx
    have h4 : 0 ≤ a * x := by positivity
    have h5 : 12 / x = 12 * x⁻¹ := div_eq_mul_inv _ _
    rw [h5] at h3
    linarith

/-- The constructed recessive solution and its logarithmic derivative at `1`, for a given polynomial-branch solution `Y`. -/
lemma recessive_identify {a : ℝ} {z : ℂ} {Y Y1 : ℝ → ℂ} (ha : 200 ≤ a) (hsec : -(1 / 48 * ‖z - a‖) ≤ (z - a).re)
    (hlam0 : z - (a : ℂ) ≠ 0) (hY : ∀ x ≥ 1, HasDerivAt Y (Y1 x) x)
    (hY1 : ∀ x ≥ 1, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x) (hY0 : ∃ x ≥ 1, Y x ≠ 0)
    (hpoly : ∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) :
    ∃ gm gm1 gm2 : ℝ → ℂ, (∀ x, HasDerivAt gm (gm1 x) x) ∧ (∀ x, HasDerivAt gm1 (gm2 x) x) ∧ Continuous gm ∧
      Continuous gm1 ∧ (∀ x, 1 ≤ x → gm2 x + (a * x : ℝ) * gm1 x = (z - a) * gm x) ∧ (∀ x, gm x ≠ 0) ∧
      Tendsto (fun x => gm1 x / gm x - rootVm a (z - a) x) atTop (𝓝 0) ∧
      deriv (fun x => ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x) 1 /
        (((Real.exp (-(a * (1 : ℝ) ^ 2 / 2)) : ℝ) : ℂ) * Y 1) = gm1 1 / gm 1 := by
  have hslit : (z - (a : ℂ)).im ≠ 0 ∨ 0 < (z - (a : ℂ)).re := sector_not_nonpos (s := 1 / 48) (by norm_num) hlam0 hsec
  obtain ⟨g₀, g₀1, g₀2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, -⟩ :=
    recessive_exists (a := a) (X₁ := 1) (lam := z - a) (by linarith) one_pos (by linarith) hsec hlam0
  obtain ⟨c, hc0, hc⟩ := poly_branch_eq (a := a) (r := 1) (z := z) (by linarith) le_rfl hsec hslit hm hm1 hodem hmnz hmlim
    hY hY1 hY0 hpoly
  refine ⟨g₀, g₀1, g₀2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, ?_⟩
  have hE : HasDerivAt (fun y => Real.exp (-(a * y ^ 2 / 2))) (Real.exp (-(a * (1 : ℝ) ^ 2 / 2)) * (-(a * 1))) (1 : ℝ) := by
    have k := ((((hasDerivAt_pow 2 (1 : ℝ)).const_mul a).div_const 2).neg).exp
    refine k.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.neg_apply]
    ring
  have k := (hE.ofReal_comp.fun_mul (hY 1 le_rfl)).deriv
  have k3 : deriv (fun x => ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x) 1 = c * g₀1 1 := by
    refine k.trans ?_
    rw [← (hc 1 le_rfl).2]
    push_cast
    ring
  rw [k3, (hc 1 le_rfl).1, mul_div_mul_left _ _ hc0]

set_option maxHeartbeats 3200000 in
/-- **Corollary `outv4:scale` (the actual transition parameter), as stated.** Fix `ν ∈ [1/2, 1)`. With the principal roots
`Q_d = (a² + 4dλ)^{1/2}` (`λ ≠ 0` in the sector `Re λ ≥ −|λ|/48`, which contains the region of Theorem `outv4:theorem`),
`Δ = (Q_ν − a)/(2ν) − (Q₁ − a)/2`, `r₋ = (a − Q₁)/2`, `p_ν = (a + Q_ν)/(2ν)`:
(i) `c_tr = Δ/Q₁ = ((1 − ν)/ν)·r₋²/(Q₁(p_ν − r₋))`, `(Q₁ + Q_ν)(a + Q_ν) = (a + Q₁)((1 − ν)a + Q_ν + νQ₁)`, and
`c_tr = Φ_ν(λ/a²)`;
(ii) `Φ_ν(w)/w² → 1 − ν` as `w → 0`, and `Φ_ν(w) → (ν^{−1/2} − 1)/2` as `|w| → ∞`, `Re w ≥ −1/8`;
(iii) at `z = a^{3/2}`, uniformly for `0 ≤ μ ≤ 1` and for every choice of the solutions of Theorem `outv4:theorem`: the
numerator of `c_out` is `1 − ν + O(a^{−1/2})`, the denominator is `a + O(a^{1/2})`, and `c_out = (1 − ν)/a + O(a^{−3/2})`. -/
theorem outv4_scale_stated {ν : ℝ} (hν0 : 1 / 2 ≤ ν) (hν1 : ν < 1) :
    (∀ (a : ℝ) (lam : ℂ), 0 < a → -(1 / 48 * ‖lam‖) ≤ lam.re → lam ≠ 0 →
      let Q : ℝ → ℂ := fun d => ((a : ℂ) ^ 2 + 4 * d * lam) ^ (2⁻¹ : ℂ)
      let Δ := (Q ν - a) / (2 * ν) - (Q 1 - a) / 2
      let r := (a - Q 1) / 2
      let p := (a + Q ν) / (2 * ν)
      Δ / Q 1 = (1 - ν) / ν * (r ^ 2 / (Q 1 * (p - r))) ∧
      (Q 1 + Q ν) * (a + Q ν) = (a + Q 1) * ((1 - ν) * a + Q ν + ν * Q 1) ∧
      Δ / Q 1 = ctrC ν (lam / (a : ℂ) ^ 2)) ∧
    Tendsto (fun w => ctrC ν w / w ^ 2) (𝓝[≠] 0) (𝓝 ((1 - ν : ℝ) : ℂ)) ∧
    (∀ ε > 0, ∃ R : ℝ, ∀ w : ℂ, -(1 / 8) ≤ w.re → R ≤ ‖w‖ → ‖ctrC ν w - (((1 / √ν - 1) / 2 : ℝ) : ℂ)‖ ≤ ε) ∧
    ∃ a₀ C : ℝ, 0 < C ∧ ∀ a, a₀ ≤ a → ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 → ∀ g g1 h h1 Y Y1 : ℝ → ℂ,
      let z : ℂ := ((a * √a : ℝ) : ℂ)
      (∀ x, HasDerivAt g (g1 x) x) → (∀ x, HasDerivAt g1 ((z - a) * g x - (a * x : ℝ) * g1 x) x) → g 0 = 1 → g1 0 = 0 →
      (∀ x, HasDerivAt h (h1 x) x) → (∀ x, HasDerivAt h1 (((z - a - μ) * h x - (a * x : ℝ) * h1 x) / ν) x) → h 0 = 1 →
      h1 0 = 0 →
      (∀ x ≥ 1, HasDerivAt Y (Y1 x) x) → (∀ x ≥ 1, HasDerivAt Y1 (z * Y x + (a * x : ℝ) * Y1 x) x) →
      (∃ x ≥ 1, Y x ≠ 0) → (∃ (K : ℝ) (N : ℕ), ∀ x ≥ 1, ‖Y x‖ ≤ K * (1 + x) ^ N) →
      let gm : ℝ → ℂ := fun x => ((Real.exp (-(a * x ^ 2 / 2)) : ℝ) : ℂ) * Y x
      let V1 := g1 1 / g 1
      let Vν := h1 1 / h 1
      let U := deriv gm 1 / gm 1
      ‖Vν - V1 - ((1 - ν : ℝ) : ℂ)‖ ≤ C * a ^ (-(1 / 2) : ℝ) ∧ ‖V1 - U - a‖ ≤ C * a ^ (1 / 2 : ℝ) ∧
      ‖(Vν - V1) / (V1 - U) - (((1 - ν) / a : ℝ) : ℂ)‖ ≤ C * a ^ (-(3 / 2) : ℝ) := by
  have hν : 0 < ν := by linarith
  have hνp : 0 < 1 - ν := by linarith
  have hνC : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν.ne'
  refine ⟨fun a lam ha hsec hlam0 => ?_, ctrC_small hν, ctrC_large hν hν1.le, ?_⟩
  · intro Q Δ r p
    have hQ : ∀ d : ℝ, Q d = rootQ a d lam 1 := fun d => by
      show ((a : ℂ) ^ 2 + 4 * d * lam) ^ (2⁻¹ : ℂ) = _
      unfold rootQ rootW
      rw [mul_one]; push_cast; rfl
    have h48 : (0 : ℝ) ≤ 1 / 48 := by norm_num
    have h482 : (1 / 48 : ℝ) ≤ 1 / 2 := by norm_num
    obtain ⟨hsq1, -, hre1⟩ := rootQ_facts (a := a) one_pos h48 h482 hsec 1
    obtain ⟨hsqν, -, hreν⟩ := rootQ_facts (a := a) hν h48 h482 hsec 1
    have hQ10 := rootQ_ne_zero (a := a) one_pos h48 h482 hsec hlam0 1
    have hp1 : 0 < (rootQ a 1 lam 1).re := by
      have := norm_pos_iff.mpr hQ10
      linarith
    have hpν : 0 < (rootQ a ν lam 1).re := by
      have := norm_pos_iff.mpr (rootQ_ne_zero (a := a) hν h48 h482 hsec hlam0 1)
      linarith
    have hne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw h0 => by rw [h0, Complex.zero_re] at hw; exact lt_irrefl _ hw
    have e1 : (Q 1) ^ 2 = (a : ℂ) ^ 2 + 4 * lam := by rw [hQ, hsq1]; unfold rootW; push_cast; ring
    have eν : (Q ν) ^ 2 = (a : ℂ) ^ 2 + 4 * ν * lam := by rw [hQ, hsqν]; unfold rootW; push_cast; ring
    have n1 : (a : ℂ) + Q 1 ≠ 0 := hne _ (by rw [Complex.add_re, Complex.ofReal_re, hQ]; linarith)
    have n2 : (a : ℂ) + Q ν ≠ 0 := hne _ (by rw [Complex.add_re, Complex.ofReal_re, hQ]; linarith)
    have n3 : Q 1 + Q ν ≠ 0 := hne _ (by rw [Complex.add_re, hQ, hQ]; linarith)
    refine ⟨?_, transition_identity e1 eν, ?_⟩
    · have k := ctr_formula e1 eν hνC n1 n2 n3 (by rw [hQ]; exact hQ10)
      show ((Q ν - a) / (2 * ν) - (Q 1 - a) / 2) / Q 1 = _
      rw [k]
      show _ = (1 - (ν : ℂ)) / ν * (((a - Q 1) / 2) ^ 2 / (Q 1 * ((a + Q ν) / (2 * ν) - (a - Q 1) / 2)))
      rw [mul_div_assoc]
    · have k := ctr_scaling_complex ha hν lam
      rw [← k]
      show ((Q ν - a) / (2 * ν) - (Q 1 - a) / 2) / Q 1 = _
      rw [hQ, hQ]
      congr 1
      unfold rootV
      push_cast
      ring
  · obtain ⟨a₁, h1⟩ := cout_three_halves hν0 hν1
    refine ⟨max (max a₁ 10000) ((1 + 248832 / (1 - ν)) ^ 2), 20000, by norm_num, fun a ha μ hμ0 hμ1 g g₁ h h₁ Y Y₁ => ?_⟩
    simp only [max_le_iff] at ha
    obtain ⟨⟨ha1, ha2⟩, ha3⟩ := ha
    intro z hg hg1 hg0 hneug hh hh1 hh0 hneuh hY hY1 hY0 hpoly gm V1 Vν U
    have ha0 : 0 < a := by linarith
    obtain ⟨s, hs⟩ : ∃ s, s = √a := ⟨_, rfl⟩
    have has : a = s ^ 2 := by rw [hs, Real.sq_sqrt ha0.le]
    have hs100 : 100 ≤ s := by
      rw [hs]; exact Real.le_sqrt_of_sq_le (by linarith)
    have hsK : 1 + 248832 / (1 - ν) ≤ s := by rw [hs]; exact Real.le_sqrt_of_sq_le ha3
    have hs0 : 0 < s := by linarith
    have hzv : z - a = ((a * √a - a : ℝ) : ℂ) := by show ((a * √a : ℝ) : ℂ) - a = _; push_cast; ring
    have hlamv : a * √a - a = a * (s - 1) := by rw [← hs]; ring
    have hρ0 : 0 ≤ a * (s - 1) := mul_nonneg ha0.le (by linarith)
    have hlamn : ‖((a * √a - a : ℝ) : ℂ)‖ = a * (s - 1) := by
      rw [Complex.norm_real, Real.norm_eq_abs, hlamv, abs_of_nonneg hρ0]
    have hlamre : (((a * √a - a : ℝ) : ℂ)).re = a * (s - 1) := by rw [Complex.ofReal_re, hlamv]
    have hsec96 : -(1 / 96 * ‖((a * √a - a : ℝ) : ℂ)‖) ≤ (((a * √a - a : ℝ) : ℂ)).re := by rw [hlamn, hlamre]; nlinarith
    have hsec48 : -(1 / 48 * ‖((a * √a - a : ℝ) : ℂ)‖) ≤ (((a * √a - a : ℝ) : ℂ)).re := by rw [hlamn, hlamre]; nlinarith
    have hM : 248832 * a ≤ (1 - ν) * ‖((a * √a - a : ℝ) : ℂ)‖ := by
      rw [hlamn]
      have h2 : 248832 ≤ (1 - ν) * (s - 1) := by
        have : 248832 / (1 - ν) ≤ s - 1 := by linarith
        rw [div_le_iff₀ hνp] at this; linarith
      nlinarith
    have hM96 : 96 * a ≤ ‖((a * √a - a : ℝ) : ℂ)‖ := by rw [hlamn]; nlinarith
    have hlam0 : z - (a : ℂ) ≠ 0 := by rw [hzv, ← norm_pos_iff]; linarith
    obtain ⟨g₀, g₀1, g₀2, hm, hm1, hmc, hm1c, hodem, hmnz, hmlim, hU⟩ :=
      recessive_identify (a := a) (z := z) (by linarith) (by rw [hzv]; exact hsec48) hlam0 hY hY1 hY0 hpoly
    have hU' : U = g₀1 1 / g₀ 1 := hU
    rw [hzv] at hg1 hh1 hodem hmlim
    have hgc : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg x).continuousAt
    have hg1c : Continuous g₁ := continuous_iff_continuousAt.mpr fun x => (hg1 x).continuousAt
    have hhc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x).continuousAt
    have hh1c : Continuous h₁ := continuous_iff_continuousAt.mpr fun x => (hh1 x).continuousAt
    have hodeg : ∀ x ∈ Icc (0 : ℝ) 1, (((a * √a - a : ℝ) : ℂ) * g x - (a * x : ℝ) * g₁ x) + (a * x : ℝ) * g₁ x =
        ((a * √a - a : ℝ) : ℂ) * g x := fun x _ => by ring
    have hodeh : ∀ x ∈ Icc (0 : ℝ) 1, (ν : ℂ) * (((((a * √a - a : ℝ) : ℂ) - μ) * h x - (a * x : ℝ) * h₁ x) / ν) +
        (a * x : ℝ) * h₁ x = (((a * √a - a : ℝ) : ℂ) - μ) * h x := fun x _ => by rw [mul_div_cancel₀ _ hνC]; ring
    have hco := h1 a ha1 μ hμ0 hμ1 hg hg1 hgc hg1c hodeg hneug hg0 hh hh1 hhc hh1c hodeh hneuh hh0 hm hm1 hmc hm1c hodem
      (fun x _ => hmnz x) hmlim
    obtain ⟨-, -, hN⟩ := outer_numerator_explicit (by linarith) hν0 hν1 hμ0 hμ1 hsec96 hM hg hg1 hgc hg1c hodeg hneug hg0 hh
      hh1 hhc hh1c hodeh hneuh hh0
    have hD := outer_denominator_error (by linarith) hsec48 hM96 hg hg1 hgc hg1c hodeg hneug hg0 hm hm1 hmc hm1c hodem
      (fun x _ => hmnz x) hmlim
    rw [hlamn] at hN
    have hX := numerator_error_three_halves hs100 has
    have hrad : ∀ d : ℝ, 0 ≤ d → 0 ≤ (a * 1) ^ 2 + 4 * d * (a * √a - a) := by intro d hd; rw [hlamv]; positivity
    have hQ : ∀ d : ℝ, 0 ≤ d → rootQ a d ((a * √a - a : ℝ) : ℂ) 1 = ((√(a ^ 2 + 4 * d * (a * (s - 1))) : ℝ) : ℂ) := by
      intro d hd
      rw [rootQ_real (hrad d hd), hlamv, mul_one]
    have hV : ∀ d : ℝ, 0 < d → rootV a d ((a * √a - a : ℝ) : ℂ) 1 =
        (((√(a ^ 2 + 4 * d * (a * (s - 1))) - a) / (2 * d) : ℝ) : ℂ) := by
      intro d hd
      unfold rootV
      rw [hQ d hd.le]
      push_cast; ring
    obtain ⟨d1, d2⟩ := Delta_three_halves (by linarith) has hν0 hν1
    have hahalf : a ^ (1 / 2 : ℝ) = s := by rw [hs, Real.sqrt_eq_rpow]
    have hahalf' : a ^ (-(1 / 2) : ℝ) = 1 / s := by rw [Real.rpow_neg ha0.le, hahalf, one_div]
    refine ⟨?_, ?_, ?_⟩
    · show ‖h₁ 1 / h 1 - g₁ 1 / g 1 - ((1 - ν : ℝ) : ℂ)‖ ≤ _
      rw [hahalf']
      have e : h₁ 1 / h 1 - g₁ 1 / g 1 - ((1 - ν : ℝ) : ℂ) =
          (h₁ 1 / h 1 - g₁ 1 / g 1 - (rootV a ν ((a * √a - a : ℝ) : ℂ) 1 - rootV a 1 ((a * √a - a : ℝ) : ℂ) 1)) +
            (rootV a ν ((a * √a - a : ℝ) : ℂ) 1 - rootV a 1 ((a * √a - a : ℝ) : ℂ) 1 - ((1 - ν : ℝ) : ℂ)) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖rootV a ν ((a * √a - a : ℝ) : ℂ) 1 - rootV a 1 ((a * √a - a : ℝ) : ℂ) 1 - ((1 - ν : ℝ) : ℂ)‖ ≤ 27 / s := by
        rw [hV ν hν, hV 1 one_pos, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor
        · linarith
        · have : 0 ≤ 27 / s := by positivity
          linarith
      have h3 : 5115 / s + 27 / s ≤ 20000 * (1 / s) := by rw [← add_div, mul_one_div]; gcongr; norm_num
      linarith [hN.trans hX]
    · show ‖g₁ 1 / g 1 - U - a‖ ≤ _
      rw [hahalf, hU']
      have e : g₁ 1 / g 1 - g₀1 1 / g₀ 1 - (a : ℂ) = (g₁ 1 / g 1 - g₀1 1 / g₀ 1 - rootQ a 1 ((a * √a - a : ℝ) : ℂ) 1) +
          (rootQ a 1 ((a * √a - a : ℝ) : ℂ) 1 - a) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h2 : ‖rootQ a 1 ((a * √a - a : ℝ) : ℂ) 1 - (a : ℂ)‖ ≤ 2 * s := by
        rw [hQ 1 zero_le_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
        have h3 : a ≤ √(a ^ 2 + 4 * 1 * (a * (s - 1))) := Real.le_sqrt_of_sq_le (by nlinarith)
        have h4 : √(a ^ 2 + 4 * 1 * (a * (s - 1))) ≤ a + 2 * s := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        constructor <;> linarith
      linarith
    · show ‖(h₁ 1 / h 1 - g₁ 1 / g 1) / (g₁ 1 / g 1 - U) - (((1 - ν) / a : ℝ) : ℂ)‖ ≤ _
      rw [hU']
      have e : (-(3 / 2) : ℝ) = -(3 : ℝ) / 2 := by norm_num
      rw [e]; exact hco

end ThermoBlowup.OuterStated
