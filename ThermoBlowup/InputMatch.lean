/-
# The regional premises, VIII: Proposition `inputv3:all-premises`

The actual matching inputs: with `c₀ = c₀(ϑ)` (`innerC0`), the cut `Z = 6 log β`, the matching root
`a_c = a_c(β)` (`acRoot … (coldA K K') β`), `P_c = P_*(a_c)`, `ε = ε_c = a_cZ²/P_c` and
`μ = μ_K(a, z)`, the data of Lemma `matchv3:closure` are

* `Λ(a, z) = log β + log a - log P + log ξ_z + log g(b)` (`LambdaM`), `w_*(a) = log(νP²/2)`;
* the cold edge data `ℓ₁, ℓ₂, ℓ₃` of the cold solution map at `(a, z, θ)`, `θ = Zy₅`;
* the middle data `e₁, e₂, d_e, d_η(-Z)` of the middle solution map at the hot edge data of the
  hot solution map at `(a, μ_K(a, z), λ, s)`, with the hot-box constant `C₀ = 1000`;
* `R₅ = G₅ - λ(s - c₀) - c₀` with the localized centroid
  `G₅ = G_cold + ∫_{-Z}^Z(η - c₀)qf + H₊` (`inputv3:centroid-split`).

`input_all_premises` proves that for every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`,
these inputs satisfy all hypotheses `MatchHyp` of Lemma `matchv3:closure` with `C = 10²⁵`,
`C_w = 2`, `δ_a = 1/100`, `δ_η = 1/(100Z)`; consequently `matching_closure` applies to the actual
regional solution maps (`input_matching`).

The regional `C¹` hypothesis enters in its Lipschitz form on the closed box: along coordinate
lines (`lip_staircase`), from the derivative bounds along curves touching the faces from inside
(`cold_lip_line`, `zone_lip_line`, `zone_lip_mu`, `hotCent_lip_line`, `hotCent_lip_mu`,
`zGapInt_lip_line`, `zGapInt_lip_mu`, `idealErr_lip_line`), with the chain rule for
`μ = μ_K(a, z)` in the form `|μ_K(a', z') - μ_K(a, z)| ≤ 2μ_max(|a' - a| + |z' - z|)`
(`lip_compose_mu`).
-/
import ThermoBlowup.InputCentroid
import ThermoBlowup.MatchClosure

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Lipschitz bounds on a product box from coordinate lines -/

/-- `|x₁ + ... + x₅| ≤ |x₁| + ... + |x₅|`. -/
lemma abs_add_five (x₁ x₂ x₃ x₄ x₅ : ℝ) :
    |x₁ + x₂ + x₃ + x₄ + x₅| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| := by
  have h1 := abs_add_le x₁ x₂
  have h2 := abs_add_le (x₁ + x₂) x₃
  have h3 := abs_add_le (x₁ + x₂ + x₃) x₄
  have h4 := abs_add_le (x₁ + x₂ + x₃ + x₄) x₅
  linarith

/-- **Staircase**: Lipschitz bounds along the five coordinate directions of a product set give a
Lipschitz bound for the sup distance. -/
lemma lip_staircase {g : V5 → ℝ} {I₁ I₂ I₃ I₄ I₅ : Set ℝ} {L₁ L₂ L₃ L₄ L₅ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hL₃ : 0 ≤ L₃) (hL₄ : 0 ≤ L₄) (hL₅ : 0 ≤ L₅)
    (h₁ : ∀ x ∈ I₁, ∀ x' ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, ∀ d ∈ I₄, ∀ e ∈ I₅,
      |g (x', b, c, d, e) - g (x, b, c, d, e)| ≤ L₁ * |x' - x|)
    (h₂ : ∀ a ∈ I₁, ∀ x ∈ I₂, ∀ x' ∈ I₂, ∀ c ∈ I₃, ∀ d ∈ I₄, ∀ e ∈ I₅,
      |g (a, x', c, d, e) - g (a, x, c, d, e)| ≤ L₂ * |x' - x|)
    (h₃ : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ x ∈ I₃, ∀ x' ∈ I₃, ∀ d ∈ I₄, ∀ e ∈ I₅,
      |g (a, b, x', d, e) - g (a, b, x, d, e)| ≤ L₃ * |x' - x|)
    (h₄ : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, ∀ x ∈ I₄, ∀ x' ∈ I₄, ∀ e ∈ I₅,
      |g (a, b, c, x', e) - g (a, b, c, x, e)| ≤ L₄ * |x' - x|)
    (h₅ : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, ∀ d ∈ I₄, ∀ x ∈ I₅, ∀ x' ∈ I₅,
      |g (a, b, c, d, x') - g (a, b, c, d, x)| ≤ L₅ * |x' - x|)
    {y y' : V5} (hy : y.1 ∈ I₁ ∧ y.2.1 ∈ I₂ ∧ y.2.2.1 ∈ I₃ ∧ y.2.2.2.1 ∈ I₄ ∧ y.2.2.2.2 ∈ I₅)
    (hy' : y'.1 ∈ I₁ ∧ y'.2.1 ∈ I₂ ∧ y'.2.2.1 ∈ I₃ ∧ y'.2.2.2.1 ∈ I₄ ∧ y'.2.2.2.2 ∈ I₅) :
    |g y - g y'| ≤ (L₁ + L₂ + L₃ + L₄ + L₅) * dist y y' := by
  obtain ⟨a, b, c, d, e⟩ := y
  obtain ⟨a', b', c', d', e'⟩ := y'
  obtain ⟨ha, hb, hc, hd, he⟩ := hy
  obtain ⟨ha', hb', hc', hd', he'⟩ := hy'
  obtain ⟨d1, d2, d3, d4, d5⟩ := le_dist5 (a, b, c, d, e) (a', b', c', d', e')
  simp only at ha hb hc hd he ha' hb' hc' hd' he' d1 d2 d3 d4 d5
  have s1 := h₁ a' ha' a ha b hb c hc d hd e he
  have s2 := h₂ a' ha' b' hb' b hb c hc d hd e he
  have s3 := h₃ a' ha' b' hb' c' hc' c hc d hd e he
  have s4 := h₄ a' ha' b' hb' c' hc' d' hd' d hd e he
  have s5 := h₅ a' ha' b' hb' c' hc' d' hd' e' he' e he
  set D := dist (a, b, c, d, e) (a', b', c', d', e')
  have t1 : L₁ * |a - a'| ≤ L₁ * D := mul_le_mul_of_nonneg_left d1 hL₁
  have t2 : L₂ * |b - b'| ≤ L₂ * D := mul_le_mul_of_nonneg_left d2 hL₂
  have t3 : L₃ * |c - c'| ≤ L₃ * D := mul_le_mul_of_nonneg_left d3 hL₃
  have t4 : L₄ * |d - d'| ≤ L₄ * D := mul_le_mul_of_nonneg_left d4 hL₄
  have t5 : L₅ * |e - e'| ≤ L₅ * D := mul_le_mul_of_nonneg_left d5 hL₅
  have tri : |g (a, b, c, d, e) - g (a', b', c', d', e')| ≤
      |g (a, b, c, d, e) - g (a', b, c, d, e)| + |g (a', b, c, d, e) - g (a', b', c, d, e)| +
        |g (a', b', c, d, e) - g (a', b', c', d, e)| +
        |g (a', b', c', d, e) - g (a', b', c', d', e)| +
        |g (a', b', c', d', e) - g (a', b', c', d', e')| := by
    have := abs_add_five (g (a, b, c, d, e) - g (a', b, c, d, e))
      (g (a', b, c, d, e) - g (a', b', c, d, e)) (g (a', b', c, d, e) - g (a', b', c', d, e))
      (g (a', b', c', d, e) - g (a', b', c', d', e)) (g (a', b', c', d', e) - g (a', b', c', d', e'))
    have e : g (a, b, c, d, e) - g (a', b', c', d', e') =
        g (a, b, c, d, e) - g (a', b, c, d, e) + (g (a', b, c, d, e) - g (a', b', c, d, e)) +
          (g (a', b', c, d, e) - g (a', b', c', d, e)) +
          (g (a', b', c', d, e) - g (a', b', c', d', e)) +
          (g (a', b', c', d', e) - g (a', b', c', d', e')) := by ring
    rw [e]; exact this
  linarith


/-- **Composition with `μ = m(a, z)`**: if `G(a, μ, λ, s)` is Lipschitz in each variable on the
hot box and `m` is positive, bounded by `μ_max` and `M`-Lipschitz in each variable on the
windows, then `y ↦ G(a, m(a, z), λ, s)` is Lipschitz on the product box in
`y = (λ, s, z, a, ϑ)` (it does not depend on `ϑ`). -/
lemma lip_compose_mu {G : ℝ → ℝ → ℝ → ℝ → ℝ} {m : ℝ → ℝ → ℝ}
    {amin amax zmin zmax μmax La Ll Ls Lμ M : ℝ}
    (hLa : 0 ≤ La) (hLl : 0 ≤ Ll) (hLs : 0 ≤ Ls) (hLμ : 0 ≤ Lμ) (hM : 0 ≤ M)
    (hm : ∀ a ∈ Icc amin amax, ∀ z ∈ Icc zmin zmax, 0 < m a z ∧ m a z ≤ μmax)
    (hma : ∀ z ∈ Icc zmin zmax, ∀ a ∈ Icc amin amax, ∀ a' ∈ Icc amin amax,
      |m a' z - m a z| ≤ M * |a' - a|)
    (hmz : ∀ a ∈ Icc amin amax, ∀ z ∈ Icc zmin zmax, ∀ z' ∈ Icc zmin zmax,
      |m a z' - m a z| ≤ M * |z' - z|)
    (hGa : ∀ μ, 0 < μ → μ ≤ μmax → ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ a ∈ Icc amin amax, ∀ a' ∈ Icc amin amax, |G a' μ l s - G a μ l s| ≤ La * |a' - a|)
    (hGl : ∀ μ, 0 < μ → μ ≤ μmax → ∀ a ∈ Icc amin amax, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ l' ∈ Icc (9 / 10 : ℝ) (11 / 10),
      |G a μ l' s - G a μ l s| ≤ Ll * |l' - l|)
    (hGs : ∀ μ, 0 < μ → μ ≤ μmax → ∀ a ∈ Icc amin amax, ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10),
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, |G a μ l s' - G a μ l s| ≤ Ls * |s' - s|)
    (hGμ : ∀ a ∈ Icc amin amax, ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ μ, 0 < μ → μ ≤ μmax → ∀ μ', 0 < μ' → μ' ≤ μmax →
        |G a μ' l s - G a μ l s| ≤ Lμ * |μ' - μ|)
    {y y' : V5}
    (hy : y.1 ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ y.2.1 ∈ Icc (-1 : ℝ) 1 ∧ y.2.2.1 ∈ Icc zmin zmax ∧
      y.2.2.2.1 ∈ Icc amin amax)
    (hy' : y'.1 ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ y'.2.1 ∈ Icc (-1 : ℝ) 1 ∧
      y'.2.2.1 ∈ Icc zmin zmax ∧ y'.2.2.2.1 ∈ Icc amin amax) :
    |G y.2.2.2.1 (m y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        G y'.2.2.2.1 (m y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      (Ll + Ls + Lμ * M + (La + Lμ * M) + 0) * dist y y' := by
  refine lip_staircase (g := fun y => G y.2.2.2.1 (m y.2.2.2.1 y.2.2.1) y.1 y.2.1)
    (I₁ := Icc (9 / 10 : ℝ) (11 / 10)) (I₂ := Icc (-1 : ℝ) 1) (I₃ := Icc zmin zmax)
    (I₄ := Icc amin amax) (I₅ := univ) hLl hLs (mul_nonneg hLμ hM)
    (add_nonneg hLa (mul_nonneg hLμ hM)) le_rfl ?_ ?_ ?_ ?_ ?_
    ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, mem_univ _⟩ ⟨hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2, mem_univ _⟩
  · intro x hx x' hx' b hb c hc d hd e _
    exact hGl (m d c) (hm d hd c hc).1 (hm d hd c hc).2 d hd b hb x hx x' hx'
  · intro a ha x hx x' hx' c hc d hd e _
    exact hGs (m d c) (hm d hd c hc).1 (hm d hd c hc).2 d hd a ha x hx x' hx'
  · intro a ha b hb x hx x' hx' d hd e _
    show |G d (m d x') a b - G d (m d x) a b| ≤ Lμ * M * |x' - x|
    have h1 := hGμ d hd a ha b hb (m d x) (hm d hd x hx).1 (hm d hd x hx).2 (m d x')
      (hm d hd x' hx').1 (hm d hd x' hx').2
    have h2 := mul_le_mul_of_nonneg_left (hmz d hd x hx x' hx') hLμ
    linarith
  · intro a ha b hb c hc x hx x' hx' e _
    show |G x' (m x' c) a b - G x (m x c) a b| ≤ (La + Lμ * M) * |x' - x|
    have h1 := hGa (m x' c) (hm x' hx' c hc).1 (hm x' hx' c hc).2 a ha b hb x hx x' hx'
    have h2 := hGμ x hx a ha b hb (m x c) (hm x hx c hc).1 (hm x hx c hc).2 (m x' c)
      (hm x' hx' c hc).1 (hm x' hx' c hc).2
    have h3 := mul_le_mul_of_nonneg_left (hma c hc x hx x' hx') hLμ
    have e : G x' (m x' c) a b - G x (m x c) a b =
        (G x' (m x' c) a b - G x (m x' c) a b) + (G x (m x' c) a b - G x (m x c) a b) := by ring
    rw [e]
    have := abs_add_le (G x' (m x' c) a b - G x (m x' c) a b) (G x (m x' c) a b - G x (m x c) a b)
    nlinarith
  · intro a _ b _ c _ d _ x _ x' _
    simp

/-! ### The scales for large `β` -/

/-- `e^{-n log β} = β^{-n}`. -/
lemma exp_neg_nat_mul_log {β : ℝ} (hβ : 0 < β) (n : ℕ) : exp (-(n * log β)) = 1 / β ^ n := by
  rw [exp_neg, ← Real.log_pow, exp_log (pow_pos hβ n), one_div]

/-- The numerical facts about the scales used in Proposition `inputv3:all-premises`, at a fixed
large `β` with matching root `a_c`. -/
structure ScaleFacts (β ν ac : ℝ) : Prop where
  hν : ν ∈ Icc (1 / 2 : ℝ) 1
  hβ : 1 ≤ β
  hlog : 10 ^ 6 ≤ log β
  hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β
  hac₁ : log β + 1 ≤ ac
  hac₂ : ac + 1 ≤ 3 * log β
  hPc₁ : β * ac / 2 ≤ Pstar ac
  hPc₂ : Pstar ac ≤ 2 * β * ac
  hPwin : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar ac / 16 ≤ Pstar a ∧ Pstar a ≤ 16 * Pstar ac
  hP32 : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar a ≤ 32 * β * a
  hexp45 : exp (-(4 / 5 * cutZ β)) ≤ 1 / β ^ 4
  hexp25 : exp (-(2 * cutZ β / 5)) ≤ 1 / β ^ 2
  hexpA : exp (-(9 / 10 * (cutZ β - 1) / √2)) ≤ 3 / β ^ 3
  hq : ∀ a ∈ Icc (ac - 1) (ac + 1), ∀ θ : ℝ,
    |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ β)| ≤ 1 → coldQ ν a θ ≤ 10 ^ 4 / β ^ 6
  hacl : |ac - 2 * log β| ≤ log (log β) + 6
  hPcl : |Pstar ac - β * ac| ≤ 2 * β

set_option maxHeartbeats 4000000 in
/-- **The scales for large `β`**: from `log β ≥ 10⁴⁰`, `|a_c - 2 log β| ≤ log log β + 6` and
`|P_*(a_c) - βa_c| ≤ 2β` (Corollary `coldv3:matching`). -/
theorem scale_facts {β ν ac : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (hlog : 10 ^ 40 ≤ log β)
    (hac : |ac - 2 * log β| ≤ log (log β) + 6) (hPc : |Pstar ac - β * ac| ≤ 2 * β) :
    ScaleFacts β ν ac := by
  -- `β > 0`
  have hβ0 : 0 < β := by
    have h0 : 0 ≤ β := by have := abs_nonneg (Pstar ac - β * ac); linarith
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, log_zero] at hlog; norm_num at hlog
    · exact h
  set x := log β with hx
  have hx0 : 0 < x := by linarith [show (0 : ℝ) < 10 ^ 40 by norm_num]
  have hβx : β = exp x := (exp_log hβ0).symm
  have hβ1 : 1 ≤ β := by rw [hβx]; exact one_le_exp hx0.le
  -- `log x + 7 ≤ x`
  have hlx : log x + 7 ≤ x := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < x / 16)
    rw [Real.log_div hx0.ne' (by norm_num)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)
    linarith
  have hac' := abs_le.mp hac
  have hac₁ : x + 1 ≤ ac := by linarith
  have hac₂ : ac + 1 ≤ 3 * x := by linarith
  have hac100 : 100 ≤ ac := by linarith [show (100 : ℝ) ≤ 10 ^ 40 by norm_num]
  have hPc' := abs_le.mp hPc
  have hPc₁ : β * ac / 2 ≤ Pstar ac := by
    have : 4 * β ≤ β * ac := by nlinarith
    linarith
  have hPc₂ : Pstar ac ≤ 2 * β * ac := by
    have : 2 * β ≤ β * ac := by nlinarith
    linarith
  -- `e^{1/2} ≤ 2`
  have he12 : exp (1 / 2) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num)]
    have := Real.log_two_gt_d9; linarith
  -- the window
  have hPwin : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar ac / 16 ≤ Pstar a ∧ Pstar a ≤ 16 * Pstar ac := by
    intro a ha
    have ha1 : 1 ≤ a := by linarith [ha.1]
    obtain ⟨hb1, hb2⟩ := Pstar_bounds ha1
    obtain ⟨hc1, hc2⟩ := Pstar_bounds (by linarith : (1 : ℝ) ≤ ac)
    have hsac := sqrt_nonneg ac
    have hea := exp_pos (ac / 2)
    constructor
    · -- `√a ≥ √a_c/2`, `e^{a/2} ≥ e^{a_c/2}/2`
      have hs : √ac / 2 ≤ √a := by
        have : √(ac / 4) = √ac / 2 := by
          rw [Real.sqrt_div' ac (by norm_num : (0 : ℝ) ≤ 4)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← this]; exact Real.sqrt_le_sqrt (by linarith [ha.1])
      have he : exp (ac / 2) / 2 ≤ exp (a / 2) := by
        have h1 : exp ((ac - 1) / 2) ≤ exp (a / 2) := exp_le_exp.mpr (by linarith [ha.1])
        have h2 : exp ((ac - 1) / 2) * exp (1 / 2) = exp (ac / 2) := by
          rw [← exp_add]; ring_nf
        have h3 : exp (ac / 2) ≤ exp ((ac - 1) / 2) * 2 := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left he12 (exp_pos _).le
        linarith
      have h4 : √ac / 2 * (exp (ac / 2) / 2) ≤ √a * exp (a / 2) :=
        mul_le_mul hs he (by positivity) (sqrt_nonneg _)
      nlinarith
    · have hs : √a ≤ 2 * √ac := by
        have : √(4 * ac) = 2 * √ac := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [← this]; exact Real.sqrt_le_sqrt (by linarith [ha.2])
      have he : exp (a / 2) ≤ 2 * exp (ac / 2) := by
        have h1 : exp (a / 2) ≤ exp ((ac + 1) / 2) := exp_le_exp.mpr (by linarith [ha.2])
        have h2 : exp ((ac + 1) / 2) = exp (ac / 2) * exp (1 / 2) := by
          rw [← exp_add]; ring_nf
        have h3 : exp (ac / 2) * exp (1 / 2) ≤ exp (ac / 2) * 2 :=
          mul_le_mul_of_nonneg_left he12 hea.le
        linarith
      have h4 : √a * exp (a / 2) ≤ 2 * √ac * (2 * exp (ac / 2)) :=
        mul_le_mul hs he (exp_pos _).le (by positivity)
      nlinarith
  have hP32 : ∀ a ∈ Icc (ac - 1) (ac + 1), Pstar a ≤ 32 * β * a := fun a ha =>
    Pstar_le_of_near hac100 (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩) hβ0 hPc
  -- the exponentials
  have hZx : cutZ β = 6 * x := rfl
  have hexp : ∀ n : ℕ, ∀ r : ℝ, (n : ℝ) * x ≤ r → exp (-r) ≤ 1 / β ^ n := by
    intro n r hr
    rw [← exp_neg_nat_mul_log hβ0 n]
    exact exp_le_exp.mpr (by rw [← hx]; linarith)
  have hexp45 : exp (-(4 / 5 * cutZ β)) ≤ 1 / β ^ 4 :=
    hexp 4 _ (by rw [hZx]; push_cast; nlinarith)
  have hexp25 : exp (-(2 * cutZ β / 5)) ≤ 1 / β ^ 2 :=
    hexp 2 _ (by rw [hZx]; push_cast; nlinarith)
  have hexpA : exp (-(9 / 10 * (cutZ β - 1) / √2)) ≤ 3 / β ^ 3 := by
    have hs2 : √2 < 1415 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hs0 : 0 < √2 := by positivity
    have h1 : 3 * x - 1 ≤ 9 / 10 * (cutZ β - 1) / √2 := by
      rw [le_div_iff₀ hs0, hZx]
      have : (3 * x - 1) * √2 ≤ (3 * x - 1) * (1415 / 1000) :=
        mul_le_mul_of_nonneg_left hs2.le (by linarith)
      linarith
    have h2 : exp (-(9 / 10 * (cutZ β - 1) / √2)) ≤ exp (-(3 * x - 1)) :=
      exp_le_exp.mpr (by linarith)
    have h3 : exp (-(3 * x - 1)) = exp 1 * exp (-((3 : ℕ) * x)) := by
      rw [← exp_add]; push_cast; ring_nf
    rw [exp_neg_nat_mul_log hβ0 3] at h3
    have h4 := Real.exp_one_lt_d9
    have h5 : 0 ≤ 1 / β ^ 3 := by positivity
    have h6 : exp 1 * (1 / β ^ 3) ≤ 3 * (1 / β ^ 3) := mul_le_mul_of_nonneg_right (by linarith) h5
    have h7 : 3 * (1 / β ^ 3) = 3 / β ^ 3 := by ring
    linarith
  -- the cold temperature
  have hq : ∀ a ∈ Icc (ac - 1) (ac + 1), ∀ θ : ℝ,
      |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ β)| ≤ 1 →
      coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 := by
    intro a ha θ hθ
    have hν0 : 0 < ν := by linarith [hν.1]
    have hPa := (hPwin a ha).1
    have hPc0 : 0 < Pstar ac := by
      have : 0 < β * ac / 2 := by positivity
      linarith
    have hPa0 : 0 < Pstar a := by linarith [div_pos hPc0 (by norm_num : (0 : ℝ) < 16)]
    have hθ' := (abs_le.mp hθ).2
    have hc := innerC0_bounds
    have hA : 0 < ν * Pstar ac ^ 2 / 2 := by positivity
    have h1 : exp θ ≤ exp (log (ν * Pstar ac ^ 2 / 2) + (1 - innerC0) + -cutZ β) :=
      exp_le_exp.mpr (by linarith)
    rw [exp_add, exp_add, exp_log hA] at h1
    have hZ6 : exp (-cutZ β) = 1 / β ^ 6 := by
      rw [← exp_neg_nat_mul_log hβ0 6, hZx, ← hx]; push_cast; ring_nf
    rw [hZ6] at h1
    have h27 : exp (1 - innerC0) ≤ 27 := by
      have : exp (1 - innerC0) ≤ exp 3 := exp_le_exp.mpr (by linarith [hc.1])
      have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      have h4 := Real.exp_one_lt_d9
      have h5 : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (exp_pos 1).le h4.le 3
      have h6 : (2.7182818286 : ℝ) ^ 3 ≤ 27 := by norm_num
      linarith
    have hb6 : 0 < β ^ 6 := by positivity
    unfold coldQ
    rw [div_le_div_iff₀ (by positivity) hb6]
    have h2 : exp θ * β ^ 6 ≤ ν * Pstar ac ^ 2 / 2 * 27 := by
      have := mul_le_mul_of_nonneg_right h1 hb6.le
      have e : ν * Pstar ac ^ 2 / 2 * exp (1 - innerC0) * (1 / β ^ 6) * β ^ 6 =
          ν * Pstar ac ^ 2 / 2 * exp (1 - innerC0) := by field_simp
      rw [e] at this
      have := mul_le_mul_of_nonneg_left h27 hA.le
      linarith
    have h3 : Pstar ac ^ 2 ≤ 256 * Pstar a ^ 2 := by nlinarith
    have h4 : ν * Pstar ac ^ 2 ≤ ν * (256 * Pstar a ^ 2) := mul_le_mul_of_nonneg_left h3 hν0.le
    nlinarith
  -- `2·10²⁸Z⁷ ≤ β`
  have hbig : 2 * 10 ^ 28 * cutZ β ^ 7 ≤ β := by
    have h8 := Real.pow_div_factorial_le_exp (x := x) hx0.le 8
    have hf : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf] at h8
    have hx7 : 0 < x ^ 7 := by positivity
    have hX : (2 * 10 ^ 28 * 6 ^ 7 * 40320 : ℝ) ≤ x := by
      have : (2 * 10 ^ 28 * 6 ^ 7 * 40320 : ℝ) ≤ 10 ^ 40 := by norm_num
      linarith
    have h1 : 2 * 10 ^ 28 * (6 * x) ^ 7 ≤ x ^ 8 / 40320 := by
      rw [le_div_iff₀ (by norm_num)]
      have e1 : 2 * 10 ^ 28 * (6 * x) ^ 7 * 40320 = (2 * 10 ^ 28 * 6 ^ 7 * 40320) * x ^ 7 := by
        ring
      have e2 : x ^ 8 = x * x ^ 7 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right hX hx7.le
    rw [hZx, hβx]
    linarith
  exact ⟨hν, hβ1, by linarith [show (10 : ℝ) ^ 6 ≤ 10 ^ 40 by norm_num], hbig, hac₁, hac₂, hPc₁,
    hPc₂, hPwin, hP32, hexp45, hexp25, hexpA, hq, hac, hPc⟩



namespace ScaleFacts

variable {β ν ac : ℝ}

lemma β_pos (S : ScaleFacts β ν ac) : 0 < β := by linarith [S.hβ]

lemma Z_ge (S : ScaleFacts β ν ac) : 6 * 10 ^ 6 ≤ cutZ β := by
  have := S.hlog; show 6 * 10 ^ 6 ≤ 6 * log β; linarith

lemma Z_one (S : ScaleFacts β ν ac) : 1 ≤ cutZ β := by linarith [S.Z_ge]

lemma Z_pos (S : ScaleFacts β ν ac) : 0 < cutZ β := by linarith [S.Z_ge]

lemma ac_ge (S : ScaleFacts β ν ac) : 10 ^ 6 ≤ ac := by linarith [S.hac₁, S.hlog]

lemma ac_le (S : ScaleFacts β ν ac) : ac + 1 ≤ cutZ β / 2 := by
  have := S.hac₂; show ac + 1 ≤ 6 * log β / 2; linarith

lemma Pc_pos (S : ScaleFacts β ν ac) : 0 < Pstar ac := by
  have h := S.hPc₁; have := S.β_pos; have := S.ac_ge
  have : 0 < β * ac / 2 := by positivity
  linarith

lemma P_pos (S : ScaleFacts β ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) : 0 < Pstar a := by
  have := (S.hPwin a ha).1; have := S.Pc_pos; linarith [div_pos this (by norm_num : (0 : ℝ) < 16)]

lemma a_pos (S : ScaleFacts β ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) : 0 < a := by
  linarith [ha.1, S.ac_ge]

lemma ε_pos (S : ScaleFacts β ν ac) : 0 < ac * cutZ β ^ 2 / Pstar ac := by
  have := S.Pc_pos; have := S.Z_pos; have := S.ac_ge; positivity

/-- `Z² ≤ 2βε`. -/
lemma Zsq_le (S : ScaleFacts β ν ac) : cutZ β ^ 2 ≤ 2 * β * (ac * cutZ β ^ 2 / Pstar ac) := by
  have hP := S.Pc_pos
  have h2 := S.hPc₂
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [mul_div_assoc', le_div_iff₀ hP]
  have : cutZ β ^ 2 * Pstar ac ≤ cutZ β ^ 2 * (2 * β * ac) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- `βε ≤ 2Z²`. -/
lemma βε_le (S : ScaleFacts β ν ac) : β * (ac * cutZ β ^ 2 / Pstar ac) ≤ 2 * cutZ β ^ 2 := by
  have hP := S.Pc_pos
  have h1 := S.hPc₁
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [mul_div_assoc', div_le_iff₀ hP]
  have : cutZ β ^ 2 * (β * ac / 2) ≤ cutZ β ^ 2 * Pstar ac :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- **Tiny terms**: `T ≤ cZ^{m+2}/β` implies `T ≤ 2cεZ^m`. -/
lemma tiny (S : ScaleFacts β ν ac) (m : ℕ) {T c : ℝ} (hc : 0 ≤ c)
    (hT : T ≤ c * cutZ β ^ (m + 2) / β) :
    T ≤ 2 * c * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ m := by
  have hb := S.β_pos
  have h := S.Zsq_le
  have e : c * cutZ β ^ (m + 2) / β = c * cutZ β ^ m * (cutZ β ^ 2 / β) := by
    rw [pow_add]; ring
  have h2 : cutZ β ^ 2 / β ≤ 2 * (ac * cutZ β ^ 2 / Pstar ac) := by
    rw [div_le_iff₀ hb]; linarith
  have hZm : 0 ≤ c * cutZ β ^ m := mul_nonneg hc (pow_nonneg S.Z_pos.le m)
  have := mul_le_mul_of_nonneg_left h2 hZm
  rw [e] at hT
  linarith

/-- `T ≤ c/β` implies `T ≤ 2cε`. -/
lemma tiny0 (S : ScaleFacts β ν ac) {T c : ℝ} (hc : 0 ≤ c) (hT : T ≤ c / β) :
    T ≤ 2 * c * (ac * cutZ β ^ 2 / Pstar ac) := by
  have h := S.tiny 0 hc (T := T) (by
    have hZ : 1 ≤ cutZ β ^ 2 := one_le_pow₀ S.Z_one
    have : c / β ≤ c * cutZ β ^ (0 + 2) / β := by
      apply div_le_div_of_nonneg_right _ S.β_pos.le
      simp only [zero_add]; nlinarith
    linarith)
  simpa using h

/-- `CεZ⁵ ≤ 1/1000` with `C = 10²⁵`. -/
lemma small (S : ScaleFacts β ν ac) :
    10 ^ 25 * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ 5 ≤ 1 / 1000 := by
  have h := S.βε_le
  have hb := S.β_pos
  have hbig := S.hbig
  have hε := S.ε_pos
  have hZ := S.Z_pos
  have h1 : β * (10 ^ 25 * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ 5) ≤
      10 ^ 25 * (2 * cutZ β ^ 2) * cutZ β ^ 5 := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (pow_nonneg hZ.le 5))
      (by norm_num : (0 : ℝ) ≤ 10 ^ 25)
    nlinarith
  have h2 : 10 ^ 25 * (2 * cutZ β ^ 2) * cutZ β ^ 5 = 2 * 10 ^ 25 * cutZ β ^ 7 := by ring
  rw [h2] at h1
  have h3 : 1000 * (2 * 10 ^ 25 * cutZ β ^ 7) ≤ β := by linarith
  rw [le_div_iff₀ (by norm_num)]
  nlinarith

/-- `zEps(a) ≤ 32ε` on the window. -/
lemma zEps_le (S : ScaleFacts β ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) :
    zEps a (Pstar a) (cutZ β) ≤ 32 * (ac * cutZ β ^ 2 / Pstar ac) := by
  unfold zEps
  have hP := S.P_pos ha
  have hPc := S.Pc_pos
  have hPa := (S.hPwin a ha).1
  have hac := S.ac_ge
  have hZ := S.Z_pos
  rw [div_le_iff₀ hP]
  have e : 32 * (ac * cutZ β ^ 2 / Pstar ac) * Pstar a =
      2 * ac * cutZ β ^ 2 * (16 * Pstar a / Pstar ac) := by field_simp; ring
  rw [e]
  have h1 : 1 ≤ 16 * Pstar a / Pstar ac := by rw [le_div_iff₀ hPc]; linarith
  have h2 : a * cutZ β ^ 2 ≤ 2 * ac * cutZ β ^ 2 := by
    have : a ≤ 2 * ac := by linarith [ha.2]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h3 : 2 * ac * cutZ β ^ 2 ≤ 2 * ac * cutZ β ^ 2 * (16 * Pstar a / Pstar ac) :=
    le_mul_of_one_le_right (by positivity) h1
  linarith

/-- `aZ/P ≤ 32ε` on the window. -/
lemma aZP_le (S : ScaleFacts β ν ac) {a : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1)) :
    a * cutZ β / Pstar a ≤ 32 * (ac * cutZ β ^ 2 / Pstar ac) := by
  have h := S.zEps_le ha
  unfold zEps at h
  have hP := S.P_pos ha
  have ha0 := S.a_pos ha
  have hZ := S.Z_one
  have : a * cutZ β / Pstar a ≤ a * cutZ β ^ 2 / Pstar a := by
    apply div_le_div_of_nonneg_right _ hP.le
    have : a * cutZ β ≤ a * cutZ β * cutZ β := le_mul_of_one_le_right (by positivity) hZ
    nlinarith
  linarith

/-- The cold temperature is tiny: `βPq ≤ 1/β` (hence `βq ≤ 1/β`). -/
lemma βPq_le (S : ScaleFacts β ν ac) {a θ : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1))
    (hθ : |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ β)| ≤ 1) :
    β * Pstar a * coldQ ν a θ ≤ 1 / β := by
  have hq := S.hq a ha θ hθ
  have hb := S.β_pos
  have hP := S.P_pos ha
  have hPa := (S.hPwin a ha).2
  have hPc := S.hPc₂
  have hac := S.ac_ge
  have hacZ := S.ac_le
  have hbig := S.hbig
  have hZ := S.Z_one
  have hq0 : 0 ≤ coldQ ν a θ := by
    unfold coldQ
    exact div_nonneg (exp_pos _).le (mul_nonneg (by linarith [S.hν.1]) (sq_nonneg _))
  have h1 : β * Pstar a * coldQ ν a θ ≤ β * (32 * β * ac) * (10 ^ 4 / β ^ 6) := by
    apply mul_le_mul _ hq hq0 (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have h2 : β * (32 * β * ac) * (10 ^ 4 / β ^ 6) = 32 * 10 ^ 4 * ac / β ^ 4 := by
    field_simp; try ring
  have h3 : 32 * 10 ^ 4 * ac / β ^ 4 ≤ 1 / β := by
    rw [div_le_div_iff₀ (by positivity) hb]
    have hZ7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
    have hb3 : β ≤ β ^ 3 := le_self_pow₀ S.hβ (by norm_num)
    have hZ70 : 0 ≤ cutZ β ^ 7 := by positivity
    have : 32 * 10 ^ 4 * ac ≤ β ^ 3 := by linarith
    have e : β ^ 4 = β ^ 3 * β := by ring
    rw [e]; nlinarith
  linarith

/-- The hot edge fuel is tiny: `PA ≤ 1/β`, and `hotCentLip ≤ 1/β`. -/
lemma hot_tiny (S : ScaleFacts β ν ac) :
    (∀ a ∈ Icc (ac - 1) (ac + 1), ∀ lam ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      Pstar a * hotA β lam s ≤ 1 / β) ∧ hotCentLip β (ac + 1) ≤ 1 / β := by
  have hb := S.β_pos
  have hZ := S.Z_one
  have hacZ := S.ac_le
  have hac := S.ac_ge
  have hbig := S.hbig
  have hE := S.hexpA
  have hE0 := exp_pos (-(9 / 10 * (cutZ β - 1) / √2))
  have hZ7 : cutZ β ^ 2 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  have hZ2 : cutZ β ≤ cutZ β ^ 2 := by nlinarith
  constructor
  · intro a ha lam hl s hs
    have hA := hotA_le hZ hl hs
    have hA0 : 0 ≤ hotA β lam s := (innerTheta_pos _).le
    have hP := S.hP32 a ha
    have hP0 := S.P_pos ha
    have h1 : Pstar a * hotA β lam s ≤ (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) := by
      apply mul_le_mul _ (by linarith) hA0 (by positivity)
      have : 32 * β * a ≤ 32 * β * (ac + 1) := mul_le_mul_of_nonneg_left ha.2 (by positivity)
      linarith
    have h2 : (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) = 192 * (ac + 1) / β ^ 2 := by
      field_simp; ring
    have h3 : 192 * (ac + 1) / β ^ 2 ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have : 192 * (ac + 1) ≤ β := by nlinarith
      nlinarith
    linarith
  · unfold hotCentLip
    have h1 : 10 ^ 7 * cutZ β * (32 * β * (ac + 1)) * (2 * exp (-(9 / 10 * (cutZ β - 1) / √2))) ≤
        10 ^ 7 * cutZ β * (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 10 ^ 7 * cutZ β * (32 * β * (ac + 1)) * (2 * (3 / β ^ 3)) =
        192 * 10 ^ 7 * cutZ β * (ac + 1) / β ^ 2 := by field_simp; ring
    have h3 : 192 * 10 ^ 7 * cutZ β * (ac + 1) / β ^ 2 ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have h4 : cutZ β * (ac + 1) ≤ cutZ β ^ 2 := by nlinarith
      have : 192 * 10 ^ 7 * cutZ β * (ac + 1) ≤ β := by nlinarith
      nlinarith
    linarith

/-- The chain-rule terms are tiny: `L_μ·M ≤ 1/β` for the three `μ`-Lipschitz constants, with
`M = 2μ_max = 820(a_c + 1)/β`. -/
lemma mu_tiny (S : ScaleFacts β ν ac) {L : ℝ}
    (hL : L ≤ 10 ^ 18 * cutZ β ^ 4 / (Pstar ac / 16) ∨ L ≤ 1 / β) (hL0 : 0 ≤ L) :
    L * (2 * (410 * (ac + 1) / β)) ≤ 1 / β := by
  have hb := S.β_pos
  have hZ := S.Z_one
  have hacZ := S.ac_le
  have hac := S.ac_ge
  have hbig := S.hbig
  have hPc := S.hPc₁
  have hPc0 := S.Pc_pos
  have hZ7 : cutZ β ^ 5 ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
  have hM0 : 0 ≤ 2 * (410 * (ac + 1) / β) := by positivity
  rcases hL with hL | hL
  · have h1 : L * (2 * (410 * (ac + 1) / β)) ≤
        10 ^ 18 * cutZ β ^ 4 / (Pstar ac / 16) * (2 * (410 * (ac + 1) / β)) :=
      mul_le_mul_of_nonneg_right hL hM0
    have h2 : 10 ^ 18 * cutZ β ^ 4 / (Pstar ac / 16) * (2 * (410 * (ac + 1) / β)) =
        16 * 820 * 10 ^ 18 * cutZ β ^ 4 * (ac + 1) / (Pstar ac * β) := by
      field_simp; ring
    have h3 : 16 * 820 * 10 ^ 18 * cutZ β ^ 4 * (ac + 1) / (Pstar ac * β) ≤ 1 / β := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have h4 : cutZ β ^ 4 * (ac + 1) ≤ cutZ β ^ 5 := by
        have : cutZ β ^ 5 = cutZ β ^ 4 * cutZ β := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : 16 * 820 * 10 ^ 18 * cutZ β ^ 4 * (ac + 1) ≤ β * ac / 2 := by
        have : 16 * 820 * 10 ^ 18 * cutZ β ^ 5 ≤ β / 2 := by nlinarith
        have h6 : β / 2 ≤ β * ac / 2 := by nlinarith
        nlinarith
      have : 16 * 820 * 10 ^ 18 * cutZ β ^ 4 * (ac + 1) ≤ Pstar ac := by linarith
      nlinarith
    linarith
  · have h1 : L * (2 * (410 * (ac + 1) / β)) ≤ 1 / β * (2 * (410 * (ac + 1) / β)) :=
      mul_le_mul_of_nonneg_right hL hM0
    have h2 : 2 * (410 * (ac + 1) / β) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hb]
      have hZ1 : cutZ β ≤ cutZ β ^ 7 := by
        calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
          _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ (by norm_num)
      have hZ70 : 0 ≤ cutZ β ^ 7 := by positivity
      linarith
    have h3 : 1 / β * (2 * (410 * (ac + 1) / β)) ≤ 1 / β * 1 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith


/-- `βq ≤ 1/β`. -/
lemma βq_le (S : ScaleFacts β ν ac) {a θ : ℝ} (ha : a ∈ Icc (ac - 1) (ac + 1))
    (hθ : |θ - (log (ν * Pstar ac ^ 2 / 2) - innerC0 - cutZ β)| ≤ 1) :
    β * coldQ ν a θ ≤ 1 / β := by
  have h := S.βPq_le ha hθ
  have hb := S.β_pos
  have hP1 : 1 ≤ Pstar a := by
    have := (S.hPwin a ha).1; have := S.hPc₁; have := S.ac_ge
    have : 32 ≤ β * ac / 2 := by nlinarith [S.hβ]
    linarith
  have hq0 : 0 ≤ coldQ ν a θ := by
    unfold coldQ
    exact div_nonneg (exp_pos _).le (mul_nonneg (by linarith [S.hν.1]) (sq_nonneg _))
  have : β * coldQ ν a θ ≤ β * Pstar a * coldQ ν a θ := by
    have := mul_le_mul_of_nonneg_left hP1 (mul_nonneg hb.le hq0)
    nlinarith
  linarith

/-- Collecting terms: `c₁ε + c₂εZ + c₃εZ⁴ ≤ 10²⁵εZ⁴` when `c₁ + c₂ + c₃ ≤ 10²⁵`. -/
lemma collect (S : ScaleFacts β ν ac) {T c₁ c₂ c₃ : ℝ} (h1 : 0 ≤ c₁) (h2 : 0 ≤ c₂)
    (h3 : 0 ≤ c₃) (hc : c₁ + c₂ + c₃ ≤ 10 ^ 25)
    (hT : T ≤ c₁ * (ac * cutZ β ^ 2 / Pstar ac) + c₂ * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β +
      c₃ * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ 4) :
    T ≤ 10 ^ 25 * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ 4 := by
  have hε := S.ε_pos
  have hZ := S.Z_one
  set ε := ac * cutZ β ^ 2 / Pstar ac
  have hZ4 : 1 ≤ cutZ β ^ 4 := one_le_pow₀ hZ
  have hZZ4 : cutZ β ≤ cutZ β ^ 4 := by
    calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
      _ ≤ cutZ β ^ 4 := pow_le_pow_right₀ hZ (by norm_num)
  have a1 : c₁ * ε ≤ c₁ * (ε * cutZ β ^ 4) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hε.le hZ4) h1
  have a2 : c₂ * ε * cutZ β ≤ c₂ * (ε * cutZ β ^ 4) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZZ4 hε.le) h2
  have a3 : (c₁ + c₂ + c₃) * (ε * cutZ β ^ 4) ≤ 10 ^ 25 * (ε * cutZ β ^ 4) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  nlinarith


/-- `zoneLipK β (32ε) ≤ 800ε + 3·10⁴K·32εZ⁴`. -/
lemma zoneLipK_le (S : ScaleFacts β ν ac) :
    zoneLipK β (32 * (ac * cutZ β ^ 2 / Pstar ac)) ≤ 800 * (ac * cutZ β ^ 2 / Pstar ac) +
      30000 * (3 * 10 ^ 9 + 13) * 32 * (ac * cutZ β ^ 2 / Pstar ac) * cutZ β ^ 4 := by
  unfold zoneLipK
  have hb := S.β_pos
  have he := S.hexp25
  have hZ := S.Z_pos
  have h1 : 400 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ≤ 400 * cutZ β ^ (0 + 2) / β := by
    have h2 : 1 / β ^ 2 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      nlinarith [S.hβ]
    have h3 : 400 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ≤ 400 * cutZ β ^ 2 * (1 / β) :=
      mul_le_mul_of_nonneg_left (he.trans h2) (by positivity)
    have e : 400 * cutZ β ^ (0 + 2) / β = 400 * cutZ β ^ 2 * (1 / β) := by
      simp only [zero_add]; ring
    linarith
  have h4 := S.tiny 0 (by norm_num : (0 : ℝ) ≤ 400) h1
  simp only [pow_zero, mul_one] at h4
  nlinarith

/-- `1/β ≤ 2ε`. -/
lemma inv_le (S : ScaleFacts β ν ac) : 1 / β ≤ 2 * (ac * cutZ β ^ 2 / Pstar ac) := by
  have := S.tiny0 (c := 1) (T := 1 / β) (by norm_num) (by rw [one_div])
  linarith

end ScaleFacts

/-! ### The actual matching inputs -/

/-- The matching root `a_c(β)` (with `c₀ = c₀(ϑ)`). -/
noncomputable def mAc (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : ℝ := acRoot K K' ν innerC0 (coldA K K') β

/-- `μ = μ_K(a, z)` (with `c₀ = c₀(ϑ)`). -/
noncomputable def mMu (K : ℝ → ℝ → ℝ) (ν a z : ℝ) : ℝ := muK K ν innerC0 a z

/-- **The localized centroid** `G₅ = G_cold + ∫_{-Z}^Z(η - c₀)qf + H₊` (`inputv3:centroid-split`)
of the three regional solution maps, at `y = (λ, s, z, a, θ/Z)`, `μ = μ_K(a, z)`. -/
noncomputable def mG5 (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5) : ℝ :=
  cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) +
    zMid 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
    hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1

/-- **The actual inputs of Lemma `matchv3:closure`** built from the three regional solution maps
(Proposition `inputv3:all-premises`): `ε = ε_c = a_cZ²/P_c`, `C = 10²⁵`, `C_w = 2`,
`δ_a = 1/100`, `δ_η = 1/(100Z)`, `Λ = LambdaM`, `w_* = log(νP²/2)`, the cold edge data at
`(a, z, Zy₅)`, the middle data at the hot edge data of `(a, μ_K(a, z), λ, s)` (hot-box constant
`1000`), and `R₅ = G₅ - λ(s - c₀) - c₀`. -/
noncomputable def matchData (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : MatchInputs where
  Z := cutZ β
  c₀ := innerC0
  ac := mAc K K' β ν
  ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)
  C := 10 ^ 25
  Cw := 2
  δa := 1 / 100
  δη := 1 / (100 * cutZ β)
  Λ := fun a η => LambdaM K K' β ν innerC0 a η
  Λa := fun a η => deriv (fun a => LambdaM K K' β ν innerC0 a η) a
  Λη := fun a η => deriv (fun η => LambdaM K K' β ν innerC0 a η) η
  ws := fun a => log (ν * Pstar a ^ 2 / 2)
  ws' := fun a => 2 * PstarD a / Pstar a
  l1 := fun y => cL1 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
  l2 := fun y => cL2 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
  l3 := fun y => cL3 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
  e1 := fun y => zE1 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  e2 := fun y => zE2 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  de := fun y => zDe 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  dEta := fun y => zDEta 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1
  R5 := fun y => mG5 K K' β ν y - (y.1 * (y.2.1 - innerC0) + innerC0)



/-! ### The regional facts at a fixed large `β` -/

variable {K K' : ℝ → ℝ → ℝ}

/-- The regional facts used to verify `MatchHyp` at a fixed `β`, `ν`: the scales, the scalar
matching inputs (`coldv3:matching`), `μ_K` and its Lipschitz bounds (`mu_curve`), and the cold
data (`cold_map_values`, `cold_lip_line`, with the `q`-constant `10⁴`). -/
structure InputFacts (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : Prop where
  S : ScaleFacts β ν (mAc K K' β ν)
  hΛ0 : LambdaM K K' β ν innerC0 (mAc K K' β ν) innerC0 = 0
  hΛ : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    (∃ L, HasDerivAt (fun a => LambdaM K K' β ν innerC0 a z) L a ∧
      |L - (-1 / 2 + 1 / (2 * a))| ≤ 400 * (1 / a ^ 2 + 1 / Pstar a)) ∧
    (∃ L, HasDerivAt (fun z => LambdaM K K' β ν innerC0 a z) L z ∧ |L| ≤ 400 / Pstar a)
  hμ : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    0 < mMu K ν a z ∧ mMu K ν a z ≤ 410 * (mAc K K' β ν + 1) / β
  hμa : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
    ∀ a' ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
    |mMu K ν a' z - mMu K ν a z| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * |a' - a|
  hμz : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
    ∀ z' ∈ Icc (innerC0 - 1) (innerC0 + 1),
    |mMu K ν a z' - mMu K ν a z| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * |z' - z|
  hcoldV : ∀ a z θ : ℝ, |a - mAc K K' β ν| ≤ 1 → |z - innerC0| ≤ 1 →
    coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 →
    |cL1 K K' ν innerC0 β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cL2 K K' ν innerC0 β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cL3 K K' ν innerC0 β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
    |cG K K' ν innerC0 β a z θ| ≤ 200 * β * Pstar a * coldQ ν a θ
  hcoldL : ∀ {a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG : ℝ}, lo < hi → 0 ≤ κ → 0 ≤ κq → 0 ≤ κa →
    0 ≤ κG →
    (∀ x ∈ Icc lo hi, 0 < a₀ + ca * x ∧ |a₀ + ca * x - mAc K K' β ν| ≤ 1 ∧
      |z₀ + cz * x - innerC0| ≤ 1 ∧ coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ 10 ^ 4 / β ^ 6 ∧
      (a₀ + ca * x) * cutZ β / Pstar (a₀ + ca * x) ≤ κ ∧
      β * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κq ∧ (a₀ + ca * x) * cutZ β ≤ κa ∧
      β * Pstar (a₀ + ca * x) * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κG) →
    ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
    |cL1 K K' ν innerC0 β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL1 K K' ν innerC0 β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cL2 K K' ν innerC0 β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL2 K K' ν innerC0 β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cL3 K K' ν innerC0 β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cL3 K K' ν innerC0 β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
    |cG K K' ν innerC0 β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
        cG K K' ν innerC0 β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
      10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG * |x₁ - x₀|

set_option maxHeartbeats 4000000 in
/-- **The regional facts hold for every sufficiently large `β`**, uniformly in `ν ∈ [1/2, 1]`. -/
theorem input_facts (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, InputFacts K K' β ν := by
  obtain ⟨β₁, -, -, hroot⟩ := hF.coldA_spec
  obtain ⟨Amd, hAmd, hmd⟩ := hF.matching_derivatives'
  obtain ⟨Amu, hAmu, hmu⟩ := ColdFamily.mu_curve hF
  obtain ⟨βV, hV⟩ := ColdFamily.cold_map_values hF innerC0 (10 ^ 4)
  obtain ⟨βL, hL⟩ := ColdFamily.cold_lip_line hF innerC0 (10 ^ 4)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 10 ^ 40 + Amd + Amu := ⟨_, rfl⟩
  refine ⟨max (max (β₁ + 1) βV) (max βL (exp X)), ?_⟩
  intro β hβ ν hν
  have hβ₁ : β₁ < β := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hβ); linarith
  have hβV : βV ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hβ)
  have hβL : βL ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hβ)
  have hβX : exp X ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hβ)
  have hlogβ : X ≤ log β := by
    rw [← log_exp X]; exact log_le_log (exp_pos X) hβX
  obtain ⟨-, -, hΛ0, hac, hPc, -, hμb⟩ := hroot ν hν innerC0 β hβ₁
  have S : ScaleFacts β ν (mAc K K' β ν) := scale_facts hν (by linarith) hac hPc
  have hb := S.β_pos
  have hac₁ := S.hac₁
  have haA : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), Amd ≤ a ∧ Amu ≤ a ∧ 400 ≤ a := by
    intro a ha
    refine ⟨by linarith [ha.1], by linarith [ha.1], by linarith [ha.1]⟩
  have hzw : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), |z - innerC0| ≤ 1 := fun z hz =>
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have haw : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1), |a - mAc K K' β ν| ≤ 1 :=
    fun a ha => abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hμmax : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      0 < mMu K ν a z ∧ mMu K ν a z ≤ 410 * (mAc K K' β ν + 1) / β := by
    intro a ha z hz
    refine ⟨ColdFamily.muK_pos hF hν (haA a ha).2.2 (hzw z hz), ?_⟩
    have h1 := (hμb a z (haw a ha) (hzw z hz)).1
    have h2 : 410 * a / β ≤ 410 * (mAc K K' β ν + 1) / β :=
      div_le_div_of_nonneg_right (by linarith [ha.2]) hb.le
    exact h1.trans h2
  have hM0 : 0 ≤ 2 * (410 * (mAc K K' β ν + 1) / β) := by
    have := S.ac_ge; positivity
  refine ⟨S, hΛ0, ?_, hμmax, ?_, ?_, hV β hβV ν hν, hL β hβL ν hν⟩
  · intro a ha z hz
    obtain ⟨h1, h2, -, -⟩ := hmd ν hν innerC0 β z a (haA a ha).1 (hzw z hz)
    exact ⟨h1, h2⟩
  · intro z hz a ha a' ha'
    refine lip_of_curves (g := fun a => mMu K ν a z) (lo := mAc K K' β ν - 1)
      (hi := mAc K K' β ν + 1) (by linarith) hM0 ?_ ha ha'
    intro x r₀ x' hx hx' hxe
    have hx0 := hxe.self_of_nhds
    obtain ⟨μ', hμ', hbd⟩ := hmu ν hν innerC0 (a := x) (z := fun _ => z) (t₀ := r₀) (a' := x')
      (z' := 0) hx (hasDerivAt_const _ _) (haA _ hx0).2.1 (hzw z hz)
    refine ⟨μ', hμ', ?_⟩
    have hm := hμmax (x r₀) hx0 z hz
    simp only [abs_zero, add_zero] at hbd
    have : 2 * mMu K ν (x r₀) z * |x'| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * 1 := by
      apply mul_le_mul (by linarith [hm.2]) hx' (abs_nonneg _) hM0
    unfold mMu at this hm
    linarith
  · intro a ha z hz z' hz'
    refine lip_of_curves (g := fun z => mMu K ν a z) (lo := innerC0 - 1)
      (hi := innerC0 + 1) (by linarith) hM0 ?_ hz hz'
    intro x r₀ x' hx hx' hxe
    have hx0 := hxe.self_of_nhds
    obtain ⟨μ', hμ', hbd⟩ := hmu ν hν innerC0 (a := fun _ => a) (z := x) (t₀ := r₀) (a' := 0)
      (z' := x') (hasDerivAt_const _ _) hx (haA a ha).2.1 (hzw _ hx0)
    refine ⟨μ', hμ', ?_⟩
    have hm := hμmax a ha (x r₀) hx0
    simp only [abs_zero, zero_add] at hbd
    have : 2 * mMu K ν a (x r₀) * |x'| ≤ 2 * (410 * (mAc K K' β ν + 1) / β) * 1 := by
      apply mul_le_mul (by linarith [hm.2]) hx' (abs_nonneg _) hM0
    unfold mMu at this hm
    linarith



/-! ### Coordinate lines from general lines -/

/-- Lipschitz bounds along general lines of `(a, λ, s)` at fixed `μ` give the three coordinate
bounds. -/
lemma coord_of_line {G : ℝ → ℝ → ℝ → ℝ → ℝ} {amin amax μmax L : ℝ} (hlt : amin < amax)
    (hline : ∀ {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}, |ca| ≤ 1 → |cl| ≤ 1 → |cs| ≤ 1 → lo < hi →
      0 < μ → μ ≤ μmax →
      (∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc amin amax ∧ l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧
        s₀ + cs * x ∈ Icc (-1 : ℝ) 1) →
      ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
      |G (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
          G (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤ L * |x₁ - x₀|) :
    (∀ μ, 0 < μ → μ ≤ μmax → ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ a ∈ Icc amin amax, ∀ a' ∈ Icc amin amax, |G a' μ l s - G a μ l s| ≤ L * |a' - a|) ∧
    (∀ μ, 0 < μ → μ ≤ μmax → ∀ a ∈ Icc amin amax, ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ l' ∈ Icc (9 / 10 : ℝ) (11 / 10),
      |G a μ l' s - G a μ l s| ≤ L * |l' - l|) ∧
    (∀ μ, 0 < μ → μ ≤ μmax → ∀ a ∈ Icc amin amax, ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10),
      ∀ s ∈ Icc (-1 : ℝ) 1, ∀ s' ∈ Icc (-1 : ℝ) 1, |G a μ l s' - G a μ l s| ≤ L * |s' - s|) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ hμ0 hμ l hl s hs a ha a' ha'
    have h := hline (ca := 1) (cl := 0) (cs := 0) (a₀ := 0) (l₀ := l) (s₀ := s) (μ := μ)
      (by norm_num) (by norm_num) (by norm_num) hlt hμ0 hμ
      (fun x hx => by simp only [zero_add, one_mul, zero_mul, add_zero]; exact ⟨hx, hl, hs⟩)
      ha ha'
    simpa only [zero_add, one_mul, zero_mul, add_zero] using h
  · intro μ hμ0 hμ a ha s hs l hl l' hl'
    have h := hline (ca := 0) (cl := 1) (cs := 0) (a₀ := a) (l₀ := 0) (s₀ := s) (μ := μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (9 / 10 : ℝ) < 11 / 10) hμ0 hμ
      (fun x hx => by simp only [zero_add, one_mul, zero_mul, add_zero]; exact ⟨ha, hx, hs⟩)
      hl hl'
    simpa only [zero_add, one_mul, zero_mul, add_zero] using h
  · intro μ hμ0 hμ a ha l hl s hs s' hs'
    have h := hline (ca := 0) (cl := 0) (cs := 1) (a₀ := a) (l₀ := l) (s₀ := 0) (μ := μ)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num : (-1 : ℝ) < 1) hμ0 hμ
      (fun x hx => by simp only [zero_add, one_mul, zero_mul, add_zero]; exact ⟨ha, hl, hx⟩)
      hs hs'
    simpa only [zero_add, one_mul, zero_mul, add_zero] using h

/-- A Lipschitz bound in `μ` on every subinterval `[lo, hi] ⊆ (0, μ_max]` gives it on
`(0, μ_max]`. -/
lemma coord_of_mu {G : ℝ → ℝ → ℝ → ℝ → ℝ} {amin amax μmax L : ℝ} (hL : 0 ≤ L)
    (hmu : ∀ {a lam s lo hi : ℝ}, a ∈ Icc amin amax → lam ∈ Icc (9 / 10 : ℝ) (11 / 10) →
      s ∈ Icc (-1 : ℝ) 1 → 0 < lo → lo < hi → hi ≤ μmax → ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi →
      x₁ ∈ Icc lo hi → |G a x₁ lam s - G a x₀ lam s| ≤ L * |x₁ - x₀|) :
    ∀ a ∈ Icc amin amax, ∀ l ∈ Icc (9 / 10 : ℝ) (11 / 10), ∀ s ∈ Icc (-1 : ℝ) 1,
      ∀ μ, 0 < μ → μ ≤ μmax → ∀ μ', 0 < μ' → μ' ≤ μmax →
        |G a μ' l s - G a μ l s| ≤ L * |μ' - μ| := by
  intro a ha l hl s hs μ hμ0 hμ μ' hμ0' hμ'
  rcases lt_trichotomy μ μ' with h | h | h
  · exact hmu ha hl hs hμ0 h hμ' ⟨le_rfl, h.le⟩ ⟨h.le, le_rfl⟩
  · subst h; simp
  · exact hmu ha hl hs hμ0' h hμ ⟨h.le, le_rfl⟩ ⟨le_rfl, h.le⟩

/-! ### Verification of `MatchHyp` -/

/-- `θ_c = w_*(a_c) - c₀ - Z`. -/
noncomputable def mThc (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) : ℝ :=
  log (ν * Pstar (mAc K K' β ν) ^ 2 / 2) - innerC0 - cutZ β

namespace InputFacts

variable {β ν : ℝ}

/-- The hot parameter box of the matching box. -/
lemma hotBox (I : InputFacts K K' β ν) :
    HotBoxHyp 1000 innerC0 β ν (mAc K K' β ν - 1) (mAc K K' β ν + 1)
      (410 * (mAc K K' β ν + 1) / β)
      (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) (Pstar (mAc K K' β ν) / 16) := by
  have S := I.S
  have hb := S.β_pos
  have hac := S.ac_ge
  refine ⟨?_, S.hν, by linarith [S.hac₁], by linarith [S.hac₂], by linarith, S.hP32, ?_,
    fun a ha => S.zEps_le ha, by linarith [S.Pc_pos], fun a ha => (S.hPwin a ha).1⟩
  · have := S.hlog
    have hc : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith [innerC0_bounds.1],
      by linarith [innerC0_bounds.2]⟩
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith
  · apply div_le_div_of_nonneg_right _ hb.le
    linarith

/-- The memberships of a point of the matching box. -/
lemma box_mem (I : InputFacts K K' β ν) {y : V5} (hy : y ∈ (matchData K K' β ν).box) :
    y.1 ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ y.2.1 ∈ Icc (-1 : ℝ) 1 ∧
      y.2.2.1 ∈ Icc (innerC0 - 1) (innerC0 + 1) ∧
      y.2.2.2.1 ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) ∧
      y.2.2.2.2 ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β) ∧
      |cutZ β * y.2.2.2.2 - mThc K K' β ν| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hy
  change |y.2.2.2.2 - mThc K K' β ν / cutZ β| ≤ 1 / cutZ β at h5
  change |y.2.2.1 - innerC0| ≤ 1 at h3
  change |y.2.2.2.1 - mAc K K' β ν| ≤ 1 at h4
  have hZ := I.S.Z_pos
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2; have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4; have a5 := abs_le.mp h5
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  have e : cutZ β * y.2.2.2.2 - mThc K K' β ν =
      cutZ β * (y.2.2.2.2 - mThc K K' β ν / cutZ β) := by field_simp
  rw [e, abs_mul, abs_of_pos hZ]
  calc cutZ β * |y.2.2.2.2 - mThc K K' β ν / cutZ β| ≤ cutZ β * (1 / cutZ β) :=
        mul_le_mul_of_nonneg_left h5 hZ.le
    _ = 1 := by field_simp

end InputFacts



/-! ### The cold data on the matching box -/

/-- Lipschitz bounds for maps of `(a, z, θ = Zϑ)` on the product box from the three coordinate
directions. -/
lemma lip_cold_type {g : ℝ → ℝ → ℝ → ℝ} {Z amin amax zmin zmax tmin tmax La Lz Lt : ℝ}
    (hLa : 0 ≤ La) (hLz : 0 ≤ Lz) (hLt : 0 ≤ Lt)
    (ha : ∀ z ∈ Icc zmin zmax, ∀ t ∈ Icc tmin tmax, ∀ a ∈ Icc amin amax, ∀ a' ∈ Icc amin amax,
      |g a' z (Z * t) - g a z (Z * t)| ≤ La * |a' - a|)
    (hz : ∀ a ∈ Icc amin amax, ∀ t ∈ Icc tmin tmax, ∀ z ∈ Icc zmin zmax, ∀ z' ∈ Icc zmin zmax,
      |g a z' (Z * t) - g a z (Z * t)| ≤ Lz * |z' - z|)
    (ht : ∀ a ∈ Icc amin amax, ∀ z ∈ Icc zmin zmax, ∀ t ∈ Icc tmin tmax, ∀ t' ∈ Icc tmin tmax,
      |g a z (Z * t') - g a z (Z * t)| ≤ Lt * |t' - t|)
    {y y' : V5}
    (hy : y.2.2.1 ∈ Icc zmin zmax ∧ y.2.2.2.1 ∈ Icc amin amax ∧ y.2.2.2.2 ∈ Icc tmin tmax)
    (hy' : y'.2.2.1 ∈ Icc zmin zmax ∧ y'.2.2.2.1 ∈ Icc amin amax ∧ y'.2.2.2.2 ∈ Icc tmin tmax) :
    |g y.2.2.2.1 y.2.2.1 (Z * y.2.2.2.2) - g y'.2.2.2.1 y'.2.2.1 (Z * y'.2.2.2.2)| ≤
      (0 + 0 + Lz + La + Lt) * dist y y' := by
  refine lip_staircase (g := fun y => g y.2.2.2.1 y.2.2.1 (Z * y.2.2.2.2)) (I₁ := univ)
    (I₂ := univ) (I₃ := Icc zmin zmax) (I₄ := Icc amin amax) (I₅ := Icc tmin tmax) le_rfl le_rfl
    hLz hLa hLt ?_ ?_ ?_ ?_ ?_ ⟨mem_univ _, mem_univ _, hy.1, hy.2.1, hy.2.2⟩
    ⟨mem_univ _, mem_univ _, hy'.1, hy'.2.1, hy'.2.2⟩
  · intro x _ x' _ b _ c _ d _ e _; simp
  · intro a _ x _ x' _ c _ d _ e _; simp
  · intro a _ b _ x hx x' hx' d hd e he; exact hz d hd e he x hx x' hx'
  · intro a _ b _ c hc x hx x' hx' e he; exact ha c hc e he x hx x' hx'
  · intro a _ b _ c hc d hd x hx x' hx'; exact ht d hd c hc x hx x' hx'

namespace InputFacts

variable {β ν : ℝ}

/-- The cold regime at a point of the box, with the uniform constants
`κ = 32ε`, `κ_q = 1/β`, `κ_a = Z²`, `κ_G = 1/β`. -/
lemma cold_point (I : InputFacts K K' β ν) {a z θ : ℝ}
    (ha : a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1)) (hz : z ∈ Icc (innerC0 - 1) (innerC0 + 1))
    (hθ : |θ - mThc K K' β ν| ≤ 1) :
    0 < a ∧ |a - mAc K K' β ν| ≤ 1 ∧ |z - innerC0| ≤ 1 ∧ coldQ ν a θ ≤ 10 ^ 4 / β ^ 6 ∧
      a * cutZ β / Pstar a ≤ 32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) ∧
      β * coldQ ν a θ ≤ 1 / β ∧ a * cutZ β ≤ cutZ β ^ 2 ∧
      β * Pstar a * coldQ ν a θ ≤ 1 / β := by
  have S := I.S
  have hac := S.ac_le
  have hZ := S.Z_pos
  refine ⟨S.a_pos ha, abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩,
    abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩, S.hq a ha θ hθ, S.aZP_le ha,
    S.βq_le ha hθ, ?_, S.βPq_le ha hθ⟩
  have : a ≤ cutZ β := by linarith [ha.2]
  have := mul_le_mul_of_nonneg_right this hZ.le
  nlinarith

/-- **The cold data are Lipschitz on the matching box**: `ℓ₁, ℓ₂, ℓ₃` with the constant
`2·10⁸·32ε + 10⁸Z/β`, and `G_cold` with `2·10⁸Z²/β + 10⁸Z/β`. -/
theorem lip_cold (I : InputFacts K K' β ν) {y y' : V5} (hy : y ∈ (matchData K K' β ν).box)
    (hy' : y' ∈ (matchData K K' β ν).box) :
    (|cL1 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
        cL1 K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ β)) * dist y y') ∧
    (|cL2 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
        cL2 K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ β)) * dist y y') ∧
    (|cL3 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
        cL3 K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (32 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν))) +
        10 ^ 8 * (1 / β * cutZ β)) * dist y y') ∧
    (|cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
        cG K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)| ≤
      (0 + 0 + 10 ^ 8 * cutZ β ^ 2 * (1 / β) + 10 ^ 8 * cutZ β ^ 2 * (1 / β) +
        10 ^ 8 * cutZ β * (1 / β)) * dist y y') := by
  have S := I.S
  have hZ := S.Z_pos
  have hb := S.β_pos
  have hε := S.ε_pos
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨-, -, hz, ha, ht, -⟩ := I.box_mem hy
  obtain ⟨-, -, hz', ha', ht', -⟩ := I.box_mem hy'
  have hκ : (0 : ℝ) ≤ 32 * ε := by positivity
  have hκq : (0 : ℝ) ≤ 1 / β := by positivity
  have hκa : (0 : ℝ) ≤ cutZ β ^ 2 := by positivity
  -- the θ-window
  have htw : ∀ t ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β),
      |cutZ β * t - mThc K K' β ν| ≤ 1 := by
    intro t ht
    have e : cutZ β * t - mThc K K' β ν = cutZ β * (t - mThc K K' β ν / cutZ β) := by field_simp
    rw [e, abs_mul, abs_of_pos hZ]
    have h1 : |t - mThc K K' β ν / cutZ β| ≤ 1 / cutZ β :=
      abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    calc cutZ β * |t - mThc K K' β ν / cutZ β| ≤ cutZ β * (1 / cutZ β) :=
          mul_le_mul_of_nonneg_left h1 hZ.le
      _ = 1 := by field_simp
  have hlt : mThc K K' β ν / cutZ β - 1 / cutZ β < mThc K K' β ν / cutZ β + 1 / cutZ β := by
    have : 0 < 1 / cutZ β := by positivity
    linarith
  -- the three coordinate lines
  have hA : ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      ∀ t ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β),
      ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ a' ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      |cL1 K K' ν innerC0 β a' z (cutZ β * t) - cL1 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cL2 K K' ν innerC0 β a' z (cutZ β * t) - cL2 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cL3 K K' ν innerC0 β a' z (cutZ β * t) - cL3 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |a' - a| ∧
      |cG K K' ν innerC0 β a' z (cutZ β * t) - cG K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * cutZ β ^ 2 * (1 / β) * |a' - a| := by
    intro z hz t ht a ha a' ha'
    have h := I.hcoldL (a₀ := 0) (ca := 1) (z₀ := z) (cz := 0) (θ₀ := cutZ β * t) (cθ := 0)
      (lo := mAc K K' β ν - 1) (hi := mAc K K' β ν + 1) (by linarith) hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point hx hz (htw t ht)) ha ha'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one] at h
    exact h
  have hZl : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ t ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1), ∀ z' ∈ Icc (innerC0 - 1) (innerC0 + 1),
      |cL1 K K' ν innerC0 β a z' (cutZ β * t) - cL1 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cL2 K K' ν innerC0 β a z' (cutZ β * t) - cL2 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cL3 K K' ν innerC0 β a z' (cutZ β * t) - cL3 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (32 * ε) * |z' - z| ∧
      |cG K K' ν innerC0 β a z' (cutZ β * t) - cG K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * cutZ β ^ 2 * (1 / β) * |z' - z| := by
    intro a ha t ht z hz z' hz'
    have h := I.hcoldL (a₀ := a) (ca := 0) (z₀ := 0) (cz := 1) (θ₀ := cutZ β * t) (cθ := 0)
      (lo := innerC0 - 1) (hi := innerC0 + 1) (by linarith) hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point ha hx (htw t ht)) hz hz'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one] at h
    exact h
  have hT : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      ∀ z ∈ Icc (innerC0 - 1) (innerC0 + 1),
      ∀ t ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β),
      ∀ t' ∈ Icc (mThc K K' β ν / cutZ β - 1 / cutZ β) (mThc K K' β ν / cutZ β + 1 / cutZ β),
      |cL1 K K' ν innerC0 β a z (cutZ β * t') - cL1 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (1 / β * cutZ β) * |t' - t| ∧
      |cL2 K K' ν innerC0 β a z (cutZ β * t') - cL2 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (1 / β * cutZ β) * |t' - t| ∧
      |cL3 K K' ν innerC0 β a z (cutZ β * t') - cL3 K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * (1 / β * cutZ β) * |t' - t| ∧
      |cG K K' ν innerC0 β a z (cutZ β * t') - cG K K' ν innerC0 β a z (cutZ β * t)| ≤
          10 ^ 8 * cutZ β * (1 / β) * |t' - t| := by
    intro a ha z hz t ht t' ht'
    have h := I.hcoldL (a₀ := a) (ca := 0) (z₀ := z) (cz := 0) (θ₀ := 0) (cθ := cutZ β)
      (lo := mThc K K' β ν / cutZ β - 1 / cutZ β) (hi := mThc K K' β ν / cutZ β + 1 / cutZ β)
      hlt hκ hκq hκa hκq
      (fun x hx => by
        simp only [zero_add, one_mul, zero_mul, add_zero]
        exact I.cold_point ha hz (htw x hx)) ht ht'
    simp only [zero_add, one_mul, zero_mul, add_zero, abs_one, abs_zero, mul_zero,
      mul_one, abs_of_pos hZ] at h
    exact h
  have hL0 : (0 : ℝ) ≤ 10 ^ 8 * (32 * ε) := by positivity
  have hLt : (0 : ℝ) ≤ 10 ^ 8 * (1 / β * cutZ β) := by positivity
  have hG0 : (0 : ℝ) ≤ 10 ^ 8 * cutZ β ^ 2 * (1 / β) := by positivity
  have hGt : (0 : ℝ) ≤ 10 ^ 8 * cutZ β * (1 / β) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lip_cold_type (g := cL1 K K' ν innerC0 β) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cL2 K K' ν innerC0 β) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cL3 K K' ν innerC0 β) hL0 hL0 hLt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.2.1)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.2.1)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.2.1) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩
  · exact lip_cold_type (g := cG K K' ν innerC0 β) hG0 hG0 hGt
      (fun z hz t ht a ha a' ha' => (hA z hz t ht a ha a' ha').2.2.2)
      (fun a ha t ht z hz z' hz' => (hZl a ha t ht z hz z' hz').2.2.2)
      (fun a ha z hz t ht t' ht' => (hT a ha z hz t ht t' ht').2.2.2) ⟨hz, ha, ht⟩ ⟨hz', ha', ht'⟩

end InputFacts



namespace InputFacts

variable {β ν : ℝ}

set_option maxHeartbeats 4000000 in
/-- **The middle data are Lipschitz on the matching box** with the constant `10²⁵εZ⁴`
(`3·zoneLipK + 2L_μM` with the chain rule for `μ_K`). -/
theorem lip_mid (I : InputFacts K K' β ν) {y y' : V5} (hy : y ∈ (matchData K K' β ν).box)
    (hy' : y' ∈ (matchData K K' β ν).box) :
    (|zE1 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zE1 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 4 * dist y y') ∧
    (|zE2 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zE2 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 4 * dist y y') ∧
    (|zDe 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zDe 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 4 * dist y y') ∧
    (|zDEta 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zDEta 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 4 * dist y y') := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  have hPc := S.Pc_pos
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  obtain ⟨h1', h2', hz', ha', -, -⟩ := I.box_mem hy'
  have hlt : mAc K K' β ν - 1 < mAc K K' β ν + 1 := by linarith
  -- the constants
  set Lz := zoneLipK β (32 * ε) with hLz
  set Lμ := 2000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / (Pstar (mAc K K' β ν) / 16) with hLμ
  set M := 2 * (410 * (mAc K K' β ν + 1) / β) with hM
  have hLz0 : 0 ≤ Lz := by rw [hLz]; unfold zoneLipK; positivity
  have hLμ0 : 0 ≤ Lμ := by rw [hLμ]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hLμM : Lμ * M ≤ 1 / β := S.mu_tiny (Or.inl (by
    rw [hLμ]; apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ cutZ β ^ 4 := by positivity
    nlinarith)) hLμ0
  have hzl := S.zoneLipK_le
  have hinv := S.inv_le
  have hbound : (Lz + Lz + Lμ * M + (Lz + Lμ * M) + 0) ≤ 10 ^ 25 * ε * cutZ β ^ 4 := by
    apply S.collect (c₁ := 2404) (c₂ := 0) (c₃ := 3 * (30000 * (3 * 10 ^ 9 + 13) * 32))
      (by norm_num) le_rfl (by norm_num) (by norm_num)
    have : 3 * (30000 * (3 * 10 ^ 9 + 13) * 32) * ε * cutZ β ^ 4 =
        3 * (30000 * (3 * 10 ^ 9 + 13) * 32 * ε * cutZ β ^ 4) := by ring
    nlinarith
  have hdist := dist_nonneg (x := y) (y := y')
  have key : ∀ G : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ {ca cl cs a₀ l₀ s₀ μ lo hi : ℝ}, |ca| ≤ 1 → |cl| ≤ 1 → |cs| ≤ 1 → lo < hi →
        0 < μ → μ ≤ 410 * (mAc K K' β ν + 1) / β →
        (∀ x ∈ Icc lo hi, a₀ + ca * x ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) ∧
          l₀ + cl * x ∈ Icc (9 / 10 : ℝ) (11 / 10) ∧ s₀ + cs * x ∈ Icc (-1 : ℝ) 1) →
        ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
        |G (a₀ + ca * x₁) μ (l₀ + cl * x₁) (s₀ + cs * x₁) -
            G (a₀ + ca * x₀) μ (l₀ + cl * x₀) (s₀ + cs * x₀)| ≤ Lz * |x₁ - x₀|) →
      (∀ {a lam s lo hi : ℝ}, a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1) →
        lam ∈ Icc (9 / 10 : ℝ) (11 / 10) → s ∈ Icc (-1 : ℝ) 1 → 0 < lo → lo < hi →
        hi ≤ 410 * (mAc K K' β ν + 1) / β → ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi →
        x₁ ∈ Icc lo hi → |G a x₁ lam s - G a x₀ lam s| ≤ Lμ * |x₁ - x₀|) →
      |G y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
          G y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
        10 ^ 25 * ε * cutZ β ^ 4 * dist y y' := by
    intro G hline hmu
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line hlt hline
    have hGμ := coord_of_mu hLμ0 hmu
    have := lip_compose_mu hLz0 hLz0 hLz0 hLμ0 hM0 I.hμ I.hμa I.hμz hGa hGl hGs hGμ
      ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
    exact this.trans (mul_le_mul_of_nonneg_right hbound hdist)
  refine ⟨key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ => (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ => (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.2.1),
    key _ (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
      (zone_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁).2.2.2.1)
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        (zone_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁).2.2.2.1)⟩

end InputFacts



namespace InputFacts

variable {β ν : ℝ}

/-- **The centroid splitting** on the box: `R₅ = G_cold + H₊ + E(λ, s) + ∫(η - c₀)g`. -/
lemma R5_eq (I : InputFacts K K' β ν) {y : V5} (hy : y ∈ (matchData K K' β ν).box) :
    (matchData K K' β ν).R5 y = cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) +
      hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
      idealErr (cutZ β) y.1 y.2.1 +
      zGapInt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  have e := zMid_sub_eq hreg
  show mG5 K K' β ν y - (y.1 * (y.2.1 - innerC0) + innerC0) = _
  unfold mG5
  linarith

set_option maxHeartbeats 8000000 in
/-- **`R₅` is Lipschitz on the matching box** with the constant `10²⁵εZ⁴` (the paper's
`|D_yR₅| ≤ Cε_cZ⁴` of `inputv3:centroid-final`). -/
theorem lip_R5 (I : InputFacts K K' β ν) {y y' : V5} (hy : y ∈ (matchData K K' β ν).box)
    (hy' : y' ∈ (matchData K K' β ν).box) :
    |(matchData K K' β ν).R5 y - (matchData K K' β ν).R5 y'| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β ^ 4 * dist y y' := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  have hPc := S.Pc_pos
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, -⟩ := I.box_mem hy
  obtain ⟨h1', h2', hz', ha', -, -⟩ := I.box_mem hy'
  have hlt : mAc K K' β ν - 1 < mAc K K' β ν + 1 := by linarith
  have hdist := dist_nonneg (x := y) (y := y')
  set M := 2 * (410 * (mAc K K' β ν + 1) / β) with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hinv := S.inv_le
  -- the cold centroid
  have hc := (I.lip_cold hy hy').2.2.2
  -- the hot centroid
  set h := hotCentLip β (mAc K K' β ν + 1) with hhdef
  have hh0 : 0 ≤ h := H.hotCentLip_nonneg
  have hh1 : h ≤ 1 / β := S.hot_tiny.2
  have hhM : h * M ≤ 1 / β := S.mu_tiny (Or.inr hh1) hh0
  have hhot : |hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      hotCent 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      (3 * h + 3 * h + h * M + (3 * h + h * M) + 0) * dist y y' := by
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := hotCent 1000 innerC0 β ν) hlt
      (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
        hotCent_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁)
    have hGμ := coord_of_mu (G := hotCent 1000 innerC0 β ν) hh0
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        hotCent_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁)
    exact lip_compose_mu (by positivity) (by positivity) (by positivity) hh0 hM0 I.hμ I.hμa I.hμz
      hGa hGl hGs hGμ ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the ideal error
  set Li := 2 * (200 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5))) with hLi
  have hLi0 : 0 ≤ Li := by rw [hLi]; positivity
  have hideal : |idealErr (cutZ β) y.1 y.2.1 - idealErr (cutZ β) y'.1 y'.2.1| ≤
      (Li + Li + 0 * M + (Li + 0 * M) + 0) * dist y y' := by
    have hZ100 : (100 : ℝ) ≤ cutZ β := by linarith [S.Z_ge]
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := fun _ _ l s => idealErr (cutZ β) l s)
      (μmax := 410 * (mAc K K' β ν + 1) / β) (L := Li) hlt
      (fun {_ _ _ _ _ _ _ _ _} _ hcl hcs hlohi _ _ hbox {_ _} hx₀ hx₁ =>
        idealErr_lip_line hZ100 hcl hcs hlohi (fun x hx => ⟨(hbox x hx).2.1, (hbox x hx).2.2⟩)
          hx₀ hx₁)
    have hGμ := coord_of_mu (G := fun _ _ l s => idealErr (cutZ β) l s)
      (amin := mAc K K' β ν - 1) (amax := mAc K K' β ν + 1)
      (μmax := 410 * (mAc K K' β ν + 1) / β) le_rfl
      (fun {_ _ _ _ _} _ _ _ _ _ _ {_ _} _ _ => by simp)
    exact lip_compose_mu (G := fun _ _ l s => idealErr (cutZ β) l s) hLi0 hLi0 hLi0 le_rfl hM0
      I.hμ I.hμa I.hμz hGa hGl hGs hGμ ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the reaction gap
  set Lg := 19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * (32 * ε) * cutZ β ^ 4) with hLg
  set Lgμ := 19 * (10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / (Pstar (mAc K K' β ν) / 16))
    with hLgμ
  have hLg0 : 0 ≤ Lg := by rw [hLg]; positivity
  have hLgμ0 : 0 ≤ Lgμ := by rw [hLgμ]; positivity
  have hLgμM : Lgμ * M ≤ 1 / β := S.mu_tiny (Or.inl (by
    rw [hLgμ]
    have e : 19 * (10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / (Pstar (mAc K K' β ν) / 16)) =
        19 * 10 ^ 6 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / (Pstar (mAc K K' β ν) / 16) := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (0 : ℝ) ≤ cutZ β ^ 4 := by positivity
    nlinarith)) hLgμ0
  have hgap : |zGapInt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      zGapInt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1| ≤
      (Lg + Lg + Lgμ * M + (Lg + Lgμ * M) + 0) * dist y y' := by
    obtain ⟨hGa, hGl, hGs⟩ := coord_of_line (G := zGapInt 1000 innerC0 β ν) hlt
      (fun {_ _ _ _ _ _ _ _ _} hca hcl hcs hlohi hμ0 hμ hbox {_ _} hx₀ hx₁ =>
        zGapInt_lip_line H hca hcl hcs hlohi hμ0 hμ hbox hx₀ hx₁)
    have hGμ := coord_of_mu (G := zGapInt 1000 innerC0 β ν) hLgμ0
      (fun {_ _ _ _ _} ha hl hs hlo hlohi hhi {_ _} hx₀ hx₁ =>
        zGapInt_lip_mu H ha hl hs hlo hlohi hhi hx₀ hx₁)
    exact lip_compose_mu hLg0 hLg0 hLg0 hLgμ0 hM0 I.hμ I.hμa I.hμz hGa hGl hGs hGμ
      ⟨h1, h2, hz, ha⟩ ⟨h1', h2', hz', ha'⟩
  -- the constants
  have hcold : 0 + 0 + 10 ^ 8 * cutZ β ^ 2 * (1 / β) + 10 ^ 8 * cutZ β ^ 2 * (1 / β) +
      10 ^ 8 * cutZ β * (1 / β) ≤ 6 * 10 ^ 8 * ε := by
    have hZZ : cutZ β ≤ cutZ β ^ 2 := by nlinarith
    have h3 : 0 + 0 + 10 ^ 8 * cutZ β ^ 2 * (1 / β) + 10 ^ 8 * cutZ β ^ 2 * (1 / β) +
        10 ^ 8 * cutZ β * (1 / β) ≤ 3 * 10 ^ 8 * cutZ β ^ (0 + 2) / β := by
      have : 10 ^ 8 * cutZ β * (1 / β) ≤ 10 ^ 8 * cutZ β ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e : 3 * 10 ^ 8 * cutZ β ^ (0 + 2) / β = 3 * (10 ^ 8 * cutZ β ^ 2 * (1 / β)) := by
        simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h3
    simp only [pow_zero, mul_one] at this
    linarith
  have hideal' : Li + Li + 0 * M + (Li + 0 * M) + 0 ≤ 2400 * ε := by
    have he := S.hexp25
    have h3 : Li ≤ 400 * cutZ β ^ (0 + 2) / β := by
      rw [hLi]
      have h4 : 1 / β ^ 2 ≤ 1 / β := by
        apply div_le_div_of_nonneg_left (by norm_num) hb; nlinarith [S.hβ]
      have h5 : 2 * (200 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5))) ≤ 2 * (200 * cutZ β ^ 2 * (1 / β)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (he.trans h4) (by positivity))
          (by norm_num)
      have e : 400 * cutZ β ^ (0 + 2) / β = 2 * (200 * cutZ β ^ 2 * (1 / β)) := by
        simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h3
    simp only [pow_zero, mul_one] at this
    linarith
  have hbound : (0 + 0 + 10 ^ 8 * cutZ β ^ 2 * (1 / β) + 10 ^ 8 * cutZ β ^ 2 * (1 / β) +
      10 ^ 8 * cutZ β * (1 / β)) + (3 * h + 3 * h + h * M + (3 * h + h * M) + 0) +
      (Li + Li + 0 * M + (Li + 0 * M) + 0) + (Lg + Lg + Lgμ * M + (Lg + Lgμ * M) + 0) ≤
      10 ^ 25 * ε * cutZ β ^ 4 := by
    apply S.collect (c₁ := 6 * 10 ^ 8 + 2400 + 30) (c₂ := 0)
      (c₃ := 3 * (19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * 32))) (by norm_num) le_rfl (by norm_num)
      (by norm_num)
    have eg : Lg = 19 * (10 ^ 7 * (3 * 10 ^ 9 + 13) * 32) * ε * cutZ β ^ 4 := by rw [hLg]; ring
    rw [eg]
    nlinarith
  rw [I.R5_eq hy, I.R5_eq hy']
  have tri := abs_add_five
    (cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
      cG K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2))
    (hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      hotCent 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1)
    (idealErr (cutZ β) y.1 y.2.1 - idealErr (cutZ β) y'.1 y'.2.1)
    (zGapInt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      zGapInt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) 0
  simp only [add_zero, abs_zero] at tri
  have e : cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) +
      hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 +
      idealErr (cutZ β) y.1 y.2.1 +
      zGapInt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
      (cG K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2) +
        hotCent 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1 +
        idealErr (cutZ β) y'.1 y'.2.1 +
        zGapInt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) =
      (cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) -
        cG K K' ν innerC0 β y'.2.2.2.1 y'.2.2.1 (cutZ β * y'.2.2.2.2)) +
      (hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        hotCent 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) +
      (idealErr (cutZ β) y.1 y.2.1 - idealErr (cutZ β) y'.1 y'.2.1) +
      (zGapInt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        zGapInt 1000 innerC0 β ν y'.2.2.2.1 (mMu K ν y'.2.2.2.1 y'.2.2.1) y'.1 y'.2.1) := by
    ring
  rw [e]
  have hsum := add_le_add (add_le_add (add_le_add hc hhot) hideal) hgap
  have hfin := mul_le_mul_of_nonneg_right hbound hdist
  nlinarith

end InputFacts



namespace InputFacts

variable {β ν : ℝ}

set_option maxHeartbeats 8000000 in
/-- **The regional data, zeroth order** (`matchv3:regional-C0a`, `matchv3:regional-C0b`, and the
first half of `inputv3:centroid-final`) with `C = 10²⁵`. -/
theorem values (I : InputFacts K K' β ν) {y : V5} (hy : y ∈ (matchData K K' β ν).box) :
    |(matchData K K' β ν).l1 y| + |(matchData K K' β ν).l2 y| + |(matchData K K' β ν).l3 y| +
        |(matchData K K' β ν).e2 y| + |(matchData K K' β ν).dEta y| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) ∧
    |(matchData K K' β ν).e1 y| + |(matchData K K' β ν).de y| + |(matchData K K' β ν).R5 y| ≤
      10 ^ 25 * (mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν)) * cutZ β := by
  have S := I.S
  have H := I.hotBox
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hb := S.β_pos
  have hε := S.ε_pos
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  obtain ⟨h1, h2, hz, ha, -, hθ⟩ := I.box_mem hy
  have hμ := I.hμ _ ha _ hz
  have hreg := H.reg ha hμ.1 hμ.2 h1 h2
  have hinv := S.inv_le
  -- the cold data
  obtain ⟨-, haw, hzw, hq, haZP, -, -, hβPq⟩ := I.cold_point ha hz hθ
  obtain ⟨c1, c2, c3, cg⟩ := I.hcoldV y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) haw hzw hq
  have e100 : 100 * y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1 =
      100 * (y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1) := by ring
  have e200 : 200 * β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2) =
      200 * (β * Pstar y.2.2.2.1 * coldQ ν y.2.2.2.1 (cutZ β * y.2.2.2.2)) := by ring
  rw [e100] at c1 c2 c3
  rw [e200] at cg
  -- the middle data
  obtain ⟨v1, v2, v3, v4⟩ := zone_values hreg
  have hm := zMid_value hreg
  have hh := hotCent_value hreg
  have hPA := S.hot_tiny.1 _ ha _ h1 _ h2
  have hPA' : 240 * Pstar y.2.2.2.1 * hotA β y.1 y.2.1 ≤ 240 * (1 / β) := by
    have := mul_le_mul_of_nonneg_left hPA (by norm_num : (0 : ℝ) ≤ 240); linarith
  set E := zEps y.2.2.2.1 (Pstar y.2.2.2.1) (cutZ β) with hEdef
  have hE := S.zEps_le ha
  have hE0 : 0 ≤ E := by
    rw [hEdef]; unfold zEps
    have := S.P_pos ha; have := S.a_pos ha; positivity
  have hEZ : E * cutZ β ≤ 32 * ε * cutZ β := mul_le_mul_of_nonneg_right hE hZ.le
  have hEZ' : E / cutZ β ≤ E := div_le_self hE0 hZ1
  have hεZ : ε ≤ ε * cutZ β := le_mul_of_one_le_right hε.le hZ1
  -- the exponentially small terms
  have hX : cutZ β * exp (-(4 / 5 * cutZ β)) ≤ 2 * ε := by
    have h4 : 1 / β ^ 4 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb
      calc β = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 4 := pow_le_pow_right₀ S.hβ (by norm_num)
    have h5 : cutZ β * exp (-(4 / 5 * cutZ β)) ≤ 1 * cutZ β ^ (0 + 2) / β := by
      have : cutZ β * exp (-(4 / 5 * cutZ β)) ≤ cutZ β * (1 / β) :=
        mul_le_mul_of_nonneg_left (S.hexp45.trans h4) hZ.le
      have h6 : cutZ β * (1 / β) ≤ cutZ β ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      have e : 1 * cutZ β ^ (0 + 2) / β = cutZ β ^ 2 * (1 / β) := by simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h5
    simp only [pow_zero, mul_one] at this
    linarith
  have hY : cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ≤ 2 * ε := by
    have h4 : 1 / β ^ 2 ≤ 1 / β := by
      apply div_le_div_of_nonneg_left (by norm_num) hb; nlinarith [S.hβ]
    have h5 : cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ≤ 1 * cutZ β ^ (0 + 2) / β := by
      have : cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) ≤ cutZ β ^ 2 * (1 / β) :=
        mul_le_mul_of_nonneg_left (S.hexp25.trans h4) (by positivity)
      have e : 1 * cutZ β ^ (0 + 2) / β = cutZ β ^ 2 * (1 / β) := by simp only [zero_add]; ring
      linarith
    have := S.tiny 0 (by norm_num) h5
    simp only [pow_zero, mul_one] at this
    linarith
  -- `R₅`
  have hR : (matchData K K' β ν).R5 y = cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) +
      (zMid 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0)) +
      hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
    show mG5 K K' β ν y - (y.1 * (y.2.1 - innerC0) + innerC0) = _
    unfold mG5; ring
  have hR5 : |(matchData K K' β ν).R5 y| ≤
      200 * (1 / β) + (200 * (cutZ β ^ 2 * exp (-(2 * cutZ β / 5))) +
        4200 * (2 * (3 * 10 ^ 9 + 13) * E + 6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * E * cutZ β))))
      + 240 * (1 / β) := by
    rw [hR]
    have t1 := abs_add_le (cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) +
      (zMid 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0)))
      (hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1)
    have t2 := abs_add_le (cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2))
      (zMid 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 -
        (y.1 * (y.2.1 - innerC0) + innerC0))
    have t3 : |cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)| ≤ 200 * (1 / β) := by
      have := mul_le_mul_of_nonneg_left hβPq (by norm_num : (0 : ℝ) ≤ 200); linarith
    have e2 : 200 * cutZ β ^ 2 * exp (-(2 * cutZ β / 5)) =
        200 * (cutZ β ^ 2 * exp (-(2 * cutZ β / 5))) := by ring
    rw [e2] at hm
    linarith
  constructor
  · show |cL1 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)| +
        |cL2 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)| +
        |cL3 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)| +
        |zE2 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |zDEta 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| ≤ 10 ^ 25 * ε
    have e60 : 60 * cutZ β * exp (-(4 / 5 * cutZ β)) = 60 * (cutZ β * exp (-(4 / 5 * cutZ β))) := by
      ring
    have eK : (3 * 10 ^ 9 + 13) * E / cutZ β = (3 * 10 ^ 9 + 13) * (E / cutZ β) := by ring
    rw [e60] at v2
    rw [eK] at v4
    nlinarith
  · show |zE1 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |zDe 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1| +
        |(matchData K K' β ν).R5 y| ≤ 10 ^ 25 * ε * cutZ β
    have e400 : 400 * cutZ β * exp (-(4 / 5 * cutZ β)) =
        400 * (cutZ β * exp (-(4 / 5 * cutZ β))) := by ring
    have eZ : 80 * (3 * 10 ^ 9 + 5) * E * cutZ β = 80 * (3 * 10 ^ 9 + 5) * (E * cutZ β) := by ring
    have eZ2 : 6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5) * E * cutZ β)) =
        6 * (11 / 10 * (70 * (3 * 10 ^ 9 + 5))) * (E * cutZ β) := by ring
    rw [e400, eZ] at v1
    rw [eZ2] at hR5
    have : 10 ^ 25 * ε * cutZ β = 10 ^ 25 * (ε * cutZ β) := by ring
    rw [this]
    nlinarith

end InputFacts



namespace InputFacts

variable {β ν : ℝ}

set_option maxHeartbeats 8000000 in
/-- **All hypotheses of Lemma `matchv3:closure`** for the actual regional maps at a fixed `β`,
`ν` with the regional facts. -/
theorem matchHyp (I : InputFacts K K' β ν) : MatchHyp (matchData K K' β ν) := by
  have S := I.S
  have hZ := S.Z_pos
  have hZ1 := S.Z_one
  have hZg := S.Z_ge
  have hb := S.β_pos
  have hε := S.ε_pos
  have hac := S.ac_ge
  set ε := mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) with hεdef
  -- facts on the window
  have hwin : ∀ a ∈ Icc (mAc K K' β ν - 1) (mAc K K' β ν + 1),
      10 ^ 5 ≤ a ∧ 40000 * cutZ β ≤ Pstar a := by
    intro a ha
    refine ⟨by linarith [ha.1], ?_⟩
    have h1 := (S.hPwin a ha).1
    have h2 := S.hPc₁
    have h3 := S.hbig
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ hZ1 (by norm_num)
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    have h70 : (0 : ℝ) ≤ cutZ β ^ 7 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, I.hΛ0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `Z ≥ 100`, `|c₀| ≤ 5/4`, `C ≥ 0`, `ε ≥ 0`, `CεZ⁵ ≤ 1/1000`
  · show (100 : ℝ) ≤ cutZ β; linarith
  · show |innerC0| ≤ 5 / 4
    exact abs_le.mpr ⟨by linarith [innerC0_bounds.1], by linarith [innerC0_bounds.2]⟩
  · show (0 : ℝ) ≤ 10 ^ 25; norm_num
  · show 0 ≤ ε; exact hε.le
  · show 10 ^ 25 * ε * cutZ β ^ 5 ≤ 1 / 1000; exact S.small
  -- the cold flux `Λ`
  · intro a ha η hη
    obtain ⟨⟨L, hL, -⟩, -⟩ := I.hΛ a ha η hη
    show HasDerivAt (fun a => LambdaM K K' β ν innerC0 a η)
      (deriv (fun a => LambdaM K K' β ν innerC0 a η) a) a
    rw [hL.deriv]; exact hL
  · intro a ha η hη
    obtain ⟨-, ⟨L, hL, -⟩⟩ := I.hΛ a ha η hη
    show HasDerivAt (fun η => LambdaM K K' β ν innerC0 a η)
      (deriv (fun η => LambdaM K K' β ν innerC0 a η) η) η
    rw [hL.deriv]; exact hL
  · intro a ha η hη
    obtain ⟨⟨L, hL, hLb⟩, -⟩ := I.hΛ a ha η hη
    show |deriv (fun a => LambdaM K K' β ν innerC0 a η) a + 1 / 2| ≤ 1 / 100
    rw [hL.deriv]
    obtain ⟨ha5, hP5⟩ := hwin a ha
    have ha0 : 0 < a := by linarith
    have hP0 : 0 < Pstar a := by linarith
    have i1 : 1 / a ≤ 1 / 10 ^ 5 := one_div_le_one_div_of_le (by norm_num) ha5
    have i2 : 1 / Pstar a ≤ 1 / 10 ^ 5 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have i3 : 1 / a ^ 2 ≤ 1 / a := by
      apply one_div_le_one_div_of_le ha0; nlinarith
    have e : 1 / (2 * a) = 1 / 2 * (1 / a) := by field_simp
    have hL' := abs_le.mp hLb
    rw [e] at hL'
    have i4 : 0 ≤ 1 / a := by positivity
    rw [abs_le]; constructor <;> nlinarith
  · intro a ha η hη
    obtain ⟨-, ⟨L, hL, hLb⟩⟩ := I.hΛ a ha η hη
    show |deriv (fun η => LambdaM K K' β ν innerC0 a η) η| ≤ 1 / (100 * cutZ β)
    rw [hL.deriv]
    obtain ⟨-, hP5⟩ := hwin a ha
    have hP0 : 0 < Pstar a := by linarith
    have : 400 / Pstar a ≤ 1 / (100 * cutZ β) := by
      rw [div_le_div_iff₀ hP0 (by positivity)]; linarith
    linarith
  · show (1 / 100 : ℝ) ≤ 1 / 100; exact le_rfl
  · show 1 / (100 * cutZ β) ≤ 1 / 100
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · show 1 / (100 * cutZ β) * cutZ β ≤ 1
    have : 1 / (100 * cutZ β) * cutZ β = 1 / 100 := by field_simp
    rw [this]; norm_num
  -- `w_* = log(νP²/2)`
  · intro a ha
    have ha0 : 0 < a := by linarith [(hwin a ha).1]
    have hP0 : 0 < Pstar a := Pstar_pos ha0
    have hν0 : 0 < ν := by linarith [S.hν.1]
    have hP := hasDerivAt_Pstar ha0
    have h2 := (((hP.fun_pow 2).const_mul ν).div_const 2).log
      (by positivity : ν * Pstar a ^ 2 / 2 ≠ 0)
    show HasDerivAt (fun a => log (ν * Pstar a ^ 2 / 2)) (2 * PstarD a / Pstar a) a
    convert h2 using 1
    unfold PstarD
    field_simp
    ring
  · intro a ha
    obtain ⟨ha5, hP5⟩ := hwin a ha
    have ha0 : 0 < a := by linarith
    have hP0 : 0 < Pstar a := by linarith
    show |2 * PstarD a / Pstar a| ≤ 2
    have hD0 := PstarD_pos ha0
    have hD := PstarD_le (a := a) (by linarith) (by linarith)
    have h0 : 0 ≤ 2 * PstarD a / Pstar a := div_nonneg (by linarith) hP0.le
    rw [abs_of_nonneg h0, div_le_iff₀ hP0]
    linarith
  · show 100 * (2 : ℝ) ≤ cutZ β; linarith
  -- the regional data
  · exact fun y hy => (I.values hy).1
  · exact fun y hy => (I.values hy).2
  · intro g hg y hy y' hy'
    have hd := dist_nonneg (x := y) (y := y')
    have hcold : (0 + 0 + 10 ^ 8 * (32 * ε) + 10 ^ 8 * (32 * ε) + 10 ^ 8 * (1 / β * cutZ β)) ≤
        10 ^ 25 * ε * cutZ β ^ 4 := by
      apply S.collect (c₁ := 7 * 10 ^ 9) (c₂ := 0) (c₃ := 0) (by norm_num) le_rfl le_rfl
        (by norm_num)
      have h5 : 10 ^ 8 * (1 / β * cutZ β) ≤ 10 ^ 8 * cutZ β ^ (0 + 2) / β := by
        have : 1 / β * cutZ β ≤ cutZ β ^ 2 / β := by
          rw [one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (by nlinarith) hb.le
        simp only [zero_add]
        have e : 10 ^ 8 * cutZ β ^ 2 / β = 10 ^ 8 * (cutZ β ^ 2 / β) := by ring
        rw [e]; nlinarith
      have := S.tiny 0 (by norm_num) h5
      simp only [pow_zero, mul_one] at this
      nlinarith
    have hc := mul_le_mul_of_nonneg_right hcold hd
    obtain ⟨m1, m2, m3, m4⟩ := I.lip_mid hy hy'
    obtain ⟨c1, c2, c3, -⟩ := I.lip_cold hy hy'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact c1.trans hc
    · exact c2.trans hc
    · exact c3.trans hc
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact I.lip_R5 hy hy'

end InputFacts

/-- **Proposition `inputv3:all-premises`.** For every sufficiently large `β`, uniformly in
`ν ∈ [1/2, 1]`, the three regional constructions (the cold solution map, the hot solution map and
the middle solution map at its edge data, composed with `μ = μ_K(a, z)`) supply data satisfying
all hypotheses of Lemma `matchv3:closure` (`matchv3:scalar-inputs`, `matchv3:regional-C0a`,
`matchv3:regional-C0b`, `matchv3:regional-C1` in Lipschitz form), with `ε = ε_c = a_cZ²/P_c`,
`C = 10²⁵`; in particular `R₅ = G₅ - λ(s - c₀) - c₀` for the localized centroid
`G₅ = G_cold + ∫_{-Z}^Z(η - c₀)qf + H₊` satisfies `inputv3:centroid-final`. -/
theorem input_all_premises (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, MatchHyp (matchData K K' β ν) := by
  obtain ⟨β₀, h⟩ := input_facts hF
  exact ⟨β₀, fun β hβ ν hν => (h β hβ ν hν).matchHyp⟩

/-- **Consequently Lemma `matchv3:closure` applies to the actual regional solution maps**: for
every sufficiently large `β` the five matching equations have exactly one zero in the box, with
the estimates `matchv3:parameters` and the global injectivity `matchv3:global-injective`; the
matching-map error is `CεZ⁵ ≤ 1/1000`. -/
theorem input_matching (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      (∃! y, y ∈ (matchData K K' β ν).box ∧ (matchData K K' β ν).Gt y = 0) ∧
      (∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
        |y.1 - 1| + |y.2.2.2.1 - (matchData K K' β ν).ac| ≤
          40 * ((matchData K K' β ν).C * (matchData K K' β ν).ε) ∧
        |y.2.1| + |y.2.2.1 - (matchData K K' β ν).c₀| +
            |(matchData K K' β ν).Z * y.2.2.2.2 - (matchData K K' β ν).thc| ≤
          30 * ((matchData K K' β ν).C * (matchData K K' β ν).ε * (matchData K K' β ν).Z)) ∧
      (∀ y ∈ (matchData K K' β ν).box, ∀ y' ∈ (matchData K K' β ν).box,
        dist y y' ≤ 10 * dist ((matchData K K' β ν).Gt y) ((matchData K K' β ν).Gt y')) ∧
      (matchData K K' β ν).C * (matchData K K' β ν).ε * (matchData K K' β ν).Z ^ 5 ≤ 1 / 1000 := by
  obtain ⟨β₀, h⟩ := input_all_premises hF
  exact ⟨β₀, fun β hβ ν hν => ⟨(h β hβ ν hν).matching_closure.1,
    (h β hβ ν hν).matching_closure.2.1, (h β hβ ν hν).matching_closure.2.2,
    (h β hβ ν hν).hsmall⟩⟩


end ThermoBlowup
