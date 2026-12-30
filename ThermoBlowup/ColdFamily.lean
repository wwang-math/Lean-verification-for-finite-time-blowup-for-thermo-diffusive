/-
# Dependence of the first zero on `σ` (Lemma `coldv3:firstzero`, continued)

For a family `K_σ` (`σ > 0`) of solutions of `K'' - x K' + σ K = 0`, `K(0) = 1`, `K'(0) = 0`,
this file proves the parts of Lemma `coldv3:firstzero` that compare different values of `σ`:

* `diff_le`: `|K_σ - K_τ|² + |K_σ' - K_τ'|² ≤ C (σ - τ)²` on `[0, X]` (energy estimate and
  Gronwall);
* `continuousAt_firstZero`: `b(σ)` is continuous;
* `firstZero_bijOn`: `b` maps `(0, 2]` bijectively onto `[1, ∞)`, decreasingly;
* `hasDerivAt_firstZero`: `b'(σ) = -I₂/(m(b) k²)`, i.e. `σ'(b) = 1/b'(σ) = -m(b) k(b)²/I₂(b)`
  (formula `coldv3:shape`), proved without differentiating `K_σ` in `σ`: the Wronskian of
  `K_σ` and `K_τ` gives `m(b_σ) k_σ K_τ(b_σ) = (σ - τ) ∫_0^{b_σ} m K_σ K_τ`;
* `shape_log`: `σ'(b)/σ = -k J_b(b)/I₂`.
-/
import ThermoBlowup.ColdFirstZero

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-- Gronwall's inequality in the affine form `E' ≤ C E + B` on `[0, X]`. -/
lemma gronwall_affine {E E' : ℝ → ℝ} {C B X : ℝ} (hC : 0 < C) (hX : 0 ≤ X)
    (hd : ∀ x ∈ Icc 0 X, HasDerivAt E (E' x) x) (hle : ∀ x ∈ Icc 0 X, E' x ≤ C * E x + B) :
    E X + B / C ≤ (E 0 + B / C) * exp (C * X) := by
  have hG : ∀ x ∈ Icc 0 X, HasDerivAt (fun x => (E x + B / C) * exp (-(C * x)))
      ((E' x - C * E x - B) * exp (-(C * x))) x := by
    intro x hx
    have h1 := (hd x hx).add_const (B / C)
    have h2 := ((hasDerivAt_id' x).const_mul C).fun_neg.exp
    refine (h1.fun_mul h2).congr_deriv ?_
    field_simp
    ring
  have hmono := sub_le_sub_of_hasDerivAt_le (φ := fun x => (E x + B / C) * exp (-(C * x)))
    (ψ := fun _ => (0 : ℝ)) (ψ' := fun _ => 0) hX hG (fun x _ => hasDerivAt_const x 0)
    (fun x hx => by
      have := hle x hx
      have := exp_pos (-(C * x))
      nlinarith)
  simp only [sub_self, mul_zero, neg_zero, exp_zero, mul_one] at hmono
  have he : exp (-(C * X)) * exp (C * X) = 1 := by rw [← exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right (show (E X + B / C) * exp (-(C * X)) ≤ E 0 + B / C by
    linarith) (exp_pos (C * X)).le
  calc E X + B / C = (E X + B / C) * exp (-(C * X)) * exp (C * X) := by
        rw [mul_assoc, he, mul_one]
    _ ≤ (E 0 + B / C) * exp (C * X) := h3

namespace ColdSol

variable {σ τ : ℝ} {K K' K₁ K₁' K₂ K₂' : ℝ → ℝ}

/-- **Energy bound**: `K(X)² + K'(X)² ≤ e^{(|1-σ| + 2X + 1) X}`. -/
theorem energy_le (h : ColdSol σ K K') {X : ℝ} (hX : 0 ≤ X) :
    K X ^ 2 + K' X ^ 2 ≤ exp ((|1 - σ| + 2 * X + 1) * X) := by
  set C := |1 - σ| + 2 * X + 1 with hC
  have hC0 : 0 < C := by positivity
  have hg := gronwall_affine (E := fun x => K x ^ 2 + K' x ^ 2)
    (E' := fun x => 2 * K x * K' x + 2 * K' x * (x * K' x - σ * K x)) (B := 0) hC0 hX
    (fun x hx => by
      refine (((h.hK x hx.1).fun_pow 2).fun_add ((h.hK' x hx.1).fun_pow 2)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by
      have hab : |2 * (1 - σ) * K x * K' x| ≤ |1 - σ| * (K x ^ 2 + K' x ^ 2) := by
        rw [show 2 * (1 - σ) * K x * K' x = (1 - σ) * (2 * K x * K' x) by ring, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (K x + K' x), sq_nonneg (K x - K' x)]
      have h4 := (abs_le.mp hab).2
      have h3 : 2 * x * K' x ^ 2 ≤ 2 * X * (K x ^ 2 + K' x ^ 2) := by
        have := sq_nonneg (K x); have := sq_nonneg (K' x)
        nlinarith [hx.1, hx.2]
      have e : 2 * K x * K' x + 2 * K' x * (x * K' x - σ * K x) =
          2 * (1 - σ) * K x * K' x + 2 * x * K' x ^ 2 := by ring
      rw [e, hC]
      nlinarith [sq_nonneg (K x), sq_nonneg (K' x)])
  simp only [h.init, h.init', zero_div, add_zero] at hg
  norm_num at hg
  exact hg

/-- The energy bound at every point of `[0, X]`. -/
theorem energy_le' (h : ColdSol σ K K') {X x : ℝ} (hx : x ∈ Icc 0 X) :
    K x ^ 2 + K' x ^ 2 ≤ exp ((|1 - σ| + 2 * X + 1) * X) := by
  refine le_trans (h.energy_le hx.1) (exp_le_exp.mpr ?_)
  have := abs_nonneg (1 - σ)
  nlinarith [hx.1, hx.2]

/-- **Continuous dependence on `σ`**:
`(K_σ - K_τ)² + (K_σ' - K_τ')² ≤ (σ - τ)² e^{(|1-τ| + 2X + 1)X} e^{(|1-σ| + 2X + 1)X}` at `X`. -/
theorem diff_le (h₁ : ColdSol σ K₁ K₁') (h₂ : ColdSol τ K₂ K₂') {X : ℝ} (hX : 0 ≤ X) :
    (K₁ X - K₂ X) ^ 2 + (K₁' X - K₂' X) ^ 2 ≤
      (σ - τ) ^ 2 * exp ((|1 - τ| + 2 * X + 1) * X) * exp ((|1 - σ| + 2 * X + 1) * X) := by
  set M₂ := exp ((|1 - τ| + 2 * X + 1) * X) with hM₂
  set C := |1 - σ| + 2 * X + 1 with hC
  have hC0 : 0 < C := by positivity
  have hC1 : 1 ≤ C := by have := abs_nonneg (1 - σ); linarith
  set D := fun x => K₁ x - K₂ x with hD
  set D' := fun x => K₁' x - K₂' x with hD'
  have h := gronwall_affine (E := fun x => D x ^ 2 + D' x ^ 2)
    (E' := fun x => 2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x + (τ - σ) * K₂ x))
    (B := (σ - τ) ^ 2 * M₂) hC0 hX
    (fun x hx => by
      have h1 : HasDerivAt D (D' x) x := (h₁.hK x hx.1).fun_sub (h₂.hK x hx.1)
      have h2 : HasDerivAt D' (x * D' x - σ * D x + (τ - σ) * K₂ x) x := by
        refine ((h₁.hK' x hx.1).fun_sub (h₂.hK' x hx.1)).congr_deriv ?_
        simp only [hD, hD']; ring
      refine ((h1.fun_pow 2).fun_add (h2.fun_pow 2)).congr_deriv ?_
      push_cast; ring)
    (fun x hx => by
      have hab : |2 * (1 - σ) * D x * D' x| ≤ |1 - σ| * (D x ^ 2 + D' x ^ 2) := by
        rw [show 2 * (1 - σ) * D x * D' x = (1 - σ) * (2 * D x * D' x) by ring, abs_mul]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (D x + D' x), sq_nonneg (D x - D' x)]
      have h4 := (abs_le.mp hab).2
      have h3 : 2 * x * D' x ^ 2 ≤ 2 * X * (D x ^ 2 + D' x ^ 2) := by
        have := sq_nonneg (D x); have := sq_nonneg (D' x)
        nlinarith [hx.1, hx.2]
      have hK2 : K₂ x ^ 2 ≤ M₂ := by
        have := h₂.energy_le' hx; have := sq_nonneg (K₂' x); linarith
      have h5 : 2 * D' x * ((τ - σ) * K₂ x) ≤ D' x ^ 2 + (σ - τ) ^ 2 * M₂ := by
        have : 2 * D' x * ((τ - σ) * K₂ x) ≤ D' x ^ 2 + ((τ - σ) * K₂ x) ^ 2 := by
          nlinarith [sq_nonneg (D' x - (τ - σ) * K₂ x)]
        have : ((τ - σ) * K₂ x) ^ 2 ≤ (σ - τ) ^ 2 * M₂ := by
          rw [mul_pow, show (τ - σ) ^ 2 = (σ - τ) ^ 2 by ring]
          exact mul_le_mul_of_nonneg_left hK2 (sq_nonneg _)
        linarith
      have e : 2 * D x * D' x + 2 * D' x * (x * D' x - σ * D x + (τ - σ) * K₂ x) =
          2 * (1 - σ) * D x * D' x + 2 * x * D' x ^ 2 + 2 * D' x * ((τ - σ) * K₂ x) := by ring
      rw [e, hC]
      nlinarith [sq_nonneg (D x), sq_nonneg (D' x)])
  simp only [hD, hD', h₁.init, h₂.init, h₁.init', h₂.init', sub_self] at h
  norm_num at h
  -- `E(X) ≤ (B/C)(e^{CX} - 1) ≤ B e^{CX}`
  have hB : 0 ≤ (σ - τ) ^ 2 * M₂ := by positivity
  have hBC : (σ - τ) ^ 2 * M₂ / C ≤ (σ - τ) ^ 2 * M₂ := div_le_self hB hC1
  have he : 1 ≤ exp (C * X) := one_le_exp (by positivity)
  have h6 : (σ - τ) ^ 2 * M₂ / C * exp (C * X) ≤ (σ - τ) ^ 2 * M₂ * exp (C * X) :=
    mul_le_mul_of_nonneg_right hBC (exp_pos _).le
  have hBC0 : 0 ≤ (σ - τ) ^ 2 * M₂ / C := by positivity
  have e2 : exp (C * X) = exp ((|1 - σ| + 2 * X + 1) * X) := by rw [hC]
  rw [← e2]
  nlinarith

end ColdSol

/-! ### The first zero as a function of `σ` -/

/-- The first positive zero of `f` (when it exists; see `IsFirstZero.eq_firstZero`). -/
noncomputable def firstZero (f : ℝ → ℝ) : ℝ := sInf {x | 0 < x ∧ f x = 0}

lemma IsFirstZero.eq_firstZero {f : ℝ → ℝ} {b : ℝ} (h : IsFirstZero f b) : firstZero f = b := by
  apply le_antisymm
  · exact csInf_le ⟨0, fun x hx => hx.1.le⟩ (show b ∈ {x | 0 < x ∧ f x = 0} from ⟨h.1, h.2.1⟩)
  · apply le_csInf ⟨b, show b ∈ {x | 0 < x ∧ f x = 0} from ⟨h.1, h.2.1⟩⟩
    rintro x ⟨hx0, hfx⟩
    by_contra hlt
    push Not at hlt
    have := h.2.2 x ⟨hx0.le, hlt⟩
    linarith

/-- A family of solutions `K_σ`, one for every `σ > 0`. -/
def ColdFamily (K K' : ℝ → ℝ → ℝ) : Prop := ∀ σ > 0, ColdSol σ (K σ) (K' σ)

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

lemma isFirstZero (hF : ColdFamily K K') {σ : ℝ} (hσ : 0 < σ) :
    IsFirstZero (K σ) (firstZero (K σ)) := by
  obtain ⟨b, hb⟩ := (hF σ hσ).cold_first_zero hσ
  rw [hb.eq_firstZero]; exact hb

/-- `b` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_firstZero (hF : ColdFamily K K') :
    StrictAntiOn (fun σ => firstZero (K σ)) (Ioi 0) := fun σ₁ h₁ σ₂ h₂ h12 =>
  ColdSol.cold_sturm (hF σ₁ h₁) (hF σ₂ h₂) h₁ h12 (hF.isFirstZero h₁) (hF.isFirstZero h₂)

/-- Uniform closeness of `K_τ` to `K_σ` on `[0, X]` for `τ` close to `σ`. -/
lemma uniform_close (hF : ColdFamily K K') {σ₀ X δ : ℝ} (hσ₀ : 0 < σ₀) (hX : 0 ≤ X)
    (hδ : 0 < δ) : ∃ ρ > 0, ∀ τ, |τ - σ₀| < ρ → 0 < τ ∧ ∀ x ∈ Icc 0 X,
      |K τ x - K σ₀ x| < δ ∧ |K' τ x - K' σ₀ x| < δ := by
  set M := exp ((|1 - σ₀| + 1 + 2 * X + 1) * X) * exp ((|1 - σ₀| + 1 + 2 * X + 1) * X) with hM
  have hM0 : 0 < M := by positivity
  refine ⟨min (σ₀ / 2) (min 1 (δ / √M)), by positivity, fun τ hτ => ?_⟩
  have hτ1 : |τ - σ₀| < σ₀ / 2 := lt_of_lt_of_le hτ (min_le_left _ _)
  have hτ2 : |τ - σ₀| < 1 := lt_of_lt_of_le hτ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hτ3 : |τ - σ₀| < δ / √M := lt_of_lt_of_le hτ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτpos : 0 < τ := by have := neg_abs_le (τ - σ₀); linarith
  refine ⟨hτpos, fun x hx => ?_⟩
  have hd := ColdSol.diff_le (hF τ hτpos) (hF σ₀ hσ₀) hx.1
  -- bound the exponential factors on `[0, X]` and with `|1 - τ| ≤ |1 - σ₀| + 1`
  have h1τ : |1 - τ| ≤ |1 - σ₀| + 1 := by
    have : |1 - τ| ≤ |1 - σ₀| + |τ - σ₀| := by
      calc |1 - τ| = |(1 - σ₀) - (τ - σ₀)| := by ring_nf
        _ ≤ |1 - σ₀| + |τ - σ₀| := abs_sub _ _
    linarith
  have hexp1 : exp ((|1 - σ₀| + 2 * x + 1) * x) ≤ exp ((|1 - σ₀| + 1 + 2 * X + 1) * X) := by
    apply exp_le_exp.mpr
    have := abs_nonneg (1 - σ₀)
    nlinarith [hx.1, hx.2]
  have hexp2 : exp ((|1 - τ| + 2 * x + 1) * x) ≤ exp ((|1 - σ₀| + 1 + 2 * X + 1) * X) := by
    apply exp_le_exp.mpr
    have := abs_nonneg (1 - τ)
    nlinarith [hx.1, hx.2]
  have hsq : (τ - σ₀) ^ 2 * M < δ ^ 2 := by
    have hs : 0 < √M := sqrt_pos.mpr hM0
    have h2 : |τ - σ₀| * √M < δ := by rwa [lt_div_iff₀ hs] at hτ3
    have h3 : (|τ - σ₀| * √M) ^ 2 < δ ^ 2 := by
      have := mul_nonneg (abs_nonneg (τ - σ₀)) hs.le
      nlinarith
    rwa [mul_pow, sq_abs, sq_sqrt hM0.le] at h3
  have hbound : (K τ x - K σ₀ x) ^ 2 + (K' τ x - K' σ₀ x) ^ 2 < δ ^ 2 := by
    refine lt_of_le_of_lt (le_trans hd ?_) hsq
    rw [mul_assoc, hM]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact mul_le_mul hexp1 hexp2 (exp_pos _).le (exp_pos _).le
  constructor
  · apply abs_lt_of_sq_lt_sq' _ hδ.le |>.elim (fun h1 h2 => abs_lt.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (K' τ x - K' σ₀ x)]
  · apply abs_lt_of_sq_lt_sq' _ hδ.le |>.elim (fun h1 h2 => abs_lt.mpr ⟨h1, h2⟩)
    nlinarith [sq_nonneg (K τ x - K σ₀ x)]

/-- **`b(σ)` is continuous** on `(0, ∞)`. -/
theorem continuousAt_firstZero (hF : ColdFamily K K') {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    ContinuousAt (fun σ => firstZero (K σ)) σ₀ := by
  have hb₀ := hF.isFirstZero hσ₀
  set b₀ := firstZero (K σ₀) with hb₀def
  obtain ⟨hb₀pos, hKb₀, hpos₀⟩ := hb₀
  have hsol := hF σ₀ hσ₀
  have hk₀ : K' σ₀ b₀ < 0 := (hsol.cold_signs hσ₀ ⟨hb₀pos, hKb₀, hpos₀⟩).2
  rw [Metric.continuousAt_iff]
  intro ε hε
  set ε₁ := min ε (b₀ / 2) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hε (by positivity)
  have hε₁b : ε₁ ≤ b₀ / 2 := min_le_right _ _
  -- a positive lower bound on `[0, b₀ - ε₁]`
  obtain ⟨δ₁, hδ₁, hlow⟩ : ∃ δ₁ > 0, ∀ x ∈ Icc 0 (b₀ - ε₁), δ₁ ≤ K σ₀ x := by
    obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr (by linarith)) (hsol.continuousOn (b₀ - ε₁))
    exact ⟨K σ₀ xm, hpos₀ xm ⟨hxm.1, by linarith [hxm.2]⟩, fun x hx => hmin hx⟩
  -- a negative value just after `b₀`
  obtain ⟨t₀, ht₀, ht₀ε, hneg⟩ : ∃ t₀ > 0, t₀ < ε₁ ∧ K σ₀ (b₀ + t₀) < 0 := by
    have hc : ContinuousAt (K' σ₀) b₀ := (hsol.hK' b₀ hb₀pos.le).continuousAt
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp hc (-(K' σ₀ b₀) / 2) (by linarith)
    set t₀ := min (η / 2) (ε₁ / 2) with ht₀def
    have ht₀0 : 0 < t₀ := lt_min (by positivity) (by positivity)
    refine ⟨t₀, ht₀0, lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    have h := sub_le_sub_of_hasDerivAt_le (φ := K σ₀) (φ' := K' σ₀)
      (ψ := fun x => K' σ₀ b₀ / 2 * x) (ψ' := fun _ => K' σ₀ b₀ / 2)
      (show b₀ ≤ b₀ + t₀ by linarith)
      (fun x hx => hsol.hK x (by linarith [hx.1]))
      (fun x _ => ((hasDerivAt_id' x).const_mul _).congr_deriv (mul_one _))
      (fun x hx => by
        have hd : dist x b₀ < η := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
          linarith [hx.2, min_le_left (η / 2) (ε₁ / 2)]
        have := hηc hd
        rw [Real.dist_eq] at this
        have := (abs_lt.mp this).2
        linarith)
    rw [hKb₀] at h
    have : K' σ₀ b₀ / 2 * (b₀ + t₀) - K' σ₀ b₀ / 2 * b₀ = K' σ₀ b₀ / 2 * t₀ := by ring
    rw [this] at h
    have : K' σ₀ b₀ / 2 * t₀ < 0 := mul_neg_of_neg_of_pos (by linarith) ht₀0
    linarith
  -- uniform closeness on `[0, b₀ + ε₁]`
  set δ := min δ₁ (-K σ₀ (b₀ + t₀)) with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ (by linarith)
  obtain ⟨ρ, hρ, hclose⟩ := hF.uniform_close hσ₀ (X := b₀ + ε₁) (by linarith) hδ0
  refine ⟨ρ, hρ, fun τ hτ => ?_⟩
  rw [Real.dist_eq] at hτ
  obtain ⟨hτpos, hK⟩ := hclose τ hτ
  have hbτ := hF.isFirstZero hτpos
  set bτ := firstZero (K τ) with hbτdef
  obtain ⟨hbτpos, hKbτ, hposτ⟩ := hbτ
  -- `K_τ > 0` on `[0, b₀ - ε₁]`
  have hlo : b₀ - ε₁ < bτ := by
    by_contra hle
    push Not at hle
    have h1 := (hK bτ ⟨hbτpos.le, by linarith⟩).1
    have h2 := hlow bτ ⟨hbτpos.le, hle⟩
    have := (abs_lt.mp h1).1
    rw [hKbτ] at this
    have : δ ≤ δ₁ := min_le_left _ _
    linarith
  -- `K_τ(b₀ + t₀) < 0`
  have hhi : bτ < b₀ + t₀ := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have h1 := (hK (b₀ + t₀) ⟨by linarith, by linarith⟩).1
      rw [heq, hKbτ] at h1
      have := (abs_lt.mp h1).2
      have : δ ≤ -K σ₀ (b₀ + t₀) := min_le_right _ _
      rw [heq] at this
      linarith
    · have h1 := hposτ (b₀ + t₀) ⟨by linarith, hlt⟩
      have h2 := (hK (b₀ + t₀) ⟨by linarith, by linarith⟩).1
      have := (abs_lt.mp h2).2
      have : δ ≤ -K σ₀ (b₀ + t₀) := min_le_right _ _
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left ε (b₀ / 2)]

/-- **`b` maps `(0, 2]` bijectively onto `[1, ∞)`**, and is strictly decreasing there. -/
theorem firstZero_bijOn (hF : ColdFamily K K') :
    BijOn (fun σ => firstZero (K σ)) (Ioc 0 2) (Ici 1) ∧
      StrictAntiOn (fun σ => firstZero (K σ)) (Ioc 0 2) := by
  have hanti := hF.strictAntiOn_firstZero
  refine ⟨⟨fun σ hσ => ?_, (hanti.mono Ioc_subset_Ioi_self).injOn, fun y hy => ?_⟩,
    hanti.mono Ioc_subset_Ioi_self⟩
  · exact ColdSol.cold_b_ge_one (hF σ hσ.1) hσ.1 hσ.2 (hF.isFirstZero hσ.1)
  · -- choose `σ₁` with `b(σ₁) ≥ y`, then use the intermediate value theorem on `[σ₁, 2]`
    have hy1 : 1 ≤ y := hy
    set σ₁ := min 2 (1 / (exp (y ^ 2 / 2) - 1)) with hσ₁
    have hE : 1 < exp (y ^ 2 / 2) := one_lt_exp_iff.mpr (by positivity)
    have hσ₁0 : 0 < σ₁ := lt_min two_pos (by have : 0 < exp (y ^ 2 / 2) - 1 := by linarith
                                             positivity)
    have hσ₁2 : σ₁ ≤ 2 := min_le_left _ _
    have hb₁ : y ≤ firstZero (K σ₁) := by
      have hl := ColdSol.cold_b_lower (hF σ₁ hσ₁0) hσ₁0 (hF.isFirstZero hσ₁0)
      have hb0 := (hF.isFirstZero hσ₁0).1
      have h1 : exp (y ^ 2 / 2) ≤ 1 + 1 / σ₁ := by
        have : σ₁ ≤ 1 / (exp (y ^ 2 / 2) - 1) := min_le_right _ _
        rw [le_div_iff₀ (by linarith)] at this
        have : 1 / σ₁ ≥ exp (y ^ 2 / 2) - 1 := by
          rw [ge_iff_le, le_div_iff₀ hσ₁0]; linarith
        linarith
      have h2 : y ^ 2 / 2 ≤ log (1 + 1 / σ₁) := by
        rw [← log_exp (y ^ 2 / 2)]; exact log_le_log (exp_pos _) h1
      nlinarith
    have hb2 : firstZero (K 2) = 1 :=
      ColdSol.cold_b_two (hF 2 two_pos) (hF.isFirstZero two_pos)
    have hcont : ContinuousOn (fun σ => firstZero (K σ)) (Icc σ₁ 2) := fun σ hσ =>
      (hF.continuousAt_firstZero (lt_of_lt_of_le hσ₁0 hσ.1)).continuousWithinAt
    obtain ⟨σ, hσ, hσy⟩ := intermediate_value_Icc' hσ₁2 hcont ⟨by rw [hb2]; exact hy1, hb₁⟩
    exact ⟨σ, ⟨lt_of_lt_of_le hσ₁0 hσ.1, hσ.2⟩, hσy⟩

end ColdFamily

/-! ### The derivative of `b(σ)` and the formula `coldv3:shape` -/

/-- The Wronskian of two members of the family at the first zero of the first:
`m(b) k K₂(b) = (σ - τ) ∫_0^b m K₁ K₂` with `k = -K₁'(b)`. -/
theorem ColdSol.family_wronskian {σ τ : ℝ} {K₁ K₁' K₂ K₂' : ℝ → ℝ} (h₁ : ColdSol σ K₁ K₁')
    (h₂ : ColdSol τ K₂ K₂') {b : ℝ} (hb : IsFirstZero K₁ b) :
    exp (-b ^ 2 / 2) * (-K₁' b) * K₂ b =
      (σ - τ) * ∫ x in (0 : ℝ)..b, exp (-x ^ 2 / 2) * K₁ x * K₂ x := by
  obtain ⟨hb0, hKb, -⟩ := hb
  have hd : ∀ x ∈ uIcc 0 b, HasDerivAt
      (fun x => exp (-x ^ 2 / 2) * (K₁ x * K₂' x - K₁' x * K₂ x))
      ((σ - τ) * (exp (-x ^ 2 / 2) * K₁ x * K₂ x)) x := by
    intro x hx
    rw [uIcc_of_le hb0.le] at hx
    refine ((hasDerivAt_gaussian x).fun_mul (((h₁.hK x hx.1).fun_mul (h₂.hK' x hx.1)).fun_sub
      ((h₁.hK' x hx.1).fun_mul (h₂.hK x hx.1)))).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun x => (σ - τ) * (exp (-x ^ 2 / 2) * K₁ x * K₂ x))
      volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb0.le]
    exact continuousOn_const.mul (((continuous_exp.comp
      (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
      (h₁.continuousOn b)).mul (h₂.continuousOn b))
  have h := integral_eq_sub_of_hasDerivAt hd hint
  rw [intervalIntegral.integral_const_mul] at h
  simp only [hKb, h₁.init, h₁.init', h₂.init', zero_mul, mul_zero, sub_zero, zero_sub] at h
  norm_num at h
  linear_combination (-1 : ℝ) * h

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- **The derivative of the first zero**: `b'(σ) = -I₂(b)/(m(b) k(b)²)`, where
`I₂(b) = ∫_0^b m K_σ²`, `k(b) = -K_σ'(b)` and `m = e^{-x²/2}`. Equivalently
`σ'(b) = -m(b) k(b)²/I₂(b)` (formula `coldv3:shape`, see `hasDerivAt_sigmaOf`). -/
theorem hasDerivAt_firstZero (hF : ColdFamily K K') {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    HasDerivAt (fun σ => firstZero (K σ))
      (-(∫ x in (0 : ℝ)..firstZero (K σ₀), exp (-x ^ 2 / 2) * K σ₀ x ^ 2) /
        (exp (-(firstZero (K σ₀)) ^ 2 / 2) * K' σ₀ (firstZero (K σ₀)) ^ 2)) σ₀ := by
  have hsol := hF σ₀ hσ₀
  have hb₀ := hF.isFirstZero hσ₀
  set b₀ := firstZero (K σ₀) with hb₀def
  obtain ⟨hb₀pos, hKb₀, hpos₀⟩ := hb₀
  have hk₀ : K' σ₀ b₀ < 0 := (hsol.cold_signs hσ₀ ⟨hb₀pos, hKb₀, hpos₀⟩).2
  set m₀ := exp (-b₀ ^ 2 / 2) with hm₀
  have hm₀pos : 0 < m₀ := exp_pos _
  set I₂ := ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x ^ 2 with hI₂
  have hmK : ContinuousOn (fun x => exp (-x ^ 2 / 2) * K σ₀ x) (Icc 0 b₀) :=
    (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
      (hsol.continuousOn b₀)
  have hI₂pos : 0 < I₂ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hb₀pos
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hb₀pos.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn b₀).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos₀ x ⟨hx.1.le, hx.2⟩) 2)
  -- `0 ≤ K_{σ₀} ≤ 1` on `[0, b₀]`
  have hK01 : ∀ x ∈ Icc 0 b₀, 0 ≤ K σ₀ x ∧ K σ₀ x ≤ 1 := by
    intro x hx
    rcases hx.2.eq_or_lt with heq | hlt
    · rw [heq, hKb₀]; norm_num
    rcases hx.1.eq_or_lt with h0 | h0
    · rw [← h0, hsol.init]; norm_num
    exact ⟨(hpos₀ x ⟨hx.1, hlt⟩).le,
      ((hsol.cold_signs hσ₀ ⟨hb₀pos, hKb₀, hpos₀⟩).1 x ⟨h0, hlt⟩).2.1.le⟩
  -- `I(τ) = ∫_0^{b₀} m K_{σ₀} K_τ → I₂`
  set I : ℝ → ℝ := fun τ => ∫ x in (0 : ℝ)..b₀, exp (-x ^ 2 / 2) * K σ₀ x * K τ x with hI
  have hIlim : Tendsto I (𝓝 σ₀) (𝓝 I₂) := by
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨ρ, hρ, hcl⟩ := hF.uniform_close hσ₀ (X := b₀) hb₀pos.le
      (show 0 < ε / (2 * (b₀ + 1)) by positivity)
    refine ⟨ρ, hρ, fun τ hτ => ?_⟩
    rw [Real.dist_eq] at hτ ⊢
    obtain ⟨hτpos, hK⟩ := hcl τ hτ
    have hsolτ := hF τ hτpos
    have hcτ : ContinuousOn (fun x => exp (-x ^ 2 / 2) * K σ₀ x * K τ x) (Icc 0 b₀) :=
      hmK.mul ((hsolτ.continuousOn (b₀ + 1)).mono (Icc_subset_Icc le_rfl (by linarith)))
    have hc0 : ContinuousOn (fun x => exp (-x ^ 2 / 2) * K σ₀ x ^ 2) (Icc 0 b₀) := by
      refine (hmK.mul (hsol.continuousOn b₀)).congr fun x _ => ?_
      simp only [Pi.mul_apply]
      ring
    have hdiff : I τ - I₂ = ∫ x in (0 : ℝ)..b₀,
        exp (-x ^ 2 / 2) * K σ₀ x * (K τ x - K σ₀ x) := by
      simp only [hI, hI₂]
      rw [← intervalIntegral.integral_sub
        (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hb₀pos.le]; exact hcτ)
        (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hb₀pos.le]; exact hc0)]
      congr 1; ext x; ring
    rw [hdiff]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := b₀) (C := ε / (2 * (b₀ + 1)))
      (f := fun x => exp (-x ^ 2 / 2) * K σ₀ x * (K τ x - K σ₀ x)) (fun x hx => by
        rw [uIoc_of_le hb₀pos.le] at hx
        have hx' : x ∈ Icc 0 b₀ := ⟨hx.1.le, hx.2⟩
        obtain ⟨h0, h1⟩ := hK01 x hx'
        have he : exp (-x ^ 2 / 2) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
        have hd := (hK x hx').1
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg h0]
        have : exp (-x ^ 2 / 2) * K σ₀ x ≤ 1 := by nlinarith [exp_pos (-x ^ 2 / 2)]
        have := abs_nonneg (K τ x - K σ₀ x)
        nlinarith [exp_pos (-x ^ 2 / 2)])
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hb₀pos] at hbound
    have : ε / (2 * (b₀ + 1)) * b₀ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  -- `Q(τ) = K_τ(b₀)/(b₀ - b_τ) → K_{σ₀}'(b₀)`
  set Q : ℝ → ℝ := fun τ => K τ b₀ / (b₀ - firstZero (K τ)) with hQ
  have hQlim : Tendsto Q (𝓝[≠] σ₀) (𝓝 (K' σ₀ b₀)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨η, hη, hηc⟩ := Metric.continuousAt_iff.mp (hsol.hK' b₀ hb₀pos.le).continuousAt
      (ε / 2) (by positivity)
    obtain ⟨ρ₁, hρ₁, hbc⟩ := Metric.continuousAt_iff.mp (hF.continuousAt_firstZero hσ₀)
      (min η 1) (by positivity)
    obtain ⟨ρ₂, hρ₂, hcl⟩ := hF.uniform_close hσ₀ (X := b₀ + 1) (by linarith) (half_pos hε)
    refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun {τ} hτne hτ => ?_⟩
    have hτ1 : dist τ σ₀ < ρ₁ := lt_of_lt_of_le hτ (min_le_left _ _)
    have hτ2 : |τ - σ₀| < ρ₂ := by
      rw [← Real.dist_eq]; exact lt_of_lt_of_le hτ (min_le_right _ _)
    obtain ⟨hτpos, hK⟩ := hcl τ hτ2
    have hsolτ := hF τ hτpos
    have hbτ := hF.isFirstZero hτpos
    set bτ := firstZero (K τ) with hbτdef
    have hbclose : |bτ - b₀| < min η 1 := by
      have := hbc hτ1; rwa [Real.dist_eq] at this
    have hbne : bτ ≠ b₀ := by
      intro heq
      rcases lt_or_gt_of_ne (show τ ≠ σ₀ from hτne) with hlt | hgt
      · have := hF.strictAntiOn_firstZero hτpos hσ₀ hlt
        simp only at this; rw [← hbτdef, ← hb₀def] at this; linarith
      · have := hF.strictAntiOn_firstZero hσ₀ hτpos hgt
        simp only at this; rw [← hbτdef, ← hb₀def] at this; linarith
    -- the mean value theorem between `b_τ` and `b₀`
    obtain ⟨ξ, hξb, hξ0, hξX, hξQ⟩ : ∃ ξ, |ξ - b₀| ≤ |bτ - b₀| ∧ 0 ≤ ξ ∧ ξ ≤ b₀ + 1 ∧
        K' τ ξ = Q τ := by
      have hmin1 := lt_of_lt_of_le (abs_lt.mp hbclose).2 (min_le_right η 1)
      rcases lt_or_gt_of_ne hbne with hlt | hgt
      · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (K τ) (K' τ) hlt
          (fun x hx => (hsolτ.hK x (le_trans hbτ.1.le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => hsolτ.hK x (le_trans hbτ.1.le hx.1.le))
        refine ⟨ξ, ?_, le_trans hbτ.1.le hξ.1.le, by linarith [hξ.2], ?_⟩
        · rw [abs_of_neg (by linarith [hξ.2] : ξ - b₀ < 0), abs_of_neg (by linarith : bτ - b₀ < 0)]
          linarith [hξ.1]
        · rw [hξe, hbτ.2.1, sub_zero]
      · obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope (K τ) (K' τ) hgt
          (fun x hx => (hsolτ.hK x (le_trans hb₀pos.le hx.1)).continuousAt.continuousWithinAt)
          (fun x hx => hsolτ.hK x (le_trans hb₀pos.le hx.1.le))
        refine ⟨ξ, ?_, le_trans hb₀pos.le hξ.1.le, by linarith [hξ.2], ?_⟩
        · rw [abs_of_pos (by linarith [hξ.1] : 0 < ξ - b₀), abs_of_pos (by linarith : 0 < bτ - b₀)]
          linarith [hξ.2]
        · rw [hξe, hbτ.2.1]
          show (0 - K τ b₀) / (bτ - b₀) = K τ b₀ / (b₀ - bτ)
          rw [zero_sub, neg_div, ← div_neg, neg_sub]
    rw [Real.dist_eq, ← hξQ]
    have h1 : |K' τ ξ - K' σ₀ ξ| < ε / 2 := (hK ξ ⟨hξ0, hξX⟩).2
    have h2 : |K' σ₀ ξ - K' σ₀ b₀| < ε / 2 := by
      have hd : dist ξ b₀ < η := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt hξb (lt_of_lt_of_le hbclose (min_le_left _ _))
      have := hηc hd
      rwa [Real.dist_eq] at this
    calc |K' τ ξ - K' σ₀ b₀| = |(K' τ ξ - K' σ₀ ξ) + (K' σ₀ ξ - K' σ₀ b₀)| := by ring_nf
      _ ≤ |K' τ ξ - K' σ₀ ξ| + |K' σ₀ ξ - K' σ₀ b₀| := abs_add_le _ _
      _ < ε := by linarith
  -- the slope identity
  have hslope : ∀ᶠ τ in 𝓝[≠] σ₀, I τ / (m₀ * -K' σ₀ b₀ * Q τ) =
      slope (fun σ => firstZero (K σ)) σ₀ τ := by
    have hIev : ∀ᶠ τ in 𝓝 σ₀, 0 < I τ := hIlim.eventually (lt_mem_nhds hI₂pos)
    have hposev : ∀ᶠ τ in 𝓝 σ₀, 0 < τ := lt_mem_nhds hσ₀
    filter_upwards [nhdsWithin_le_nhds hIev, nhdsWithin_le_nhds hposev, self_mem_nhdsWithin]
      with τ hIτ hτpos hτne
    have hτne' : τ ≠ σ₀ := hτne
    have hW := ColdSol.family_wronskian hsol (hF τ hτpos) ⟨hb₀pos, hKb₀, hpos₀⟩
    set bτ := firstZero (K τ) with hbτdef
    -- `K_τ(b₀) ≠ 0`, hence `b_τ ≠ b₀`
    have hKτ : K τ b₀ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hW
      have : σ₀ - τ ≠ 0 := sub_ne_zero.mpr (Ne.symm hτne')
      have : (σ₀ - τ) * I τ ≠ 0 := mul_ne_zero this hIτ.ne'
      exact this hW.symm
    have hbne : b₀ - bτ ≠ 0 := by
      intro h0
      have : bτ = b₀ := by linarith
      apply hKτ
      rw [← this]
      exact (hF.isFirstZero hτpos).2.1
    have hτσ : τ - σ₀ ≠ 0 := sub_ne_zero.mpr hτne'
    rw [slope_def_field]
    simp only [hQ]
    have hk : -K' σ₀ b₀ ≠ 0 := by linarith
    rw [div_eq_div_iff (by
      have : K τ b₀ / (b₀ - bτ) ≠ 0 := div_ne_zero hKτ hbne
      exact mul_ne_zero (mul_ne_zero hm₀pos.ne' hk) this) hτσ]
    show I τ * (τ - σ₀) = (bτ - b₀) * (m₀ * -K' σ₀ b₀ * (K τ b₀ / (b₀ - bτ)))
    have e1 : (bτ - b₀) * (K τ b₀ / (b₀ - bτ)) = -K τ b₀ := by
      field_simp; ring
    have hW' : m₀ * -K' σ₀ b₀ * K τ b₀ = (σ₀ - τ) * I τ := hW
    linear_combination (-(m₀ * -K' σ₀ b₀)) * e1 + hW'
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Tendsto (fun τ => I τ / (m₀ * -K' σ₀ b₀ * Q τ)) (𝓝[≠] σ₀)
      (𝓝 (I₂ / (m₀ * -K' σ₀ b₀ * K' σ₀ b₀))) :=
    (hIlim.mono_left nhdsWithin_le_nhds).div
      ((tendsto_const_nhds (x := m₀ * -K' σ₀ b₀)).mul hQlim)
      (mul_ne_zero (mul_ne_zero hm₀pos.ne' (by linarith)) hk₀.ne)
  have e : I₂ / (m₀ * -K' σ₀ b₀ * K' σ₀ b₀) = -I₂ / (m₀ * K' σ₀ b₀ ^ 2) := by
    have : K' σ₀ b₀ ≠ 0 := hk₀.ne
    field_simp
  rw [e] at hlim
  exact hlim.congr' hslope

/-- The inverse `σ(b)` of `b(σ)` on `[1, ∞)`. -/
noncomputable def sigmaOf (K : ℝ → ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (fun σ => firstZero (K σ)) (Ioc 0 2) y

lemma sigmaOf_spec (hF : ColdFamily K K') {y : ℝ} (hy : 1 ≤ y) :
    sigmaOf K y ∈ Ioc 0 2 ∧ firstZero (K (sigmaOf K y)) = y := by
  obtain ⟨hbij, -⟩ := hF.firstZero_bijOn
  have hex : ∃ σ ∈ Ioc 0 2, firstZero (K σ) = y := hbij.surjOn hy
  exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩

/-- **`σ'(b) = -m(b) k(b)²/I₂(b)`** (formula `coldv3:shape`), for `b > 1`. -/
theorem hasDerivAt_sigmaOf (hF : ColdFamily K K') {y : ℝ} (hy : 1 < y) :
    HasDerivAt (sigmaOf K)
      (-(exp (-y ^ 2 / 2) * K' (sigmaOf K y) y ^ 2) /
        ∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K (sigmaOf K y) x ^ 2) y := by
  obtain ⟨hbij, hanti⟩ := hF.firstZero_bijOn
  have hspec : ∀ z, 1 ≤ z → sigmaOf K z ∈ Ioc 0 2 ∧ firstZero (K (sigmaOf K z)) = z :=
    fun z hz => hF.sigmaOf_spec hz
  obtain ⟨⟨hσ0, hσ2⟩, hby⟩ := hspec y hy.le
  set σy := sigmaOf K y with hσy
  -- `σ(·)` is strictly decreasing on `[1, ∞)`
  have hσanti : ∀ z₁ z₂, 1 ≤ z₁ → z₁ < z₂ → sigmaOf K z₂ < sigmaOf K z₁ := by
    intro z₁ z₂ hz₁ h12
    obtain ⟨hm₁, hb₁⟩ := hspec z₁ hz₁
    obtain ⟨hm₂, hb₂⟩ := hspec z₂ (by linarith)
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · have : firstZero (K (sigmaOf K z₁)) = firstZero (K (sigmaOf K z₂)) := by rw [heq]
      rw [hb₁, hb₂] at this; linarith
    · have := hanti hm₁ hm₂ hlt
      simp only at this
      rw [hb₁, hb₂] at this; linarith
  -- `σ_y < 2` since `b(2) = 1 < y`
  have hσ2' : σy < 2 := by
    have hb2 : firstZero (K 2) = 1 := ColdSol.cold_b_two (hF 2 two_pos) (hF.isFirstZero two_pos)
    rcases hσ2.eq_or_lt with heq | hlt
    · rw [heq, hb2] at hby; linarith
    · exact hlt
  -- continuity of `σ(·)` at `y`
  have hcont : ContinuousAt (sigmaOf K) y := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set ε' := min ε (min (σy / 2) ((2 - σy) / 2)) with hε'
    have hε'0 : 0 < ε' := lt_min hε (lt_min (by positivity) (by linarith))
    have hε'1 : ε' ≤ σy / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε'2 : ε' ≤ (2 - σy) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hm1 : σy - ε' ∈ Ioc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hm2 : σy + ε' ∈ Ioc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
    have hyP : y < firstZero (K (σy - ε')) := by
      have := hanti hm1 ⟨hσ0, hσ2⟩ (by linarith : σy - ε' < σy)
      simp only at this; rw [hby] at this; exact this
    have hyM : firstZero (K (σy + ε')) < y := by
      have := hanti ⟨hσ0, hσ2⟩ hm2 (by linarith : σy < σy + ε')
      simp only at this; rw [hby] at this; exact this
    have hyM1 : 1 ≤ firstZero (K (σy + ε')) := hbij.mapsTo hm2
    refine ⟨min (firstZero (K (σy - ε')) - y) (y - firstZero (K (σy + ε'))),
      lt_min (by linarith) (by linarith), fun {z} hz => ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 := lt_of_lt_of_le hz (min_le_right _ _)
    have hzlo : firstZero (K (σy + ε')) < z := by linarith [(abs_lt.mp hz2).1]
    have hzhi : z < firstZero (K (σy - ε')) := by linarith [(abs_lt.mp hz1).2]
    have hz1' : 1 ≤ z := by linarith
    -- invert: `σ(z) ∈ (σ_y - ε', σ_y + ε')`
    have hinv1 : sigmaOf K (firstZero (K (σy - ε'))) = σy - ε' :=
      hbij.injOn (hspec _ (hbij.mapsTo hm1)).1 hm1 (hspec _ (hbij.mapsTo hm1)).2
    have hinv2 : sigmaOf K (firstZero (K (σy + ε'))) = σy + ε' :=
      hbij.injOn (hspec _ (hbij.mapsTo hm2)).1 hm2 (hspec _ (hbij.mapsTo hm2)).2
    have hl : σy - ε' < sigmaOf K z := by
      have := hσanti z _ hz1' hzhi; rwa [hinv1] at this
    have hr : sigmaOf K z < σy + ε' := by
      have := hσanti _ z hyM1 hzlo; rwa [hinv2] at this
    rw [abs_lt]; constructor <;> linarith [min_le_left ε (min (σy / 2) ((2 - σy) / 2))]
  -- the inverse function rule
  have hd := hF.hasDerivAt_firstZero hσ0
  rw [hby] at hd
  have hsol := hF σy hσ0
  have hbz := hF.isFirstZero hσ0
  rw [hby] at hbz
  have hk : K' σy y < 0 := (hsol.cold_signs hσ0 hbz).2
  have hI₂ : 0 < ∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K σy x ^ 2 := by
    obtain ⟨hy0, -, hpos⟩ := hbz
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hy0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy0.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn y).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)
  have hne : -(∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K σy x ^ 2) /
      (exp (-y ^ 2 / 2) * K' σy y ^ 2) ≠ 0 := by
    apply div_ne_zero (by linarith)
    exact mul_ne_zero (exp_pos _).ne' (pow_ne_zero 2 hk.ne)
  have h := HasDerivAt.of_local_left_inverse hcont hd hne
    (by filter_upwards [lt_mem_nhds hy] with z hz using (hspec z hz.le).2)
  convert h using 1
  rw [inv_div, neg_div, div_neg]

/-- **`σ'(b)/σ = -k(b) J_b(b)/I₂(b)`**, the second formula of `coldv3:shape`: with
`σ'(b) = -m(b) k(b)²/I₂(b)` (`hasDerivAt_sigmaOf`) and `k(b) = -K'(b)`. -/
theorem shape_log (hF : ColdFamily K K') {y : ℝ} (hy : 1 < y) :
    -(exp (-y ^ 2 / 2) * K' (sigmaOf K y) y ^ 2) /
        (∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K (sigmaOf K y) x ^ 2) / sigmaOf K y =
      -(-K' (sigmaOf K y) y) * (∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K (sigmaOf K y) x) /
        ∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K (sigmaOf K y) x ^ 2 := by
  obtain ⟨⟨hσ0, -⟩, hby⟩ := hF.sigmaOf_spec hy.le
  set σy := sigmaOf K y with hσy
  have hsol := hF σy hσ0
  have hbz := hF.isFirstZero hσ0
  rw [hby] at hbz
  have hk := (ColdSol.cold_integrals hsol hbz).2
  set J := ∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K σy x with hJ
  set I₂ := ∫ x in (0 : ℝ)..y, exp (-x ^ 2 / 2) * K σy x ^ 2 with hI₂
  have hI₂pos : 0 < I₂ := by
    obtain ⟨hy0, -, hpos⟩ := hbz
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun x hx => ?_) hy0
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hy0.le]
      exact (continuous_exp.comp (by fun_prop : Continuous fun x : ℝ => -x ^ 2 / 2)).continuousOn.mul
        ((hsol.continuousOn y).pow 2)
    · exact mul_pos (exp_pos _) (pow_pos (hpos x ⟨hx.1.le, hx.2⟩) 2)
  have hm : exp (-y ^ 2 / 2) * exp (y ^ 2 / 2) = 1 := by rw [← exp_add]; ring_nf; simp
  rw [div_div, div_eq_div_iff (mul_ne_zero hI₂pos.ne' hσ0.ne') hI₂pos.ne']
  linear_combination (-(exp (-y ^ 2 / 2)) * (-K' σy y) * I₂) * hk -
    ((-K' σy y) * J * I₂ * σy) * hm

end ColdFamily

end ThermoBlowup
