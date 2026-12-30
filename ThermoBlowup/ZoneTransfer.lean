/-
# Transfer across the reaction interval (Lemma `zonev3:nonlinear`)

On `[-Z, Z]` the paper integrates, toward smaller `η`, the initial-value problem
```
f'' = q f + ε_ν f' - δ_μ f,                        f(Z) = A,        f'(Z) = -u₊ A,
d'' = ε₁ d' + (ε_ν - ε₁) f' - δ_μ f + γ,           d(Z) = 2 log λ,  d'(Z) = p₊ - u₊ A,
```
with `q = e^{d-f}/2`, `ξ(η) = 1 + (η - c)/P`, `ε_ν = aξ/(νP)`, `ε₁ = aξ/P`, `δ_μ = μ/(νP²)`,
`γ = 2a/P²`, `A = ϑ(λ(Z - s))` and `ε = aZ²/P`.

This file proves the lemma with explicit constants (`zone_nonlinear`): the solution exists on
`[-Z, Z]` and is unique, `f > 0`, `f' < 0`,
`|d - 2 log λ| ≤ 2(C₀+13)ε`, `|d'| ≤ (C₀+13)ε/Z`,
`|f'² - e^d F(f)| ≤ 25(C₀+4) ε e^d F(f)`, `f(η) = ϑ(λ(η + Δ - s))` with `|Δ| ≤ 70(C₀+5)εZ`,
and the cold-edge values
`|f(-Z) - (c₀ + λ(Z+s))| ≤ 80(C₀+5)εZ + 400 Z e^{-4Z/5}`,
`|-f'(-Z) - λ| ≤ 40(C₀+5)ε + 60 Z e^{-4Z/5}`.

The proof follows the paper: the energy `E = f'² - e^d F(f)` satisfies
`E' = 2ε_ν f'² - 2δ_μ f f' - d' e^d F(f)`, and a backward bootstrap closes the estimates.
Existence is obtained from a truncated, globally Lipschitz field (`GlobalODE.lean`), the
bootstrap showing that the truncation is never active on `[-Z, Z]`.
-/
import ThermoBlowup.GlobalODE
import ThermoBlowup.InnerProfile
import ThermoBlowup.RealCalculus

open Real Set Filter Topology Metric
open scoped NNReal

namespace ThermoBlowup

/-! ### Generic tools -/

/-- A `LipField` from the Lipschitz bound and a bound on `F t 0`. -/
lemma LipField.of_lip {E : Type*} [NormedAddCommGroup E] {F : ℝ → E → E} {K B : ℝ}
    (cont : ∀ x, Continuous fun t => F t x) (hK : 0 ≤ K)
    (lip : ∀ t x y, dist (F t x) (F t y) ≤ K * dist x y) (h0 : ∀ t, ‖F t 0‖ ≤ B) :
    LipField F K B where
  cont := cont
  hK := hK
  hB := (norm_nonneg _).trans (h0 0)
  lip := lip
  bound t x := by
    have h1 := lip t x 0
    rw [dist_zero_right, dist_eq_norm] at h1
    have h2 := norm_le_insert' (F t x) (F t 0)
    linarith [h0 t]

/-- **Backward continuity argument.** If the weak condition `W` is open, the strong condition
`S` closed, `S ⇒ W`, `W` holds at the right end, and `W` on `[η, hi]` implies `S` on `[η, hi]`,
then `S` holds on all of `[lo, hi]`. -/
lemma bootstrap_backward {lo hi : ℝ} (hlh : lo ≤ hi) {W S : ℝ → Prop}
    (hWc : IsClosed {t | ¬ W t}) (hSc : IsClosed {t | S t})
    (hSW : ∀ t ∈ Icc lo hi, S t → W t) (hhi : W hi)
    (himp : ∀ η ∈ Icc lo hi, (∀ t ∈ Icc η hi, W t) → ∀ t ∈ Icc η hi, S t) :
    ∀ t ∈ Icc lo hi, S t := by
  by_cases hall : ∀ t ∈ Icc lo hi, W t
  · exact himp lo (left_mem_Icc.mpr hlh) hall
  exfalso
  push Not at hall
  obtain ⟨t₀, ht₀, hW₀⟩ := hall
  set B := Icc lo hi ∩ {t | ¬ W t} with hB
  have hBc : IsClosed B := isClosed_Icc.inter hWc
  have hBne : B.Nonempty := ⟨t₀, ht₀, hW₀⟩
  have hBbdd : BddAbove B := ⟨hi, fun t ht => ht.1.2⟩
  set m := sSup B with hm_def
  have hm : m ∈ B := hBc.csSup_mem hBne hBbdd
  have hmhi : m < hi := lt_of_le_of_ne hm.1.2 (fun h => hm.2 (h ▸ hhi))
  have hW' : ∀ t ∈ Ioc m hi, W t := by
    intro t ht
    by_contra h
    have hmem : t ∈ B := ⟨⟨by linarith [hm.1.1, ht.1], ht.2⟩, h⟩
    have := le_csSup hBbdd hmem
    linarith [ht.1]
  have hS' : ∀ t ∈ Ioc m hi, S t := by
    intro t ht
    exact himp t ⟨by linarith [hm.1.1, ht.1], ht.2⟩
      (fun u hu => hW' u ⟨by linarith [hu.1, ht.1], hu.2⟩) t ⟨le_rfl, ht.2⟩
  have hSm : S m := by
    have hcl : m ∈ closure (Ioc m hi) := by
      rw [closure_Ioc hmhi.ne]; exact left_mem_Icc.mpr hmhi.le
    exact (closure_minimal (fun t ht => hS' t ht) hSc) hcl
  exact hm.2 (hSW m hm.1 hSm)

/-- `|φ(X) - φ(x)| ≤ M (X - x)` from `|φ'| ≤ M`. -/
lemma abs_sub_le_of_hasDerivAt {φ φ' : ℝ → ℝ} {x X M : ℝ} (hxX : x ≤ X)
    (hφ : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t) (hb : ∀ t ∈ Icc x X, |φ' t| ≤ M) :
    |φ X - φ x| ≤ M * (X - x) := by
  have hlin : ∀ k : ℝ, ∀ t, HasDerivAt (fun t => k * t) k t := fun k t => by
    simpa using (hasDerivAt_id t).const_mul k
  have h1 := sub_le_sub_of_hasDerivAt_le (φ := φ) (φ' := φ') (ψ := fun t => M * t)
    (ψ' := fun _ => M) hxX hφ (fun t _ => hlin M t)
    (fun t ht => (le_abs_self _).trans (hb t ht))
  have h2 := sub_le_sub_of_hasDerivAt_le (φ := fun t => -M * t) (φ' := fun _ => -M) (ψ := φ)
    (ψ' := φ') hxX (fun t _ => hlin (-M) t) hφ
    (fun t ht => by have := neg_abs_le (φ' t); linarith [hb t ht])
  rw [abs_le]
  constructor <;> nlinarith

/-- A function with nonpositive derivative on `[x, X]` is antitone there. -/
lemma le_of_hasDerivAt_nonpos {φ φ' : ℝ → ℝ} {x X : ℝ}
    (hφ : ∀ t ∈ Icc x X, HasDerivAt φ (φ' t) t) (hneg : ∀ t ∈ Icc x X, φ' t ≤ 0)
    {t t' : ℝ} (ht : x ≤ t) (htt' : t ≤ t') (ht' : t' ≤ X) : φ t' ≤ φ t := by
  have h := sub_le_sub_of_hasDerivAt_le (φ := φ) (φ' := φ') (ψ := fun _ => (0 : ℝ))
    (ψ' := fun _ => 0) htt' (fun u hu => hφ u ⟨ht.trans hu.1, hu.2.trans ht'⟩)
    (fun u _ => hasDerivAt_const u 0) (fun u hu => hneg u ⟨ht.trans hu.1, hu.2.trans ht'⟩)
  simp only [sub_self] at h
  linarith

/-- A continuous function that is negative at the right end and never vanishes on `[x, X]`
is negative on `[x, X]`. -/
lemma neg_of_ne_zero {g : ℝ → ℝ} {x X : ℝ} (hg : ContinuousOn g (Icc x X)) (hX : g X < 0)
    (hne : ∀ t ∈ Icc x X, g t ≠ 0) : ∀ t ∈ Icc x X, g t < 0 := by
  intro t ht
  by_contra h
  push Not at h
  have hsub : Icc t X ⊆ Icc x X := Icc_subset_Icc ht.1 le_rfl
  obtain ⟨t', ht', ht'0⟩ := intermediate_value_Icc' ht.2 (hg.mono hsub) ⟨hX.le, h⟩
  exact hne t' (hsub ht') ht'0

/-- `|w - 1| ≤ |w² - 1|` for `w ≥ 0`. -/
lemma abs_sub_one_le_abs_sq_sub_one {w : ℝ} (hw : 0 ≤ w) : |w - 1| ≤ |w ^ 2 - 1| := by
  have e : w ^ 2 - 1 = (w - 1) * (w + 1) := by ring
  rw [e, abs_mul, abs_of_pos (by linarith : 0 < w + 1)]
  have := abs_nonneg (w - 1)
  nlinarith

/-! ### Clamping -/

/-- Clamping to `[-R, R]`. -/
noncomputable def clampR (R x : ℝ) : ℝ := max (-R) (min x R)

lemma abs_clampR_sub_le (R x y : ℝ) : |clampR R x - clampR R y| ≤ |x - y| := by
  unfold clampR
  have h1 := abs_max_sub_max_le_max (-R) (min x R) (-R) (min y R)
  have h2 := abs_min_sub_min_le_max x R y R
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min x R - min y R))] at h1
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg (x - y))] at h2
  exact h1.trans h2

lemma clampR_of_abs_le {R x : ℝ} (h : |x| ≤ R) : clampR R x = x := by
  unfold clampR
  rw [abs_le] at h
  rw [min_eq_left h.2, max_eq_right h.1]

lemma abs_clampR_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : |clampR R x| ≤ R := by
  unfold clampR
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma clampR_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clampR R x ∈ Icc (-R) R :=
  abs_le.mp (abs_clampR_le hR x)

lemma continuous_clampR (R : ℝ) : Continuous (clampR R) :=
  continuous_const.max (continuous_id.min continuous_const)

/-! ### The system -/

/-- `ξ(η) = 1 + (η - c)/P`. -/
noncomputable def zXi (P c η : ℝ) : ℝ := 1 + (η - c) / P

/-- `ε_ν = aξ/(νP)`. -/
noncomputable def zEpsN (ν a P c η : ℝ) : ℝ := a * zXi P c η / (ν * P)

/-- `ε₁ = aξ/P`. -/
noncomputable def zEps1 (a P c η : ℝ) : ℝ := a * zXi P c η / P

/-- `δ_μ = μ/(νP²)`. -/
noncomputable def zDel (ν μ P : ℝ) : ℝ := μ / (ν * P ^ 2)

/-- `γ = 2a/P²`. -/
noncomputable def zGam (a P : ℝ) : ℝ := 2 * a / P ^ 2

/-- `ε = aZ²/P`. -/
noncomputable def zEps (a P Z : ℝ) : ℝ := a * Z ^ 2 / P

/-- The hot-edge value `A = ϑ(λ(Z - s))`. -/
noncomputable def zA (lam Z s : ℝ) : ℝ := innerTheta (lam * (Z - s))

/-- Right side of the `f` equation, `qf + ε_ν f' - δ_μ f` with `q = e^{d-f}/2`. -/
noncomputable def zRhsF (ν a P μ c η f g d : ℝ) : ℝ :=
  exp (d - f) / 2 * f + zEpsN ν a P c η * g - zDel ν μ P * f

/-- Right side of the `d` equation, `ε₁ d' + (ε_ν - ε₁) f' - δ_μ f + γ`. -/
noncomputable def zRhsD (ν a P μ c η f g h : ℝ) : ℝ :=
  zEps1 a P c η * h + (zEpsN ν a P c η - zEps1 a P c η) * g - zDel ν μ P * f + zGam a P

/-- `(f, f', d, d')` solves the system at every point of `I`. -/
def ZoneSol (ν a P μ c : ℝ) (I : Set ℝ) (f f' d d' : ℝ → ℝ) : Prop :=
  ∀ η ∈ I, HasDerivAt f (f' η) η ∧ HasDerivAt f' (zRhsF ν a P μ c η (f η) (f' η) (d η)) η ∧
    HasDerivAt d (d' η) η ∧ HasDerivAt d' (zRhsD ν a P μ c η (f η) (f' η) (d' η)) η

/-- The truncated field on `ℝ⁴`: `η` is clamped to `[-Z, Z]`, and `f`, `d` to `[-R, R]` in the
nonlinear terms. -/
noncomputable def zoneField (ν a P μ c Z R η : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.2.1, zRhsF ν a P μ c (clampR Z η) (clampR R x.1) x.2.1 (clampR R x.2.2.1), x.2.2.2,
    zRhsD ν a P μ c (clampR Z η) (clampR R x.1) x.2.1 x.2.2.2)

lemma dist4_le {v w : ℝ × ℝ × ℝ × ℝ} {M : ℝ} (h1 : |v.1 - w.1| ≤ M) (h2 : |v.2.1 - w.2.1| ≤ M)
    (h3 : |v.2.2.1 - w.2.2.1| ≤ M) (h4 : |v.2.2.2 - w.2.2.2| ≤ M) : dist v w ≤ M := by
  simp only [Prod.dist_eq, Real.dist_eq]
  exact max_le h1 (max_le h2 (max_le h3 h4))

lemma le_dist4 (v w : ℝ × ℝ × ℝ × ℝ) :
    |v.1 - w.1| ≤ dist v w ∧ |v.2.1 - w.2.1| ≤ dist v w ∧ |v.2.2.1 - w.2.2.1| ≤ dist v w ∧
      |v.2.2.2 - w.2.2.2| ≤ dist v w := by
  simp only [Prod.dist_eq, Real.dist_eq]
  refine ⟨le_max_left _ _, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- The nonlinearity `e^{d-f} f` is Lipschitz on `[-R, R]²`. -/
lemma abs_expmul_sub_le {R d₁ f₁ d₂ f₂ : ℝ} (hd₁ : |d₁| ≤ R) (hf₁ : |f₁| ≤ R) (hd₂ : |d₂| ≤ R)
    (hf₂ : |f₂| ≤ R) :
    |exp (d₁ - f₁) * f₁ - exp (d₂ - f₂) * f₂| ≤ exp (2 * R) * (R + 1) * (|d₁ - d₂| + |f₁ - f₂|) := by
  have e : exp (d₁ - f₁) * f₁ - exp (d₂ - f₂) * f₂ =
      (exp (d₁ - f₁) - exp (d₂ - f₂)) * f₁ + exp (d₂ - f₂) * (f₁ - f₂) := by ring
  rw [e]
  have hR : 0 ≤ R := (abs_nonneg _).trans hd₁
  have hmax : max (d₁ - f₁) (d₂ - f₂) ≤ 2 * R := by
    rw [abs_le] at hd₁ hf₁ hd₂ hf₂
    exact max_le (by linarith) (by linarith)
  have h1 := abs_exp_sub_exp_le (d₁ - f₁) (d₂ - f₂)
  have h2 : exp (max (d₁ - f₁) (d₂ - f₂)) ≤ exp (2 * R) := exp_le_exp.mpr hmax
  have h3 : |d₁ - f₁ - (d₂ - f₂)| ≤ |d₁ - d₂| + |f₁ - f₂| := by
    rw [show d₁ - f₁ - (d₂ - f₂) = (d₁ - d₂) - (f₁ - f₂) by ring]; exact abs_sub _ _
  have h4 : exp (d₂ - f₂) ≤ exp (2 * R) := by
    rw [abs_le] at hd₂ hf₂; exact exp_le_exp.mpr (by linarith)
  have hE := exp_pos (2 * R)
  have hD : 0 ≤ |d₁ - d₂| + |f₁ - f₂| := by positivity
  calc |(exp (d₁ - f₁) - exp (d₂ - f₂)) * f₁ + exp (d₂ - f₂) * (f₁ - f₂)|
      ≤ |exp (d₁ - f₁) - exp (d₂ - f₂)| * |f₁| + exp (d₂ - f₂) * |f₁ - f₂| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    _ ≤ (exp (2 * R) * (|d₁ - d₂| + |f₁ - f₂|)) * R + exp (2 * R) * (|d₁ - d₂| + |f₁ - f₂|) := by
        gcongr
        · exact h1.trans (mul_le_mul h2 h3 (abs_nonneg _) hE.le)
        · linarith [abs_nonneg (d₁ - d₂)]
    _ = exp (2 * R) * (R + 1) * (|d₁ - d₂| + |f₁ - f₂|) := by ring

/-- The truncated field is globally Lipschitz. -/
lemma zoneField_lipField {ν a P μ c Z R : ℝ} (hR : 0 ≤ R) (hZ : 0 ≤ Z)
    (hN : ∀ e ∈ Icc (-Z) Z, |zEpsN ν a P c e| ≤ 1) (h1 : ∀ e ∈ Icc (-Z) Z, |zEps1 a P c e| ≤ 1)
    (hδ : |zDel ν μ P| ≤ 1) :
    LipField (zoneField ν a P μ c Z R) (exp (2 * R) * (R + 1) + 4) |zGam a P| := by
  have hK1 : 1 ≤ exp (2 * R) * (R + 1) + 4 := by
    have := exp_pos (2 * R); nlinarith
  refine LipField.of_lip ?_ (by linarith) ?_ ?_
  · intro x
    have hc := continuous_clampR Z
    unfold zoneField zRhsF zRhsD zEpsN zEps1 zXi
    refine continuous_const.prodMk (Continuous.prodMk ?_ (continuous_const.prodMk ?_)) <;>
      fun_prop
  · intro η x y
    set e := clampR Z η
    have he : e ∈ Icc (-Z) Z := clampR_mem hZ η
    obtain ⟨d1, d2, d3, d4⟩ := le_dist4 x y
    have hNe := hN e he
    have h1e := h1 e he
    set δx := dist x y
    have hδx : 0 ≤ δx := dist_nonneg
    have hKδ : δx ≤ (exp (2 * R) * (R + 1) + 4) * δx := le_mul_of_one_le_left hδx hK1
    have hf := (abs_clampR_sub_le R x.1 y.1).trans d1
    have hd := (abs_clampR_sub_le R x.2.2.1 y.2.2.1).trans d3
    -- products with bounded coefficients
    have pN : |zEpsN ν a P c e * (x.2.1 - y.2.1)| ≤ δx := by
      rw [abs_mul]; exact (mul_le_mul hNe d2 (abs_nonneg _) zero_le_one).trans (by linarith)
    have p1 : |zEps1 a P c e * (x.2.2.2 - y.2.2.2)| ≤ δx := by
      rw [abs_mul]; exact (mul_le_mul h1e d4 (abs_nonneg _) zero_le_one).trans (by linarith)
    have pN1 : |(zEpsN ν a P c e - zEps1 a P c e) * (x.2.1 - y.2.1)| ≤ 2 * δx := by
      rw [abs_mul]
      have : |zEpsN ν a P c e - zEps1 a P c e| ≤ 2 := (abs_sub _ _).trans (by linarith)
      exact (mul_le_mul this d2 (abs_nonneg _) zero_le_two)
    have pδ : |zDel ν μ P * (clampR R x.1 - clampR R y.1)| ≤ δx := by
      rw [abs_mul]; exact (mul_le_mul hδ hf (abs_nonneg _) zero_le_one).trans (by linarith)
    apply dist4_le
    · simp only [zoneField]; exact d2.trans hKδ
    · simp only [zoneField, zRhsF]
      have hnl := abs_expmul_sub_le (abs_clampR_le hR x.2.2.1) (abs_clampR_le hR x.1)
        (abs_clampR_le hR y.2.2.1) (abs_clampR_le hR y.1)
      set n₁ := exp (clampR R x.2.2.1 - clampR R x.1) * clampR R x.1
      set n₂ := exp (clampR R y.2.2.1 - clampR R y.1) * clampR R y.1
      have e1 : exp (clampR R x.2.2.1 - clampR R x.1) / 2 * clampR R x.1 +
            zEpsN ν a P c e * x.2.1 - zDel ν μ P * clampR R x.1 -
          (exp (clampR R y.2.2.1 - clampR R y.1) / 2 * clampR R y.1 +
            zEpsN ν a P c e * y.2.1 - zDel ν μ P * clampR R y.1) =
          (n₁ - n₂) / 2 + zEpsN ν a P c e * (x.2.1 - y.2.1) -
            zDel ν μ P * (clampR R x.1 - clampR R y.1) := by
        simp only [n₁, n₂]; ring
      rw [e1]
      have hnl' : |n₁ - n₂| ≤ exp (2 * R) * (R + 1) * (2 * δx) :=
        hnl.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      rw [abs_le] at hnl' pN pδ ⊢
      constructor <;> nlinarith
    · simp only [zoneField]; exact d4.trans hKδ
    · simp only [zoneField, zRhsD]
      have e1 : zEps1 a P c e * x.2.2.2 + (zEpsN ν a P c e - zEps1 a P c e) * x.2.1 -
            zDel ν μ P * clampR R x.1 + zGam a P -
          (zEps1 a P c e * y.2.2.2 + (zEpsN ν a P c e - zEps1 a P c e) * y.2.1 -
            zDel ν μ P * clampR R y.1 + zGam a P) =
          zEps1 a P c e * (x.2.2.2 - y.2.2.2) + (zEpsN ν a P c e - zEps1 a P c e) *
            (x.2.1 - y.2.1) - zDel ν μ P * (clampR R x.1 - clampR R y.1) := by ring
      rw [e1]
      have hE : 0 ≤ exp (2 * R) * (R + 1) * δx := by positivity
      rw [abs_le] at p1 pN1 pδ ⊢
      constructor <;> nlinarith
  · intro η
    have h0 : clampR R 0 = 0 := clampR_of_abs_le (by simpa using hR)
    have e : zoneField ν a P μ c Z R η 0 = (0, 0, 0, zGam a P) := by
      simp only [zoneField, zRhsF, zRhsD, Prod.fst_zero, Prod.snd_zero, h0]
      simp
    rw [e]
    simp [Prod.norm_def]

/-- Projections of a curve in `ℝ⁴`. -/
lemma hasDerivAt_comp4 {α : ℝ → ℝ × ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ × ℝ} {t : ℝ}
    (h : HasDerivAt α v t) :
    HasDerivAt (fun t => (α t).1) v.1 t ∧ HasDerivAt (fun t => (α t).2.1) v.2.1 t ∧
      HasDerivAt (fun t => (α t).2.2.1) v.2.2.1 t ∧ HasDerivAt (fun t => (α t).2.2.2) v.2.2.2 t := by
  have h1 : HasDerivAt (fun t => (α t).1) v.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (α t).2) v.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t h
  have h21 : HasDerivAt (fun t => (α t).2.1) v.2.1 t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2)).comp_hasDerivAt t h2
    exact this
  have h22 : HasDerivAt (fun t => (α t).2.2) v.2.2 t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2)).comp_hasDerivAt t h2
    exact this
  have h221 : HasDerivAt (fun t => (α t).2.2.1) v.2.2.1 t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2.2)).comp_hasDerivAt t h22
    exact this
  have h222 : HasDerivAt (fun t => (α t).2.2.2) v.2.2.2 t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2.2)).comp_hasDerivAt t h22
    exact this
  exact ⟨h1, h21, h221, h222⟩

/-! ### Numerical facts -/

lemma exp_two_log {lam : ℝ} (h : 0 < lam) : exp (2 * log lam) = lam ^ 2 := by
  rw [show 2 * log lam = log lam + log lam by ring, exp_add, exp_log h]; ring

lemma exp_tenth_le : exp (1 / 10) ≤ 10 / 9 := by
  have h1 := add_one_le_exp (-(1 / 10 : ℝ))
  have h2 : exp (1 / 10) * exp (-(1 / 10)) = 1 := by rw [← exp_add]; norm_num
  have h3 := exp_pos (1 / 10 : ℝ)
  nlinarith

lemma exp_neg_tenth_ge : 9 / 10 ≤ exp (-(1 / 10)) := by
  have := add_one_le_exp (-(1 / 10 : ℝ)); linarith

lemma abs_two_log_le {lam : ℝ} (h1 : 9 / 10 ≤ lam) (h2 : lam ≤ 11 / 10) :
    |2 * log lam| ≤ 1 / 4 := by
  have hl : 0 < lam := by linarith
  have u1 := Real.log_le_sub_one_of_pos hl
  have u2 := Real.one_sub_inv_le_log_of_pos hl
  have u3 : lam⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ hl (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

/-- Near `2 log λ`, `7/10 ≤ e^x ≤ 27/20`. -/
lemma exp_bounds_of_near {lam x : ℝ} (h1 : 9 / 10 ≤ lam) (h2 : lam ≤ 11 / 10)
    (hx : |x - 2 * log lam| ≤ 1 / 10) : 7 / 10 ≤ exp x ∧ exp x ≤ 27 / 20 := by
  have hl : 0 < lam := by linarith
  have e : exp x = exp (x - 2 * log lam) * lam ^ 2 := by
    rw [← exp_two_log hl, ← exp_add]; ring_nf
  rw [abs_le] at hx
  have hu : exp (x - 2 * log lam) ≤ 10 / 9 :=
    (exp_le_exp.mpr hx.2).trans exp_tenth_le
  have hd : 9 / 10 ≤ exp (x - 2 * log lam) :=
    exp_neg_tenth_ge.trans (exp_le_exp.mpr (by linarith))
  have hl2 : 81 / 100 ≤ lam ^ 2 := by nlinarith
  have hl3 : lam ^ 2 ≤ 121 / 100 := by nlinarith
  rw [e]
  constructor <;> nlinarith

lemma innerF_one_ge : 1 / 4 ≤ innerF 1 := by
  unfold innerF
  have := Real.exp_neg_one_lt_d9
  norm_num at this ⊢
  linarith

lemma innerF_ge_sixth {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) : v ^ 2 / 6 ≤ innerF v := by
  have h := innerF_ge h0
  have he : 1 / 3 ≤ exp (-v) := by
    have h2 : exp (-1) ≤ exp (-v) := exp_le_exp.mpr (by linarith)
    have h3 := Real.exp_neg_one_gt_d9
    norm_num at h3
    linarith
  have : v ^ 2 / 6 ≤ v ^ 2 * exp (-v) / 2 := by nlinarith [sq_nonneg v]
  linarith

lemma innerF_le_one {v : ℝ} (hv : 0 ≤ v) : innerF v ≤ 1 :=
  (innerF_lt_one (by linarith)).le

/-- `v|w| ≤ 40 Z e F(v)` when `w² ≤ (3/2) e F(v)` and `0 < v ≤ 4Z`. -/
lemma f_mul_abs_fd_le {v w e Z : ℝ} (hv : 0 < v) (hvZ : v ≤ 4 * Z) (hZ : 1 ≤ Z) (he : 7 / 10 ≤ e)
    (hw : w ^ 2 ≤ 3 / 2 * (e * innerF v)) (hw' : |w| ≤ 3 / 2) :
    v * |w| ≤ 40 * Z * (e * innerF v) := by
  have hF0 : 0 < innerF v := innerF_pos hv
  have he0 : 0 < e := by linarith
  have hpos : 0 ≤ 40 * Z * (e * innerF v) := by positivity
  rcases le_total v 1 with h1 | h1
  · have hF := innerF_ge_sixth hv.le h1
    have hsq : (v * |w|) ^ 2 ≤ 9 * e * innerF v ^ 2 := by
      rw [mul_pow, sq_abs]
      calc v ^ 2 * w ^ 2 ≤ (6 * innerF v) * (3 / 2 * (e * innerF v)) :=
            mul_le_mul (by linarith) hw (sq_nonneg _) (by positivity)
        _ = 9 * e * innerF v ^ 2 := by ring
    have hR : 9 * e * innerF v ^ 2 ≤ (40 * Z * (e * innerF v)) ^ 2 := by
      have h9 : 9 ≤ 1600 * Z ^ 2 * e := by nlinarith
      have hF2 : 0 ≤ e * innerF v ^ 2 := by positivity
      calc 9 * e * innerF v ^ 2 = 9 * (e * innerF v ^ 2) := by ring
        _ ≤ (1600 * Z ^ 2 * e) * (e * innerF v ^ 2) := mul_le_mul_of_nonneg_right h9 hF2
        _ = (40 * Z * (e * innerF v)) ^ 2 := by ring
    have := abs_le_of_sq_le_sq (hsq.trans hR) hpos
    exact (le_abs_self _).trans this
  · have hF := innerF_monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (by linarith)) h1
    have h2 := innerF_one_ge
    have h3 : v * |w| ≤ 4 * Z * (3 / 2) := mul_le_mul hvZ hw' (abs_nonneg _) (by linarith)
    have h4 : 7 / 10 * (1 / 4) ≤ e * innerF v := mul_le_mul he (h2.trans hF) (by norm_num) he0.le
    nlinarith

/-- The energy identity `E' = 2ε_ν f'² - 2δ_μ f f' - d' e^d F(f)`. -/
lemma hasDerivAt_zoneE {ν a P μ c η : ℝ} {f f' d d' : ℝ → ℝ}
    (hf : HasDerivAt f (f' η) η) (hf' : HasDerivAt f' (zRhsF ν a P μ c η (f η) (f' η) (d η)) η)
    (hd : HasDerivAt d (d' η) η) :
    HasDerivAt (fun t => f' t ^ 2 - exp (d t) * innerF (f t))
      (2 * zEpsN ν a P c η * f' η ^ 2 - 2 * zDel ν μ P * f η * f' η -
        d' η * (exp (d η) * innerF (f η))) η := by
  have h1 : HasDerivAt (fun t => f' t ^ 2) (2 * f' η * zRhsF ν a P μ c η (f η) (f' η) (d η)) η := by
    have := hf'.pow 2
    convert this using 1
    norm_num
  have h2 := hd.exp
  have h3 := (hasDerivAt_innerF (f η)).comp η hf
  have h4 := h1.fun_sub (h2.fun_mul h3)
  refine h4.congr_deriv ?_
  simp only [zRhsF, Function.comp]
  rw [exp_sub, exp_neg]
  field_simp
  ring

/-! ### The regime -/

/-- Hypotheses of Lemma `zonev3:nonlinear`, with explicit thresholds. Here `A = ϑ(λ(Z - s))`,
`κ = u₊ - λ√F(A)/A`, `ε = aZ²/P`, and `c` is the centre of `ξ(η) = 1 + (η - c)/P`. -/
structure ZoneHyp (ν a P μ c Z s lam C₀ u p : ℝ) : Prop where
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  ha : 1 ≤ a
  hZ : 10 ≤ Z
  hc : |c| ≤ Z
  hs : |s| ≤ 1
  hlam1 : 9 / 10 ≤ lam
  hlam2 : lam ≤ 11 / 10
  hZP : 10 * Z ≤ P
  hμ1 : 0 ≤ μ
  hμ2 : μ ≤ 1
  hC₀ : 0 ≤ C₀
  hAZ : zA lam Z s * Z ≤ 1 / P
  hκ : |u - lam * √(innerF (zA lam Z s)) / zA lam Z s| ≤ C₀ * (zA lam Z s + a / P)
  hp : |p| ≤ C₀ / P
  hε : (C₀ + 13) * zEps a P Z ≤ 1 / 1000

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

lemma P_ge (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 100 ≤ P := by linarith [H.hZ, H.hZP]

lemma P_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < P := by linarith [H.P_ge]

lemma Z_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < Z := by linarith [H.hZ]

lemma lam_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < lam := by linarith [H.hlam1]

lemma nu_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < ν := by linarith [H.hν1]

lemma rho_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < a / P :=
  div_pos (by linarith [H.ha]) H.P_pos

lemma eps_eq (_H : ZoneHyp ν a P μ c Z s lam C₀ u p) : zEps a P Z = a / P * Z ^ 2 := by
  unfold zEps; ring

lemma eps_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < zEps a P Z := by
  rw [H.eps_eq]; exact mul_pos H.rho_pos (by have := H.Z_pos; positivity)

lemma inv_P_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 1 / P ≤ a / P :=
  div_le_div_of_nonneg_right H.ha H.P_pos.le

lemma rho_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : a / P * 100 ≤ zEps a P Z := by
  rw [H.eps_eq]
  have : (100 : ℝ) ≤ Z ^ 2 := by nlinarith [H.hZ]
  exact mul_le_mul_of_nonneg_left this H.rho_pos.le

lemma C₀rho_small (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    (C₀ + 13) * (a / P) ≤ 1 / 100000 := by
  have h1 := H.rho_le
  have h2 := H.hε
  have h3 : 0 ≤ C₀ + 13 := by linarith [H.hC₀]
  have h4 : (C₀ + 13) * (a / P * 100) ≤ (C₀ + 13) * zEps a P Z := mul_le_mul_of_nonneg_left h1 h3
  nlinarith

lemma Z_div_P (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : Z / P ≤ 1 / 10 := by
  rw [div_le_iff₀ H.P_pos]; linarith [H.hZP]

lemma A_pos (_H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < zA lam Z s := innerTheta_pos _

lemma A_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : zA lam Z s ≤ a / P / 10 := by
  have h1 := H.hAZ
  have h2 := H.inv_P_le
  have hA := H.A_pos.le
  have h3 : zA lam Z s * 10 ≤ zA lam Z s * Z := mul_le_mul_of_nonneg_left H.hZ hA
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10)]
  linarith

lemma xi_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    4 / 5 ≤ zXi P c η ∧ zXi P c η ≤ 6 / 5 := by
  unfold zXi
  have hc := abs_le.mp H.hc
  have hP := H.P_pos
  have h2 : |(η - c) / P| ≤ 1 / 5 := by
    rw [abs_div, abs_of_pos hP, div_le_iff₀ hP, abs_le]
    constructor <;> linarith [hη.1, hη.2, hc.1, hc.2, H.hZP]
  rw [abs_le] at h2
  constructor <;> linarith [h2.1, h2.2]

lemma eps1_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ zEps1 a P c η ∧ zEps1 a P c η ≤ 6 / 5 * (a / P) := by
  have e : zEps1 a P c η = a / P * zXi P c η := by unfold zEps1; ring
  rw [e]
  obtain ⟨h1, h2⟩ := H.xi_bounds hη
  have hρ := H.rho_pos
  constructor
  · exact mul_nonneg hρ.le (by linarith)
  · calc a / P * zXi P c η ≤ a / P * (6 / 5) := mul_le_mul_of_nonneg_left h2 hρ.le
      _ = 6 / 5 * (a / P) := by ring

lemma epsN_eq (H : ZoneHyp ν a P μ c Z s lam C₀ u p) (η : ℝ) :
    zEpsN ν a P c η = zEps1 a P c η / ν := by
  have := H.nu_pos; have := H.P_pos
  unfold zEpsN zEps1; field_simp

lemma epsN_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ zEpsN ν a P c η ∧ zEpsN ν a P c η ≤ 3 * (a / P) := by
  rw [H.epsN_eq]
  obtain ⟨h1, h2⟩ := H.eps1_bounds hη
  have hν := H.nu_pos
  have hρ := H.rho_pos
  constructor
  · exact div_nonneg h1 hν.le
  · rw [div_le_iff₀ hν]; nlinarith [H.hν1]

lemma epsN_sub_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {η : ℝ} (hη : η ∈ Icc (-Z) Z) :
    0 ≤ zEpsN ν a P c η - zEps1 a P c η ∧ zEpsN ν a P c η - zEps1 a P c η ≤ 2 * (a / P) := by
  rw [H.epsN_eq]
  obtain ⟨h1, h2⟩ := H.eps1_bounds hη
  have hν := H.nu_pos
  have e : zEps1 a P c η / ν - zEps1 a P c η = zEps1 a P c η * ((1 - ν) / ν) := by
    field_simp
  rw [e]
  have hq0 : 0 ≤ (1 - ν) / ν := div_nonneg (by linarith [H.hν2]) hν.le
  have hq1 : (1 - ν) / ν ≤ 1 := by rw [div_le_one hν]; linarith [H.hν1]
  constructor
  · exact mul_nonneg h1 hq0
  · calc zEps1 a P c η * ((1 - ν) / ν) ≤ zEps1 a P c η * 1 := mul_le_mul_of_nonneg_left hq1 h1
      _ ≤ 2 * (a / P) := by have := H.rho_pos; linarith

lemma del_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    0 ≤ zDel ν μ P ∧ zDel ν μ P ≤ 2 / P ^ 2 := by
  unfold zDel
  have hν := H.nu_pos
  have hP := H.P_pos
  constructor
  · exact div_nonneg H.hμ1 (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : μ * P ^ 2 ≤ 1 * P ^ 2 := mul_le_mul_of_nonneg_right H.hμ2 (by positivity)
    have h2 : 1 * P ^ 2 ≤ 2 * (ν * P ^ 2) := by nlinarith [H.hν1]
    linarith

lemma del_Z (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : zDel ν μ P * Z ≤ a / P / 5 := by
  obtain ⟨_, h1⟩ := H.del_bounds
  have hP := H.P_pos
  have hZP := H.Z_div_P
  have hiP := H.inv_P_le
  calc zDel ν μ P * Z ≤ 2 / P ^ 2 * Z := mul_le_mul_of_nonneg_right h1 H.Z_pos.le
    _ = 2 * (Z / P) * (1 / P) := by field_simp
    _ ≤ 2 * (1 / 10) * (a / P) :=
        mul_le_mul (by linarith) hiP (by positivity) (by norm_num)
    _ = a / P / 5 := by ring

lemma gam_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    0 ≤ zGam a P ∧ zGam a P ≤ a / P / 50 := by
  have hP := H.P_pos
  have hρ := H.rho_pos
  have e : zGam a P = a / P * (2 / P) := by unfold zGam; field_simp
  rw [e]
  have h2 : 2 / P ≤ 1 / 50 := by rw [div_le_div_iff₀ hP (by norm_num)]; linarith [H.P_ge]
  constructor
  · positivity
  · calc a / P * (2 / P) ≤ a / P * (1 / 50) := mul_le_mul_of_nonneg_left h2 hρ.le
      _ = a / P / 50 := by ring

lemma A_le_one (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : zA lam Z s ≤ 1 := by
  have := H.A_le; have := H.C₀rho_small; have := H.hC₀; have := H.rho_pos
  nlinarith

lemma sqrtF_A (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    2 / 5 * zA lam Z s ≤ √(innerF (zA lam Z s)) ∧ √(innerF (zA lam Z s)) ≤ zA lam Z s := by
  have hA := H.A_pos
  have hA1 := H.A_le_one
  constructor
  · have hF := innerF_ge_sixth hA.le hA1
    rw [Real.le_sqrt (by positivity) (innerF_pos hA).le]
    nlinarith
  · have h1 := sqrt_innerF_le hA.le
    have h2 : (1 : ℝ) ≤ √2 := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : zA lam Z s / √2 ≤ zA lam Z s := div_le_self hA.le h2
    linarith

lemma kappa_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    |u - lam * √(innerF (zA lam Z s)) / zA lam Z s| ≤ 2 * C₀ * (a / P) := by
  have hA := H.A_le
  have hρ := H.rho_pos
  calc _ ≤ C₀ * (zA lam Z s + a / P) := H.hκ
    _ ≤ C₀ * (2 * (a / P)) := mul_le_mul_of_nonneg_left (by linarith) H.hC₀
    _ = 2 * C₀ * (a / P) := by ring

lemma kappa_small (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    |u - lam * √(innerF (zA lam Z s)) / zA lam Z s| ≤ 1 / 1000 := by
  have h1 := H.kappa_le
  have h2 := H.C₀rho_small
  have h3 := H.rho_pos
  nlinarith

lemma uA_eq (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    u * zA lam Z s = lam * √(innerF (zA lam Z s)) +
      (u - lam * √(innerF (zA lam Z s)) / zA lam Z s) * zA lam Z s := by
  have := H.A_pos
  field_simp
  ring

lemma uA_bounds (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    0 < u * zA lam Z s ∧ u * zA lam Z s ≤ 3 * zA lam Z s := by
  have hA := H.A_pos
  obtain ⟨hS1, hS2⟩ := H.sqrtF_A
  have hκ := abs_le.mp H.kappa_small
  rw [H.uA_eq]
  set κ := u - lam * √(innerF (zA lam Z s)) / zA lam Z s
  have hl1 := H.hlam1
  have hl2 := H.hlam2
  have h1 : 9 / 10 * (2 / 5 * zA lam Z s) ≤ lam * √(innerF (zA lam Z s)) :=
    mul_le_mul hl1 hS1 (by positivity) (by linarith)
  have h2 : lam * √(innerF (zA lam Z s)) ≤ 11 / 10 * zA lam Z s :=
    mul_le_mul hl2 hS2 (Real.sqrt_nonneg _) (by norm_num)
  have h3 : -(1 / 1000) * zA lam Z s ≤ κ * zA lam Z s :=
    mul_le_mul_of_nonneg_right hκ.1 hA.le
  have h4 : κ * zA lam Z s ≤ 1 / 1000 * zA lam Z s :=
    mul_le_mul_of_nonneg_right hκ.2 hA.le
  constructor <;> linarith

lemma u_pos (H : ZoneHyp ν a P μ c Z s lam C₀ u p) : 0 < u :=
  pos_of_mul_pos_left H.uA_bounds.1 H.A_pos.le

lemma d'Z_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    |p - u * zA lam Z s| ≤ (C₀ + 1) * (a / P) := by
  obtain ⟨h1, h2⟩ := H.uA_bounds
  have hA := H.A_le
  have hp : |p| ≤ C₀ * (a / P) := by
    calc |p| ≤ C₀ / P := H.hp
      _ = C₀ * (1 / P) := by ring
      _ ≤ C₀ * (a / P) := mul_le_mul_of_nonneg_left H.inv_P_le H.hC₀
  have hρ := H.rho_pos
  calc |p - u * zA lam Z s| ≤ |p| + |u * zA lam Z s| := abs_sub _ _
    _ ≤ C₀ * (a / P) + a / P := by rw [abs_of_pos h1]; linarith
    _ = (C₀ + 1) * (a / P) := by ring

lemma EZ_le (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    |(u * zA lam Z s) ^ 2 - lam ^ 2 * innerF (zA lam Z s)| ≤
      15 * C₀ * (a / P) * (lam ^ 2 * innerF (zA lam Z s)) := by
  have hA := H.A_pos
  obtain ⟨hS1, hS2⟩ := H.sqrtF_A
  have hF0 : 0 < innerF (zA lam Z s) := innerF_pos hA
  have hS2' : √(innerF (zA lam Z s)) ^ 2 = innerF (zA lam Z s) := Real.sq_sqrt hF0.le
  have hκ := H.kappa_le
  have hκs := H.kappa_small
  have huA := H.uA_eq
  set A := zA lam Z s
  set S := √(innerF A)
  set F := innerF A
  set κ := u - lam * S / A
  have hl1 := H.hlam1
  have hl2 := H.hlam2
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have e : (u * A) ^ 2 - lam ^ 2 * F = κ * (2 * lam * A * S + κ * A ^ 2) := by
    rw [huA, ← hS2']; ring
  rw [e, abs_mul]
  have hAS : A * S ≤ 5 / 2 * F := by rw [← hS2']; nlinarith
  have hA2 : A ^ 2 ≤ 25 / 4 * F := by rw [← hS2']; nlinarith
  have h1 : |2 * lam * A * S + κ * A ^ 2| ≤ 6 * F := by
    have h := abs_add_le (2 * lam * A * S) (κ * A ^ 2)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * lam * A * S), abs_mul,
      abs_of_nonneg (sq_nonneg A)] at h
    have h5 : 2 * lam * A * S ≤ 2 * (11 / 10) * (5 / 2 * F) := by
      have : 2 * lam * A * S = 2 * lam * (A * S) := by ring
      rw [this]
      exact mul_le_mul (by linarith) hAS (by positivity) (by norm_num)
    have h6 : |κ| * A ^ 2 ≤ 1 / 1000 * (25 / 4 * F) :=
      mul_le_mul hκs hA2 (sq_nonneg _) (by norm_num)
    linarith
  have hC := H.hC₀
  have hρ := H.rho_pos
  calc |κ| * |2 * lam * A * S + κ * A ^ 2| ≤ (2 * C₀ * (a / P)) * (6 * F) :=
        mul_le_mul hκ h1 (abs_nonneg _) (by positivity)
    _ = 12 * C₀ * (a / P) * F := by ring
    _ ≤ 15 * C₀ * (a / P) * (lam ^ 2 * F) := by
        have hl : 81 / 100 ≤ lam ^ 2 := by nlinarith
        have hlam : 12 * F ≤ 15 * (lam ^ 2 * F) := by
          have := mul_le_mul_of_nonneg_right hl hF0.le
          linarith
        have h0 : 0 ≤ C₀ * (a / P) := by positivity
        nlinarith

end ZoneHyp

/-! ### The bootstrap step -/

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

set_option maxHeartbeats 2000000 in
/-- **The bootstrap step.** Under the weak conditions on `[η₁, Z]` (`f > 0`, `|d - 2 log λ| < 1/10`,
`|d'| < 1`, `|E| < e^d F(f)/2`), the strong estimates hold there. -/
theorem estimates (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {η₁ : ℝ} (hη₁ : -Z ≤ η₁)
    {f f' d d' : ℝ → ℝ} (hsol : ZoneSol ν a P μ c (Icc η₁ Z) f f' d d')
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s)
    (hW : ∀ t ∈ Icc η₁ Z, 0 < f t ∧ |d t - 2 * log lam| < 1 / 10 ∧ |d' t| < 1 ∧
      |f' t ^ 2 - exp (d t) * innerF (f t)| < exp (d t) * innerF (f t) / 2) :
    ∀ t ∈ Icc η₁ Z, f' t < 0 ∧ zA lam Z s ≤ f t ∧ f t ≤ zA lam Z s + 3 * Z ∧
      |d t - 2 * log lam| ≤ 2 * (C₀ + 13) * zEps a P Z ∧
      |d' t| ≤ (C₀ + 13) * zEps a P Z / Z ∧
      |f' t ^ 2 - exp (d t) * innerF (f t)| ≤
        25 * (C₀ + 4) * zEps a P Z * (exp (d t) * innerF (f t)) := by
  -- collect the regime facts, then forget the parameters' definitions
  have hρ0 := H.rho_pos
  have hZ0 := H.Z_pos
  have hZ1 : 1 ≤ Z := by linarith [H.hZ]
  have hA0 := H.A_pos
  have hAle := H.A_le
  have hA1 := H.A_le_one
  have hC₀ := H.hC₀
  have hsmall := H.hε
  have hCρ := H.C₀rho_small
  have hερ := H.eps_eq
  have huA := H.uA_bounds
  have hd'Z := H.d'Z_le
  have hEZ0 := H.EZ_le
  obtain ⟨hδ0, hδ1⟩ := H.del_bounds
  have hδZ := H.del_Z
  obtain ⟨hγ0, hγ1⟩ := H.gam_bounds
  have hlam0 := H.lam_pos
  have hlam1 := H.hlam1
  have hlam2 := H.hlam2
  have he1 : ∀ t ∈ Icc (-Z) Z, 0 ≤ zEps1 a P c t ∧ zEps1 a P c t ≤ 6 / 5 * (a / P) :=
    fun t ht => H.eps1_bounds ht
  have heN : ∀ t ∈ Icc (-Z) Z, 0 ≤ zEpsN ν a P c t ∧ zEpsN ν a P c t ≤ 3 * (a / P) :=
    fun t ht => H.epsN_bounds ht
  have heN1 : ∀ t ∈ Icc (-Z) Z, 0 ≤ zEpsN ν a P c t - zEps1 a P c t ∧
      zEpsN ν a P c t - zEps1 a P c t ≤ 2 * (a / P) := fun t ht => H.epsN_sub_bounds ht
  clear H
  generalize hρdef : a / P = ρ at *
  generalize hAdef : zA lam Z s = A at *
  generalize hεdef : zEps a P Z = ε at *
  have hsubI : ∀ t ∈ Icc η₁ Z, t ∈ Icc (-Z) Z := fun t ht => ⟨hη₁.trans ht.1, ht.2⟩
  have hFpos : ∀ t ∈ Icc η₁ Z, 0 < innerF (f t) := fun t ht => innerF_pos (hW t ht).1
  have hFle : ∀ t ∈ Icc η₁ Z, innerF (f t) ≤ 1 := fun t ht => innerF_le_one (hW t ht).1.le
  have hed : ∀ t ∈ Icc η₁ Z, 7 / 10 ≤ exp (d t) ∧ exp (d t) ≤ 27 / 20 := fun t ht =>
    exp_bounds_of_near hlam1 hlam2 (hW t ht).2.1.le
  have hGpos : ∀ t ∈ Icc η₁ Z, 0 < exp (d t) * innerF (f t) := fun t ht =>
    mul_pos (exp_pos _) (hFpos t ht)
  have hf'sq : ∀ t ∈ Icc η₁ Z, exp (d t) * innerF (f t) / 2 < f' t ^ 2 ∧
      f' t ^ 2 < 3 / 2 * (exp (d t) * innerF (f t)) := by
    intro t ht
    have := abs_lt.mp (hW t ht).2.2.2
    constructor <;> linarith [this.1, this.2]
  -- Step 1: `f' < 0`
  have hcf' : ContinuousOn f' (Icc η₁ Z) := fun t ht =>
    (hsol t ht).2.1.continuousAt.continuousWithinAt
  have hneg : ∀ t ∈ Icc η₁ Z, f' t < 0 := by
    refine neg_of_ne_zero hcf' ?_ ?_
    · rw [hf'0]; linarith [huA.1]
    · intro t ht h0
      have h1 := (hf'sq t ht).1
      rw [h0] at h1
      have := hGpos t ht
      norm_num at h1
      linarith
  -- Step 2: `|f'| ≤ 3/2`
  have hf'b : ∀ t ∈ Icc η₁ Z, |f' t| ≤ 3 / 2 := by
    intro t ht
    have h1 := (hf'sq t ht).2
    have h4 : exp (d t) * innerF (f t) ≤ 27 / 20 := by
      calc exp (d t) * innerF (f t) ≤ 27 / 20 * 1 :=
            mul_le_mul (hed t ht).2 (hFle t ht) (hFpos t ht).le (by norm_num)
        _ = 27 / 20 := by ring
    exact abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  -- Step 3: `A ≤ f ≤ A + 3Z`
  have hfmono : ∀ t ∈ Icc η₁ Z, ∀ t' ∈ Icc t Z, f t' ≤ f t := fun t ht t' ht' =>
    le_of_hasDerivAt_nonpos (fun v hv => (hsol v hv).1) (fun v hv => (hneg v hv).le)
      ht.1 ht'.1 ht'.2
  have hfA : ∀ t ∈ Icc η₁ Z, A ≤ f t := fun t ht => by
    have := hfmono t ht Z ⟨ht.2, le_rfl⟩; rwa [hf0] at this
  have hfup : ∀ t ∈ Icc η₁ Z, f t ≤ A + 3 * Z := by
    intro t ht
    have h := abs_sub_le_of_hasDerivAt ht.2 (fun v hv => (hsol v ⟨ht.1.trans hv.1, hv.2⟩).1)
      (fun v hv => hf'b v ⟨ht.1.trans hv.1, hv.2⟩)
    rw [hf0] at h
    have := (abs_le.mp h).1
    linarith [hη₁, ht.1]
  have hf4 : ∀ t ∈ Icc η₁ Z, f t ≤ 4 * Z := fun t ht => by linarith [hfup t ht]
  -- Step 4: `|d''| ≤ 6ρ`
  have hd''b : ∀ t ∈ Icc η₁ Z, |zRhsD ν a P μ c t (f t) (f' t) (d' t)| ≤ 6 * ρ := by
    intro t ht
    obtain ⟨e1a, e1b⟩ := he1 t (hsubI t ht)
    obtain ⟨eNa, eNb⟩ := heN1 t (hsubI t ht)
    have hd'1 := (hW t ht).2.2.1.le
    have hf'1 := hf'b t ht
    have hfnn : 0 ≤ f t := (hW t ht).1.le
    have p1 : |zEps1 a P c t * d' t| ≤ 6 / 5 * ρ := by
      rw [abs_mul, abs_of_nonneg e1a]
      calc zEps1 a P c t * |d' t| ≤ 6 / 5 * ρ * 1 :=
            mul_le_mul e1b hd'1 (abs_nonneg _) (by positivity)
        _ = 6 / 5 * ρ := by ring
    have p2 : |(zEpsN ν a P c t - zEps1 a P c t) * f' t| ≤ 3 * ρ := by
      rw [abs_mul, abs_of_nonneg eNa]
      calc (zEpsN ν a P c t - zEps1 a P c t) * |f' t| ≤ 2 * ρ * (3 / 2) :=
            mul_le_mul eNb hf'1 (abs_nonneg _) (by positivity)
        _ = 3 * ρ := by ring
    have p3 : zDel ν μ P * f t ≤ 4 / 5 * ρ := by
      calc zDel ν μ P * f t ≤ zDel ν μ P * (4 * Z) := mul_le_mul_of_nonneg_left (hf4 t ht) hδ0
        _ = 4 * (zDel ν μ P * Z) := by ring
        _ ≤ 4 * (ρ / 5) := by linarith
        _ = 4 / 5 * ρ := by ring
    have p3' : 0 ≤ zDel ν μ P * f t := mul_nonneg hδ0 hfnn
    unfold zRhsD
    rw [abs_le] at p1 p2 ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
  -- Step 5: `|d'| ≤ (C₀ + 13) ρ Z`
  have hd'b : ∀ t ∈ Icc η₁ Z, |d' t| ≤ (C₀ + 13) * ρ * Z := by
    intro t ht
    have h := abs_sub_le_of_hasDerivAt ht.2
      (fun v hv => (hsol v ⟨ht.1.trans hv.1, hv.2⟩).2.2.2)
      (fun v hv => hd''b v ⟨ht.1.trans hv.1, hv.2⟩)
    rw [hd'0] at h
    have h2 : |d' t| ≤ |p - u * A| + |p - u * A - d' t| := by
      have := abs_sub (p - u * A) (p - u * A - d' t)
      rwa [show p - u * A - (p - u * A - d' t) = d' t by ring] at this
    have h3 : 6 * ρ * (Z - t) ≤ 6 * ρ * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith [hη₁, ht.1]) (by positivity)
    have h4 : (C₀ + 1) * ρ * 1 ≤ (C₀ + 1) * ρ * Z :=
      mul_le_mul_of_nonneg_left hZ1 (by positivity)
    linarith
  -- Step 6: `|d - 2 log λ| ≤ 2(C₀ + 13) ρ Z²`
  have hDb : ∀ t ∈ Icc η₁ Z, |d t - 2 * log lam| ≤ 2 * (C₀ + 13) * ρ * Z ^ 2 := by
    intro t ht
    have h := abs_sub_le_of_hasDerivAt ht.2
      (fun v hv => (hsol v ⟨ht.1.trans hv.1, hv.2⟩).2.2.1)
      (fun v hv => hd'b v ⟨ht.1.trans hv.1, hv.2⟩)
    rw [hd0, abs_sub_comm] at h
    have h3 : (C₀ + 13) * ρ * Z * (Z - t) ≤ (C₀ + 13) * ρ * Z * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith [hη₁, ht.1]) (by positivity)
    linarith
  have hkε : 2 * (C₀ + 13) * ρ * Z ^ 2 = 2 * ((C₀ + 13) * ε) := by rw [hερ]; ring
  -- Step 7: the derivative of the energy
  have hE'b : ∀ t ∈ Icc η₁ Z, |2 * zEpsN ν a P c t * f' t ^ 2 - 2 * zDel ν μ P * f t * f' t -
      d' t * (exp (d t) * innerF (f t))| ≤ (C₀ + 38) * ρ * Z * (exp (d t) * innerF (f t)) := by
    intro t ht
    have hG := hGpos t ht
    obtain ⟨eNa, eNb⟩ := heN t (hsubI t ht)
    have hsq := (hf'sq t ht).2
    have hff' := f_mul_abs_fd_le (hW t ht).1 (hf4 t ht) hZ1 (hed t ht).1 hsq.le (hf'b t ht)
    have p1 : |2 * zEpsN ν a P c t * f' t ^ 2| ≤ 9 * ρ * (exp (d t) * innerF (f t)) := by
      rw [abs_of_nonneg (by positivity)]
      calc 2 * zEpsN ν a P c t * f' t ^ 2 ≤ (2 * (3 * ρ)) * (3 / 2 * (exp (d t) * innerF (f t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left eNb (by norm_num)) hsq.le (sq_nonneg _)
              (by positivity)
        _ = 9 * ρ * (exp (d t) * innerF (f t)) := by ring
    have p2 : |2 * zDel ν μ P * f t * f' t| ≤ 16 * ρ * (exp (d t) * innerF (f t)) := by
      rw [show 2 * zDel ν μ P * f t * f' t = 2 * zDel ν μ P * (f t * f' t) by ring, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * zDel ν μ P), abs_mul,
        abs_of_nonneg (hW t ht).1.le]
      calc 2 * zDel ν μ P * (f t * |f' t|) ≤ 2 * zDel ν μ P * (40 * Z * (exp (d t) * innerF (f t))) :=
            mul_le_mul_of_nonneg_left hff' (by positivity)
        _ = 80 * (zDel ν μ P * Z) * (exp (d t) * innerF (f t)) := by ring
        _ ≤ 80 * (ρ / 5) * (exp (d t) * innerF (f t)) :=
            mul_le_mul_of_nonneg_right (by linarith) hG.le
        _ = 16 * ρ * (exp (d t) * innerF (f t)) := by ring
    have p3 : |d' t * (exp (d t) * innerF (f t))| ≤ (C₀ + 13) * ρ * Z * (exp (d t) * innerF (f t)) := by
      rw [abs_mul, abs_of_pos hG]; exact mul_le_mul_of_nonneg_right (hd'b t ht) hG.le
    have p4 : 25 * ρ * (exp (d t) * innerF (f t)) ≤ 25 * ρ * Z * (exp (d t) * innerF (f t)) := by
      have : 25 * ρ * 1 ≤ 25 * ρ * Z := mul_le_mul_of_nonneg_left hZ1 (by positivity)
      nlinarith
    rw [abs_le] at p1 p2 p3 ⊢
    constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2]
  -- Step 8: comparison of `e^d F(f)` along `[η, Z]`
  have hratio : ∀ η ∈ Icc η₁ Z, ∀ t ∈ Icc η Z,
      exp (d t) * innerF (f t) ≤ 6 / 5 * (exp (d η) * innerF (f η)) := by
    intro η hη t ht
    have htI : t ∈ Icc η₁ Z := ⟨hη.1.trans ht.1, ht.2⟩
    have hF : innerF (f t) ≤ innerF (f η) :=
      innerF_monotoneOn (mem_Ici.mpr (hW t htI).1.le) (mem_Ici.mpr (hW η hη).1.le)
        (hfmono η hη t ht)
    have hD1 := abs_le.mp (hDb t htI)
    have hD2 := abs_le.mp (hDb η hη)
    have hdd : d t - d η ≤ 1 / 10 := by linarith
    have he : exp (d t) ≤ 10 / 9 * exp (d η) := by
      have e : exp (d t) = exp (d t - d η) * exp (d η) := by rw [← exp_add]; ring_nf
      rw [e]
      exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr hdd).trans exp_tenth_le) (exp_pos _).le
    have hG := hGpos η hη
    calc exp (d t) * innerF (f t) ≤ (10 / 9 * exp (d η)) * innerF (f η) :=
          mul_le_mul he hF (hFpos t htI).le (by positivity)
      _ ≤ 6 / 5 * (exp (d η) * innerF (f η)) := by nlinarith
  -- Step 9: the energy estimate
  have hEb : ∀ η ∈ Icc η₁ Z, |f' η ^ 2 - exp (d η) * innerF (f η)| ≤
      25 * (C₀ + 4) * ε * (exp (d η) * innerF (f η)) := by
    intro η hη
    have hG := hGpos η hη
    have hder : ∀ t ∈ Icc η Z, HasDerivAt (fun t => f' t ^ 2 - exp (d t) * innerF (f t))
        (2 * zEpsN ν a P c t * f' t ^ 2 - 2 * zDel ν μ P * f t * f' t -
          d' t * (exp (d t) * innerF (f t))) t := by
      intro t ht
      have htI : t ∈ Icc η₁ Z := ⟨hη.1.trans ht.1, ht.2⟩
      exact hasDerivAt_zoneE (hsol t htI).1 (hsol t htI).2.1 (hsol t htI).2.2.1
    have hbd : ∀ t ∈ Icc η Z, |2 * zEpsN ν a P c t * f' t ^ 2 - 2 * zDel ν μ P * f t * f' t -
        d' t * (exp (d t) * innerF (f t))| ≤
          (C₀ + 38) * ρ * Z * (6 / 5 * (exp (d η) * innerF (f η))) := by
      intro t ht
      have htI : t ∈ Icc η₁ Z := ⟨hη.1.trans ht.1, ht.2⟩
      exact (hE'b t htI).trans (mul_le_mul_of_nonneg_left (hratio η hη t ht) (by positivity))
    have h := abs_sub_le_of_hasDerivAt hη.2 hder hbd
    have hEZ : |f' Z ^ 2 - exp (d Z) * innerF (f Z)| ≤
        15 * C₀ * ρ * (6 / 5 * (exp (d η) * innerF (f η))) := by
      have e1 : f' Z ^ 2 - exp (d Z) * innerF (f Z) = (u * A) ^ 2 - lam ^ 2 * innerF A := by
        rw [hf'0, hd0, hf0, exp_two_log hlam0]; ring
      rw [e1]
      have h2 : lam ^ 2 * innerF A ≤ 6 / 5 * (exp (d η) * innerF (f η)) := by
        have := hratio η hη Z ⟨hη.2, le_rfl⟩
        rwa [hd0, hf0, exp_two_log hlam0] at this
      exact hEZ0.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have h3 : |f' η ^ 2 - exp (d η) * innerF (f η)| ≤
        |f' Z ^ 2 - exp (d Z) * innerF (f Z)| +
          |f' Z ^ 2 - exp (d Z) * innerF (f Z) - (f' η ^ 2 - exp (d η) * innerF (f η))| := by
      have := abs_sub (f' Z ^ 2 - exp (d Z) * innerF (f Z))
        (f' Z ^ 2 - exp (d Z) * innerF (f Z) - (f' η ^ 2 - exp (d η) * innerF (f η)))
      rwa [show f' Z ^ 2 - exp (d Z) * innerF (f Z) - (f' Z ^ 2 - exp (d Z) * innerF (f Z) -
        (f' η ^ 2 - exp (d η) * innerF (f η))) = f' η ^ 2 - exp (d η) * innerF (f η) by ring]
        at this
    have h4 : (C₀ + 38) * ρ * Z * (6 / 5 * (exp (d η) * innerF (f η))) * (Z - η) ≤
        (C₀ + 38) * ρ * Z * (6 / 5 * (exp (d η) * innerF (f η))) * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith [hη₁, hη.1]) (by positivity)
    have h5 : C₀ * ρ * (exp (d η) * innerF (f η)) * 1 ≤
        C₀ * ρ * (exp (d η) * innerF (f η)) * Z ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h6 : 0 ≤ C₀ * ρ * Z ^ 2 * (exp (d η) * innerF (f η)) := by positivity
    have h7 : 0 ≤ ρ * Z ^ 2 * (exp (d η) * innerF (f η)) := by positivity
    rw [hερ]
    linarith
  -- assemble
  intro t ht
  refine ⟨hneg t ht, hfA t ht, hfup t ht, ?_, ?_, hEb t ht⟩
  · have := hDb t ht; linarith
  · rw [hερ, show (C₀ + 13) * (ρ * Z ^ 2) / Z = (C₀ + 13) * ρ * Z by field_simp]
    exact hd'b t ht

end ZoneHyp

/-! ### The bootstrap conditions -/

/-- The weak (open) bootstrap condition at `t`. -/
def zoneWeak (Z lam : ℝ) (f f' d d' : ℝ → ℝ) (t : ℝ) : Prop :=
  0 < f t ∧ f t < 5 * Z ∧ |d t - 2 * log lam| < 1 / 10 ∧ |d' t| < 1 ∧
    |f' t ^ 2 - exp (d t) * innerF (f t)| < exp (d t) * innerF (f t) / 2

/-- The strong (closed) bootstrap condition at `t`. -/
def zoneStrong (A Z lam C₀ ε : ℝ) (f f' d d' : ℝ → ℝ) (t : ℝ) : Prop :=
  A ≤ f t ∧ f t ≤ A + 3 * Z ∧ |d t - 2 * log lam| ≤ 2 * (C₀ + 13) * ε ∧
    |d' t| ≤ (C₀ + 13) * ε / Z ∧
    |f' t ^ 2 - exp (d t) * innerF (f t)| ≤ 25 * (C₀ + 4) * ε * (exp (d t) * innerF (f t))

lemma isClosed_not_zoneWeak {Z lam : ℝ} {f f' d d' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hd : Continuous d) (hd' : Continuous d') :
    IsClosed {t | ¬ zoneWeak Z lam f f' d d' t} := by
  have hG : Continuous fun t => exp (d t) * innerF (f t) :=
    (continuous_exp.comp hd).mul (continuous_innerF.comp hf)
  have hE : Continuous fun t => |f' t ^ 2 - exp (d t) * innerF (f t)| :=
    ((hf'.pow 2).sub hG).abs
  have hopen : IsOpen {t | zoneWeak Z lam f f' d d' t} := by
    show IsOpen ({t | 0 < f t} ∩ ({t | f t < 5 * Z} ∩ ({t | |d t - 2 * log lam| < 1 / 10} ∩
      ({t | |d' t| < 1} ∩ {t | |f' t ^ 2 - exp (d t) * innerF (f t)| <
        exp (d t) * innerF (f t) / 2}))))
    exact (isOpen_lt continuous_const hf).inter ((isOpen_lt hf continuous_const).inter
      ((isOpen_lt (hd.sub continuous_const).abs continuous_const).inter
        ((isOpen_lt hd'.abs continuous_const).inter (isOpen_lt hE (hG.div_const 2)))))
  exact hopen.isClosed_compl

lemma isClosed_zoneStrong {A Z lam C₀ ε : ℝ} {f f' d d' : ℝ → ℝ} (hf : Continuous f)
    (hf' : Continuous f') (hd : Continuous d) (hd' : Continuous d') :
    IsClosed {t | zoneStrong A Z lam C₀ ε f f' d d' t} := by
  have hG : Continuous fun t => exp (d t) * innerF (f t) :=
    (continuous_exp.comp hd).mul (continuous_innerF.comp hf)
  have hE : Continuous fun t => |f' t ^ 2 - exp (d t) * innerF (f t)| :=
    ((hf'.pow 2).sub hG).abs
  show IsClosed ({t | A ≤ f t} ∩ ({t | f t ≤ A + 3 * Z} ∩
    ({t | |d t - 2 * log lam| ≤ 2 * (C₀ + 13) * ε} ∩ ({t | |d' t| ≤ (C₀ + 13) * ε / Z} ∩
      {t | |f' t ^ 2 - exp (d t) * innerF (f t)| ≤
        25 * (C₀ + 4) * ε * (exp (d t) * innerF (f t))}))))
  exact (isClosed_le continuous_const hf).inter ((isClosed_le hf continuous_const).inter
    ((isClosed_le (hd.sub continuous_const).abs continuous_const).inter
      ((isClosed_le hd'.abs continuous_const).inter
        (isClosed_le hE (continuous_const.mul hG)))))

/-- A truncated solution solves the true system where the truncation is inactive. -/
lemma zoneSol_of_trunc {ν a P μ c Z R : ℝ} {f f' d d' : ℝ → ℝ} {I : Set ℝ}
    (hder : ∀ t, HasDerivAt f (f' t) t ∧
      HasDerivAt f' (zRhsF ν a P μ c (clampR Z t) (clampR R (f t)) (f' t) (clampR R (d t))) t ∧
      HasDerivAt d (d' t) t ∧
      HasDerivAt d' (zRhsD ν a P μ c (clampR Z t) (clampR R (f t)) (f' t) (d' t)) t)
    (hI : ∀ t ∈ I, |t| ≤ Z ∧ |f t| ≤ R ∧ |d t| ≤ R) : ZoneSol ν a P μ c I f f' d d' := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := hder t
  obtain ⟨hZ, hf, hd⟩ := hI t ht
  rw [clampR_of_abs_le hZ, clampR_of_abs_le hf, clampR_of_abs_le hd] at h2
  rw [clampR_of_abs_le hZ, clampR_of_abs_le hf] at h4
  exact ⟨h1, h2, h3, h4⟩

/-- A solution of the true system solves the truncated one where the truncation is inactive. -/
lemma field_of_zoneSol {ν a P μ c Z R : ℝ} {f f' d d' : ℝ → ℝ} {I : Set ℝ}
    (hsol : ZoneSol ν a P μ c I f f' d d') (hI : ∀ t ∈ I, |t| ≤ Z ∧ |f t| ≤ R ∧ |d t| ≤ R) :
    ∀ t ∈ I, HasDerivAt (fun t => (f t, f' t, d t, d' t))
      (zoneField ν a P μ c Z R t (f t, f' t, d t, d' t)) t := by
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := hsol t ht
  obtain ⟨hZ, hf, hd⟩ := hI t ht
  have := h1.prodMk (h2.prodMk (h3.prodMk h4))
  simp only [zoneField, clampR_of_abs_le hZ, clampR_of_abs_le hf, clampR_of_abs_le hd]
  exact this

/-! ### Numerical facts for the cold edge -/

lemma innerC0_bounds : -5 / 4 ≤ innerC0 ∧ innerC0 ≤ 1 := by
  obtain ⟨h1, h2⟩ := innerC0_spec.2 1 le_rfl
  rw [thetaInv_one] at h1 h2
  have h3 := Real.exp_neg_one_lt_d9
  constructor
  · norm_num at h2 h3 ⊢; linarith
  · linarith

lemma exp_quarter_le : exp (1 / 4) ≤ 21 / 16 := by
  have h := Real.abs_exp_sub_one_sub_id_le (by norm_num : |(1 / 4 : ℝ)| ≤ 1)
  rw [abs_le] at h
  linarith [h.2]

lemma exp_five_quarters_le : exp (5 / 4) ≤ 357 / 100 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_quarter_le
  have e : exp (5 / 4) = exp 1 * exp (1 / 4) := by rw [← exp_add]; norm_num
  rw [e]
  have := exp_pos (1 / 4 : ℝ)
  have := exp_pos (1 : ℝ)
  norm_num at h1
  nlinarith

lemma innerCc_le : 2 * (6 + |innerC0|) * exp (-innerC0) ≤ 52 := by
  obtain ⟨h1, h2⟩ := innerC0_bounds
  have habs : |innerC0| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have he : exp (-innerC0) ≤ 357 / 100 :=
    (exp_le_exp.mpr (by linarith)).trans exp_five_quarters_le
  have hpos := exp_pos (-innerC0)
  have h0 := abs_nonneg innerC0
  nlinarith

/-- **The edge value.** With `y = λ(-Z + Δ - s)` and `|Δ| ≤ KZ`, `K ≤ 7/100`. -/
lemma zone_edge_value {lam s Z Δ K : ℝ} (hlam1 : 9 / 10 ≤ lam) (hlam2 : lam ≤ 11 / 10)
    (hs : |s| ≤ 1) (hZ : 10 ≤ Z) (hK1 : K ≤ 7 / 100) (hΔ : |Δ| ≤ K * Z) :
    |innerTheta (lam * (-Z + Δ - s)) - (innerC0 + lam * (Z + s))| ≤
        11 / 10 * K * Z + 400 * Z * exp (-(4 / 5 * Z)) ∧
      innerC0 + 4 / 5 * Z - 9 / 10 ≤ innerTheta (lam * (-Z + Δ - s)) := by
  have hΔ' := abs_le.mp hΔ
  have hs' := abs_le.mp hs
  have hKZ : K * Z ≤ 7 / 100 * Z := mul_le_mul_of_nonneg_right hK1 (by linarith)
  have hX : -Z + Δ - s ≤ -(93 / 100) * Z + 1 := by linarith
  have hX0 : -Z + Δ - s ≤ 0 := by linarith
  have hy1 : lam * (-Z + Δ - s) ≤ 9 / 10 - 4 / 5 * Z := by nlinarith
  have hy0 : lam * (-Z + Δ - s) ≤ 0 := by linarith
  have hyabs : 1 + |lam * (-Z + Δ - s)| ≤ 2 * Z := by
    rw [abs_of_nonpos hy0]
    have : lam * (Z - Δ + s) ≤ 11 / 10 * (Z - Δ + s) :=
      mul_le_mul_of_nonneg_right hlam2 (by linarith)
    nlinarith
  set y := lam * (-Z + Δ - s) with hy
  have hasym := innerTheta_asymp_atBot hy0
  have hlow := (innerTheta_sub_le hy0).1
  have hCc := innerCc_le
  have hey : exp y ≤ 2.7182818286 * exp (-(4 / 5 * Z)) := by
    have h1 : exp y ≤ exp (9 / 10) * exp (-(4 / 5 * Z)) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have h2 : exp (9 / 10) ≤ 2.7182818286 :=
      (exp_le_exp.mpr (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans Real.exp_one_lt_d9.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
  have hT : 2 * (6 + |innerC0|) * exp (-innerC0) * ((1 + |y|) * exp y) ≤
      400 * Z * exp (-(4 / 5 * Z)) := by
    have hE0 := exp_pos (-(4 / 5 * Z))
    have hC0 : 0 ≤ 2 * (6 + |innerC0|) * exp (-innerC0) := by positivity
    have h1 : (1 + |y|) * exp y ≤ (2 * Z) * (2.7182818286 * exp (-(4 / 5 * Z))) :=
      mul_le_mul hyabs hey (exp_pos _).le (by linarith)
    calc 2 * (6 + |innerC0|) * exp (-innerC0) * ((1 + |y|) * exp y)
        ≤ 52 * ((2 * Z) * (2.7182818286 * exp (-(4 / 5 * Z)))) :=
          mul_le_mul hCc h1 (by positivity) (by norm_num)
      _ ≤ 400 * Z * exp (-(4 / 5 * Z)) := by nlinarith
  constructor
  · have e : innerTheta y - (innerC0 + lam * (Z + s)) =
        (innerTheta y - (innerC0 - y)) + (-(lam * Δ)) := by rw [hy]; ring
    rw [e]
    have hlΔ : |-(lam * Δ)| ≤ 11 / 10 * K * Z := by
      rw [abs_neg, abs_mul, abs_of_pos (by linarith : 0 < lam)]
      calc lam * |Δ| ≤ 11 / 10 * (K * Z) := mul_le_mul hlam2 hΔ (abs_nonneg _) (by norm_num)
        _ = 11 / 10 * K * Z := by ring
    calc |innerTheta y - (innerC0 - y) + -(lam * Δ)|
        ≤ |innerTheta y - (innerC0 - y)| + |-(lam * Δ)| := abs_add_le _ _
      _ ≤ 400 * Z * exp (-(4 / 5 * Z)) + 11 / 10 * K * Z := add_le_add (hasym.trans hT) hlΔ
      _ = 11 / 10 * K * Z + 400 * Z * exp (-(4 / 5 * Z)) := by ring
  · linarith

/-- **The edge slope.** -/
lemma zone_edge_slope {lam v w K Z : ℝ} (hlam1 : 9 / 10 ≤ lam) (hlam2 : lam ≤ 11 / 10)
    (hZ : 10 ≤ Z) (hv0 : 0 < v) (hvlo : innerC0 + 4 / 5 * Z - 9 / 10 ≤ v) (hvhi : v ≤ 4 * Z)
    (hq : |-rsF v * w / lam - 1| ≤ K) :
    |-w - lam| ≤ 11 / 10 * K + 60 * Z * exp (-(4 / 5 * Z)) := by
  have hl0 : 0 < lam := by linarith
  have hF := innerF_pos hv0
  have hF1 := innerF_le_one hv0.le
  set S := √(innerF v) with hS
  have hS0 : 0 < S := Real.sqrt_pos.mpr hF
  have hS1 : S ≤ 1 := by rw [hS]; exact Real.sqrt_le_one.mpr hF1
  have hS2 : S ^ 2 = innerF v := Real.sq_sqrt hF.le
  have hFS : innerF v ≤ S := by rw [← hS2]; nlinarith
  set q := -rsF v * w / lam with hq_def
  have hwq : -w = lam * (q * S) := by
    rw [hq_def]; unfold rsF; rw [← hS]; field_simp
  have e : -w - lam = lam * ((q - 1) * S + (S - 1)) := by rw [hwq]; ring
  -- the tail `1 - F(v) = (1 + v) e^{-v}`
  have htail : 1 - innerF v ≤ 5 * Z * (9.71 * exp (-(4 / 5 * Z))) := by
    have e1 : 1 - innerF v = (1 + v) * exp (-v) := by unfold innerF; ring
    rw [e1]
    have hc := innerC0_bounds
    have h1 : exp (-v) ≤ exp (9 / 10 + 5 / 4) * exp (-(4 / 5 * Z)) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hc.1])
    have h2 : exp (9 / 10 + 5 / 4) ≤ 9.71 := by
      have e2 : exp (9 / 10 + 5 / 4) = exp (9 / 10) * exp (5 / 4) := exp_add _ _
      have h3 : exp (9 / 10) ≤ 2.7182818286 :=
        (exp_le_exp.mpr (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans Real.exp_one_lt_d9.le
      have h4 := exp_five_quarters_le
      rw [e2]
      have := exp_pos (9 / 10 : ℝ)
      have := exp_pos (5 / 4 : ℝ)
      nlinarith
    have h5 : exp (-v) ≤ 9.71 * exp (-(4 / 5 * Z)) :=
      h1.trans (mul_le_mul_of_nonneg_right h2 (exp_pos _).le)
    exact mul_le_mul (by linarith) h5 (exp_pos _).le (by linarith)
  rw [e, abs_mul, abs_of_pos hl0]
  have h1 : |(q - 1) * S + (S - 1)| ≤ K + (1 - innerF v) := by
    have := abs_add_le ((q - 1) * S) (S - 1)
    rw [abs_mul, abs_of_pos hS0, abs_of_nonpos (by linarith : S - 1 ≤ 0)] at this
    have h2 : |q - 1| * S ≤ K * 1 := mul_le_mul hq hS1 hS0.le ((abs_nonneg _).trans hq)
    linarith
  have hK0 : 0 ≤ K := (abs_nonneg _).trans hq
  have hE0 := exp_pos (-(4 / 5 * Z))
  calc lam * |(q - 1) * S + (S - 1)| ≤ 11 / 10 * (K + 5 * Z * (9.71 * exp (-(4 / 5 * Z)))) :=
        mul_le_mul hlam2 (h1.trans (by linarith)) (abs_nonneg _) (by norm_num)
    _ ≤ 11 / 10 * K + 60 * Z * exp (-(4 / 5 * Z)) := by nlinarith

/-- **The phase derivative** `|(-F(f)^{-1/2} f'/λ) - 1| ≤ 35(C₀ + 5)ε`. -/
lemma phase_deriv_le {lam v w x C₀ ε : ℝ} (hlam : 0 < lam) (hv : 0 < v) (hw : w < 0)
    (hD : |x - 2 * log lam| ≤ 2 * (C₀ + 13) * ε)
    (hE : |w ^ 2 - exp x * innerF v| ≤ 25 * (C₀ + 4) * ε * (exp x * innerF v))
    (hsmall : (C₀ + 13) * ε ≤ 1 / 1000) (hC₀ : 0 ≤ C₀) (hε : 0 ≤ ε) :
    |-rsF v * w / lam - 1| ≤ 35 * (C₀ + 5) * ε := by
  have hF := innerF_pos hv
  have hsF : 0 < √(innerF v) := Real.sqrt_pos.mpr hF
  set q := -rsF v * w / lam with hq
  have hq0 : 0 ≤ q := by
    rw [hq]; unfold rsF
    have h1 : 0 < (√(innerF v))⁻¹ := inv_pos.mpr hsF
    have h2 : 0 ≤ -(√(innerF v))⁻¹ * w := by nlinarith
    exact div_nonneg h2 hlam.le
  have hq2 : q ^ 2 = w ^ 2 / (lam ^ 2 * innerF v) := by
    rw [hq]; unfold rsF
    rw [div_pow, mul_pow, neg_sq, inv_pow, Real.sq_sqrt hF.le]
    field_simp
  have hexp : exp x = lam ^ 2 * exp (x - 2 * log lam) := by
    rw [← exp_two_log hlam, ← exp_add]; ring_nf
  have e : q ^ 2 - 1 = (w ^ 2 - exp x * innerF v) / (lam ^ 2 * innerF v) +
      (exp (x - 2 * log lam) - 1) := by
    rw [hq2, hexp]; field_simp; ring
  have h1 := abs_sub_one_le_abs_sq_sub_one hq0
  have hD1 : |x - 2 * log lam| ≤ 1 := by nlinarith
  have hexpD : |exp (x - 2 * log lam) - 1| ≤ 2 * |x - 2 * log lam| := Real.abs_exp_sub_one_le hD1
  have hexpD' : exp (x - 2 * log lam) ≤ 10 / 9 := by
    have : x - 2 * log lam ≤ 1 / 10 := by linarith [(abs_le.mp hD).2]
    exact (exp_le_exp.mpr this).trans exp_tenth_le
  have hpos : 0 < lam ^ 2 * innerF v := by positivity
  have hT1 : |(w ^ 2 - exp x * innerF v) / (lam ^ 2 * innerF v)| ≤ 25 * (C₀ + 4) * ε * (10 / 9) := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc |w ^ 2 - exp x * innerF v| ≤ 25 * (C₀ + 4) * ε * (exp x * innerF v) := hE
      _ = 25 * (C₀ + 4) * ε * exp (x - 2 * log lam) * (lam ^ 2 * innerF v) := by rw [hexp]; ring
      _ ≤ 25 * (C₀ + 4) * ε * (10 / 9) * (lam ^ 2 * innerF v) := by
          apply mul_le_mul_of_nonneg_right _ hpos.le
          exact mul_le_mul_of_nonneg_left hexpD' (by positivity)
  calc |q - 1| ≤ |q ^ 2 - 1| := h1
    _ = |(w ^ 2 - exp x * innerF v) / (lam ^ 2 * innerF v) + (exp (x - 2 * log lam) - 1)| := by
        rw [e]
    _ ≤ |(w ^ 2 - exp x * innerF v) / (lam ^ 2 * innerF v)| + |exp (x - 2 * log lam) - 1| :=
        abs_add_le _ _
    _ ≤ 25 * (C₀ + 4) * ε * (10 / 9) + 2 * (2 * (C₀ + 13) * ε) := by linarith
    _ ≤ 35 * (C₀ + 5) * ε := by nlinarith

/-! ### Existence and uniqueness -/

namespace ZoneHyp

variable {ν a P μ c Z s lam C₀ u p : ℝ}

lemma coef_le_one (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    (∀ e ∈ Icc (-Z) Z, |zEpsN ν a P c e| ≤ 1) ∧ (∀ e ∈ Icc (-Z) Z, |zEps1 a P c e| ≤ 1) ∧
      |zDel ν μ P| ≤ 1 := by
  have hρ := H.C₀rho_small
  have hC := H.hC₀
  have hρ0 := H.rho_pos
  refine ⟨fun e he => ?_, fun e he => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := H.epsN_bounds he
    rw [abs_of_nonneg h1]; nlinarith
  · obtain ⟨h1, h2⟩ := H.eps1_bounds he
    rw [abs_of_nonneg h1]; nlinarith
  · obtain ⟨h1, h2⟩ := H.del_bounds
    rw [abs_of_nonneg h1]
    have hP := H.P_ge
    have : 2 / P ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    linarith

/-- The truncated problem has a global solution. -/
lemma truncated_exists (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    ∃ f f' d d' : ℝ → ℝ, (∀ t, HasDerivAt f (f' t) t ∧
      HasDerivAt f' (zRhsF ν a P μ c (clampR Z t) (clampR (5 * Z) (f t)) (f' t)
        (clampR (5 * Z) (d t))) t ∧
      HasDerivAt d (d' t) t ∧
      HasDerivAt d' (zRhsD ν a P μ c (clampR Z t) (clampR (5 * Z) (f t)) (f' t) (d' t)) t) ∧
      f Z = zA lam Z s ∧ f' Z = -(u * zA lam Z s) ∧ d Z = 2 * log lam ∧
      d' Z = p - u * zA lam Z s := by
  obtain ⟨hN, h1, hδ⟩ := H.coef_le_one
  have hLF := zoneField_lipField (R := 5 * Z) (by linarith [H.Z_pos]) H.Z_pos.le hN h1 hδ
  obtain ⟨α, hα0, hα⟩ := hLF.exists_global Z
    (zA lam Z s, -(u * zA lam Z s), 2 * log lam, p - u * zA lam Z s)
  refine ⟨fun t => (α t).1, fun t => (α t).2.1, fun t => (α t).2.2.1, fun t => (α t).2.2.2,
    fun t => ?_, by simp [hα0], by simp [hα0], by simp [hα0], by simp [hα0]⟩
  exact hasDerivAt_comp4 (hα t)

/-- **Uniqueness** of the solution of the initial-value problem on `[-Z, Z]`. -/
theorem unique (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {f f' d d' f₂ f₂' d₂ d₂' : ℝ → ℝ}
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d')
    (hsol₂ : ZoneSol ν a P μ c (Icc (-Z) Z) f₂ f₂' d₂ d₂')
    (h0 : f Z = f₂ Z) (h1 : f' Z = f₂' Z) (h2 : d Z = d₂ Z) (h3 : d' Z = d₂' Z) :
    ∀ η ∈ Icc (-Z) Z, f η = f₂ η ∧ f' η = f₂' η ∧ d η = d₂ η ∧ d' η = d₂' η := by
  have hcont : ∀ {g g' : ℝ → ℝ}, (∀ t ∈ Icc (-Z) Z, HasDerivAt g (g' t) t) →
      ContinuousOn g (Icc (-Z) Z) := fun h t ht => (h t ht).continuousAt.continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont fun t ht => (hsol t ht).1)
  obtain ⟨M₂, hM₂⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont fun t ht => (hsol t ht).2.2.1)
  obtain ⟨M₃, hM₃⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont fun t ht => (hsol₂ t ht).1)
  obtain ⟨M₄, hM₄⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (hcont fun t ht => (hsol₂ t ht).2.2.1)
  set R := |M₁| + |M₂| + |M₃| + |M₄| with hR
  have hR0 : 0 ≤ R := by positivity
  have hb : ∀ {g : ℝ → ℝ} {M : ℝ}, (∀ t ∈ Icc (-Z) Z, ‖g t‖ ≤ M) → M ≤ R →
      ∀ t ∈ Icc (-Z) Z, |g t| ≤ R := fun hg hMR t ht => by
    have := hg t ht; rw [Real.norm_eq_abs] at this; linarith
  have hM1R : M₁ ≤ R := by have := le_abs_self M₁; have := abs_nonneg M₂;
                            have := abs_nonneg M₃; have := abs_nonneg M₄; linarith
  have hM2R : M₂ ≤ R := by have := le_abs_self M₂; have := abs_nonneg M₁;
                            have := abs_nonneg M₃; have := abs_nonneg M₄; linarith
  have hM3R : M₃ ≤ R := by have := le_abs_self M₃; have := abs_nonneg M₂;
                            have := abs_nonneg M₁; have := abs_nonneg M₄; linarith
  have hM4R : M₄ ≤ R := by have := le_abs_self M₄; have := abs_nonneg M₂;
                            have := abs_nonneg M₃; have := abs_nonneg M₁; linarith
  have hZt : ∀ t ∈ Icc (-Z) Z, |t| ≤ Z := fun t ht => abs_le.mpr ht
  obtain ⟨hN, hN1, hδ⟩ := H.coef_le_one
  have hLF := zoneField_lipField (R := R) hR0 H.Z_pos.le hN hN1 hδ
  have hα₁ := field_of_zoneSol (R := R) hsol fun t ht =>
    ⟨hZt t ht, hb hM₁ hM1R t ht, hb hM₂ hM2R t ht⟩
  have hα₂ := field_of_zoneSol (R := R) hsol₂ fun t ht =>
    ⟨hZt t ht, hb hM₃ hM3R t ht, hb hM₄ hM4R t ht⟩
  have heq := ODE_solution_unique_of_mem_Icc_left (v := zoneField ν a P μ c Z R)
    (s := fun _ => univ) (K := ⟨_, hLF.hK⟩)
    (fun t _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => hLF.lip t x y)
    (fun t ht => (hα₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hα₁ t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (fun t ht => (hα₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hα₂ t (Ioc_subset_Icc_self ht)).hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (by simp [h0, h1, h2, h3])
  intro η hη
  have := heq hη
  simp only [Prod.mk.injEq] at this
  exact this

/-- **The bootstrap**: the truncated solution never activates the truncation on `[-Z, Z]`. -/
theorem bootstrap (H : ZoneHyp ν a P μ c Z s lam C₀ u p) {f f' d d' : ℝ → ℝ}
    (hder : ∀ t, HasDerivAt f (f' t) t ∧
      HasDerivAt f' (zRhsF ν a P μ c (clampR Z t) (clampR (5 * Z) (f t)) (f' t)
        (clampR (5 * Z) (d t))) t ∧
      HasDerivAt d (d' t) t ∧
      HasDerivAt d' (zRhsD ν a P μ c (clampR Z t) (clampR (5 * Z) (f t)) (f' t) (d' t)) t)
    (hf0 : f Z = zA lam Z s) (hf'0 : f' Z = -(u * zA lam Z s)) (hd0 : d Z = 2 * log lam)
    (hd'0 : d' Z = p - u * zA lam Z s) :
    ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d' ∧
      ∀ t ∈ Icc (-Z) Z, f' t < 0 ∧ zA lam Z s ≤ f t ∧ f t ≤ zA lam Z s + 3 * Z ∧
        |d t - 2 * log lam| ≤ 2 * (C₀ + 13) * zEps a P Z ∧
        |d' t| ≤ (C₀ + 13) * zEps a P Z / Z ∧
        |f' t ^ 2 - exp (d t) * innerF (f t)| ≤
          25 * (C₀ + 4) * zEps a P Z * (exp (d t) * innerF (f t)) := by
  have hcf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hder t).1.continuousAt
  have hcf' : Continuous f' :=
    continuous_iff_continuousAt.mpr fun t => (hder t).2.1.continuousAt
  have hcd : Continuous d :=
    continuous_iff_continuousAt.mpr fun t => (hder t).2.2.1.continuousAt
  have hcd' : Continuous d' :=
    continuous_iff_continuousAt.mpr fun t => (hder t).2.2.2.continuousAt
  have hZ0 := H.Z_pos
  have hZ10 := H.hZ
  have hlog := abs_le.mp (abs_two_log_le H.hlam1 H.hlam2)
  have hA0 := H.A_pos
  have hA1 := H.A_le_one
  have hε0 := H.eps_pos
  have hsmall := H.hε
  have hC := H.hC₀
  -- truncation is inactive under the weak condition
  have hinact : ∀ η ∈ Icc (-Z) Z, (∀ t ∈ Icc η Z, zoneWeak Z lam f f' d d' t) →
      ZoneSol ν a P μ c (Icc η Z) f f' d d' := by
    intro η hη hW
    refine zoneSol_of_trunc hder fun t ht => ⟨abs_le.mpr ⟨by linarith [hη.1, ht.1], ht.2⟩, ?_, ?_⟩
    · have := hW t ht
      rw [abs_le]; constructor <;> linarith [this.1, this.2.1]
    · have := abs_le.mp (hW t ht).2.2.1.le
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have himp : ∀ η ∈ Icc (-Z) Z, (∀ t ∈ Icc η Z, zoneWeak Z lam f f' d d' t) →
      ∀ t ∈ Icc η Z, zoneStrong (zA lam Z s) Z lam C₀ (zEps a P Z) f f' d d' t := by
    intro η hη hW t ht
    have := H.estimates hη.1 (hinact η hη hW) hf0 hf'0 hd0 hd'0
      (fun t ht => ⟨(hW t ht).1, (hW t ht).2.2.1, (hW t ht).2.2.2.1, (hW t ht).2.2.2.2⟩) t ht
    exact this.2
  have hSW : ∀ t ∈ Icc (-Z) Z, zoneStrong (zA lam Z s) Z lam C₀ (zEps a P Z) f f' d d' t →
      zoneWeak Z lam f f' d d' t := by
    intro t _ hS
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS
    have hft : 0 < f t := lt_of_lt_of_le hA0 h1
    have hG : 0 < exp (d t) * innerF (f t) := mul_pos (exp_pos _) (innerF_pos hft)
    refine ⟨hft, by linarith, by linarith, ?_, ?_⟩
    · have : (C₀ + 13) * zEps a P Z / Z ≤ (C₀ + 13) * zEps a P Z :=
        div_le_self (by positivity) (by linarith [H.hZ])
      linarith
    · have : 25 * (C₀ + 4) * zEps a P Z ≤ 1 / 40 := by nlinarith
      have : 25 * (C₀ + 4) * zEps a P Z * (exp (d t) * innerF (f t)) ≤
          1 / 40 * (exp (d t) * innerF (f t)) := mul_le_mul_of_nonneg_right this hG.le
      linarith
  have hWZ : zoneWeak Z lam f f' d d' Z := by
    have hG : 0 < exp (d Z) * innerF (f Z) := mul_pos (exp_pos _) (innerF_pos (hf0 ▸ hA0))
    have hEZ := H.EZ_le
    have hCρ := H.C₀rho_small
    have hρ0 := H.rho_pos
    refine ⟨by rw [hf0]; exact hA0, by rw [hf0]; linarith, by rw [hd0]; simp, ?_, ?_⟩
    · rw [hd'0]
      have := H.d'Z_le
      nlinarith
    · have e1 : f' Z ^ 2 - exp (d Z) * innerF (f Z) =
          (u * zA lam Z s) ^ 2 - lam ^ 2 * innerF (zA lam Z s) := by
        rw [hf'0, hd0, hf0, exp_two_log H.lam_pos]; ring
      have e2 : exp (d Z) * innerF (f Z) = lam ^ 2 * innerF (zA lam Z s) := by
        rw [hd0, hf0, exp_two_log H.lam_pos]
      rw [e1, e2]
      rw [e2] at hG
      have : 15 * C₀ * (a / P) ≤ 1 / 4 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hG.le
      linarith
  have hS := bootstrap_backward (by linarith : -Z ≤ Z) (isClosed_not_zoneWeak hcf hcf' hcd hcd')
    (isClosed_zoneStrong hcf hcf' hcd hcd') hSW hWZ himp
  have hall : ∀ t ∈ Icc (-Z) Z, zoneWeak Z lam f f' d d' t := fun t ht => hSW t ht (hS t ht)
  have hsol := hinact (-Z) ⟨le_rfl, by linarith⟩ hall
  refine ⟨hsol, ?_⟩
  exact H.estimates le_rfl hsol hf0 hf'0 hd0 hd'0
    fun t ht => ⟨(hall t ht).1, (hall t ht).2.2.1, (hall t ht).2.2.2.1, (hall t ht).2.2.2.2⟩

end ZoneHyp

/-! ### Lemma `zonev3:nonlinear` -/

/-- **Lemma `zonev3:nonlinear` (nonlinear interval transfer).** Under `ZoneHyp`, the
initial-value problem integrated from `η = Z` toward smaller `η` has a unique solution on
`[-Z, Z]`, with `f > 0`, `f' < 0`, the bounds on `d - 2 log λ`, `d'`, the energy
`f'² - e^d F(f)`, the phase `f(η) = ϑ(λ(η + Δ(η) - s))`, and the cold-edge values. -/
theorem zone_nonlinear {ν a P μ c Z s lam C₀ u p : ℝ} (H : ZoneHyp ν a P μ c Z s lam C₀ u p) :
    ∃ f f' d d' : ℝ → ℝ,
      ZoneSol ν a P μ c (Icc (-Z) Z) f f' d d' ∧
      f Z = zA lam Z s ∧ f' Z = -(u * zA lam Z s) ∧ d Z = 2 * log lam ∧
      d' Z = p - u * zA lam Z s ∧
      (∀ η ∈ Icc (-Z) Z, 0 < f η ∧ f' η < 0 ∧
        |d η - 2 * log lam| ≤ 2 * (C₀ + 13) * zEps a P Z ∧
        |d' η| ≤ (C₀ + 13) * zEps a P Z / Z ∧
        |f' η ^ 2 - exp (d η) * innerF (f η)| ≤
          25 * (C₀ + 4) * zEps a P Z * (exp (d η) * innerF (f η)) ∧
        ∃ Δ, f η = innerTheta (lam * (η + Δ - s)) ∧ |Δ| ≤ 70 * (C₀ + 5) * zEps a P Z * Z) ∧
      |f (-Z) - (innerC0 + lam * (Z + s))| ≤
        80 * (C₀ + 5) * zEps a P Z * Z + 400 * Z * exp (-(4 / 5 * Z)) ∧
      |-f' (-Z) - lam| ≤ 40 * (C₀ + 5) * zEps a P Z + 60 * Z * exp (-(4 / 5 * Z)) ∧
      (∀ f₂ f₂' d₂ d₂' : ℝ → ℝ, ZoneSol ν a P μ c (Icc (-Z) Z) f₂ f₂' d₂ d₂' →
        f₂ Z = zA lam Z s → f₂' Z = -(u * zA lam Z s) → d₂ Z = 2 * log lam →
        d₂' Z = p - u * zA lam Z s →
        ∀ η ∈ Icc (-Z) Z, f₂ η = f η ∧ f₂' η = f' η ∧ d₂ η = d η ∧ d₂' η = d' η) := by
  obtain ⟨f, f', d, d', hder, hf0, hf'0, hd0, hd'0⟩ := H.truncated_exists
  obtain ⟨hsol, hest⟩ := H.bootstrap hder hf0 hf'0 hd0 hd'0
  have hZ10 := H.hZ
  have hlam0 := H.lam_pos
  have hε0 := H.eps_pos
  have hsmall := H.hε
  have hC := H.hC₀
  have hA0 := H.A_pos
  have hA1 := H.A_le_one
  have hfpos : ∀ t ∈ Icc (-Z) Z, 0 < f t := fun t ht => lt_of_lt_of_le hA0 (hest t ht).2.1
  -- the phase `Δ(η) = s + Θ(f(η))/λ - η`
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ → ℝ, Δ = fun η => s + thetaInv (f η) / lam - η := ⟨_, rfl⟩
  have hΔZ : Δ Z = 0 := by
    rw [hΔ]
    show s + thetaInv (f Z) / lam - Z = 0
    rw [hf0, zA, thetaInv_innerTheta]
    field_simp
    ring
  have hΔd : ∀ t ∈ Icc (-Z) Z, HasDerivAt Δ (-rsF (f t) * f' t / lam - 1) t := by
    intro t ht
    have h1 := (hasDerivAt_thetaInv (hfpos t ht)).comp t (hsol t ht).1
    have h2 := ((h1.div_const lam).const_add s).fun_sub (hasDerivAt_id t)
    rw [hΔ]
    exact h2
  have hΔ'b : ∀ t ∈ Icc (-Z) Z, |-rsF (f t) * f' t / lam - 1| ≤ 35 * (C₀ + 5) * zEps a P Z :=
    fun t ht => phase_deriv_le hlam0 (hfpos t ht) (hest t ht).1 (hest t ht).2.2.2.1
      (hest t ht).2.2.2.2.2 hsmall hC hε0.le
  have hΔb : ∀ η ∈ Icc (-Z) Z, |Δ η| ≤ 70 * (C₀ + 5) * zEps a P Z * Z := by
    intro η hη
    have h := abs_sub_le_of_hasDerivAt hη.2 (fun t ht => hΔd t ⟨hη.1.trans ht.1, ht.2⟩)
      (fun t ht => hΔ'b t ⟨hη.1.trans ht.1, ht.2⟩)
    rw [hΔZ, zero_sub, abs_neg] at h
    have : 35 * (C₀ + 5) * zEps a P Z * (Z - η) ≤ 35 * (C₀ + 5) * zEps a P Z * (2 * Z) :=
      mul_le_mul_of_nonneg_left (by linarith [hη.1]) (by positivity)
    linarith
  have hΔf : ∀ η ∈ Icc (-Z) Z, f η = innerTheta (lam * (η + Δ η - s)) := by
    intro η hη
    have e : lam * (η + Δ η - s) = thetaInv (f η) := by
      rw [hΔ]
      show lam * (η + (s + thetaInv (f η) / lam - η) - s) = thetaInv (f η)
      field_simp
      ring
    rw [e, innerTheta_thetaInv (hfpos η hη)]
  -- the cold edge
  have hmZ : -Z ∈ Icc (-Z) Z := ⟨le_rfl, by linarith⟩
  have hK1 : 70 * (C₀ + 5) * zEps a P Z ≤ 7 / 100 := by nlinarith
  obtain ⟨hedge, hlow⟩ := zone_edge_value H.hlam1 H.hlam2 H.hs hZ10 hK1 (hΔb (-Z) hmZ)
  rw [← hΔf (-Z) hmZ] at hedge hlow
  have hp1 : 0 ≤ C₀ * zEps a P Z * Z := by positivity
  have hp2 : 0 ≤ zEps a P Z * Z := by positivity
  have hp3 : 0 ≤ C₀ * zEps a P Z := by positivity
  refine ⟨f, f', d, d', hsol, hf0, hf'0, hd0, hd'0, ?_, ?_, ?_, ?_⟩
  · intro η hη
    obtain ⟨h1, _, _, h4, h5, h6⟩ := hest η hη
    exact ⟨hfpos η hη, h1, h4, h5, h6, Δ η, hΔf η hη, hΔb η hη⟩
  · calc _ ≤ 11 / 10 * (70 * (C₀ + 5) * zEps a P Z) * Z + 400 * Z * exp (-(4 / 5 * Z)) := hedge
      _ ≤ 80 * (C₀ + 5) * zEps a P Z * Z + 400 * Z * exp (-(4 / 5 * Z)) := by linarith
  · have hslope := zone_edge_slope H.hlam1 H.hlam2 hZ10 (hfpos (-Z) hmZ) hlow
      (by linarith [(hest (-Z) hmZ).2.2.1]) (hΔ'b (-Z) hmZ)
    calc _ ≤ 11 / 10 * (35 * (C₀ + 5) * zEps a P Z) + 60 * Z * exp (-(4 / 5 * Z)) := hslope
      _ ≤ 40 * (C₀ + 5) * zEps a P Z + 60 * Z * exp (-(4 / 5 * Z)) := by linarith
  · intro f₂ f₂' d₂ d₂' hsol₂ h0 h1 h2 h3 η hη
    exact H.unique hsol₂ hsol (h0.trans hf0.symm) (h1.trans hf'0.symm) (h2.trans hd0.symm)
      (h3.trans hd'0.symm) η hη

end ThermoBlowup
