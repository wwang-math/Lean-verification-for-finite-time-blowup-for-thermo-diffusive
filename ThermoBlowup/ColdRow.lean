/-
# Lemma `directv4:lem:cold` (the cold fuel row): the Volterra majorant

> **Lemma `directv4:lem:cold`.** Assume `|λ - μ| ≤ C₀μ` with `C₀ ≤ N₀(a)`. Then
> `sup_{[0,ξ₋]}|Ψ| ≤ (1 + 12eC₀)(Ca^{1/4} + N(a)P^{L+2-M})‖ψ‖`.

> *Proof (structure).* For `s ≤ ξ` put `k(ξ,s) = m_ν(s)∫_s^ξ dt/(νm_ν(t)) ≥ 0`,
> `(𝒦Φ)(ξ) = ∫_0^ξ k(ξ,s)Φ(s) ds`, `𝒦(ξ) = (𝒦1)(ξ)`; thus `𝒜_ν𝒦Φ = Φ` with zero Cauchy data.
> By `(F2)` and `mψ_u = m_νΨ`, `Ψ = Ψ(0) + (λ-μ)𝒦Ψ - g` with `g = ∫_0^ξ k hEς`.
> *A majorant:* `𝒦` is a Volterra operator with a positive kernel, so
> `|Ψ| ≤ (|Ψ(0)| + sup|g|)Φ₊` with `Φ₊ = 1 + |λ-μ|𝒦Φ₊`. *Bound on `Φ₊`:* through
> `Φ₊ = ₁F₁(b; ½; z)`, `z = aLξ²/2`, `b = |λ-μ|/(2a)`, one gets `Φ₊ ≤ 1 + e|λ-μ|𝒦(ξ)` when
> `bz ≤ 1`. ...

## What is formalized

* `coldK`: the Volterra operator in the iterated form
  `𝒦Φ(ξ) = ∫_0^ξ (L/m_ν(t))∫_0^t m_νΦ ds dt` (Fubini turns it into `∫_0^ξ k(ξ,s)Φ(s) ds`), with
  `coldK_of_ode`: `w = w(0) + 𝒦(𝒜_νw)` for `C²` functions with `w'(0) = 0`.
* `coldK_const_mul`, `coldK_sub`, `coldK_mono`, `coldK_nonneg`, `coldK_le`, `abs_coldK_le`:
  linearity, positivity and the kernel bound `𝒦φ(ξ) ≤ ξ(L/m_ν(ξ))∫_0^ξ m_νφ`
  (the paper's `kh ≤ m(s)ξ/(νm_ν(ξ))`).
* `volterra_nonpos`, `coldK_volterra`: if `δ ≤ c𝒦δ` on `[0, X]` then `δ ≤ 0` (Grönwall).
* `coldK_one_ode`: `𝒜_ν𝒦 = 1`, with `𝒦' = (L/m_ν)∫_0^ξ m_ν`;
  `coldK_one_tderiv`: `t𝒦'(t) ≥ 2𝒦(t)`; `coldK_one_scale`:
  `𝒦(lξ) ≤ l²e^{(l²-1)aLξ²/2}𝒦(ξ)` for `l ≥ 1` (the paper's `G((1+b)z) ≤ (1+b)e^{bz}G(z)`).
* `cold_supersolution`: `Ω(ξ) = 1 + (c/(1+b))𝒦(√(1+b)ξ)`, `b = c/(2a)`, satisfies
  `Ω ≥ 1 + c𝒦Ω` and `Ω ≤ 1 + ce^{cLξ²/4}𝒦(ξ)`. This replaces the `₁F₁` computation: `Ω` is an
  explicit supersolution of `𝒜_νΩ ≥ cΩ`.
* `cold_row_volterra`, `cold_forcing_bound`: `Ψ = Ψ(0) + ℓ𝒦Ψ - 𝒦F` from the ODE
  `νΨ'' - aξΨ' = ℓΨ - F` with `Ψ'(0) = 0`, and `|𝒦F(ξ)| ≤ ξ(L/m_ν(ξ))∫_0^ξ m_ν|F|`.
* `cold_row_majorant`, `cold_row_majorant_e`: if `Ψ = Ψ(0) + ℓ𝒦Ψ - g` on `[0, X]` with
  `|g| ≤ G`, then `|Ψ| ≤ (|Ψ(0)| + G)(1 + |ℓ|e^{|ℓ|Lξ²/4}𝒦(ξ))`, and
  `≤ (|Ψ(0)| + G)(1 + e|ℓ|𝒦(ξ))` when `|ℓ|LX²/4 ≤ 1` (the paper's `bz ≤ 1`).
* `cold_centre_close`, `cold_centre_value`: `|Ψ - Ψ(0)| ≤ ½|Ψ(0)| + 2G` where `|ℓ|𝒦` is small,
  and the `L²` lower bound `|Ψ(0)| ≤ 2N/√(w₀r) + 4G`.
* `cold_row_bound`: the assembled statement
  `sup_{[0,X]}|Ψ| ≤ (1 + 12eC₀)(2N/√(w₀r) + 5G)` under `|ℓ| ≤ C₀μ`, `bz ≤ 1`, `μ𝒦(X) ≤ 12`,
  the smallness near the centre and `∫_0^r wΨ² ≤ N²`.

Not formalized: the bound `μ𝒦(ξ₋) ≤ 12` (through the reference fuel `U₀ = Lf/β` and the
asymptotics of `∫ dt/(νm_ν)`), the forcing estimate `sup|g| ≤ N(a)P^{L+2-M}‖ψ‖` from (H4), and
the smallness of `|λ-μ|𝒦` on `[0, a^{-1/2}]`; they enter `cold_row_bound` as hypotheses.
-/
import ThermoBlowup.AdjointSystem

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### The Volterra operator -/

/-- **The Volterra operator `𝒦`** in iterated form:
`𝒦Φ(ξ) = ∫_0^ξ (L/m_ν(t))∫_0^t m_ν(s)Φ(s) ds dt` with `m_ν = e^{-aLξ²/2}` and
`1/m_ν(t) = e^{aLt²/2} = expSq (aL/2) t`. -/
noncomputable def coldK (a L : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..ξ, L * expSq (a * L / 2) t * ∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s

lemma expSq_mul_gw (b x : ℝ) : expSq (b / 2) x * gw b x = 1 := by
  unfold expSq gw
  rw [← exp_add, show b / 2 * x ^ 2 + -(b * x ^ 2) / 2 = 0 by ring, exp_zero]

lemma gw_le_one' {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : gw b x ≤ 1 := by
  unfold gw
  rw [exp_le_one_iff]
  have : 0 ≤ b * x ^ 2 := by positivity
  linarith

lemma gw_le_gw {b s t : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) : gw b t ≤ gw b s := by
  unfold gw
  apply exp_le_exp.mpr
  have h1 : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have h2 := mul_le_mul_of_nonneg_left h1 hb
  linarith

lemma expSq_le_expSq {c s t : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hst : s ≤ t) :
    expSq c s ≤ expSq c t := by
  unfold expSq
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst 2) hc

lemma hasDerivAt_coldInner {a L : ℝ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (t : ℝ) :
    HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s) (gw (a * L) t * Φ t) t :=
  (((continuous_gw (a * L)).mul hΦ).integral_hasStrictDerivAt 0 t).hasDerivAt

lemma continuous_coldIntegrand {a L : ℝ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    Continuous (fun t => L * expSq (a * L / 2) t * ∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s) :=
  (continuous_const.mul (differentiable_expSq _).continuous).mul
    (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_coldInner hΦ t).continuousAt)

lemma hasDerivAt_coldK {a L : ℝ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (ξ : ℝ) :
    HasDerivAt (coldK a L Φ)
      (L * expSq (a * L / 2) ξ * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * Φ s) ξ :=
  ((continuous_coldIntegrand hΦ).integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma continuous_coldK {a L : ℝ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) : Continuous (coldK a L Φ) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_coldK hΦ ξ).continuousAt

lemma coldK_zero (a L : ℝ) (Φ : ℝ → ℝ) : coldK a L Φ 0 = 0 := by
  simp only [coldK, intervalIntegral.integral_same]

/-- **`w = w(0) + 𝒦(𝒜_νw)`** for a `C²` function with `w'(0) = 0`, where
`𝒜_νw = νw'' - aξw'`, `ν = L^{-1}`: the operator `𝒦` inverts `𝒜_ν` with zero Cauchy data. -/
theorem coldK_of_ode {a L : ℝ} (hL : L ≠ 0) {w w' w'' : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : ∀ x, HasDerivAt w' (w'' x) x) (hc : Continuous w'')
    (h0 : w' 0 = 0) (ξ : ℝ) :
    w ξ = w 0 + coldK a L (fun s => L⁻¹ * w'' s - a * s * w' s) ξ := by
  have cw' : Continuous w' := continuous_iff_continuousAt.mpr fun x => (hw' x).continuousAt
  have hLL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL
  have hin : ∀ t, ∫ s in (0 : ℝ)..t, gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s) =
      L⁻¹ * (gw (a * L) t * w' t) := by
    intro t
    have hd : ∀ x, HasDerivAt (fun x => L⁻¹ * (gw (a * L) x * w' x))
        (gw (a * L) x * (L⁻¹ * w'' x - a * x * w' x)) x := by
      intro x
      refine (((hasDerivAt_gw (a * L) x).mul (hw' x)).const_mul L⁻¹).congr_deriv ?_
      linear_combination (-(a * x * gw (a * L) x * w' x)) * hLL
    have hcont : Continuous fun x => gw (a * L) x * (L⁻¹ * w'' x - a * x * w' x) := by
      have := continuous_gw (a * L)
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hcont.intervalIntegrable _ _), h0, gw_zero]
    ring
  have hfun : (fun t => L * expSq (a * L / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * L) s * (L⁻¹ * w'' s - a * s * w' s)) = w' := by
    funext t
    rw [hin t]
    have h1 := expSq_mul_gw (a * L) t
    calc L * expSq (a * L / 2) t * (L⁻¹ * (gw (a * L) t * w' t))
        = (L⁻¹ * L) * (expSq (a * L / 2) t * gw (a * L) t) * w' t := by ring
      _ = w' t := by rw [hLL, h1]; ring
  simp only [coldK]
  rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hw x)
    (cw'.intervalIntegrable _ _)]
  ring

/-! ### Linearity, positivity, the kernel bound -/

lemma coldK_const_mul (a L c : ℝ) (Φ : ℝ → ℝ) (ξ : ℝ) :
    coldK a L (fun s => c * Φ s) ξ = c * coldK a L Φ ξ := by
  simp only [coldK]
  have h : ∀ t, ∫ s in (0 : ℝ)..t, gw (a * L) s * (c * Φ s) =
      c * ∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s := by
    intro t
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; ring
  simp_rw [h]
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext t; ring

lemma coldK_sub {a L : ℝ} {Φ Ψ : ℝ → ℝ} (hΦ : Continuous Φ) (hΨ : Continuous Ψ) (ξ : ℝ) :
    coldK a L (fun s => Φ s - Ψ s) ξ = coldK a L Φ ξ - coldK a L Ψ ξ := by
  simp only [coldK]
  have cg := continuous_gw (a * L)
  have h : ∀ t, ∫ s in (0 : ℝ)..t, gw (a * L) s * (Φ s - Ψ s) =
      (∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s) - ∫ s in (0 : ℝ)..t, gw (a * L) s * Ψ s := by
    intro t
    have i1 : IntervalIntegrable (fun s => gw (a * L) s * Φ s) volume 0 t :=
      (cg.mul hΦ).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => gw (a * L) s * Ψ s) volume 0 t :=
      (cg.mul hΨ).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub i1 i2]
    congr 1; funext s; ring
  simp_rw [h]
  have j1 : IntervalIntegrable (fun t => L * expSq (a * L / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * L) s * Φ s) volume 0 ξ :=
    (continuous_coldIntegrand hΦ).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun t => L * expSq (a * L / 2) t *
      ∫ s in (0 : ℝ)..t, gw (a * L) s * Ψ s) volume 0 ξ :=
    (continuous_coldIntegrand hΨ).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub j1 j2]
  congr 1; funext t; ring

lemma coldK_mono {a L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {Φ Ψ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΨ : Continuous Ψ) (h : ∀ s ∈ Icc 0 ξ, Φ s ≤ Ψ s) : coldK a L Φ ξ ≤ coldK a L Ψ ξ := by
  simp only [coldK]
  have cg := continuous_gw (a * L)
  refine intervalIntegral.integral_mono_on hξ
    ((continuous_coldIntegrand (a := a) (L := L) hΦ).intervalIntegrable _ _)
    ((continuous_coldIntegrand (a := a) (L := L) hΨ).intervalIntegrable _ _) fun t ht => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hL (expSq_pos _ _).le)
  refine intervalIntegral.integral_mono_on ht.1 ((cg.mul hΦ).intervalIntegrable _ _)
    ((cg.mul hΨ).intervalIntegrable _ _) fun s hs => ?_
  exact mul_le_mul_of_nonneg_left (h s ⟨hs.1, hs.2.trans ht.2⟩) (gw_pos _ _).le

lemma coldK_congr {a L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {Φ Ψ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΨ : Continuous Ψ) (h : ∀ s ∈ Icc 0 ξ, Φ s = Ψ s) : coldK a L Φ ξ = coldK a L Ψ ξ :=
  le_antisymm (coldK_mono hL hξ hΦ hΨ fun s hs => (h s hs).le)
    (coldK_mono hL hξ hΨ hΦ fun s hs => (h s hs).ge)

lemma coldK_nonneg {a L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {φ : ℝ → ℝ}
    (h : ∀ s ∈ Icc 0 ξ, 0 ≤ φ s) : 0 ≤ coldK a L φ ξ := by
  simp only [coldK]
  refine intervalIntegral.integral_nonneg hξ fun t ht =>
    mul_nonneg (mul_nonneg hL (expSq_pos _ _).le) ?_
  exact intervalIntegral.integral_nonneg ht.1 fun s hs =>
    mul_nonneg (gw_pos _ _).le (h s ⟨hs.1, hs.2.trans ht.2⟩)

/-- **The kernel bound** `𝒦φ(ξ) ≤ ξ(L/m_ν(ξ))∫_0^ξ m_νφ` for `φ ≥ 0` (the paper's
`kh ≤ m(s)ξ/(νm_ν(ξ))`, with `m_νh = m`). -/
lemma coldK_le {a L ξ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (h0 : ∀ s ∈ Icc 0 ξ, 0 ≤ φ s) :
    coldK a L φ ξ ≤ ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * φ s := by
  have haL : 0 ≤ a * L := mul_nonneg ha hL
  have cg := continuous_gw (a * L)
  have hcg : Continuous fun s => gw (a * L) s * φ s := cg.mul hφ
  have hIφ : ∀ t ∈ Icc 0 ξ, ∫ s in (0 : ℝ)..t, gw (a * L) s * φ s ≤
      ∫ s in (0 : ℝ)..ξ, gw (a * L) s * φ s := by
    intro t ht
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcg.intervalIntegrable (μ := volume) 0 t) (hcg.intervalIntegrable (μ := volume) t ξ)
    have h3 : 0 ≤ ∫ s in t..ξ, gw (a * L) s * φ s := intervalIntegral.integral_nonneg ht.2
      fun s hs => mul_nonneg (gw_pos _ _).le (h0 s ⟨ht.1.trans hs.1, hs.2⟩)
    linarith
  have hin0 : ∀ t ∈ Icc 0 ξ, 0 ≤ ∫ s in (0 : ℝ)..t, gw (a * L) s * φ s := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg (gw_pos _ _).le (h0 s ⟨hs.1, hs.2.trans ht.2⟩)
  have hc2 : 0 ≤ a * L / 2 := by positivity
  simp only [coldK]
  calc ∫ t in (0 : ℝ)..ξ, L * expSq (a * L / 2) t * ∫ s in (0 : ℝ)..t, gw (a * L) s * φ s
      ≤ ∫ t in (0 : ℝ)..ξ, L * expSq (a * L / 2) ξ * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * φ s := by
        refine intervalIntegral.integral_mono_on hξ
          ((continuous_coldIntegrand (a := a) (L := L) hφ).intervalIntegrable _ _)
          intervalIntegrable_const fun t ht => ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (expSq_le_expSq hc2 ht.1 ht.2) hL)
          (hIφ t ht) (hin0 t ht) (mul_nonneg hL (expSq_pos _ _).le)
    _ = ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * φ s := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

/-- `|𝒦Φ| ≤ 𝒦|Φ|`. -/
lemma abs_coldK_le {a L ξ : ℝ} (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {Φ : ℝ → ℝ} (hΦ : Continuous Φ) :
    |coldK a L Φ ξ| ≤ coldK a L (fun s => |Φ s|) ξ := by
  have ha : Continuous fun s => |Φ s| := continuous_abs.comp hΦ
  have h1 := coldK_mono (a := a) hL hξ hΦ ha fun s _ => le_abs_self (Φ s)
  have h2 : coldK a L (fun s => (-1) * |Φ s|) ξ ≤ coldK a L Φ ξ :=
    coldK_mono hL hξ (continuous_const.mul ha) hΦ fun s _ => by
      have := neg_abs_le (Φ s)
      show (-1) * |Φ s| ≤ Φ s
      linarith
  rw [coldK_const_mul] at h2
  rw [abs_le]
  constructor <;> linarith

/-! ### The Volterra comparison -/

/-- **Grönwall for a Volterra inequality.** If `δ` is continuous and
`δ(ξ) ≤ κ∫_0^ξ δ⁺` on `[0, X]` with `κ ≥ 0`, then `δ ≤ 0` on `[0, X]`. -/
lemma volterra_nonpos {X κ : ℝ} (hκ : 0 ≤ κ) {δ : ℝ → ℝ} (hδ : Continuous δ)
    (h : ∀ ξ ∈ Icc 0 X, δ ξ ≤ κ * ∫ s in (0 : ℝ)..ξ, max (δ s) 0) :
    ∀ ξ ∈ Icc 0 X, δ ξ ≤ 0 := by
  have hcp : Continuous fun s => max (δ s) 0 := hδ.max continuous_const
  have hM : ∀ ξ, HasDerivAt (fun ξ => ∫ s in (0 : ℝ)..ξ, max (δ s) 0) (max (δ ξ) 0) ξ :=
    fun ξ => (hcp.integral_hasStrictDerivAt 0 ξ).hasDerivAt
  have hM0 : ∀ ξ, 0 ≤ ξ → 0 ≤ ∫ s in (0 : ℝ)..ξ, max (δ s) 0 := fun ξ hξ =>
    intervalIntegral.integral_nonneg hξ fun s _ => le_max_right _ _
  have hE : ∀ ξ, HasDerivAt (fun ξ => exp (-κ * ξ) * ∫ s in (0 : ℝ)..ξ, max (δ s) 0)
      (exp (-κ * ξ) * (max (δ ξ) 0 - κ * ∫ s in (0 : ℝ)..ξ, max (δ s) 0)) ξ := by
    intro ξ
    have h1 : HasDerivAt (fun ξ => exp (-κ * ξ)) (exp (-κ * ξ) * (-κ)) ξ :=
      ((hasDerivAt_id' ξ).const_mul (-κ)).exp.congr_deriv (by ring)
    exact (h1.mul (hM ξ)).congr_deriv (by ring)
  have hanti : AntitoneOn (fun ξ => exp (-κ * ξ) * ∫ s in (0 : ℝ)..ξ, max (δ s) 0) (Icc 0 X) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 X)
      (fun ξ _ => (hE ξ).continuousAt.continuousWithinAt)
      (fun ξ _ => (hE ξ).differentiableAt.differentiableWithinAt) fun ξ hξ => ?_
    have hξ' := interior_subset hξ
    rw [(hE ξ).deriv]
    have h1 := h ξ hξ'
    have h2 : 0 ≤ κ * ∫ s in (0 : ℝ)..ξ, max (δ s) 0 := mul_nonneg hκ (hM0 ξ hξ'.1)
    have h3 : max (δ ξ) 0 ≤ κ * ∫ s in (0 : ℝ)..ξ, max (δ s) 0 := max_le h1 h2
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
  intro ξ hξ
  have h3 := hanti ⟨le_rfl, hξ.1.trans hξ.2⟩ hξ hξ.1
  simp only [intervalIntegral.integral_same, mul_zero] at h3
  have hMξ : ∫ s in (0 : ℝ)..ξ, max (δ s) 0 ≤ 0 := by
    by_contra hcon
    have := mul_pos (exp_pos (-κ * ξ)) (not_le.mp hcon)
    linarith
  have h4 := h ξ hξ
  have h5 : κ * ∫ s in (0 : ℝ)..ξ, max (δ s) 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hκ hMξ
  linarith

/-- **The Volterra comparison for `𝒦`.** If `δ` is continuous, `c ≥ 0` and `δ ≤ c𝒦δ` on
`[0, X]`, then `δ ≤ 0` on `[0, X]`. -/
theorem coldK_volterra {a L X c : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hX : 0 ≤ X) (hc : 0 ≤ c)
    {δ : ℝ → ℝ} (hδ : Continuous δ) (h : ∀ ξ ∈ Icc 0 X, δ ξ ≤ c * coldK a L δ ξ) :
    ∀ ξ ∈ Icc 0 X, δ ξ ≤ 0 := by
  have hc2 : 0 ≤ a * L / 2 := by positivity
  refine volterra_nonpos (κ := c * (X * (L * expSq (a * L / 2) X)))
    (mul_nonneg hc (mul_nonneg hX (mul_nonneg hL (expSq_pos _ _).le))) hδ fun ξ hξ => ?_
  have hδp : Continuous fun s => max (δ s) 0 := hδ.max continuous_const
  have h1 := h ξ hξ
  have h2 : coldK a L δ ξ ≤ coldK a L (fun s => max (δ s) 0) ξ :=
    coldK_mono hL hξ.1 hδ hδp fun s _ => le_max_left _ _
  have h3 := coldK_le ha hL hξ.1 hδp fun s _ => le_max_right _ _
  have h4 : ∫ s in (0 : ℝ)..ξ, gw (a * L) s * max (δ s) 0 ≤ ∫ s in (0 : ℝ)..ξ, max (δ s) 0 :=
    intervalIntegral.integral_mono_on hξ.1 (((continuous_gw _).mul hδp).intervalIntegrable _ _)
      (hδp.intervalIntegrable _ _) fun s _ =>
        mul_le_of_le_one_left (le_max_right _ _) (gw_le_one' (by positivity) s)
  have h5 : ξ * (L * expSq (a * L / 2) ξ) ≤ X * (L * expSq (a * L / 2) X) :=
    mul_le_mul hξ.2 (mul_le_mul_of_nonneg_left (expSq_le_expSq hc2 hξ.1 hξ.2) hL)
      (mul_nonneg hL (expSq_pos _ _).le) hX
  have hI0 : 0 ≤ ∫ s in (0 : ℝ)..ξ, gw (a * L) s * max (δ s) 0 :=
    intervalIntegral.integral_nonneg hξ.1 fun s _ => mul_nonneg (gw_pos _ _).le (le_max_right _ _)
  have h6 : ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * max (δ s) 0 ≤
      X * (L * expSq (a * L / 2) X) * ∫ s in (0 : ℝ)..ξ, max (δ s) 0 :=
    mul_le_mul h5 h4 hI0 (mul_nonneg hX (mul_nonneg hL (expSq_pos _ _).le))
  calc δ ξ ≤ c * coldK a L δ ξ := h1
    _ ≤ c * (X * (L * expSq (a * L / 2) X) * ∫ s in (0 : ℝ)..ξ, max (δ s) 0) :=
        mul_le_mul_of_nonneg_left (h2.trans (h3.trans h6)) hc
    _ = c * (X * (L * expSq (a * L / 2) X)) * ∫ s in (0 : ℝ)..ξ, max (δ s) 0 := by ring

/-! ### The function `𝒦 = 𝒦1` -/

/-- `I(t) = ∫_0^t m_ν`, so that `𝒦' = (L/m_ν)I`. -/
noncomputable def coldI (a L : ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, gw (a * L) s

lemma hasDerivAt_coldI (a L ξ : ℝ) : HasDerivAt (coldI a L) (gw (a * L) ξ) ξ :=
  ((continuous_gw (a * L)).integral_hasStrictDerivAt 0 ξ).hasDerivAt

lemma continuous_coldI (a L : ℝ) : Continuous (coldI a L) :=
  continuous_iff_continuousAt.mpr fun ξ => (hasDerivAt_coldI a L ξ).continuousAt

lemma coldI_zero (a L : ℝ) : coldI a L 0 = 0 := by
  simp only [coldI, intervalIntegral.integral_same]

lemma coldI_bounds {a L x : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hx : 0 ≤ x) :
    0 ≤ coldI a L x ∧ coldI a L x ≤ x := by
  constructor
  · exact intervalIntegral.integral_nonneg hx fun s _ => (gw_pos _ _).le
  · calc coldI a L x ≤ ∫ _ in (0 : ℝ)..x, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hx ((continuous_gw _).intervalIntegrable _ _)
            intervalIntegrable_const fun s _ => gw_le_one' (mul_nonneg ha hL) s
      _ = x := by simp

lemma hasDerivAt_coldK_one (a L ξ : ℝ) :
    HasDerivAt (coldK a L fun _ => 1) (L * expSq (a * L / 2) ξ * coldI a L ξ) ξ :=
  (hasDerivAt_coldK continuous_const ξ).congr_deriv (by simp only [coldI, mul_one])

lemma hasDerivAt_coldKp (a L ξ : ℝ) :
    HasDerivAt (fun x => L * expSq (a * L / 2) x * coldI a L x)
      (L * (a * L * ξ) * expSq (a * L / 2) ξ * coldI a L ξ + L) ξ := by
  have h := ((hasDerivAt_expSq (a * L / 2) ξ).const_mul L).mul (hasDerivAt_coldI a L ξ)
  refine h.congr_deriv ?_
  have h1 := expSq_mul_gw (a * L) ξ
  linear_combination L * h1

/-- **`𝒜_ν𝒦 = 1`**: with `𝒦' = (L/m_ν)I` and `𝒦'' = L(aLξ/m_ν)I + L`,
`ν𝒦'' - aξ𝒦' = 1`. -/
lemma coldK_one_ode {a L : ℝ} (hL : L ≠ 0) (ξ : ℝ) :
    L⁻¹ * (L * (a * L * ξ) * expSq (a * L / 2) ξ * coldI a L ξ + L) -
      a * ξ * (L * expSq (a * L / 2) ξ * coldI a L ξ) = 1 := by
  have hLL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL
  linear_combination (a * L * ξ * expSq (a * L / 2) ξ * coldI a L ξ + 1) * hLL

lemma one_sub_mul_exp_le {u : ℝ} (hu : 0 ≤ u) : (1 - u) * exp (u / 2) ≤ 1 := by
  by_cases h : u ≤ 1
  · have h1 := add_one_le_exp (-(u / 2))
    have h2 : 1 - u ≤ exp (-(u / 2)) := by linarith
    calc (1 - u) * exp (u / 2) ≤ exp (-(u / 2)) * exp (u / 2) :=
          mul_le_mul_of_nonneg_right h2 (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  · have := mul_nonpos_of_nonneg_of_nonpos (exp_pos (u / 2)).le
      (by linarith : 1 - u ≤ 0)
    linarith

/-- **`t𝒦'(t) ≥ 2𝒦(t)`** for `t ≥ 0` (in the variable `z = aLξ²/2` this is `zG' ≥ G`). -/
lemma coldK_one_tderiv {a L t : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    2 * coldK a L (fun _ => 1) t ≤ t * (L * expSq (a * L / 2) t * coldI a L t) := by
  have hQd : ∀ x, HasDerivAt (fun x => x * (L * expSq (a * L / 2) x * coldI a L x) -
      2 * coldK a L (fun _ => 1) x)
      (L * ((a * L * x ^ 2 - 1) * expSq (a * L / 2) x * coldI a L x + x)) x := by
    intro x
    have h := ((hasDerivAt_id' x).mul (hasDerivAt_coldKp a L x)).sub
      ((hasDerivAt_coldK_one a L x).const_mul 2)
    refine h.congr_deriv ?_
    ring
  have hQ' : ∀ x, 0 ≤ x →
      0 ≤ L * ((a * L * x ^ 2 - 1) * expSq (a * L / 2) x * coldI a L x + x) := by
    intro x hx
    obtain ⟨hI0, hIx⟩ := coldI_bounds ha hL hx
    have hu : 0 ≤ a * L * x ^ 2 := by positivity
    have hE : expSq (a * L / 2) x = exp (a * L * x ^ 2 / 2) := by
      unfold expSq; congr 1; ring
    have h1 := one_sub_mul_exp_le hu
    rw [← hE] at h1
    have h2 : (1 - a * L * x ^ 2) * expSq (a * L / 2) x * coldI a L x ≤ coldI a L x := by
      have := mul_le_mul_of_nonneg_right h1 hI0
      linarith
    apply mul_nonneg hL
    have e : (a * L * x ^ 2 - 1) * expSq (a * L / 2) x * coldI a L x =
        -((1 - a * L * x ^ 2) * expSq (a * L / 2) x * coldI a L x) := by ring
    linarith
  have hmono : MonotoneOn (fun x => x * (L * expSq (a * L / 2) x * coldI a L x) -
      2 * coldK a L (fun _ => 1) x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hQd x).continuousAt.continuousWithinAt)
      (fun x _ => (hQd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hQd x).deriv]
    exact hQ' x (interior_subset hx)
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  simp only [zero_mul, coldK_zero, mul_zero, sub_zero] at h
  linarith

/-- `I(lx) ≤ lI(x)` for `l ≥ 1` (the average of the decreasing `m_ν` decreases). -/
lemma coldI_scale {a L l x : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hl : 1 ≤ l) (hx : 0 ≤ x) :
    coldI a L (l * x) ≤ l * coldI a L x := by
  have hl0 : 0 < l := by linarith
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (gw (a * L)) hl0.ne'
  simp only [mul_zero, smul_eq_mul] at h
  have e : coldI a L (l * x) = l * ∫ u in (0 : ℝ)..x, gw (a * L) (l * u) := by
    unfold coldI
    rw [h, ← mul_assoc, mul_inv_cancel₀ hl0.ne', one_mul]
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hl0.le
  have hc : Continuous fun u => gw (a * L) (l * u) :=
    (continuous_gw _).comp (continuous_const.mul continuous_id)
  refine intervalIntegral.integral_mono_on hx (hc.intervalIntegrable _ _)
    ((continuous_gw _).intervalIntegrable _ _) fun u hu => ?_
  exact gw_le_gw (mul_nonneg ha hL) hu.1 (le_mul_of_one_le_left hu.1 hl)

/-- **The scaling bound** `𝒦(lξ) ≤ l²e^{(l²-1)aLξ²/2}𝒦(ξ)` for `l ≥ 1`, `ξ ≥ 0` (the paper's
`G((1+b)z) ≤ (1+b)e^{bz}G(z)` with `l² = 1 + b`). -/
lemma coldK_one_scale {a L l ξ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hl : 1 ≤ l) (hξ : 0 ≤ ξ) :
    coldK a L (fun _ => 1) (l * ξ) ≤
      l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) ξ * coldK a L (fun _ => 1) ξ := by
  have hl0 : 0 ≤ l := by linarith
  have hc : 0 ≤ (l ^ 2 - 1) * (a * L) / 2 := by
    have h1 : 1 ≤ l ^ 2 := one_le_pow₀ hl
    have h2 : 0 ≤ (l ^ 2 - 1) * (a * L) := mul_nonneg (by linarith) (mul_nonneg ha hL)
    linarith
  have hid : ∀ x, expSq ((l ^ 2 - 1) * (a * L) / 2) x * expSq (a * L / 2) x =
      expSq (a * L / 2) (l * x) := by
    intro x; unfold expSq; rw [← exp_add]; congr 1; ring
  have hRd : ∀ x, HasDerivAt (fun x => l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x *
        coldK a L (fun _ => 1) x - coldK a L (fun _ => 1) (l * x))
      (l ^ 2 * (2 * ((l ^ 2 - 1) * (a * L) / 2) * x * expSq ((l ^ 2 - 1) * (a * L) / 2) x) *
          coldK a L (fun _ => 1) x +
        l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x * (L * expSq (a * L / 2) x * coldI a L x) -
        L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l) x := by
    intro x
    have h1 := ((hasDerivAt_expSq ((l ^ 2 - 1) * (a * L) / 2) x).const_mul (l ^ 2)).mul
      (hasDerivAt_coldK_one a L x)
    have h2 : HasDerivAt (fun x => coldK a L (fun _ => 1) (l * x))
        (L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l) x := by
      have := (hasDerivAt_coldK_one a L (l * x)).comp x ((hasDerivAt_id' x).const_mul l)
      exact this.congr_deriv (by ring)
    exact h1.sub h2
  have hR' : ∀ x, 0 ≤ x → 0 ≤
      l ^ 2 * (2 * ((l ^ 2 - 1) * (a * L) / 2) * x * expSq ((l ^ 2 - 1) * (a * L) / 2) x) *
          coldK a L (fun _ => 1) x +
        l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x * (L * expSq (a * L / 2) x * coldI a L x) -
        L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l := by
    intro x hx
    have hK0 : 0 ≤ coldK a L (fun _ => 1) x := coldK_nonneg hL hx fun _ _ => zero_le_one
    have hT1 : 0 ≤ l ^ 2 * (2 * ((l ^ 2 - 1) * (a * L) / 2) * x *
        expSq ((l ^ 2 - 1) * (a * L) / 2) x) * coldK a L (fun _ => 1) x :=
      mul_nonneg (mul_nonneg (sq_nonneg l) (mul_nonneg (mul_nonneg (by linarith) hx)
        (expSq_pos _ _).le)) hK0
    have hI := coldI_scale ha hL hl hx
    have hE := (expSq_pos (a * L / 2) (l * x)).le
    have hT : L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l ≤
        l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x *
          (L * expSq (a * L / 2) x * coldI a L x) := by
      have e : l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x *
          (L * expSq (a * L / 2) x * coldI a L x) =
          L * expSq (a * L / 2) (l * x) * (l * coldI a L x) * l := by
        rw [← hid x]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI (mul_nonneg hL hE)) hl0
    linarith
  have hmono : MonotoneOn (fun x => l ^ 2 * expSq ((l ^ 2 - 1) * (a * L) / 2) x *
      coldK a L (fun _ => 1) x - coldK a L (fun _ => 1) (l * x)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hRd x).continuousAt.continuousWithinAt)
      (fun x _ => (hRd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hRd x).deriv]
    exact hR' x (interior_subset hx)
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hξ) hξ
  simp only [mul_zero, coldK_zero, sub_zero] at h
  linarith

/-! ### The explicit supersolution -/

/-- **The supersolution** `Ω(ξ) = 1 + (c/(1+b))𝒦(√(1+b)ξ)` with `b = c/(2a)`. -/
noncomputable def coldOmega (a L c : ℝ) (ξ : ℝ) : ℝ :=
  1 + c / (1 + c / (2 * a)) * coldK a L (fun _ => 1) (√(1 + c / (2 * a)) * ξ)

/-- **`Ω` is a supersolution and is bounded by `1 + ce^{cLξ²/4}𝒦(ξ)`.** For `a, L > 0` and
`c ≥ 0`: `Ω` is continuous, `Ω(ξ) ≥ 1 + c𝒦Ω(ξ)` and `Ω(ξ) ≤ 1 + ce^{cLξ²/4}𝒦(ξ)` for
`ξ ≥ 0`. -/
theorem cold_supersolution {a L c : ℝ} (ha : 0 < a) (hL : 0 < L) (hc : 0 ≤ c) :
    Continuous (coldOmega a L c) ∧
      (∀ ξ, 0 ≤ ξ → 1 + c * coldK a L (coldOmega a L c) ξ ≤ coldOmega a L c ξ) ∧
      (∀ ξ, 0 ≤ ξ → coldOmega a L c ξ ≤
        1 + c * expSq (c * L / 4) ξ * coldK a L (fun _ => 1) ξ) := by
  set b := c / (2 * a) with hb
  have hb0 : 0 ≤ b := by positivity
  set l := √(1 + b) with hl
  have hl2 : l ^ 2 = 1 + b := Real.sq_sqrt (by linarith)
  have hl1 : 1 ≤ l := by
    have h := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + b)
    rw [Real.sqrt_one] at h
    exact h
  set C₁ := c / (1 + b) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC : C₁ * (1 + b) = c := div_mul_cancel₀ c (by linarith)
  have hba : b * a = c / 2 := by rw [hb]; field_simp
  have hLL : L⁻¹ * L = 1 := inv_mul_cancel₀ hL.ne'
  have hOm : ∀ x, coldOmega a L c x = 1 + C₁ * coldK a L (fun _ => 1) (l * x) := fun x => rfl
  -- derivatives of `Ω`
  have hd1 : ∀ x, HasDerivAt (coldOmega a L c)
      (C₁ * (L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l)) x := by
    intro x
    have h := (((hasDerivAt_coldK_one a L (l * x)).comp x
      ((hasDerivAt_id' x).const_mul l)).const_mul C₁).const_add 1
    exact h.congr_deriv (by ring)
  have hd2 : ∀ x, HasDerivAt (fun x => C₁ * (L * expSq (a * L / 2) (l * x) *
      coldI a L (l * x) * l))
      (C₁ * ((L * (a * L * (l * x)) * expSq (a * L / 2) (l * x) * coldI a L (l * x) + L) *
        l * l)) x := by
    intro x
    have h := (((hasDerivAt_coldKp a L (l * x)).comp x
      ((hasDerivAt_id' x).const_mul l)).mul_const l).const_mul C₁
    exact h.congr_deriv (by ring)
  have hcont2 : Continuous fun x => C₁ * ((L * (a * L * (l * x)) *
      expSq (a * L / 2) (l * x) * coldI a L (l * x) + L) * l * l) := by
    have h1 := (differentiable_expSq (a * L / 2)).continuous
    have h2 := continuous_coldI a L
    fun_prop
  have hcont : Continuous (coldOmega a L c) :=
    continuous_iff_continuousAt.mpr fun x => (hd1 x).continuousAt
  -- the supersolution inequality `𝒜_νΩ ≥ cΩ`
  have hsuper : ∀ x, 0 ≤ x → c * coldOmega a L c x ≤
      L⁻¹ * (C₁ * ((L * (a * L * (l * x)) * expSq (a * L / 2) (l * x) * coldI a L (l * x) + L) *
        l * l)) - a * x * (C₁ * (L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l)) := by
    intro x hx
    have hlx : 0 ≤ l * x := mul_nonneg (by linarith) hx
    have ht := coldK_one_tderiv ha.le hL.le hlx
    have key : L⁻¹ * (C₁ * ((L * (a * L * (l * x)) * expSq (a * L / 2) (l * x) *
          coldI a L (l * x) + L) * l * l)) -
        a * x * (C₁ * (L * expSq (a * L / 2) (l * x) * coldI a L (l * x) * l)) -
        c * coldOmega a L c x =
        C₁ * (c / 2) * (l * x * (L * expSq (a * L / 2) (l * x) * coldI a L (l * x)) -
          2 * coldK a L (fun _ => 1) (l * x)) := by
      rw [hOm]
      linear_combination (C₁ * l ^ 2 * (a * L * (l * x) * expSq (a * L / 2) (l * x) *
          coldI a L (l * x)) + C₁ * l ^ 2) * hLL +
        (C₁ * (a * L * (l * x) * expSq (a * L / 2) (l * x) * coldI a L (l * x) + 1)) * hl2 +
        hC + (C₁ * L * (l * x) * expSq (a * L / 2) (l * x) * coldI a L (l * x)) * hba
    have hpos : 0 ≤ C₁ * (c / 2) * (l * x * (L * expSq (a * L / 2) (l * x) *
        coldI a L (l * x)) - 2 * coldK a L (fun _ => 1) (l * x)) :=
      mul_nonneg (mul_nonneg hC₁0 (by linarith)) (by linarith)
    linarith
  refine ⟨hcont, fun ξ hξ => ?_, fun ξ hξ => ?_⟩
  · -- `Ω = Ω(0) + 𝒦(𝒜_νΩ) ≥ 1 + c𝒦Ω`
    have h0' : C₁ * (L * expSq (a * L / 2) (l * 0) * coldI a L (l * 0) * l) = 0 := by
      simp [coldI_zero]
    have hrep := coldK_of_ode (a := a) hL.ne' hd1 hd2 hcont2 h0' ξ
    have hΩ0 : coldOmega a L c 0 = 1 := by
      rw [hOm]; simp [coldK_zero]
    have hcA : Continuous fun s => L⁻¹ * (C₁ * ((L * (a * L * (l * s)) *
        expSq (a * L / 2) (l * s) * coldI a L (l * s) + L) * l * l)) -
        a * s * (C₁ * (L * expSq (a * L / 2) (l * s) * coldI a L (l * s) * l)) := by
      have h1 := (differentiable_expSq (a * L / 2)).continuous
      have h2 := continuous_coldI a L
      fun_prop
    have hmono : coldK a L (fun s => c * coldOmega a L c s) ξ ≤
        coldK a L (fun s => L⁻¹ * (C₁ * ((L * (a * L * (l * s)) *
          expSq (a * L / 2) (l * s) * coldI a L (l * s) + L) * l * l)) -
          a * s * (C₁ * (L * expSq (a * L / 2) (l * s) * coldI a L (l * s) * l))) ξ :=
      coldK_mono hL.le hξ (continuous_const.mul hcont) hcA fun s hs => hsuper s hs.1
    rw [coldK_const_mul] at hmono
    rw [hΩ0] at hrep
    linarith
  · -- the upper bound through the scaling bound
    have hsc := coldK_one_scale ha.le hL.le hl1 hξ
    have harg : (l ^ 2 - 1) * (a * L) / 2 = c * L / 4 := by
      rw [hl2]; linear_combination (L / 2) * hba
    rw [harg, hl2] at hsc
    rw [hOm]
    have h1 := mul_le_mul_of_nonneg_left hsc hC₁0
    have e : C₁ * ((1 + b) * expSq (c * L / 4) ξ * coldK a L (fun _ => 1) ξ) =
        (C₁ * (1 + b)) * expSq (c * L / 4) ξ * coldK a L (fun _ => 1) ξ := by ring
    rw [e, hC] at h1
    linarith

/-! ### The majorant -/

/-- **The Volterra form of the cold row.** If `Ψ` is `C²`, `Ψ'(0) = 0` and
`νΨ'' - aξΨ' = ℓΨ - F` on `[0, ∞)` (for the paper's `Ψ = hψ_u`, `ℓ = λ - μ`, `F = hEς` by
`(F2)`), then `Ψ = Ψ(0) + ℓ𝒦Ψ - 𝒦F` on `[0, ∞)`. -/
theorem cold_row_volterra {a L ℓ : ℝ} (hL : 0 < L) {Ψ Ψ' Ψ'' F : ℝ → ℝ}
    (hΨ : ∀ x, HasDerivAt Ψ (Ψ' x) x) (hΨ' : ∀ x, HasDerivAt Ψ' (Ψ'' x) x)
    (hc : Continuous Ψ'') (hF : Continuous F) (h0 : Ψ' 0 = 0)
    (hode : ∀ x, 0 ≤ x → L⁻¹ * Ψ'' x - a * x * Ψ' x = ℓ * Ψ x - F x) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    Ψ ξ = Ψ 0 + ℓ * coldK a L Ψ ξ - coldK a L F ξ := by
  have cΨ : Continuous Ψ := continuous_iff_continuousAt.mpr fun x => (hΨ x).continuousAt
  have cΨ' : Continuous Ψ' := continuous_iff_continuousAt.mpr fun x => (hΨ' x).continuousAt
  have hrep := coldK_of_ode (a := a) hL.ne' hΨ hΨ' hc h0 ξ
  have hA : Continuous fun s => L⁻¹ * Ψ'' s - a * s * Ψ' s := by fun_prop
  have hB : Continuous fun s => ℓ * Ψ s - F s := by fun_prop
  have h1 := coldK_congr (a := a) hL.le hξ hA hB fun s hs => hode s hs.1
  have h2 : coldK a L (fun s => ℓ * Ψ s - F s) ξ = coldK a L (fun s => ℓ * Ψ s) ξ -
      coldK a L F ξ := coldK_sub (continuous_const.mul cΨ) hF ξ
  rw [coldK_const_mul] at h2
  rw [hrep, h1, h2]
  ring

/-- **The forcing bound** `|𝒦F(ξ)| ≤ ξ(L/m_ν(ξ))∫_0^ξ m_ν|F|`; with `F = hEς` and `m_νh = m`
this is the paper's `|g| ≤ (ξ/(νm_ν(ξ)))∫_0^ξ mE|ς|`. -/
theorem cold_forcing_bound {a L ξ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {F : ℝ → ℝ}
    (hF : Continuous F) :
    |coldK a L F ξ| ≤ ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |F s| :=
  (abs_coldK_le hL hξ hF).trans
    (coldK_le ha hL hξ (continuous_abs.comp hF) fun s _ => abs_nonneg (F s))

/-- **Lemma `directv4:lem:cold`, the majorant.** If `Ψ = Ψ(0) + ℓ𝒦Ψ - g` on `[0, X]` with
`|g| ≤ G`, then `|Ψ(ξ)| ≤ (|Ψ(0)| + G)(1 + |ℓ|e^{|ℓ|Lξ²/4}𝒦(ξ))` there. -/
theorem cold_row_majorant {a L ℓ X Ψ0 G : ℝ} (ha : 0 < a) (hL : 0 < L) (hX : 0 ≤ X)
    {Ψ g : ℝ → ℝ} (hΨ : Continuous Ψ)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G) :
    ∀ ξ ∈ Icc 0 X, |Ψ ξ| ≤
      (|Ψ0| + G) * (1 + |ℓ| * expSq (|ℓ| * L / 4) ξ * coldK a L (fun _ => 1) ξ) := by
  obtain ⟨hcont, hsup, hupper⟩ := cold_supersolution ha hL (abs_nonneg ℓ)
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  set A := |Ψ0| + G with hA
  have hA0 : 0 ≤ A := by positivity
  have cabs : Continuous fun s => |Ψ s| := continuous_abs.comp hΨ
  have cAΩ : Continuous fun s => A * coldOmega a L |ℓ| s := continuous_const.mul hcont
  have hδ : ∀ ξ ∈ Icc 0 X, (fun s => |Ψ s| - A * coldOmega a L |ℓ| s) ξ ≤
      |ℓ| * coldK a L (fun s => |Ψ s| - A * coldOmega a L |ℓ| s) ξ := by
    intro ξ hξ
    show |Ψ ξ| - A * coldOmega a L |ℓ| ξ ≤
      |ℓ| * coldK a L (fun s => |Ψ s| - A * coldOmega a L |ℓ| s) ξ
    have h1 : |Ψ ξ| ≤ |Ψ0| + |ℓ| * coldK a L (fun s => |Ψ s|) ξ + G := by
      rw [heq ξ hξ]
      have i1 := abs_coldK_le (a := a) hL.le hξ.1 hΨ
      have i2 : |ℓ * coldK a L Ψ ξ| ≤ |ℓ| * coldK a L (fun s => |Ψ s|) ξ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left i1 (abs_nonneg ℓ)
      have i3 := abs_sub (Ψ0 + ℓ * coldK a L Ψ ξ) (g ξ)
      have i4 := abs_add_le Ψ0 (ℓ * coldK a L Ψ ξ)
      linarith [hG ξ hξ]
    have h2 : A + |ℓ| * coldK a L (fun s => A * coldOmega a L |ℓ| s) ξ ≤
        A * coldOmega a L |ℓ| ξ := by
      rw [coldK_const_mul]
      have := mul_le_mul_of_nonneg_left (hsup ξ hξ.1) hA0
      linarith
    have h3 : coldK a L (fun s => |Ψ s| - A * coldOmega a L |ℓ| s) ξ =
        coldK a L (fun s => |Ψ s|) ξ - coldK a L (fun s => A * coldOmega a L |ℓ| s) ξ :=
      coldK_sub cabs cAΩ ξ
    rw [h3]
    linarith
  have hneg := coldK_volterra ha.le hL.le hX (abs_nonneg ℓ) (cabs.sub cAΩ) hδ
  intro ξ hξ
  have h1 : |Ψ ξ| - A * coldOmega a L |ℓ| ξ ≤ 0 := hneg ξ hξ
  have h2 := mul_le_mul_of_nonneg_left (hupper ξ hξ.1) hA0
  linarith

/-- **Lemma `directv4:lem:cold`, `Φ₊ ≤ 1 + e|λ - μ|𝒦`.** Under `|ℓ|LX²/4 ≤ 1` (the paper's
`bz ≤ 1` on `[0, ξ₋]`), `|Ψ(ξ)| ≤ (|Ψ(0)| + G)(1 + e|ℓ|𝒦(ξ))` on `[0, X]`. -/
theorem cold_row_majorant_e {a L ℓ X Ψ0 G : ℝ} (ha : 0 < a) (hL : 0 < L) (hX : 0 ≤ X)
    (hsmall : |ℓ| * L * X ^ 2 / 4 ≤ 1) {Ψ g : ℝ → ℝ} (hΨ : Continuous Ψ)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G) :
    ∀ ξ ∈ Icc 0 X, |Ψ ξ| ≤ (|Ψ0| + G) * (1 + exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ) := by
  intro ξ hξ
  have h := cold_row_majorant ha hL hX hΨ heq hG ξ hξ
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  have hK0 : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL.le hξ.1 fun _ _ => zero_le_one
  have hexp : expSq (|ℓ| * L / 4) ξ ≤ exp 1 := by
    unfold expSq
    apply exp_le_exp.mpr
    have h1 : ξ ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hξ.1 hξ.2 2
    have h2 : 0 ≤ |ℓ| * L / 4 := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have h1 : |ℓ| * expSq (|ℓ| * L / 4) ξ * coldK a L (fun _ => 1) ξ ≤
      exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (abs_nonneg ℓ)) hK0
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ |Ψ0| + G)
  linarith

/-! ### The centre value and the assembled bound -/

lemma coldK_one_mono {a L s t : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) (hst : s ≤ t) :
    coldK a L (fun _ => 1) s ≤ coldK a L (fun _ => 1) t := by
  have hc := continuous_coldIntegrand (a := a) (L := L) (Φ := fun _ => (1 : ℝ)) continuous_const
  have h := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 s)
    (hc.intervalIntegrable (μ := volume) s t)
  have h2 : 0 ≤ ∫ x in s..t, L * expSq (a * L / 2) x * ∫ u in (0 : ℝ)..x, gw (a * L) u * 1 :=
    intervalIntegral.integral_nonneg hst fun x hx =>
      mul_nonneg (mul_nonneg hL (expSq_pos _ _).le)
        (intervalIntegral.integral_nonneg (hs.trans hx.1) fun u _ =>
          mul_nonneg (gw_pos _ _).le zero_le_one)
  simp only [coldK]
  linarith

/-- **Lemma `directv4:lem:cold`, closeness near the centre.** If `Ψ = Ψ(0) + ℓ𝒦Ψ - g` on
`[0, X]` with `|g| ≤ G`, and on `[0, r] ⊆ [0, X]` the factor `|ℓ|𝒦(r)Ω_r ≤ ¼` is small, where
`Ω_r = 1 + |ℓ|e^{|ℓ|Lr²/4}𝒦(r)`, then `|Ψ - Ψ(0)| ≤ ½|Ψ(0)| + 2G` on `[0, r]` (the paper:
`|λ-μ|𝒦` is tiny on `[0, a^{-1/2}]`). -/
theorem cold_centre_close {a L ℓ X r Ψ0 G : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 ≤ r)
    (hrX : r ≤ X) {Ψ g : ℝ → ℝ} (hΨ : Continuous Ψ)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G)
    (hsmall : |ℓ| * coldK a L (fun _ => 1) r *
      (1 + |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r) ≤ 1 / 4) :
    ∀ ξ ∈ Icc 0 r, |Ψ ξ - Ψ0| ≤ |Ψ0| / 2 + 2 * G := by
  have hX : 0 ≤ X := hr.trans hrX
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  set A := |Ψ0| + G with hA
  have hA0 : 0 ≤ A := by positivity
  set Ωr := 1 + |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r with hΩr
  have hc4 : 0 ≤ |ℓ| * L / 4 := by positivity
  have hmaj := cold_row_majorant ha hL hX hΨ heq hG
  have hbound : ∀ s ∈ Icc 0 r, |Ψ s| ≤ A * Ωr := by
    intro s hs
    have h1 := hmaj s ⟨hs.1, hs.2.trans hrX⟩
    have hK := coldK_one_mono (a := a) hL.le hs.1 hs.2
    have hK0 : 0 ≤ coldK a L (fun _ => 1) s := coldK_nonneg hL.le hs.1 fun _ _ => zero_le_one
    have hE := expSq_le_expSq hc4 hs.1 hs.2
    have h2 : |ℓ| * expSq (|ℓ| * L / 4) s * coldK a L (fun _ => 1) s ≤
        |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r :=
      mul_le_mul (mul_le_mul_of_nonneg_left hE (abs_nonneg ℓ)) hK hK0
        (mul_nonneg (abs_nonneg ℓ) (expSq_pos _ _).le)
    have h3 := mul_le_mul_of_nonneg_left (add_le_add_left h2 1) hA0
    linarith
  intro ξ hξ
  have hξX : ξ ∈ Icc 0 X := ⟨hξ.1, hξ.2.trans hrX⟩
  have cabs : Continuous fun s => |Ψ s| := continuous_abs.comp hΨ
  have hmono : coldK a L (fun s => |Ψ s|) ξ ≤ coldK a L (fun s => (A * Ωr) * 1) ξ :=
    coldK_mono hL.le hξ.1 cabs continuous_const fun s hs =>
      by rw [mul_one]; exact hbound s ⟨hs.1, hs.2.trans hξ.2⟩
  rw [coldK_const_mul] at hmono
  have hKξ := coldK_one_mono (a := a) hL.le hξ.1 hξ.2
  have hK0 : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL.le hξ.1 fun _ _ => zero_le_one
  have hΩ0 : 0 ≤ Ωr := by
    have : 0 ≤ coldK a L (fun _ => 1) r := coldK_nonneg hL.le hr fun _ _ => zero_le_one
    have : 0 ≤ |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r :=
      mul_nonneg (mul_nonneg (abs_nonneg ℓ) (expSq_pos _ _).le) this
    linarith
  have hdiff : |Ψ ξ - Ψ0| ≤ |ℓ| * coldK a L (fun s => |Ψ s|) ξ + G := by
    rw [heq ξ hξX]
    have e : Ψ0 + ℓ * coldK a L Ψ ξ - g ξ - Ψ0 = ℓ * coldK a L Ψ ξ - g ξ := by ring
    rw [e]
    have i1 := abs_sub (ℓ * coldK a L Ψ ξ) (g ξ)
    have i2 : |ℓ * coldK a L Ψ ξ| ≤ |ℓ| * coldK a L (fun s => |Ψ s|) ξ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_coldK_le hL.le hξ.1 hΨ) (abs_nonneg ℓ)
    linarith [hG ξ hξX]
  have h1 : |ℓ| * coldK a L (fun s => |Ψ s|) ξ ≤ |ℓ| * coldK a L (fun _ => 1) r * Ωr * A := by
    have i1 := mul_le_mul_of_nonneg_left hmono (abs_nonneg ℓ)
    have i2 : |ℓ| * (A * Ωr * coldK a L (fun _ => 1) ξ) ≤
        |ℓ| * (A * Ωr * coldK a L (fun _ => 1) r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hKξ (mul_nonneg hA0 hΩ0))
        (abs_nonneg ℓ)
    have e : |ℓ| * (A * Ωr * coldK a L (fun _ => 1) r) =
        |ℓ| * coldK a L (fun _ => 1) r * Ωr * A := by ring
    linarith
  have h2 : |ℓ| * coldK a L (fun _ => 1) r * Ωr * A ≤ 1 / 4 * A :=
    mul_le_mul_of_nonneg_right hsmall hA0
  have h3 := abs_nonneg Ψ0
  linarith

/-- **Lemma `directv4:lem:cold`, the centre value.** If `|Ψ - Ψ(0)| ≤ ½|Ψ(0)| + 2G` on
`[0, r]`, `w ≥ w₀ > 0` there and `∫_0^r wΨ² ≤ N²`, then `|Ψ(0)| ≤ 2N/√(w₀r) + 4G`. With
`w = h^{-2}m = e^{-a(L-½)ξ²} ≥ e^{-(L-½)}` on `r = a^{-1/2}` and `N = ‖ψ‖` this is the paper's
`|Ψ(0)| ≤ Ca^{1/4}‖ψ‖ + 4 sup|g|`. -/
theorem cold_centre_value {r w₀ N Ψ0 G : ℝ} (hr : 0 < r) (hw₀ : 0 < w₀) (hN : 0 ≤ N)
    {Ψ w : ℝ → ℝ} (hΨ : Continuous Ψ) (hw : Continuous w) (hwlow : ∀ x ∈ Icc 0 r, w₀ ≤ w x)
    (hclose : ∀ x ∈ Icc 0 r, |Ψ x - Ψ0| ≤ |Ψ0| / 2 + 2 * G)
    (hL2 : ∫ x in (0 : ℝ)..r, w x * Ψ x ^ 2 ≤ N ^ 2) :
    |Ψ0| ≤ 2 * N / √(w₀ * r) + 4 * G := by
  have hsq : 0 < √(w₀ * r) := Real.sqrt_pos.mpr (mul_pos hw₀ hr)
  have hq : 0 ≤ 2 * N / √(w₀ * r) := div_nonneg (by linarith) hsq.le
  by_cases hD : |Ψ0| / 2 - 2 * G ≤ 0
  · linarith
  · have hD' : 0 < |Ψ0| / 2 - 2 * G := not_le.mp hD
    set D := |Ψ0| / 2 - 2 * G with hDdef
    have hlow : ∀ x ∈ Icc 0 r, w₀ * D ^ 2 ≤ w x * Ψ x ^ 2 := by
      intro x hx
      have h1 := hclose x hx
      have h2 : D ≤ |Ψ x| := by
        have i1 := abs_sub_abs_le_abs_sub Ψ0 (Ψ x)
        rw [abs_sub_comm] at i1
        linarith
      have h3 : D ^ 2 ≤ Ψ x ^ 2 := by
        rw [← sq_abs (Ψ x)]
        exact pow_le_pow_left₀ hD'.le h2 2
      exact mul_le_mul (hwlow x hx) h3 (sq_nonneg D) (hw₀.le.trans (hwlow x hx))
    have hint : r * (w₀ * D ^ 2) ≤ ∫ x in (0 : ℝ)..r, w x * Ψ x ^ 2 := by
      have := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => w₀ * D ^ 2)
        (g := fun x => w x * Ψ x ^ 2) hr.le intervalIntegrable_const
        ((hw.mul (hΨ.pow 2)).intervalIntegrable _ _) hlow
      rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    have h1 : (w₀ * r) * D ^ 2 ≤ N ^ 2 := by
      have e : (w₀ * r) * D ^ 2 = r * (w₀ * D ^ 2) := by ring
      linarith
    have h3 : (√(w₀ * r) * D) ^ 2 ≤ N ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hw₀ hr).le]
      exact h1
    have h2 : √(w₀ * r) * D ≤ N := by
      have hsD : 0 ≤ √(w₀ * r) * D := mul_nonneg hsq.le hD'.le
      nlinarith
    have h4 : D ≤ N / √(w₀ * r) := by
      rw [le_div_iff₀ hsq]
      linarith
    have e : 2 * N / √(w₀ * r) = 2 * (N / √(w₀ * r)) := by ring
    linarith

/-- **Lemma `directv4:lem:cold`, assembled.** Let `Ψ = Ψ(0) + ℓ𝒦Ψ - g` on `[0, X]` (the paper's
`X = ξ₋`, `ℓ = λ - μ`) with `|g| ≤ G`, and assume `|ℓ| ≤ C₀μ`, `|ℓ|LX²/4 ≤ 1` (`bz ≤ 1`),
`μ𝒦(X) ≤ 12`, the smallness of `|ℓ|𝒦` on `[0, r]`, and the `L²` bound
`∫_0^r wΨ² ≤ N²` with `w ≥ w₀ > 0` on `[0, r]`. Then
`sup_{[0,X]}|Ψ| ≤ (1 + 12eC₀)(2N/√(w₀r) + 5G)`; with `r = a^{-1/2}`, `w₀ = e^{-(L-½)}`,
`N = ‖ψ‖` and `G ≤ N(a)P^{L+2-M}‖ψ‖` this is the statement of the lemma. -/
theorem cold_row_bound {a L ℓ X r C₀ μ Ψ0 G w₀ N : ℝ} (ha : 0 < a) (hL : 0 < L) (hr : 0 < r)
    (hrX : r ≤ X) (hw₀ : 0 < w₀) (hN : 0 ≤ N) (hC₀ : 0 ≤ C₀) (hμ : 0 ≤ μ)
    {Ψ g w : ℝ → ℝ} (hΨ : Continuous Ψ) (hw : Continuous w)
    (heq : ∀ ξ ∈ Icc 0 X, Ψ ξ = Ψ0 + ℓ * coldK a L Ψ ξ - g ξ)
    (hG : ∀ ξ ∈ Icc 0 X, |g ξ| ≤ G)
    (hℓ : |ℓ| ≤ C₀ * μ) (hbz : |ℓ| * L * X ^ 2 / 4 ≤ 1)
    (hμK : μ * coldK a L (fun _ => 1) X ≤ 12)
    (hsmall : |ℓ| * coldK a L (fun _ => 1) r *
      (1 + |ℓ| * expSq (|ℓ| * L / 4) r * coldK a L (fun _ => 1) r) ≤ 1 / 4)
    (hwlow : ∀ x ∈ Icc 0 r, w₀ ≤ w x) (hL2 : ∫ x in (0 : ℝ)..r, w x * Ψ x ^ 2 ≤ N ^ 2) :
    ∀ ξ ∈ Icc 0 X, |Ψ ξ| ≤ (1 + 12 * exp 1 * C₀) * (2 * N / √(w₀ * r) + 5 * G) := by
  have hX : 0 ≤ X := hr.le.trans hrX
  have hG0 : 0 ≤ G := le_trans (abs_nonneg _) (hG 0 ⟨le_rfl, hX⟩)
  have hclose := cold_centre_close ha hL hr.le hrX hΨ heq hG hsmall
  have hΨ0 := cold_centre_value hr hw₀ hN hΨ hw hwlow hclose hL2
  have hmaj := cold_row_majorant_e ha hL hX hbz hΨ heq hG
  intro ξ hξ
  have h1 := hmaj ξ hξ
  have hK := coldK_one_mono (a := a) hL.le hξ.1 hξ.2
  have hK0 : 0 ≤ coldK a L (fun _ => 1) ξ := coldK_nonneg hL.le hξ.1 fun _ _ => zero_le_one
  have h2 : exp 1 * |ℓ| * coldK a L (fun _ => 1) ξ ≤ 12 * exp 1 * C₀ := by
    have i1 : |ℓ| * coldK a L (fun _ => 1) ξ ≤ C₀ * μ * coldK a L (fun _ => 1) X :=
      mul_le_mul hℓ hK hK0 (mul_nonneg hC₀ hμ)
    have i2 : C₀ * μ * coldK a L (fun _ => 1) X ≤ C₀ * 12 := by
      have := mul_le_mul_of_nonneg_left hμK hC₀
      linarith
    have i3 := mul_le_mul_of_nonneg_left (i1.trans i2) (exp_pos 1).le
    linarith
  have hA : 0 ≤ |Ψ0| + G := by positivity
  have h3 : |Ψ ξ| ≤ (|Ψ0| + G) * (1 + 12 * exp 1 * C₀) := by
    have := mul_le_mul_of_nonneg_left (add_le_add_left h2 1) hA
    linarith
  have h4 : |Ψ0| + G ≤ 2 * N / √(w₀ * r) + 5 * G := by linarith
  have h5 : 0 ≤ 1 + 12 * exp 1 * C₀ := by positivity
  calc |Ψ ξ| ≤ (|Ψ0| + G) * (1 + 12 * exp 1 * C₀) := h3
    _ ≤ (2 * N / √(w₀ * r) + 5 * G) * (1 + 12 * exp 1 * C₀) :=
        mul_le_mul_of_nonneg_right h4 h5
    _ = (1 + 12 * exp 1 * C₀) * (2 * N / √(w₀ * r) + 5 * G) := by ring

end ThermoBlowup
