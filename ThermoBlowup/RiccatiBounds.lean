/-
# Riccati bounds for the reference fuel (Lemma `rc9:riccati` (b), (c))

With `g = -∂_η log f` and `b₀ = ax/(νP) ≥ 0`, the fuel equation becomes the Riccati equation
`g_η = g² + b₀ g - q_β + μ/(νP²)`. Part (a) (`g ≤ ḡ`) is `riccati_le` in `ElementaryTools.lean`.

> **(b)** Put `g_* = ½√c_h` and `ϱ = g_*/(4 + 4g_*)`. For large `β`, `g ≥ g_*` on
> `η_h ≤ η ≤ ϱP`.
>
> **(c)** Let `η₀ ≥ η_h` be fixed with `q(η) ≥ 0.46` for `η ≥ η₀`. For every fixed `K₁` and
> large `β`, `0.6 ≤ g ≤ ḡ` on `η₀ ≤ η ≤ K₁ log P`.

The paper's inputs enter as explicit hypotheses:
* (H3)(i) as `q ≥ c_h` on `[η_h, η(2)]`, where `η(2) = c₀ + P`;
* "`b₀ + μ/(νP²) ≤ c_h/8` for large `β`" as a hypothesis on that interval;
* part (a) as `g ≤ 1`, i.e. `∂_η log f ≥ -1`;
* (H2) as `f(η_h) ≥ δ > 0`, and (H3)(iii) as `f(η(2)) ≤ C_f`;
* for (c), (H2) as `q_β ≥ 0.455` and the smallness as `b₀ + μ/(νP²) ≤ 0.01` on
  `[η₀, K₁ log P + 40]`.

"For large `β`" becomes "for `P ≥ P₀`", with `P₀` depending only on the fixed constants.

The proofs follow the paper. Every "while ..., `g` decreases at a definite rate, and it cannot
return" step is a barrier comparison (`le_barrier`).
-/
import ThermoBlowup.ElementaryTools
import ThermoBlowup.RealCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Real Set Filter Topology

namespace ThermoBlowup

/-- Barrier comparison: if `g(a) ≤ B(a)` and `g' < B'` wherever `g = B`, then `g ≤ B` on
`[a, b]`. -/
lemma le_barrier {g g' B B' : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (hB : ∀ x ∈ Icc a b, HasDerivAt B (B' x) x)
    (ha : g a ≤ B a) (hcross : ∀ x ∈ Ico a b, g x = B x → g' x < B' x) :
    ∀ x ∈ Icc a b, g x ≤ B x :=
  fun _ hx => image_le_of_deriv_right_lt_deriv_boundary'
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hg y (Ico_subset_Icc_self hy)).hasDerivWithinAt) ha
    (fun y hy => (hB y hy).continuousAt.continuousWithinAt)
    (fun y hy => (hB y (Ico_subset_Icc_self hy)).hasDerivWithinAt) hcross hx

set_option maxHeartbeats 400000 in
/-- **Lemma `rc9:riccati` (b).** Let `0 < c_h < 1`, `g_* = ½√c_h` and `ϱ = g_*/(4 + 4g_*)`.
There is `P₀` (depending only on `c_h, δ, C_f, c₀, η_h`) such that for `P ≥ P₀`: if `f > 0`
satisfies `f' = -g f` on `[η_h, c₀ + P]`, `g` solves `g' = g² + b₀ g - q + κ` there with
`b₀ ≥ 0`, `b₀ + κ ≤ c_h/8`, `q ≥ c_h` and `g ≤ 1` (part (a)), and `f(η_h) ≥ δ`,
`f(c₀ + P) ≤ C_f`, then `g ≥ g_*` on `[η_h, ϱP]`. -/
theorem riccati_lower {c_h δ C_f c₀ η_h : ℝ} (hch : 0 < c_h) (hch1 : c_h < 1) (hδ : 0 < δ) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, ∀ (f g g' q b₀ : ℝ → ℝ) (κ : ℝ),
      (∀ η ∈ Icc η_h (c₀ + P), 0 < f η) →
      (∀ η ∈ Icc η_h (c₀ + P), HasDerivAt f (-(g η) * f η) η) →
      (∀ η ∈ Icc η_h (c₀ + P), HasDerivAt g (g' η) η) →
      (∀ η ∈ Icc η_h (c₀ + P), g' η = g η ^ 2 + b₀ η * g η - q η + κ) →
      (∀ η ∈ Icc η_h (c₀ + P), 0 ≤ b₀ η ∧ b₀ η + κ ≤ c_h / 8) →
      (∀ η ∈ Icc η_h (c₀ + P), c_h ≤ q η) →
      (∀ η ∈ Icc η_h (c₀ + P), g η ≤ 1) →
      δ ≤ f η_h → f (c₀ + P) ≤ C_f →
      ∀ η ∈ Icc η_h (√c_h / 2 / (4 + 4 * (√c_h / 2)) * P), √c_h / 2 ≤ g η := by
  set gs := √c_h / 2 with hgs
  have hsq : √c_h ^ 2 = c_h := sq_sqrt hch.le
  have hs0 : 0 < √c_h := sqrt_pos.mpr hch
  have hs1 : √c_h < 1 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact sqrt_lt_sqrt hch.le hch1
  have hgs0 : 0 < gs := by positivity
  have hgs2 : gs ^ 2 = c_h / 4 := by rw [hgs, div_pow, hsq]; norm_num
  have hgs1 : gs < 1 / 2 := by rw [hgs]; linarith
  set ϱ := gs / (4 + 4 * gs) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ1 : ϱ < 1 / 4 := by
    rw [hϱ, div_lt_iff₀ (by positivity)]
    linarith
  have hϱeq : (1 + gs) * ϱ = gs / 4 := by
    rw [hϱ]
    field_simp
  set D := 2 / √c_h with hD
  have hD0 : 0 < D := by positivity
  have hcD : c_h / 2 * D = 2 * gs := by
    rw [hD, hgs]
    field_simp
    nlinarith [hsq]
  set K₀ := η_h + gs * c₀ - (1 + gs) * D with hK₀
  refine ⟨max (2 * (D + |c₀|)) ((C_f / δ - K₀) / (3 / 4 * gs) + 1), ?_⟩
  intro P hP f g g' q b₀ κ hfpos hfd hgd hric hb hq hg1 hfh hf2 η hη
  by_contra hcon
  push Not at hcon
  have hP1 : 2 * (D + |c₀|) ≤ P := le_trans (le_max_left _ _) hP
  have hP2 : (C_f / δ - K₀) / (3 / 4 * gs) + 1 ≤ P := le_trans (le_max_right _ _) hP
  have hP0 : 0 ≤ P := by have := abs_nonneg c₀; linarith
  have hηh : η_h ≤ η := hη.1
  have hηϱ : η ≤ ϱ * P := hη.2
  have hη2 : η + D ≤ c₀ + P := by
    have h1 : ϱ * P ≤ P / 4 := by nlinarith
    have h2 := neg_abs_le c₀
    linarith
  have hsub : ∀ x ∈ Icc η (c₀ + P), x ∈ Icc η_h (c₀ + P) :=
    fun x hx => ⟨le_trans hηh hx.1, hx.2⟩
  -- Phase 1: `g` falls at rate `c_h/2` while `|g| ≤ g_*`, down to `-g_*` at `η + D`.
  have hph1 := le_barrier (g := g) (g' := g') (B := fun x => gs - c_h / 2 * (x - η))
    (B' := fun _ => -(c_h / 2)) (a := η) (b := η + D)
    (fun x hx => hgd x (hsub x ⟨hx.1, le_trans hx.2 hη2⟩))
    (fun x _ => (((hasDerivAt_id' x).sub_const η).const_mul (c_h / 2) |>.const_sub gs).congr_deriv
      (by ring))
    (by simp only [sub_self, mul_zero, sub_zero]; exact hcon.le)
    (fun x hx hgx => by
      have hxI := hsub x ⟨hx.1, le_trans hx.2.le hη2⟩
      have hgx' : g x = gs - c_h / 2 * (x - η) := hgx
      have hB1 : gs - c_h / 2 * (x - η) ≤ gs := by nlinarith [hx.1]
      have hB2 : -gs ≤ gs - c_h / 2 * (x - η) := by
        have : c_h / 2 * (x - η) ≤ c_h / 2 * D :=
          mul_le_mul_of_nonneg_left (by linarith [hx.2]) (by positivity)
        linarith
      rw [hric x hxI]
      obtain ⟨hb0, hbk⟩ := hb x hxI
      have hqx := hq x hxI
      have hg1' : g x ≤ gs := by rw [hgx']; exact hB1
      have hg2' : -gs ≤ g x := by rw [hgx']; exact hB2
      have hsqg : g x ^ 2 ≤ gs ^ 2 := by nlinarith
      have hbg : b₀ x * g x ≤ b₀ x := by nlinarith
      linarith)
  have hgD : g (η + D) ≤ -gs := by
    have := hph1 (η + D) ⟨by linarith, le_rfl⟩
    linarith
  -- Phase 2: `g` cannot come back above `-g_*`.
  have hph2 := le_barrier (g := g) (g' := g') (B := fun _ => -gs) (B' := fun _ => 0)
    (a := η + D) (b := c₀ + P)
    (fun x hx => hgd x ⟨le_trans hηh (le_trans (by linarith) hx.1), hx.2⟩)
    (fun x _ => hasDerivAt_const x (-gs)) hgD
    (fun x hx hgx => by
      have hxI : x ∈ Icc η_h (c₀ + P) := ⟨le_trans hηh (le_trans (by linarith) hx.1), hx.2.le⟩
      have hgx' : g x = -gs := hgx
      rw [hric x hxI, hgx']
      obtain ⟨hb0, hbk⟩ := hb x hxI
      have hqx := hq x hxI
      have : 0 ≤ b₀ x * gs := mul_nonneg hb0 hgs0.le
      nlinarith)
  -- Phase 3: integrate `∂ log f = -g`.
  have hlogd : ∀ x ∈ Icc η_h (c₀ + P), HasDerivAt (fun y => log (f y)) (-(g x)) x := by
    intro x hx
    refine ((hfd x hx).log (hfpos x hx).ne').congr_deriv ?_
    field_simp [(hfpos x hx).ne']
  have hL1 : -(η + D) - -η_h ≤ log (f (η + D)) - log (f η_h) :=
    sub_le_sub_of_hasDerivAt_le (φ := fun y => -y) (φ' := fun _ => -1)
      (ψ := fun y => log (f y)) (ψ' := fun x => -(g x)) (by linarith)
      (fun t _ => (hasDerivAt_id' t).fun_neg)
      (fun t ht => hlogd t ⟨ht.1, le_trans ht.2 hη2⟩)
      (fun t ht => by linarith [hg1 t ⟨ht.1, le_trans ht.2 hη2⟩])
  have hL2 : gs * (c₀ + P) - gs * (η + D) ≤ log (f (c₀ + P)) - log (f (η + D)) :=
    sub_le_sub_of_hasDerivAt_le (φ := fun y => gs * y) (φ' := fun _ => gs)
      (ψ := fun y => log (f y)) (ψ' := fun x => -(g x)) hη2
      (fun t _ => ((hasDerivAt_id' t).const_mul gs).congr_deriv (mul_one gs))
      (fun t ht => hlogd t ⟨le_trans hηh (le_trans (by linarith) ht.1), ht.2⟩)
      (fun t ht => by have := hph2 t ht; linarith)
  have hE : log δ + (K₀ + 3 / 4 * gs * P) ≤ log (f (c₀ + P)) := by
    have h1 : log δ ≤ log (f η_h) := log_le_log hδ hfh
    have h3 : (1 + gs) * η ≤ (1 + gs) * (ϱ * P) := mul_le_mul_of_nonneg_left hηϱ (by linarith)
    have h4 : (1 + gs) * (ϱ * P) = gs / 4 * P := by rw [← mul_assoc, hϱeq]
    have e1 : gs * (c₀ + P) - gs * (η + D) = gs * c₀ + gs * P - gs * η - gs * D := by ring
    have e2 : (1 + gs) * η = η + gs * η := by ring
    have e3 : (1 + gs) * D = D + gs * D := by ring
    rw [hK₀]
    linarith
  have hfE : δ * exp (K₀ + 3 / 4 * gs * P) ≤ f (c₀ + P) := by
    calc δ * exp (K₀ + 3 / 4 * gs * P) = exp (log δ + (K₀ + 3 / 4 * gs * P)) := by
          rw [exp_add (log δ), exp_log hδ]
      _ ≤ exp (log (f (c₀ + P))) := exp_le_exp.mpr hE
      _ = f (c₀ + P) := exp_log (hfpos (c₀ + P) ⟨le_trans hηh (by linarith), le_rfl⟩)
  have hbig : C_f < δ * exp (K₀ + 3 / 4 * gs * P) := by
    have h1 := add_one_le_exp (K₀ + 3 / 4 * gs * P)
    have h2 : C_f / δ < K₀ + 3 / 4 * gs * P := by
      have h3 : (C_f / δ - K₀) / (3 / 4 * gs) < P := by linarith
      rw [div_lt_iff₀ (by positivity)] at h3
      linarith
    rw [div_lt_iff₀ hδ] at h2
    nlinarith
  linarith

/-- **Lemma `rc9:riccati` (c), the trapping step.** On an interval `[η₀, η₁]` where
`g' = g² + b₀ g - q + κ` with `b₀ ≥ 0`, `b₀ + κ ≤ 0.01`, `q ≥ 0.455` and `g ≥ g_* > 0`
(part (b)), one has `g ≥ 0.6` on `[η₀, η₁ - 20]`. -/
theorem riccati_trap {η₀ η₁ gs κ : ℝ} {g g' q b₀ : ℝ → ℝ} (hgs : 0 < gs)
    (hd : ∀ η ∈ Icc η₀ η₁, HasDerivAt g (g' η) η)
    (hric : ∀ η ∈ Icc η₀ η₁, g' η = g η ^ 2 + b₀ η * g η - q η + κ)
    (hb : ∀ η ∈ Icc η₀ η₁, 0 ≤ b₀ η ∧ b₀ η + κ ≤ 1 / 100)
    (hq : ∀ η ∈ Icc η₀ η₁, 455 / 1000 ≤ q η)
    (hlow : ∀ η ∈ Icc η₀ η₁, gs ≤ g η) :
    ∀ η ∈ Icc η₀ (η₁ - 20), 3 / 5 ≤ g η := by
  intro η hη
  by_contra hcon
  push Not at hcon
  have hη1 : η + 20 ≤ η₁ := by linarith [hη.2]
  have hsub : ∀ x ∈ Icc η (η + 20), x ∈ Icc η₀ η₁ :=
    fun x hx => ⟨le_trans hη.1 hx.1, le_trans hx.2 hη1⟩
  have hbar := le_barrier (g := g) (g' := g') (B := fun x => 3 / 5 - 3 / 100 * (x - η))
    (B' := fun _ => -(3 / 100)) (a := η) (b := η + 20)
    (fun x hx => hd x (hsub x hx))
    (fun x _ => (((hasDerivAt_id' x).sub_const η).const_mul (3 / 100) |>.const_sub (3 / 5)).congr_deriv
      (by ring))
    (by simp only [sub_self, mul_zero, sub_zero]; exact hcon.le)
    (fun x hx hgx => by
      have hxI := hsub x (Ico_subset_Icc_self hx)
      have hgx' : g x = 3 / 5 - 3 / 100 * (x - η) := hgx
      have hg1 : g x ≤ 3 / 5 := by rw [hgx']; nlinarith [hx.1]
      have hg0 : 0 ≤ g x := le_trans hgs.le (hlow x hxI)
      obtain ⟨hb0, hbk⟩ := hb x hxI
      have hqx := hq x hxI
      rw [hric x hxI]
      have : g x ^ 2 ≤ 9 / 25 := by nlinarith
      have : b₀ x * g x ≤ b₀ x := by nlinarith
      linarith)
  have h20 := hbar (η + 20) ⟨by linarith, le_rfl⟩
  have hlow20 := hlow (η + 20) (hsub (η + 20) ⟨by linarith, le_rfl⟩)
  linarith

/-- **Lemma `rc9:riccati` (c).** Under the hypotheses of part (b) on `[η_h, c₀ + P]`, if
moreover `η_h ≤ η₀` and `q ≥ 0.455`, `b₀ + κ ≤ 0.01` on `[η₀, K₁ log P + 40]` (hypothesis
(H2) and the smallness of `b₀ + μ/(νP²)`), then for all sufficiently large `P`,
`g ≥ 0.6` on `[η₀, K₁ log P]`. (The upper bound `g ≤ ḡ` is part (a), `riccati_le`.) -/
theorem riccati_large {c_h δ C_f c₀ η_h η₀ K₁ : ℝ} (hch : 0 < c_h) (hch1 : c_h < 1)
    (hδ : 0 < δ) (hη₀ : η_h ≤ η₀) :
    ∃ P₀ : ℝ, ∀ P ≥ P₀, ∀ (f g g' q b₀ : ℝ → ℝ) (κ : ℝ),
      (∀ η ∈ Icc η_h (c₀ + P), 0 < f η) →
      (∀ η ∈ Icc η_h (c₀ + P), HasDerivAt f (-(g η) * f η) η) →
      (∀ η ∈ Icc η_h (c₀ + P), HasDerivAt g (g' η) η) →
      (∀ η ∈ Icc η_h (c₀ + P), g' η = g η ^ 2 + b₀ η * g η - q η + κ) →
      (∀ η ∈ Icc η_h (c₀ + P), 0 ≤ b₀ η ∧ b₀ η + κ ≤ c_h / 8) →
      (∀ η ∈ Icc η_h (c₀ + P), c_h ≤ q η) →
      (∀ η ∈ Icc η_h (c₀ + P), g η ≤ 1) →
      δ ≤ f η_h → f (c₀ + P) ≤ C_f →
      (∀ η ∈ Icc η₀ (K₁ * log P + 40), 455 / 1000 ≤ q η ∧ b₀ η + κ ≤ 1 / 100) →
      ∀ η ∈ Icc η₀ (K₁ * log P), 3 / 5 ≤ g η := by
  obtain ⟨P₁, hP₁⟩ := riccati_lower (C_f := C_f) (c₀ := c₀) (η_h := η_h) hch hch1 hδ
  set gs := √c_h / 2 with hgs
  have hgs0 : 0 < gs := by have := sqrt_pos.mpr hch; positivity
  set ϱ := gs / (4 + 4 * gs) with hϱ
  have hϱ0 : 0 < ϱ := by positivity
  have hϱ1 : ϱ < 1 / 4 := by
    rw [hϱ, div_lt_iff₀ (by positivity)]
    have : gs < 1 / 2 := by
      have h1 : √c_h < 1 := by
        rw [show (1 : ℝ) = √1 by simp]
        exact sqrt_lt_sqrt hch.le hch1
      rw [hgs]; linarith
    linarith
  -- thresholds: `P ≥ P₁`, `K₁ log P + 40 ≤ ϱ P`, and `ϱ P ≤ c₀ + P`
  set T := max (max P₁ 1) (max ((4 * |K₁| / ϱ) ^ 2) (max (80 / ϱ) (2 * |c₀|))) with hT
  refine ⟨T, fun P hP f g g' q b₀ κ hfpos hfd hgd hric hb hq hg1 hfh hf2 hc => ?_⟩
  have hPP₁ : P₁ ≤ P := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hP
  have hP1 : 1 ≤ P := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hP
  have hPK : (4 * |K₁| / ϱ) ^ 2 ≤ P :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hP
  have hP80 : 80 / ϱ ≤ P :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hP
  have hPc : 2 * |c₀| ≤ P :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hP
  have hP0 : 0 < P := by linarith
  -- `K₁ log P + 40 ≤ ϱ P`
  have hlog : K₁ * log P + 40 ≤ ϱ * P := by
    have h1 : log P ≤ P ^ (1 / 2 : ℝ) / (1 / 2) := log_le_rpow_div hP0.le (by norm_num)
    have hsqrtP : P ^ (1 / 2 : ℝ) = √P := (sqrt_eq_rpow P).symm
    rw [hsqrtP] at h1
    have hlog0 : 0 ≤ log P := log_nonneg hP1
    have h2 : K₁ * log P ≤ |K₁| * (2 * √P) := by
      calc K₁ * log P ≤ |K₁| * log P := mul_le_mul_of_nonneg_right (le_abs_self K₁) hlog0
        _ ≤ |K₁| * (2 * √P) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg K₁)
    have h3 : 4 * |K₁| / ϱ ≤ √P := by
      rw [show (4 * |K₁| / ϱ) = √((4 * |K₁| / ϱ) ^ 2) by
        rw [sqrt_sq (by positivity)]]
      exact sqrt_le_sqrt hPK
    have h4 : |K₁| * (2 * √P) ≤ ϱ * P / 2 := by
      have hsP : √P * √P = P := mul_self_sqrt hP0.le
      have : 4 * |K₁| ≤ ϱ * √P := by rw [div_le_iff₀ hϱ0] at h3; linarith
      nlinarith [sqrt_nonneg P]
    have h5 : 40 ≤ ϱ * P / 2 := by
      rw [div_le_iff₀ hϱ0] at hP80
      linarith
    linarith
  have hϱc : ϱ * P ≤ c₀ + P := by
    have := neg_abs_le c₀
    nlinarith
  have hlowb := hP₁ P hPP₁ f g g' q b₀ κ hfpos hfd hgd hric hb hq hg1 hfh hf2
  have hsub : ∀ η ∈ Icc η₀ (K₁ * log P + 40), η ∈ Icc η_h (c₀ + P) :=
    fun η hη => ⟨le_trans hη₀ hη.1, le_trans hη.2 (le_trans hlog hϱc)⟩
  have htrap := riccati_trap (η₀ := η₀) (η₁ := K₁ * log P + 40) (κ := κ) (g := g) (g' := g')
    (q := q) (b₀ := b₀) hgs0
    (fun η hη => hgd η (hsub η hη)) (fun η hη => hric η (hsub η hη))
    (fun η hη => ⟨(hb η (hsub η hη)).1, (hc η hη).2⟩) (fun η hη => (hc η hη).1)
    (fun η hη => hlowb η ⟨le_trans hη₀ hη.1, le_trans hη.2 hlog⟩)
  intro η hη
  exact htrap η ⟨hη.1, by linarith [hη.2]⟩

end ThermoBlowup
