/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Local existence for the thermo-diffusive system: the mild solution

For bounded data `F₀, T₀` with bounded continuous derivatives and a `C¹` rate `g`, this file
constructs a mild solution on `[0, τ₀]` by the contraction mapping principle in the Banach space
of bounded continuous maps `ℝ × ℝ → ℝ × ℝ`:

`F(t) = S(νt)F₀ - ∫_0^t S(ν(t - s)) (F g(T))(s) ds`,
`T(t) = S(t)T₀ + ∫_0^t S(t - s) (F g(T))(s) ds`.

The existence time depends only on the sup bound `M₀` of the data (`mild_solution_exists`). The
reaction is truncated at level `R = M₀ + 1`, which makes the fixed-point map a global
contraction; the solution stays below `M₀ + 1/2`, so the truncation is never active.
-/
import ThermoBlowup.DuhamelOp
import Mathlib.Topology.MetricSpace.Contracting

open Real Set MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal

namespace ThermoBlowup

/-! ### Clamping -/

/-- Clamping time to `[0, τ₀]`. -/
noncomputable def clampT (τ₀ s : ℝ) : ℝ := max 0 (min s τ₀)

lemma clampT_continuous (τ₀ : ℝ) : Continuous (clampT τ₀) := by
  unfold clampT; fun_prop

lemma clampT_of_mem {τ₀ s : ℝ} (hs : s ∈ Icc 0 τ₀) : clampT τ₀ s = s := by
  unfold clampT
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma clampT_mem {τ₀ : ℝ} (hτ₀ : 0 ≤ τ₀) (s : ℝ) : clampT τ₀ s ∈ Icc 0 τ₀ := by
  unfold clampT
  exact ⟨le_max_left _ _, max_le hτ₀ (min_le_right _ _)⟩

/-- Clamping values to `[-R, R]`. -/
noncomputable def clampV (R c : ℝ) : ℝ := max (-R) (min c R)

lemma clampV_continuous (R : ℝ) : Continuous (clampV R) := by
  unfold clampV; fun_prop

lemma abs_clampV_le {R : ℝ} (hR : 0 ≤ R) (c : ℝ) : |clampV R c| ≤ R := by
  unfold clampV
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

lemma clampV_of_abs_le {R c : ℝ} (hc : |c| ≤ R) : clampV R c = c := by
  unfold clampV
  rw [abs_le] at hc
  rw [min_eq_left hc.2, max_eq_right hc.1]

lemma clampV_lipschitz (R c c' : ℝ) : |clampV R c - clampV R c'| ≤ |c - c'| := by
  unfold clampV
  have h1 : |min c R - min c' R| ≤ |c - c'| := abs_min_sub_min_le_max c R c' R |>.trans
    (by simp)
  exact le_trans (abs_max_sub_max_le_max _ _ _ _) (by simpa using h1)

/-! ### The truncated reaction -/

/-- Bounds for the rate `g` on `[-R, R]`. -/
structure RateBounds (g : ℝ → ℝ) (R G L : ℝ) : Prop where
  G_nonneg : 0 ≤ G
  L_nonneg : 0 ≤ L
  bdd : ∀ b, |b| ≤ R → |g b| ≤ G
  lip : ∀ b b', |b| ≤ R → |b'| ≤ R → |g b - g b'| ≤ L * |b - b'|

/-- A `C¹` rate has bounds on every `[-R, R]`. -/
lemma exists_rateBounds {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (R : ℝ) :
    ∃ G L, RateBounds g R G L := by
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg.continuous R
  obtain ⟨L, hL0, hL⟩ := lipschitz_on_Icc_of_contDiff hg R
  exact ⟨G, L, hG0, hL0, hG, hL⟩

/-- The truncated reaction `N_R(a, b) = clamp(a) g(clamp(b))`. -/
noncomputable def reactTr (g : ℝ → ℝ) (R a b : ℝ) : ℝ := clampV R a * g (clampV R b)

lemma abs_reactTr_le {g : ℝ → ℝ} {R G L : ℝ} (hR : 0 ≤ R) (hb : RateBounds g R G L) (a b : ℝ) :
    |reactTr g R a b| ≤ R * G := by
  unfold reactTr
  rw [abs_mul]
  exact mul_le_mul (abs_clampV_le hR a) (hb.bdd _ (abs_clampV_le hR b)) (abs_nonneg _) hR

lemma reactTr_lip {g : ℝ → ℝ} {R G L : ℝ} (hR : 0 ≤ R) (hb : RateBounds g R G L)
    (a b a' b' : ℝ) :
    |reactTr g R a b - reactTr g R a' b'| ≤ (G + R * L) * (|a - a'| + |b - b'|) := by
  unfold reactTr
  have e : clampV R a * g (clampV R b) - clampV R a' * g (clampV R b') =
      (clampV R a - clampV R a') * g (clampV R b) +
        clampV R a' * (g (clampV R b) - g (clampV R b')) := by ring
  rw [e]
  have h1 : |(clampV R a - clampV R a') * g (clampV R b)| ≤ |a - a'| * G := by
    rw [abs_mul]
    exact mul_le_mul (clampV_lipschitz R a a') (hb.bdd _ (abs_clampV_le hR b)) (abs_nonneg _)
      (abs_nonneg _)
  have h2 : |clampV R a' * (g (clampV R b) - g (clampV R b'))| ≤ R * (L * |b - b'|) := by
    rw [abs_mul]
    refine mul_le_mul (abs_clampV_le hR a') ?_ (abs_nonneg _) hR
    exact le_trans (hb.lip _ _ (abs_clampV_le hR b) (abs_clampV_le hR b'))
      (mul_le_mul_of_nonneg_left (clampV_lipschitz R b b') hb.L_nonneg)
  have h3 := abs_add_le ((clampV R a - clampV R a') * g (clampV R b))
    (clampV R a' * (g (clampV R b) - g (clampV R b')))
  have h4 : 0 ≤ |a - a'| := abs_nonneg _
  have h5 : 0 ≤ |b - b'| := abs_nonneg _
  have h6 := hb.G_nonneg
  have h7 : 0 ≤ R * L := mul_nonneg hR hb.L_nonneg
  nlinarith

lemma reactTr_eq {g : ℝ → ℝ} {R a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    reactTr g R a b = a * g b := by
  unfold reactTr
  rw [clampV_of_abs_le ha, clampV_of_abs_le hb]

/-! ### The fixed-point map -/

lemma abs_freeEvol_le_cb {d M₀ : ℝ} {φ : ℝ → ℝ} (hd : 0 ≤ d) (hD : CBData M₀ φ) (t x : ℝ) :
    |freeEvol d φ t x| ≤ M₀ := by
  unfold freeEvol
  split_ifs with h
  · exact hD.bdd x
  · exact abs_heatSG_le hD.cont.aestronglyMeasurable hD.bdd
      (mul_nonneg hd (le_of_lt (not_le.mp h))) x

section Mild

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {M₀ R G L τ₀ : ℝ}

/-- The truncated source of a candidate `u`: `N_R(u(clamp s, y))`. -/
noncomputable def srcTr (g : ℝ → ℝ) (R τ₀ : ℝ) (u : ℝ × ℝ → ℝ × ℝ) (s y : ℝ) : ℝ :=
  reactTr g R (u (clampT τ₀ s, y)).1 (u (clampT τ₀ s, y)).2

lemma srcTr_gsource (hR : 0 ≤ R) (hb : RateBounds g R G L) (hg : Continuous g)
    (u : ℝ × ℝ →ᵇ ℝ × ℝ) : GSource (R * G) (srcTr g R τ₀ u) := by
  refine ⟨?_, fun s y => abs_reactTr_le hR hb _ _⟩
  have hu : Continuous fun p : ℝ × ℝ => u (clampT τ₀ p.1, p.2) :=
    u.continuous.comp ((clampT_continuous τ₀).comp continuous_fst |>.prodMk continuous_snd)
  unfold Function.uncurry srcTr reactTr
  exact ((clampV_continuous R).comp (continuous_fst.comp hu)).mul
    (hg.comp ((clampV_continuous R).comp (continuous_snd.comp hu)))

/-- The fixed-point map, pointwise. -/
noncomputable def mildFun (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (R τ₀ : ℝ)
    (u : ℝ × ℝ → ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (freeEvol ν F₀ (clampT τ₀ p.1) p.2 - duhOp ν (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2,
   freeEvol 1 T₀ (clampT τ₀ p.1) p.2 + duhOp 1 (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2)

lemma mildFun_continuous (hν : 0 < ν) (hF : CBData M₀ F₀) (hT : CBData M₀ T₀) (hR : 0 ≤ R)
    (hb : RateBounds g R G L) (hg : Continuous g) (u : ℝ × ℝ →ᵇ ℝ × ℝ) :
    Continuous (mildFun ν g F₀ T₀ R τ₀ u) := by
  have hmap : Continuous fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ) :=
    ((clampT_continuous τ₀).comp continuous_fst).prodMk continuous_snd
  have H := srcTr_gsource (τ₀ := τ₀) hR hb hg u
  have h1 := (freeEvol_continuous hν hF).comp hmap
  have h2 := (duhOp_continuous hν H).comp hmap
  have h3 := (freeEvol_continuous one_pos hT).comp hmap
  have h4 := (duhOp_continuous one_pos H).comp hmap
  exact (h1.sub h2).prodMk (h3.add h4)

lemma mildFun_bound (hτ₀ : 0 ≤ τ₀) (hν : 0 < ν) (hF : CBData M₀ F₀) (hT : CBData M₀ T₀)
    (hR : 0 ≤ R) (hb : RateBounds g R G L) (hg : Continuous g) (u : ℝ × ℝ →ᵇ ℝ × ℝ)
    (p : ℝ × ℝ) : ‖mildFun ν g F₀ T₀ R τ₀ u p - (freeEvol ν F₀ (clampT τ₀ p.1) p.2,
      freeEvol 1 T₀ (clampT τ₀ p.1) p.2)‖ ≤ τ₀ * (R * G) := by
  have H := srcTr_gsource (τ₀ := τ₀) hR hb hg u
  have hc := clampT_mem hτ₀ p.1
  have h1 := abs_duhOp_le (d := ν) (H.toSource τ₀) hν.le hc.1 hc.2 p.2
  have h2 := abs_duhOp_le (d := 1) (H.toSource τ₀) zero_le_one hc.1 hc.2 p.2
  have hRG : 0 ≤ R * G := mul_nonneg hR hb.G_nonneg
  unfold mildFun
  rw [Prod.norm_def]
  simp only [Prod.mk_sub_mk, sub_sub_cancel_left, add_sub_cancel_left, Real.norm_eq_abs, abs_neg]
  refine max_le (le_trans h1 ?_) (le_trans h2 ?_) <;> nlinarith [hc.2]

lemma mildFun_norm_le (hτ₀ : 0 ≤ τ₀) (hν : 0 < ν) (hF : CBData M₀ F₀) (hT : CBData M₀ T₀)
    (hR : 0 ≤ R) (hb : RateBounds g R G L) (hg : Continuous g) (u : ℝ × ℝ →ᵇ ℝ × ℝ)
    (p : ℝ × ℝ) : ‖mildFun ν g F₀ T₀ R τ₀ u p‖ ≤ M₀ + τ₀ * (R * G) := by
  have h1 := mildFun_bound hτ₀ hν hF hT hR hb hg u p
  have h2 : ‖((freeEvol ν F₀ (clampT τ₀ p.1) p.2, freeEvol 1 T₀ (clampT τ₀ p.1) p.2) : ℝ × ℝ)‖ ≤
      M₀ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_freeEvol_le_cb hν.le hF _ _) (abs_freeEvol_le_cb zero_le_one hT _ _)
  calc ‖mildFun ν g F₀ T₀ R τ₀ u p‖
      ≤ ‖mildFun ν g F₀ T₀ R τ₀ u p - (freeEvol ν F₀ (clampT τ₀ p.1) p.2,
          freeEvol 1 T₀ (clampT τ₀ p.1) p.2)‖ +
        ‖((freeEvol ν F₀ (clampT τ₀ p.1) p.2, freeEvol 1 T₀ (clampT τ₀ p.1) p.2) : ℝ × ℝ)‖ :=
        norm_le_norm_sub_add _ _
    _ ≤ τ₀ * (R * G) + M₀ := add_le_add h1 h2
    _ = M₀ + τ₀ * (R * G) := by ring

/-- The difference of two truncated sources is a global source of size `2(G + RL) dist u w`. -/
lemma srcTr_sub_gsource (hR : 0 ≤ R) (hb : RateBounds g R G L) (hg : Continuous g)
    (u w : ℝ × ℝ →ᵇ ℝ × ℝ) :
    GSource (2 * (G + R * L) * dist u w)
      (fun s y => srcTr g R τ₀ u s y - srcTr g R τ₀ w s y) := by
  have Hu := srcTr_gsource (τ₀ := τ₀) hR hb hg u
  have Hw := srcTr_gsource (τ₀ := τ₀) hR hb hg w
  refine ⟨Hu.cont.sub Hw.cont, fun s y => ?_⟩
  set q : ℝ × ℝ := (clampT τ₀ s, y)
  have hd := BoundedContinuousFunction.dist_coe_le_dist (f := u) (g := w) q
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  have h1 : |(u q).1 - (w q).1| ≤ dist u w := le_trans (le_max_left _ _) hd
  have h2 : |(u q).2 - (w q).2| ≤ dist u w := le_trans (le_max_right _ _) hd
  have hl := reactTr_lip hR hb (u q).1 (u q).2 (w q).1 (w q).2
  have hGRL : 0 ≤ G + R * L := add_nonneg hb.G_nonneg (mul_nonneg hR hb.L_nonneg)
  unfold srcTr
  calc |reactTr g R (u q).1 (u q).2 - reactTr g R (w q).1 (w q).2|
      ≤ (G + R * L) * (|(u q).1 - (w q).1| + |(u q).2 - (w q).2|) := hl
    _ ≤ (G + R * L) * (dist u w + dist u w) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hGRL
    _ = 2 * (G + R * L) * dist u w := by ring

/-- **The contraction estimate.** -/
lemma mildFun_dist (hτ₀ : 0 ≤ τ₀) (hν : 0 < ν) (hR : 0 ≤ R) (hb : RateBounds g R G L)
    (hg : Continuous g) (u w : ℝ × ℝ →ᵇ ℝ × ℝ) (p : ℝ × ℝ) :
    dist (mildFun ν g F₀ T₀ R τ₀ u p) (mildFun ν g F₀ T₀ R τ₀ w p) ≤
      τ₀ * (2 * (G + R * L) * dist u w) := by
  have Hu := srcTr_gsource (τ₀ := τ₀) hR hb hg u
  have Hw := srcTr_gsource (τ₀ := τ₀) hR hb hg w
  have HD := srcTr_sub_gsource (τ₀ := τ₀) hR hb hg u w
  have hc := clampT_mem hτ₀ p.1
  have hK : 0 ≤ 2 * (G + R * L) * dist u w := by
    have := add_nonneg hb.G_nonneg (mul_nonneg hR hb.L_nonneg)
    positivity
  have h1 := abs_duhOp_le (d := ν) (HD.toSource τ₀) hν.le hc.1 hc.2 p.2
  have h2 := abs_duhOp_le (d := 1) (HD.toSource τ₀) zero_le_one hc.1 hc.2 p.2
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  unfold mildFun
  simp only
  have e1 : freeEvol ν F₀ (clampT τ₀ p.1) p.2 - duhOp ν (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2 -
      (freeEvol ν F₀ (clampT τ₀ p.1) p.2 - duhOp ν (srcTr g R τ₀ w) (clampT τ₀ p.1) p.2) =
      -(duhOp ν (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2 -
        duhOp ν (srcTr g R τ₀ w) (clampT τ₀ p.1) p.2) := by ring
  have e2 : freeEvol 1 T₀ (clampT τ₀ p.1) p.2 + duhOp 1 (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2 -
      (freeEvol 1 T₀ (clampT τ₀ p.1) p.2 + duhOp 1 (srcTr g R τ₀ w) (clampT τ₀ p.1) p.2) =
      duhOp 1 (srcTr g R τ₀ u) (clampT τ₀ p.1) p.2 -
        duhOp 1 (srcTr g R τ₀ w) (clampT τ₀ p.1) p.2 := by ring
  rw [e1, e2, abs_neg, duhOp_sub hν Hu Hw hc.1, duhOp_sub one_pos Hu Hw hc.1]
  refine max_le (le_trans h1 ?_) (le_trans h2 ?_) <;> nlinarith [hc.2]

/-- **The mild solution exists on a time interval depending only on the data bound.** -/
theorem mild_solution_exists (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {M₀ : ℝ} (hM₀ : 0 ≤ M₀) :
    ∃ τ₀ > 0, ∃ G L, RateBounds g (M₀ + 1) G L ∧ τ₀ * ((M₀ + 1) * G) ≤ 1 / 2 ∧
      ∀ F₀ T₀ : ℝ → ℝ, CBData M₀ F₀ → CBData M₀ T₀ →
        ∃ u : ℝ × ℝ →ᵇ ℝ × ℝ, (∀ p, u p = mildFun ν g F₀ T₀ (M₀ + 1) τ₀ u p) ∧
          ∀ p, ‖u p‖ ≤ M₀ + 1 / 2 := by
  set R := M₀ + 1 with hRdef
  have hR : 0 ≤ R := by positivity
  obtain ⟨G, L, hb⟩ := exists_rateBounds hg R
  have hG := hb.G_nonneg
  have hL := hb.L_nonneg
  set τ₀ := 1 / (4 * (G + R * L) + 2 * (R * G) + 1) with hτ₀def
  have hden : 0 < 4 * (G + R * L) + 2 * (R * G) + 1 := by positivity
  have hτ₀ : 0 < τ₀ := by positivity
  have hτ₀1 : τ₀ * (R * G) ≤ 1 / 2 := by
    rw [hτ₀def, div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
    nlinarith [mul_nonneg hR hL]
  have hτ₀2 : τ₀ * (2 * (G + R * L)) ≤ 1 / 2 := by
    rw [hτ₀def, div_mul_eq_mul_div, one_mul, div_le_iff₀ hden]
    nlinarith [mul_nonneg hR hG]
  refine ⟨τ₀, hτ₀, G, L, hb, hτ₀1, fun F₀ T₀ hF hT => ?_⟩
  have hgc := hg.continuous
  let Φ : (ℝ × ℝ →ᵇ ℝ × ℝ) → (ℝ × ℝ →ᵇ ℝ × ℝ) := fun u =>
    ofNormedAddCommGroup (mildFun ν g F₀ T₀ R τ₀ u) (mildFun_continuous hν hF hT hR hb hgc u)
      (M₀ + τ₀ * (R * G)) (mildFun_norm_le hτ₀.le hν hF hT hR hb hgc u)
  have hΦ : ∀ u p, Φ u p = mildFun ν g F₀ T₀ R τ₀ u p := fun u p => rfl
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    rw [BoundedContinuousFunction.dist_le (by positivity)]
    intro p
    rw [hΦ, hΦ]
    refine le_trans (mildFun_dist hτ₀.le hν hR hb hgc u w p) ?_
    have hd : 0 ≤ dist u w := dist_nonneg
    have : τ₀ * (2 * (G + R * L) * dist u w) = τ₀ * (2 * (G + R * L)) * dist u w := by ring
    rw [this]
    have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [h12]
    exact mul_le_mul_of_nonneg_right hτ₀2 hd
  set u := ContractingWith.fixedPoint Φ hcontr
  have hfix : Φ u = u := ContractingWith.fixedPoint_isFixedPt (f := Φ) hcontr
  have hu : ∀ p, u p = mildFun ν g F₀ T₀ R τ₀ u p := by
    intro p
    rw [← hΦ, hfix]
  refine ⟨u, hu, fun p => ?_⟩
  rw [hu p]
  refine le_trans (mildFun_norm_le hτ₀.le hν hF hT hR hb hgc u p) ?_
  linarith

end Mild

end ThermoBlowup
