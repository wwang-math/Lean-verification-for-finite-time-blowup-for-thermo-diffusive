/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Local existence of classical solutions

The mild solution of `LocalExistence.lean` is a classical solution: its space derivatives are
given by differentiating the Duhamel formula once onto the kernel (`hasDerivAt_duhOp_x`), the
source `F g(T)` is then `C¹` in space, so a second derivative and the time derivative exist
(`hasDerivAt_duhOpX_x`, `duhOp_hasDerivAt_time`), and the equations hold.

`local_classical_exists`: for `C¹` data bounded by `M₀` (with bounded continuous derivatives),
there is a classical solution on `[0, τ₀)`, where `τ₀ > 0` depends only on `M₀` and `g`. The
solution is bounded by `M₀ + 1/2`, and at every time `t ∈ [0, τ₀]` it is again `C¹` data,
which is what restarting it requires.
-/
import ThermoBlowup.LocalExistence

open Real Set MeasureTheory Filter Topology BoundedContinuousFunction

namespace ThermoBlowup

/-- A function with a continuous second derivative is `C²`. -/
lemma contDiff_two_of_derivs {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) (h3 : Continuous f'') : ContDiff ℝ 2 f := by
  have hd : deriv f = f' := funext fun x => (h1 x).deriv
  have hd2 : deriv f' = f'' := funext fun x => (h2 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (h1 x).differentiableAt, fun h => absurd h (by decide), ?_⟩
  rw [hd, contDiff_one_iff_deriv, hd2]
  exact ⟨fun x => (h2 x).differentiableAt, h3⟩

/-- The clamped-time map is continuous. -/
lemma clampMap_continuous (τ₀ : ℝ) :
    Continuous fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ) :=
  ((clampT_continuous τ₀).comp continuous_fst).prodMk continuous_snd

/-! ### The mild solution and its derivatives -/

/-- A fixed point of the mild map, bounded by `M₀ + 1/2`. -/
structure MildSol (ν : ℝ) (g : ℝ → ℝ) (F₀ T₀ : ℝ → ℝ) (M₀ τ₀ : ℝ) (u : ℝ × ℝ →ᵇ ℝ × ℝ) :
    Prop where
  fix : ∀ p, u p = mildFun ν g F₀ T₀ (M₀ + 1) τ₀ u p
  bdd : ∀ p, ‖u p‖ ≤ M₀ + 1 / 2

namespace MildSol

variable {ν : ℝ} {g : ℝ → ℝ} {F₀ F₀' T₀ T₀' : ℝ → ℝ} {M₀ M₁ τ₀ G L : ℝ}
  {u : ℝ × ℝ →ᵇ ℝ × ℝ}

/-- The fuel component. -/
def F (u : ℝ × ℝ →ᵇ ℝ × ℝ) (t x : ℝ) : ℝ := (u (t, x)).1
/-- The temperature component. -/
def T (u : ℝ × ℝ →ᵇ ℝ × ℝ) (t x : ℝ) : ℝ := (u (t, x)).2

lemma abs_F_le (H : MildSol ν g F₀ T₀ M₀ τ₀ u) (t x : ℝ) : |F u t x| ≤ M₀ + 1 / 2 :=
  le_trans (by rw [← Real.norm_eq_abs]; exact norm_fst_le _) (H.bdd (t, x))

lemma abs_T_le (H : MildSol ν g F₀ T₀ M₀ τ₀ u) (t x : ℝ) : |T u t x| ≤ M₀ + 1 / 2 :=
  le_trans (by rw [← Real.norm_eq_abs]; exact norm_snd_le _) (H.bdd (t, x))

lemma F_continuous : Continuous (Function.uncurry (F u)) := continuous_fst.comp u.continuous

lemma T_continuous : Continuous (Function.uncurry (T u)) := continuous_snd.comp u.continuous

/-- The source equals the untruncated reaction. -/
lemma src_eq (H : MildSol ν g F₀ T₀ M₀ τ₀ u) (s y : ℝ) :
    srcTr g (M₀ + 1) τ₀ u s y = F u (clampT τ₀ s) y * g (T u (clampT τ₀ s) y) := by
  have h1 := H.abs_F_le (clampT τ₀ s) y
  have h2 := H.abs_T_le (clampT τ₀ s) y
  unfold F at h1 ⊢
  unfold T at h2 ⊢
  unfold srcTr
  exact reactTr_eq (by linarith) (by linarith)

/-- The mild equation for the fuel. -/
lemma mild_F (H : MildSol ν g F₀ T₀ M₀ τ₀ u) {t : ℝ} (ht : t ∈ Icc 0 τ₀) (x : ℝ) :
    F u t x = freeEvol ν F₀ t x - duhOp ν (srcTr g (M₀ + 1) τ₀ u) t x := by
  unfold F
  rw [H.fix (t, x)]
  unfold mildFun
  simp only [clampT_of_mem ht]

/-- The mild equation for the temperature. -/
lemma mild_T (H : MildSol ν g F₀ T₀ M₀ τ₀ u) {t : ℝ} (ht : t ∈ Icc 0 τ₀) (x : ℝ) :
    T u t x = freeEvol 1 T₀ t x + duhOp 1 (srcTr g (M₀ + 1) τ₀ u) t x := by
  unfold T
  rw [H.fix (t, x)]
  unfold mildFun
  simp only [clampT_of_mem ht]

/-- The candidate space derivative of the fuel. -/
noncomputable def Fx (ν : ℝ) (g : ℝ → ℝ) (F₀' : ℝ → ℝ) (M₀ τ₀ : ℝ) (u : ℝ × ℝ →ᵇ ℝ × ℝ)
    (t x : ℝ) : ℝ :=
  freeEvol ν F₀' (clampT τ₀ t) x - duhOpX ν (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x

/-- The candidate space derivative of the temperature. -/
noncomputable def Tx (g : ℝ → ℝ) (T₀' : ℝ → ℝ) (M₀ τ₀ : ℝ) (u : ℝ × ℝ →ᵇ ℝ × ℝ)
    (t x : ℝ) : ℝ :=
  freeEvol 1 T₀' (clampT τ₀ t) x + duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x

lemma _root_.ThermoBlowup.heatSGx_cont_x {d M₀' : ℝ} {φ : ℝ → ℝ} (hd : 0 < d) (hφ : CBData M₀' φ) {t : ℝ}
    (ht : 0 < t) : Continuous (heatSGx (d * t) φ) :=
  continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_heatSGx_x (mul_pos hd ht) hφ.cont.aestronglyMeasurable hφ.bdd x).continuousAt

/-- The derivative of the source. -/
noncomputable def srcDer (ν : ℝ) (g : ℝ → ℝ) (F₀' T₀' : ℝ → ℝ) (M₀ τ₀ : ℝ)
    (u : ℝ × ℝ →ᵇ ℝ × ℝ) (s y : ℝ) : ℝ :=
  Fx ν g F₀' M₀ τ₀ u (clampT τ₀ s) y * g (T u (clampT τ₀ s) y) +
    F u (clampT τ₀ s) y * (deriv g (T u (clampT τ₀ s) y) * Tx g T₀' M₀ τ₀ u (clampT τ₀ s) y)

section Deriv

variable (hν : 0 < ν) (hg : ContDiff ℝ 1 g) (hb : RateBounds g (M₀ + 1) G L) (hM₀ : 0 ≤ M₀)
  (hτ₀ : 0 < τ₀) (hF : C1Data M₀ M₁ F₀ F₀') (hT : C1Data M₀ M₁ T₀ T₀')
  (H : MildSol ν g F₀ T₀ M₀ τ₀ u)
include hν hg hb hM₀ hτ₀ hF hT H

lemma hsrc : GSource ((M₀ + 1) * G) (srcTr g (M₀ + 1) τ₀ u) :=
  srcTr_gsource (by linarith) hb hg.continuous u

lemma F_hasDerivAt {t : ℝ} (ht : t ∈ Icc 0 τ₀) (x : ℝ) :
    HasDerivAt (F u t) (Fx ν g F₀' M₀ τ₀ u t x) x := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  unfold Fx
  rw [clampT_of_mem ht]
  rcases ht.1.lt_or_eq with hpos | hzero
  · have e : F u t = fun x => freeEvol ν F₀ t x - duhOp ν (srcTr g (M₀ + 1) τ₀ u) t x :=
      funext fun x => H.mild_F ht x
    rw [e]
    exact (freeEvol_hasDerivAt_x hν hF hpos x).sub
      (hasDerivAt_duhOp_x hν (hs.toSource τ₀) hpos.le ht.2 x)
  · subst hzero
    have e : F u 0 = F₀ := by
      funext x
      rw [H.mild_F ht x, freeEvol_of_nonpos le_rfl, duhOp_nonpos hν.le le_rfl, sub_zero]
    rw [e, freeEvol_of_nonpos le_rfl, duhOpX_nonpos hν.le le_rfl, sub_zero]
    exact hF.deriv x

lemma T_hasDerivAt {t : ℝ} (ht : t ∈ Icc 0 τ₀) (x : ℝ) :
    HasDerivAt (T u t) (Tx g T₀' M₀ τ₀ u t x) x := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  unfold Tx
  rw [clampT_of_mem ht]
  rcases ht.1.lt_or_eq with hpos | hzero
  · have e : T u t = fun x => freeEvol 1 T₀ t x + duhOp 1 (srcTr g (M₀ + 1) τ₀ u) t x :=
      funext fun x => H.mild_T ht x
    rw [e]
    exact (freeEvol_hasDerivAt_x one_pos hT hpos x).add
      (hasDerivAt_duhOp_x one_pos (hs.toSource τ₀) hpos.le ht.2 x)
  · subst hzero
    have e : T u 0 = T₀ := by
      funext x
      rw [H.mild_T ht x, freeEvol_of_nonpos le_rfl, duhOp_nonpos zero_le_one le_rfl, add_zero]
    rw [e, freeEvol_of_nonpos le_rfl, duhOpX_nonpos zero_le_one le_rfl, add_zero]
    exact hT.deriv x

lemma Fx_continuous : Continuous (Function.uncurry (Fx ν g F₀' M₀ τ₀ u)) := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  have h1 : Continuous fun p : ℝ × ℝ => freeEvol ν F₀' (clampT τ₀ p.1) p.2 :=
    (freeEvol_continuous hν hF.derivCB).comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ))
      (clampMap_continuous τ₀)
  have h2 : Continuous fun p : ℝ × ℝ =>
      duhOpX ν (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ p.1) p.2 :=
    (duhOpX_continuous hν hs).comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ))
      (clampMap_continuous τ₀)
  have e : Function.uncurry (Fx ν g F₀' M₀ τ₀ u) = fun p : ℝ × ℝ =>
      freeEvol ν F₀' (clampT τ₀ p.1) p.2 - duhOpX ν (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ p.1) p.2 :=
    rfl
  rw [e]
  exact h1.sub h2

lemma Tx_continuous : Continuous (Function.uncurry (Tx g T₀' M₀ τ₀ u)) := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  have h1 : Continuous fun p : ℝ × ℝ => freeEvol 1 T₀' (clampT τ₀ p.1) p.2 :=
    (freeEvol_continuous one_pos hT.derivCB).comp
      (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ)) (clampMap_continuous τ₀)
  have h2 : Continuous fun p : ℝ × ℝ =>
      duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ p.1) p.2 :=
    (duhOpX_continuous one_pos hs).comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ))
      (clampMap_continuous τ₀)
  have e : Function.uncurry (Tx g T₀' M₀ τ₀ u) = fun p : ℝ × ℝ =>
      freeEvol 1 T₀' (clampT τ₀ p.1) p.2 + duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ p.1) p.2 :=
    rfl
  rw [e]
  exact h1.add h2

/-- The common bound for the space derivatives. -/
noncomputable def derivBound (ν M₀ M₁ τ₀ G : ℝ) : ℝ :=
  M₁ + (M₀ + 1) * G * (2 * √τ₀ / √(π * min ν 1))

lemma abs_Fx_le (t x : ℝ) : |Fx ν g F₀' M₀ τ₀ u t x| ≤ derivBound ν M₀ M₁ τ₀ G := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  have hc := clampT_mem hτ₀.le t
  have h1 := abs_freeEvol_le_cb hν.le hF.derivCB (clampT τ₀ t) x
  have h2 := abs_duhOpX_le hν (hs.toSource τ₀) hc.1 hc.2 x
  have hG := hb.G_nonneg
  have h3 : (M₀ + 1) * G * (2 * √(clampT τ₀ t) / √(π * ν)) ≤
      (M₀ + 1) * G * (2 * √τ₀ / √(π * min ν 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc.2)
      (by norm_num)) (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le
  unfold Fx derivBound
  calc |freeEvol ν F₀' (clampT τ₀ t) x - duhOpX ν (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x|
      ≤ |freeEvol ν F₀' (clampT τ₀ t) x| +
        |duhOpX ν (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x| := abs_sub _ _
    _ ≤ M₁ + (M₀ + 1) * G * (2 * √τ₀ / √(π * min ν 1)) := add_le_add h1 (le_trans h2 h3)

lemma abs_Tx_le (t x : ℝ) : |Tx g T₀' M₀ τ₀ u t x| ≤ derivBound ν M₀ M₁ τ₀ G := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  have hc := clampT_mem hτ₀.le t
  have h1 := abs_freeEvol_le_cb zero_le_one hT.derivCB (clampT τ₀ t) x
  have h2 := abs_duhOpX_le one_pos (hs.toSource τ₀) hc.1 hc.2 x
  have hG := hb.G_nonneg
  have h3 : (M₀ + 1) * G * (2 * √(clampT τ₀ t) / √(π * 1)) ≤
      (M₀ + 1) * G * (2 * √τ₀ / √(π * min ν 1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc.2)
      (by norm_num)) (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le
  unfold Tx derivBound
  calc |freeEvol 1 T₀' (clampT τ₀ t) x + duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x|
      ≤ |freeEvol 1 T₀' (clampT τ₀ t) x| +
        |duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) (clampT τ₀ t) x| := abs_add_le _ _
    _ ≤ M₁ + (M₀ + 1) * G * (2 * √τ₀ / √(π * min ν 1)) := add_le_add h1 (le_trans h2 h3)

lemma src_hasDerivAt (s y : ℝ) :
    HasDerivAt (srcTr g (M₀ + 1) τ₀ u s) (srcDer ν g F₀' T₀' M₀ τ₀ u s y) y := by
  have hc := clampT_mem hτ₀.le s
  have e : srcTr g (M₀ + 1) τ₀ u s =
      fun y => F u (clampT τ₀ s) y * g (T u (clampT τ₀ s) y) :=
    funext fun y => H.src_eq s y
  rw [e]
  have h1 := F_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H hc y
  have h2 := T_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H hc y
  have h3 : HasDerivAt g (deriv g (T u (clampT τ₀ s) y)) (T u (clampT τ₀ s) y) :=
    ((hg.differentiable one_ne_zero) _).hasDerivAt
  exact h1.mul (h3.comp y h2)

lemma srcDer_gsource : ∃ Md, GSource Md (srcDer ν g F₀' T₀' M₀ τ₀ u) := by
  obtain ⟨G', hG'0, hG'⟩ := exists_bound_on_Icc (hg.continuous_deriv le_rfl) (M₀ + 1)
  set DB := derivBound ν M₀ M₁ τ₀ G with hDB
  refine ⟨DB * G + (M₀ + 1) * (G' * DB), ?_, fun s y => ?_⟩
  · have hFx := Fx_continuous hν hg hb hM₀ hτ₀ hF hT H
    have hTx := Tx_continuous hν hg hb hM₀ hτ₀ hF hT H
    have hcm := clampMap_continuous τ₀
    have c1 : Continuous fun p : ℝ × ℝ => Fx ν g F₀' M₀ τ₀ u (clampT τ₀ p.1) p.2 :=
      hFx.comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ)) hcm
    have c2 : Continuous fun p : ℝ × ℝ => Tx g T₀' M₀ τ₀ u (clampT τ₀ p.1) p.2 :=
      hTx.comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ)) hcm
    have c3 : Continuous fun p : ℝ × ℝ => F u (clampT τ₀ p.1) p.2 :=
      F_continuous.comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ)) hcm
    have c4 : Continuous fun p : ℝ × ℝ => T u (clampT τ₀ p.1) p.2 :=
      T_continuous.comp (f := fun p : ℝ × ℝ => ((clampT τ₀ p.1, p.2) : ℝ × ℝ)) hcm
    have e : Function.uncurry (srcDer ν g F₀' T₀' M₀ τ₀ u) = fun p : ℝ × ℝ =>
        Fx ν g F₀' M₀ τ₀ u (clampT τ₀ p.1) p.2 * g (T u (clampT τ₀ p.1) p.2) +
          F u (clampT τ₀ p.1) p.2 * (deriv g (T u (clampT τ₀ p.1) p.2) *
            Tx g T₀' M₀ τ₀ u (clampT τ₀ p.1) p.2) := rfl
    rw [e]
    exact (c1.mul (hg.continuous.comp c4)).add
      (c3.mul (((hg.continuous_deriv le_rfl).comp c4).mul c2))
  · have hFx := abs_Fx_le hν hg hb hM₀ hτ₀ hF hT H (clampT τ₀ s) y
    have hTx := abs_Tx_le hν hg hb hM₀ hτ₀ hF hT H (clampT τ₀ s) y
    have hF' := H.abs_F_le (clampT τ₀ s) y
    have hT' := H.abs_T_le (clampT τ₀ s) y
    have hgT := hb.bdd _ (by linarith : |T u (clampT τ₀ s) y| ≤ M₀ + 1)
    have hg'T := hG' _ (by linarith : |T u (clampT τ₀ s) y| ≤ M₀ + 1)
    have hDB0 : 0 ≤ DB := le_trans (abs_nonneg _) hFx
    have hG0 := hb.G_nonneg
    unfold srcDer
    calc |Fx ν g F₀' M₀ τ₀ u (clampT τ₀ s) y * g (T u (clampT τ₀ s) y) +
          F u (clampT τ₀ s) y * (deriv g (T u (clampT τ₀ s) y) *
            Tx g T₀' M₀ τ₀ u (clampT τ₀ s) y)|
        ≤ |Fx ν g F₀' M₀ τ₀ u (clampT τ₀ s) y * g (T u (clampT τ₀ s) y)| +
          |F u (clampT τ₀ s) y * (deriv g (T u (clampT τ₀ s) y) *
            Tx g T₀' M₀ τ₀ u (clampT τ₀ s) y)| := abs_add_le _ _
      _ ≤ DB * G + (M₀ + 1) * (G' * DB) := by
          rw [abs_mul, abs_mul, abs_mul]
          refine add_le_add (mul_le_mul hFx hgT (abs_nonneg _) hDB0) ?_
          refine mul_le_mul (by linarith) (mul_le_mul hg'T hTx (abs_nonneg _) hG'0)
            (by positivity) (by linarith)

lemma Fx_hasDerivAt {t : ℝ} (ht : t ∈ Ioc 0 τ₀) (x : ℝ) :
    HasDerivAt (Fx ν g F₀' M₀ τ₀ u t)
      (heatSGx (ν * t) F₀' x - duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) t x) x := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  obtain ⟨Md, hsd⟩ := srcDer_gsource hν hg hb hM₀ hτ₀ hF hT H
  have e : Fx ν g F₀' M₀ τ₀ u t =
      fun x => freeEvol ν F₀' t x - duhOpX ν (srcTr g (M₀ + 1) τ₀ u) t x := by
    funext z
    unfold Fx
    rw [clampT_of_mem ⟨ht.1.le, ht.2⟩]
  rw [e]
  exact (freeEvol_hasDerivAt_xx hν hF ht.1 x).sub (hasDerivAt_duhOpX_x hν (hs.toSource τ₀)
    (hsd.toSource τ₀) ⟨fun s _ y => src_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H s y⟩ ht.1.le ht.2 x)

lemma Tx_hasDerivAt {t : ℝ} (ht : t ∈ Ioc 0 τ₀) (x : ℝ) :
    HasDerivAt (Tx g T₀' M₀ τ₀ u t)
      (heatSGx (1 * t) T₀' x + duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) t x) x := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  obtain ⟨Md, hsd⟩ := srcDer_gsource hν hg hb hM₀ hτ₀ hF hT H
  have e : Tx g T₀' M₀ τ₀ u t =
      fun x => freeEvol 1 T₀' t x + duhOpX 1 (srcTr g (M₀ + 1) τ₀ u) t x := by
    funext z
    unfold Tx
    rw [clampT_of_mem ⟨ht.1.le, ht.2⟩]
  rw [e]
  exact (freeEvol_hasDerivAt_xx one_pos hT ht.1 x).add (hasDerivAt_duhOpX_x one_pos
    (hs.toSource τ₀) (hsd.toSource τ₀)
    ⟨fun s _ y => src_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H s y⟩ ht.1.le ht.2 x)

lemma F_hasDerivAt_time {t : ℝ} (ht : t ∈ Ioo 0 τ₀) (x : ℝ) :
    HasDerivAt (fun t => F u t x) (ν * heatSGx (ν * t) F₀' x -
      (srcTr g (M₀ + 1) τ₀ u t x + ν * duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) t x)) t := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  obtain ⟨Md, hsd⟩ := srcDer_gsource hν hg hb hM₀ hτ₀ hF hT H
  have h1 := freeEvol_hasDerivAt_t hν hF ht.1 x
  have h2 := duhOp_hasDerivAt_time hν hs hsd
    (fun s y => src_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H s y) ht.1 x
  refine (h1.sub h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
  exact H.mild_F ⟨ht'.1.le, ht'.2.le⟩ x

lemma T_hasDerivAt_time {t : ℝ} (ht : t ∈ Ioo 0 τ₀) (x : ℝ) :
    HasDerivAt (fun t => T u t x) (1 * heatSGx (1 * t) T₀' x +
      (srcTr g (M₀ + 1) τ₀ u t x + 1 * duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) t x)) t := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  obtain ⟨Md, hsd⟩ := srcDer_gsource hν hg hb hM₀ hτ₀ hF hT H
  have h1 := freeEvol_hasDerivAt_t one_pos hT ht.1 x
  have h2 := duhOp_hasDerivAt_time one_pos hs hsd
    (fun s y => src_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H s y) ht.1 x
  refine (h1.add h2).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t' ht'
  exact H.mild_T ⟨ht'.1.le, ht'.2.le⟩ x

/-- **The mild solution is a classical solution on `[0, τ₀)`.** -/
theorem isClassical : IsClassicalSolution ν g F₀ T₀ τ₀ (F u) (T u) := by
  have hs := hsrc hν hg hb hM₀ hτ₀ hF hT H
  obtain ⟨Md, hsd⟩ := srcDer_gsource hν hg hb hM₀ hτ₀ hF hT H
  have hIcc : ∀ τ ∈ Ioo 0 τ₀, τ ∈ Icc 0 τ₀ := fun τ hτ => ⟨hτ.1.le, hτ.2.le⟩
  have hIoc : ∀ τ ∈ Ioo 0 τ₀, τ ∈ Ioc 0 τ₀ := fun τ hτ => ⟨hτ.1, hτ.2.le⟩
  -- identification of the derivatives
  have dF1 : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dSpace (F u) τ X = Fx ν g F₀' M₀ τ₀ u τ X := fun τ hτ X =>
    (F_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ) X).deriv
  have dT1 : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dSpace (T u) τ X = Tx g T₀' M₀ τ₀ u τ X := fun τ hτ X =>
    (T_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ) X).deriv
  have dF2 : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dSpace2 (F u) τ X =
      heatSGx (ν * τ) F₀' X - duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) τ X := by
    intro τ hτ X
    have e : deriv (F u τ) = Fx ν g F₀' M₀ τ₀ u τ :=
      funext fun z => (F_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ) z).deriv
    unfold dSpace2
    rw [e]
    exact (Fx_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIoc τ hτ) X).deriv
  have dT2 : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dSpace2 (T u) τ X =
      heatSGx (1 * τ) T₀' X + duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) τ X := by
    intro τ hτ X
    have e : deriv (T u τ) = Tx g T₀' M₀ τ₀ u τ :=
      funext fun z => (T_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ) z).deriv
    unfold dSpace2
    rw [e]
    exact (Tx_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIoc τ hτ) X).deriv
  have dFt : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dTime (F u) τ X = ν * heatSGx (ν * τ) F₀' X -
      (srcTr g (M₀ + 1) τ₀ u τ X + ν * duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) τ X) :=
    fun τ hτ X => (F_hasDerivAt_time hν hg hb hM₀ hτ₀ hF hT H hτ X).deriv
  have dTt : ∀ τ ∈ Ioo 0 τ₀, ∀ X, dTime (T u) τ X = 1 * heatSGx (1 * τ) T₀' X +
      (srcTr g (M₀ + 1) τ₀ u τ X + 1 * duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) τ X) :=
    fun τ hτ X => (T_hasDerivAt_time hν hg hb hM₀ hτ₀ hF hT H hτ X).deriv
  -- continuity of the expressions on the open strip
  have cHx : ∀ (d : ℝ) (φ : ℝ → ℝ) (M' : ℝ), 0 < d → CBData M' φ →
      ContinuousOn (fun p : ℝ × ℝ => heatSGx (d * p.1) φ p.2) (Ioo 0 τ₀ ×ˢ univ) :=
    fun d φ M' hd hφ p hp => (heatSGx_continuousAt hd hφ hp.1.1).continuousWithinAt
  have cDX : ∀ (d : ℝ), 0 < d →
      Continuous (fun p : ℝ × ℝ => duhOpX d (srcDer ν g F₀' T₀' M₀ τ₀ u) p.1 p.2) :=
    fun d hd => duhOpX_continuous hd hsd
  have cSrc : Continuous (fun p : ℝ × ℝ => srcTr g (M₀ + 1) τ₀ u p.1 p.2) := hs.cont
  have hsrcEq : ∀ τ ∈ Ioo 0 τ₀, ∀ X, srcTr g (M₀ + 1) τ₀ u τ X = F u τ X * g (T u τ X) := by
    intro τ hτ X
    rw [H.src_eq τ X, clampT_of_mem (hIcc τ hτ)]
  refine
    { pos_time := hτ₀
      initial_F := fun X => by
        rw [H.mild_F ⟨le_rfl, hτ₀.le⟩, freeEvol_of_nonpos le_rfl, duhOp_nonpos hν.le le_rfl,
          sub_zero]
      initial_T := fun X => by
        rw [H.mild_T ⟨le_rfl, hτ₀.le⟩, freeEvol_of_nonpos le_rfl,
          duhOp_nonpos zero_le_one le_rfl, add_zero]
      cont_F := F_continuous.continuousOn
      cont_T := T_continuous.continuousOn
      diffTime_F := fun τ hτ X => (F_hasDerivAt_time hν hg hb hM₀ hτ₀ hF hT H hτ X).differentiableAt
      diffTime_T := fun τ hτ X => (T_hasDerivAt_time hν hg hb hM₀ hτ₀ hF hT H hτ X).differentiableAt
      contDiffSpace_F := fun τ hτ => contDiff_two_of_derivs
        (F_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ))
        (Fx_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIoc τ hτ))
        ((heatSGx_cont_x hν hF.derivCB hτ.1).sub
          ((cDX ν hν).comp (f := fun x : ℝ => ((τ, x) : ℝ × ℝ)) (by fun_prop)))
      contDiffSpace_T := fun τ hτ => contDiff_two_of_derivs
        (T_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIcc τ hτ))
        (Tx_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H (hIoc τ hτ))
        ((heatSGx_cont_x one_pos hT.derivCB hτ.1).add
          ((cDX 1 one_pos).comp (f := fun x : ℝ => ((τ, x) : ℝ × ℝ)) (by fun_prop)))
      contDeriv_F := ⟨?_, ?_, ?_⟩
      contDeriv_T := ⟨?_, ?_, ?_⟩
      pde_F := fun τ hτ X => ?_
      pde_T := fun τ hτ X => ?_
      bounded := fun τ' _ => ⟨M₀ + 1 / 2, fun τ _ X => ⟨H.abs_F_le τ X, H.abs_T_le τ X⟩⟩ }
  · have c1 : ContinuousOn (fun p : ℝ × ℝ => ν * heatSGx (ν * p.1) F₀' p.2 -
        (srcTr g (M₀ + 1) τ₀ u p.1 p.2 + ν * duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) p.1 p.2))
        (Ioo 0 τ₀ ×ˢ univ) :=
      (continuousOn_const.mul (cHx ν F₀' M₁ hν hF.derivCB)).sub
        (cSrc.continuousOn.add (continuousOn_const.mul (cDX ν hν).continuousOn))
    exact c1.congr fun p hp => dFt p.1 hp.1 p.2
  · exact (Fx_continuous hν hg hb hM₀ hτ₀ hF hT H).continuousOn.congr fun p hp => dF1 p.1 hp.1 p.2
  · have c1 : ContinuousOn (fun p : ℝ × ℝ => heatSGx (ν * p.1) F₀' p.2 -
        duhOpX ν (srcDer ν g F₀' T₀' M₀ τ₀ u) p.1 p.2) (Ioo 0 τ₀ ×ˢ univ) :=
      (cHx ν F₀' M₁ hν hF.derivCB).sub (cDX ν hν).continuousOn
    exact c1.congr fun p hp => dF2 p.1 hp.1 p.2
  · have c1 : ContinuousOn (fun p : ℝ × ℝ => 1 * heatSGx (1 * p.1) T₀' p.2 +
        (srcTr g (M₀ + 1) τ₀ u p.1 p.2 + 1 * duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) p.1 p.2))
        (Ioo 0 τ₀ ×ˢ univ) :=
      (continuousOn_const.mul (cHx 1 T₀' M₁ one_pos hT.derivCB)).add
        (cSrc.continuousOn.add (continuousOn_const.mul (cDX 1 one_pos).continuousOn))
    exact c1.congr fun p hp => dTt p.1 hp.1 p.2
  · exact (Tx_continuous hν hg hb hM₀ hτ₀ hF hT H).continuousOn.congr fun p hp => dT1 p.1 hp.1 p.2
  · have c1 : ContinuousOn (fun p : ℝ × ℝ => heatSGx (1 * p.1) T₀' p.2 +
        duhOpX 1 (srcDer ν g F₀' T₀' M₀ τ₀ u) p.1 p.2) (Ioo 0 τ₀ ×ˢ univ) :=
      (cHx 1 T₀' M₁ one_pos hT.derivCB).add (cDX 1 one_pos).continuousOn
    exact c1.congr fun p hp => dT2 p.1 hp.1 p.2
  · rw [dFt τ hτ X, dF2 τ hτ X, hsrcEq τ hτ X]
    ring
  · rw [dTt τ hτ X, dT2 τ hτ X, hsrcEq τ hτ X]
    ring

/-- At every time `t ∈ [0, τ₀]`, the solution is again `C¹` data. -/
lemma c1data_at {t : ℝ} (ht : t ∈ Icc 0 τ₀) :
    C1Data (M₀ + 1 / 2) (derivBound ν M₀ M₁ τ₀ G) (F u t) (Fx ν g F₀' M₀ τ₀ u t) ∧
      C1Data (M₀ + 1 / 2) (derivBound ν M₀ M₁ τ₀ G) (T u t) (Tx g T₀' M₀ τ₀ u t) := by
  refine ⟨⟨?_, F_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H ht, ?_, H.abs_F_le t,
    abs_Fx_le hν hg hb hM₀ hτ₀ hF hT H t⟩,
    ⟨?_, T_hasDerivAt hν hg hb hM₀ hτ₀ hF hT H ht, ?_, H.abs_T_le t,
    abs_Tx_le hν hg hb hM₀ hτ₀ hF hT H t⟩⟩
  · exact F_continuous.comp (f := fun x : ℝ => ((t, x) : ℝ × ℝ)) (by fun_prop)
  · exact (Fx_continuous hν hg hb hM₀ hτ₀ hF hT H).comp (f := fun x : ℝ => ((t, x) : ℝ × ℝ))
      (by fun_prop)
  · exact T_continuous.comp (f := fun x : ℝ => ((t, x) : ℝ × ℝ)) (by fun_prop)
  · exact (Tx_continuous hν hg hb hM₀ hτ₀ hF hT H).comp (f := fun x : ℝ => ((t, x) : ℝ × ℝ))
      (by fun_prop)

end Deriv

end MildSol

/-- **Local existence of classical solutions.** For a `C¹` rate `g` and `C¹` data bounded by
`M₀` with bounded continuous derivatives, there is a classical solution on `[0, τ₀)`, where
`τ₀ > 0` depends only on `M₀`, `ν` and `g`. The solution is continuous on the plane, bounded by
`M₀ + 1/2`, and at every time `t ∈ [0, τ₀]` it is again `C¹` data. -/
theorem local_classical_exists {ν : ℝ} {g : ℝ → ℝ} (hν : 0 < ν) (hg : ContDiff ℝ 1 g) {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀) :
    ∃ τ₀ > 0, ∀ (M₁ : ℝ) (F₀ F₀' T₀ T₀' : ℝ → ℝ), C1Data M₀ M₁ F₀ F₀' →
      C1Data M₀ M₁ T₀ T₀' →
      ∃ F T Fx Tx : ℝ → ℝ → ℝ, IsClassicalSolution ν g F₀ T₀ τ₀ F T ∧
        Continuous (Function.uncurry F) ∧ Continuous (Function.uncurry T) ∧
        (∀ t x, |F t x| ≤ M₀ + 1 / 2 ∧ |T t x| ≤ M₀ + 1 / 2) ∧
        ∃ M₁', ∀ t ∈ Icc 0 τ₀, C1Data (M₀ + 1 / 2) M₁' (F t) (Fx t) ∧
          C1Data (M₀ + 1 / 2) M₁' (T t) (Tx t) := by
  obtain ⟨τ₀, hτ₀, G, L, hb, _, hex⟩ := mild_solution_exists hν hg hM₀
  refine ⟨τ₀, hτ₀, fun M₁ F₀ F₀' T₀ T₀' hF hT => ?_⟩
  obtain ⟨u, hfix, hbd⟩ := hex F₀ T₀ hF.toCB hT.toCB
  have H : MildSol ν g F₀ T₀ M₀ τ₀ u := ⟨hfix, hbd⟩
  refine ⟨MildSol.F u, MildSol.T u, MildSol.Fx ν g F₀' M₀ τ₀ u, MildSol.Tx g T₀' M₀ τ₀ u,
    MildSol.isClassical hν hg hb hM₀ hτ₀ hF hT H, MildSol.F_continuous, MildSol.T_continuous,
    fun t x => ⟨H.abs_F_le t x, H.abs_T_le t x⟩, MildSol.derivBound ν M₀ M₁ τ₀ G,
    fun t ht => MildSol.c1data_at hν hg hb hM₀ hτ₀ hF hT H ht⟩

end ThermoBlowup
