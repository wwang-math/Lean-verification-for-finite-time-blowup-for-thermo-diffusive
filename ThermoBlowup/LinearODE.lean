/-
# Global existence for planar linear ODEs with continuous coefficients

Mathlib's Picard–Lindelöf theorem gives *local* solutions. For a linear system
`x' = A(t) x + g(t)` with continuous coefficients the step length can be chosen independently of
the initial value, so local solutions can be glued into solutions on every compact interval, and
then (by uniqueness) into solutions on all of `ℝ`.

The paper uses such solutions throughout without comment ("let `K_σ` solve", "solve the linear
fuel initial value problem"). With this file the corresponding hypotheses of the formalization
(`ColdFamily`, `ColdVarFamily`) are discharged, see `ColdExistence.lean`.

Main results:
* `LinCoeff.exists_global`: for continuous coefficients and any `t₀`, `x₀` there is
  `α : ℝ → ℝ × ℝ` with `α t₀ = x₀` and `α' = A(t) α + g(t)` everywhere;
* `exists_secondOrder`: the same for `y'' = p y' + q y + r`.
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact

open Real Set Filter Topology Metric
open scoped NNReal

namespace ThermoBlowup

/-- Coefficients of a planar linear system `x' = A(t) x + g(t)`. -/
structure LinCoeff where
  a11 : ℝ → ℝ
  a12 : ℝ → ℝ
  a21 : ℝ → ℝ
  a22 : ℝ → ℝ
  g1 : ℝ → ℝ
  g2 : ℝ → ℝ

namespace LinCoeff

variable (c : LinCoeff)

/-- The vector field `x ↦ A(t) x + g(t)`. -/
def field (t : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (c.a11 t * x.1 + c.a12 t * x.2 + c.g1 t, c.a21 t * x.1 + c.a22 t * x.2 + c.g2 t)

/-- Continuity of all coefficients. -/
def Cont : Prop :=
  Continuous c.a11 ∧ Continuous c.a12 ∧ Continuous c.a21 ∧ Continuous c.a22 ∧
    Continuous c.g1 ∧ Continuous c.g2

/-- A Lipschitz bound for `A(t)` in the sup norm. -/
def lip (t : ℝ) : ℝ := |c.a11 t| + |c.a12 t| + |c.a21 t| + |c.a22 t| + 1

/-- A bound for `g(t)`. -/
def frc (t : ℝ) : ℝ := |c.g1 t| + |c.g2 t|

/-- The time-reversed system: `y(t) = x(-t)` solves `y' = -A(-t) y - g(-t)`. -/
def rev : LinCoeff :=
  ⟨fun t => -c.a11 (-t), fun t => -c.a12 (-t), fun t => -c.a21 (-t), fun t => -c.a22 (-t),
    fun t => -c.g1 (-t), fun t => -c.g2 (-t)⟩

lemma rev_field (u : ℝ) (x : ℝ × ℝ) : c.rev.field u x = -(c.field (-u) x) := by
  simp only [rev, field, Prod.neg_mk]
  ext <;> ring

lemma Cont.rev {c : LinCoeff} (hc : c.Cont) : c.rev.Cont := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  exact ⟨(h1.comp continuous_neg).neg, (h2.comp continuous_neg).neg,
    (h3.comp continuous_neg).neg, (h4.comp continuous_neg).neg,
    (h5.comp continuous_neg).neg, (h6.comp continuous_neg).neg⟩

lemma continuous_lip {c : LinCoeff} (hc : c.Cont) : Continuous c.lip := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hc
  unfold lip; fun_prop

lemma continuous_frc {c : LinCoeff} (hc : c.Cont) : Continuous c.frc := by
  obtain ⟨-, -, -, -, h5, h6⟩ := hc
  unfold frc; fun_prop

lemma lip_pos (t : ℝ) : 0 < c.lip t := by unfold lip; positivity

lemma frc_nonneg (t : ℝ) : 0 ≤ c.frc t := by unfold frc; positivity

lemma dist_field_le (t : ℝ) (x y : ℝ × ℝ) :
    dist (c.field t x) (c.field t y) ≤ c.lip t * dist x y := by
  have h1 : |x.1 - y.1| ≤ dist x y := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have h2 : |x.2 - y.2| ≤ dist x y := by
    rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hd := dist_nonneg (x := x) (y := y)
  have hb : |c.a11 t| * dist x y + |c.a12 t| * dist x y + (|c.a21 t| * dist x y +
      |c.a22 t| * dist x y) + dist x y = c.lip t * dist x y := by unfold lip; ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  simp only [field]
  have e1 : c.a11 t * x.1 + c.a12 t * x.2 + c.g1 t - (c.a11 t * y.1 + c.a12 t * y.2 + c.g1 t) =
      c.a11 t * (x.1 - y.1) + c.a12 t * (x.2 - y.2) := by ring
  have e2 : c.a21 t * x.1 + c.a22 t * x.2 + c.g2 t - (c.a21 t * y.1 + c.a22 t * y.2 + c.g2 t) =
      c.a21 t * (x.1 - y.1) + c.a22 t * (x.2 - y.2) := by ring
  rw [e1, e2]
  have k1 : |c.a11 t * (x.1 - y.1) + c.a12 t * (x.2 - y.2)| ≤
      |c.a11 t| * dist x y + |c.a12 t| * dist x y := by
    calc |c.a11 t * (x.1 - y.1) + c.a12 t * (x.2 - y.2)| ≤
        |c.a11 t * (x.1 - y.1)| + |c.a12 t * (x.2 - y.2)| := abs_add_le _ _
      _ = |c.a11 t| * |x.1 - y.1| + |c.a12 t| * |x.2 - y.2| := by rw [abs_mul, abs_mul]
      _ ≤ |c.a11 t| * dist x y + |c.a12 t| * dist x y := by
          gcongr
  have k2 : |c.a21 t * (x.1 - y.1) + c.a22 t * (x.2 - y.2)| ≤
      |c.a21 t| * dist x y + |c.a22 t| * dist x y := by
    calc |c.a21 t * (x.1 - y.1) + c.a22 t * (x.2 - y.2)| ≤
        |c.a21 t * (x.1 - y.1)| + |c.a22 t * (x.2 - y.2)| := abs_add_le _ _
      _ = |c.a21 t| * |x.1 - y.1| + |c.a22 t| * |x.2 - y.2| := by rw [abs_mul, abs_mul]
      _ ≤ |c.a21 t| * dist x y + |c.a22 t| * dist x y := by
          gcongr
  have p1 : 0 ≤ |c.a11 t| * dist x y := by positivity
  have p2 : 0 ≤ |c.a12 t| * dist x y := by positivity
  have p3 : 0 ≤ |c.a21 t| * dist x y := by positivity
  have p4 : 0 ≤ |c.a22 t| * dist x y := by positivity
  apply max_le <;> linarith

lemma norm_field_le (t : ℝ) (x : ℝ × ℝ) : ‖c.field t x‖ ≤ c.lip t * ‖x‖ + c.frc t := by
  have h0 : c.field t 0 = (c.g1 t, c.g2 t) := by simp [field]
  have h1 := c.dist_field_le t x 0
  rw [dist_zero_right, dist_eq_norm, h0] at h1
  have h2 : ‖((c.g1 t, c.g2 t) : ℝ × ℝ)‖ ≤ c.frc t := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    unfold frc
    apply max_le <;> linarith [abs_nonneg (c.g1 t), abs_nonneg (c.g2 t)]
  calc ‖c.field t x‖ = ‖(c.field t x - (c.g1 t, c.g2 t)) + (c.g1 t, c.g2 t)‖ := by
        rw [sub_add_cancel]
    _ ≤ ‖c.field t x - (c.g1 t, c.g2 t)‖ + ‖((c.g1 t, c.g2 t) : ℝ × ℝ)‖ := norm_add_le _ _
    _ ≤ c.lip t * ‖x‖ + c.frc t := add_le_add h1 h2

/-- **Local existence** on `[s, s + δ]`, for a step `δ` controlled by bounds of the coefficients
only (not of the initial value). -/
lemma exists_local {c : LinCoeff} (hc : c.Cont) {s δ M R : ℝ} (hδ : 0 < δ)
    (hM : ∀ t ∈ Icc s (s + δ), c.lip t ≤ M) (hR : ∀ t ∈ Icc s (s + δ), c.frc t ≤ R)
    (hδM : δ * M ≤ 1 / 2) (hδR : δ * R ≤ 1 / 2) (x : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α s = x ∧
      ∀ t ∈ Icc s (s + δ), HasDerivWithinAt α (c.field t (α t)) (Icc s (s + δ)) t := by
  have hs : s ∈ Icc s (s + δ) := left_mem_Icc.mpr (by linarith)
  have hM0 : 0 ≤ M := le_trans (c.lip_pos s).le (hM s hs)
  have hR0 : 0 ≤ R := le_trans (c.frc_nonneg s) (hR s hs)
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  let t₀ : Icc s (s + δ) := ⟨s, hs⟩
  let a : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  let L : ℝ≥0 := ⟨M * (2 * ‖x‖ + 1) + R, by positivity⟩
  let K : ℝ≥0 := ⟨M, hM0⟩
  have hf : IsPicardLindelof c.field t₀ x a 0 L K := {
    lipschitzOnWith := fun t ht => LipschitzOnWith.of_dist_le_mul fun y _ z _ =>
      (c.dist_field_le t y z).trans (mul_le_mul_of_nonneg_right (hM t ht) dist_nonneg)
    continuousOn := fun y _ => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
      have : Continuous fun t => c.field t y := by
        unfold field
        exact ((h1.mul continuous_const).add (h2.mul continuous_const) |>.add h5).prodMk
          ((h3.mul continuous_const).add (h4.mul continuous_const) |>.add h6)
      exact this.continuousOn
    norm_le := fun t ht y hy => by
      have h1 := c.norm_field_le t y
      have hy' : ‖y‖ ≤ 2 * ‖x‖ + 1 := by
        have h2 : dist y x ≤ ‖x‖ + 1 := hy
        rw [dist_eq_norm] at h2
        have h3 := norm_le_insert' y x
        linarith
      have h4 : c.lip t * ‖y‖ ≤ M * (2 * ‖x‖ + 1) :=
        mul_le_mul (hM t ht) hy' (norm_nonneg _) hM0
      show ‖c.field t y‖ ≤ M * (2 * ‖x‖ + 1) + R
      linarith [hR t ht]
    mul_max_le := by
      show (M * (2 * ‖x‖ + 1) + R) * max (s + δ - s) (s - s) ≤ ‖x‖ + 1 - 0
      rw [show s + δ - s = δ by ring, sub_self, max_eq_left hδ.le]
      nlinarith }
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

/-- Gluing two solutions at a common point. -/
lemma glue {f : ℝ → ℝ × ℝ → ℝ × ℝ} {α β : ℝ → ℝ × ℝ} {a c e : ℝ} (hac : a ≤ c) (hce : c ≤ e)
    (hα : ∀ t ∈ Icc a c, HasDerivWithinAt α (f t (α t)) (Icc a c) t)
    (hβ : ∀ t ∈ Icc c e, HasDerivWithinAt β (f t (β t)) (Icc c e) t) (hαβ : α c = β c) :
    ∀ t ∈ Icc a e, HasDerivWithinAt (fun t => if t ≤ c then α t else β t)
      (f t (if t ≤ c then α t else β t)) (Icc a e) t := by
  intro t ht
  set γ := fun t => if t ≤ c then α t else β t with hγ
  have hγα : ∀ u ∈ Icc a c, γ u = α u := fun u hu => by simp [hγ, hu.2]
  have hγβ : ∀ u ∈ Icc c e, γ u = β u := fun u hu => by
    simp only [hγ]
    split_ifs with h
    · rw [le_antisymm h hu.1, hαβ]
    · rfl
  rcases lt_trichotomy t c with htc | rfl | htc
  · have h1 := (hα t ⟨ht.1, htc.le⟩).congr hγα (hγα t ⟨ht.1, htc.le⟩)
    rw [← hγα t ⟨ht.1, htc.le⟩] at h1
    refine h1.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Iio c, isOpen_Iio, htc, fun u hu => ⟨hu.2.1, hu.1.le⟩⟩
  · have h1 := (hα t ⟨ht.1, le_rfl⟩).congr hγα (hγα t ⟨ht.1, le_rfl⟩)
    have h2 := (hβ t ⟨le_rfl, hce⟩).congr hγβ (hγβ t ⟨le_rfl, hce⟩)
    rw [← hγα t ⟨ht.1, le_rfl⟩] at h1
    rw [← hγβ t ⟨le_rfl, hce⟩] at h2
    have := h1.union h2
    rwa [Icc_union_Icc_eq_Icc hac hce] at this
  · have h2 := (hβ t ⟨htc.le, ht.2⟩).congr hγβ (hγβ t ⟨htc.le, ht.2⟩)
    rw [← hγβ t ⟨htc.le, ht.2⟩] at h2
    refine h2.mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.mpr ⟨Ioi c, isOpen_Ioi, htc, fun u hu => ⟨hu.1.le, hu.2.2⟩⟩

/-- **Forward existence on `[s, s + T]`.** -/
lemma exists_forward {c : LinCoeff} (hc : c.Cont) (s : ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α s = x ∧
      ∀ t ∈ Icc s (s + T), HasDerivWithinAt α (c.field t (α t)) (Icc s (s + T)) t := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := s) (b := s + T)).bddAbove_image
    (continuous_lip hc).continuousOn
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := s) (b := s + T)).bddAbove_image
    (continuous_frc hc).continuousOn
  have hM' : ∀ t ∈ Icc s (s + T), c.lip t ≤ max M 1 := fun t ht =>
    (hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  have hR' : ∀ t ∈ Icc s (s + T), c.frc t ≤ max R 1 := fun t ht =>
    (hR (mem_image_of_mem _ ht)).trans (le_max_left _ _)
  set M₁ := max M 1 with hM₁
  set R₁ := max R 1 with hR₁
  have hM₁1 : 1 ≤ M₁ := le_max_right _ _
  have hR₁1 : 1 ≤ R₁ := le_max_right _ _
  set N : ℕ := ⌈2 * T * (M₁ + R₁)⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNge : 2 * T * (M₁ + R₁) ≤ N := by
    have := Nat.le_ceil (2 * T * (M₁ + R₁))
    have h2 : (⌈2 * T * (M₁ + R₁)⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    linarith
  set δ := T / N with hδ
  have hδ0 : 0 < δ := div_pos hT hNpos
  have hδM : δ * M₁ ≤ 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith
  have hδR : δ * R₁ ≤ 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith
  have hNδ : (N : ℝ) * δ = T := by rw [hδ]; field_simp
  -- induction on the number of steps
  have key : ∀ n : ℕ, n + 1 ≤ N → ∃ α : ℝ → ℝ × ℝ, α s = x ∧
      ∀ t ∈ Icc s (s + (n + 1) * δ),
        HasDerivWithinAt α (c.field t (α t)) (Icc s (s + (n + 1) * δ)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      have hsub : Icc s (s + δ) ⊆ Icc s (s + T) := by
        apply Icc_subset_Icc le_rfl
        have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
        have h2 : δ * 1 ≤ δ * N := mul_le_mul_of_nonneg_left hN1' hδ0.le
        have h3 : δ * N = T := by rw [mul_comm]; exact hNδ
        linarith
      obtain ⟨α, hα0, hα⟩ := exists_local hc hδ0 (fun t ht => hM' t (hsub ht))
        (fun t ht => hR' t (hsub ht)) hδM hδR x
      refine ⟨α, hα0, ?_⟩
      simp only [CharP.cast_eq_zero, zero_add, one_mul]
      exact hα
    | succ n ih =>
      intro hn
      obtain ⟨α, hα0, hα⟩ := ih (by omega)
      set c₁ := s + (n + 1) * δ with hc₁
      have hsc : s ≤ c₁ := le_add_of_nonneg_right (by positivity)
      have hsub : Icc c₁ (c₁ + δ) ⊆ Icc s (s + T) := by
        apply Icc_subset_Icc hsc
        have h1 : ((n : ℝ) + 2) ≤ N := by exact_mod_cast hn
        have : c₁ + δ = s + ((n : ℝ) + 2) * δ := by rw [hc₁]; ring
        rw [this, ← hNδ]
        have := mul_le_mul_of_nonneg_right h1 hδ0.le
        linarith
      obtain ⟨β, hβ0, hβ⟩ := exists_local hc hδ0 (fun t ht => hM' t (hsub ht))
        (fun t ht => hR' t (hsub ht)) hδM hδR (α c₁)
      have hglue := glue (f := c.field) hsc (by linarith : c₁ ≤ c₁ + δ) hα hβ hβ0.symm
      refine ⟨fun t => if t ≤ c₁ then α t else β t, by simp [hsc, hα0], ?_⟩
      have e : s + ((↑(n + 1) : ℝ) + 1) * δ = c₁ + δ := by rw [hc₁]; push_cast; ring
      rw [e]
      exact hglue
  obtain ⟨α, hα0, hα⟩ := key (N - 1) (by omega)
  have e : s + (((N - 1 : ℕ) : ℝ) + 1) * δ = s + T := by
    rw [Nat.cast_sub hN1]; push_cast; rw [← hNδ]; ring
  rw [e] at hα
  exact ⟨α, hα0, hα⟩

/-- **Existence on `[t₀ - T, t₀ + T]`**, by forward existence for the system and for its time
reversal. -/
lemma exists_symm {c : LinCoeff} (hc : c.Cont) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) (x : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α t₀ = x ∧
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt α (c.field t (α t)) (Icc (t₀ - T) (t₀ + T)) t := by
  obtain ⟨αp, hαp0, hαp⟩ := exists_forward hc t₀ hT x
  obtain ⟨αr, hαr0, hαr⟩ := exists_forward hc.rev (-t₀) hT x
  -- the backward solution `t ↦ αr (-t)` on `[t₀ - T, t₀]`
  have hαm : ∀ t ∈ Icc (t₀ - T) t₀,
      HasDerivWithinAt (fun t => αr (-t)) (c.field t (αr (-t))) (Icc (t₀ - T) t₀) t := by
    intro t ht
    have hmaps : MapsTo (fun t : ℝ => -t) (Icc (t₀ - T) t₀) (Icc (-t₀) (-t₀ + T)) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := (hαr (-t) (hmaps ht)).scomp t ((hasDerivAt_neg t).hasDerivWithinAt) hmaps
    have e : ((-1 : ℝ) • c.rev.field (-t) (αr (-t))) = c.field t (αr (-t)) := by
      rw [rev_field, neg_neg, neg_one_smul, neg_neg]
    rw [e] at h1
    exact h1
  have hglue := glue (f := c.field) (by linarith : t₀ - T ≤ t₀) (by linarith : t₀ ≤ t₀ + T)
    hαm hαp (by show αr (-t₀) = αp t₀; rw [hαr0, hαp0])
  refine ⟨fun t => if t ≤ t₀ then αr (-t) else αp t, by simp [hαr0], hglue⟩

/-- Uniqueness on `[t₀ - T, t₀ + T]`. -/
lemma unique_symm {c : LinCoeff} (hc : c.Cont) (t₀ : ℝ) {T : ℝ} (hT : 0 < T)
    {α β : ℝ → ℝ × ℝ}
    (hα : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt α (c.field t (α t)) (Icc (t₀ - T) (t₀ + T)) t)
    (hβ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt β (c.field t (β t)) (Icc (t₀ - T) (t₀ + T)) t)
    (h0 : α t₀ = β t₀) : EqOn α β (Icc (t₀ - T) (t₀ + T)) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := t₀ - T) (b := t₀ + T)).bddAbove_image
    (continuous_lip hc).continuousOn
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  let K : ℝ≥0 := ⟨max M 0, hM0⟩
  have hint : ∀ t ∈ Ioo (t₀ - T) (t₀ + T), Icc (t₀ - T) (t₀ + T) ∈ 𝓝 t := fun t ht =>
    Icc_mem_nhds ht.1 ht.2
  refine ODE_solution_unique_of_mem_Icc (v := c.field) (s := fun _ => univ) (K := K)
    (fun t ht => LipschitzOnWith.of_dist_le_mul fun y _ z _ => (c.dist_field_le t y z).trans
      (mul_le_mul_of_nonneg_right ((hM (mem_image_of_mem _ (Ioo_subset_Icc_self ht))).trans
        (le_max_left _ _)) dist_nonneg))
    (show t₀ ∈ Ioo (t₀ - T) (t₀ + T) from ⟨by linarith, by linarith⟩)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (hint t ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ioo_subset_Icc_self ht)).hasDerivAt (hint t ht))
    (fun _ _ => mem_univ _) h0

/-- **Global existence**: a solution on all of `ℝ` with `α t₀ = x₀`. -/
theorem exists_global {c : LinCoeff} (hc : c.Cont) (t₀ : ℝ) (x : ℝ × ℝ) :
    ∃ α : ℝ → ℝ × ℝ, α t₀ = x ∧ ∀ t, HasDerivAt α (c.field t (α t)) t := by
  have hex : ∀ n : ℕ, ∃ α : ℝ → ℝ × ℝ, α t₀ = x ∧ ∀ t ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)),
      HasDerivWithinAt α (c.field t (α t)) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) t :=
    fun n => exists_symm hc t₀ (by positivity) x
  choose α hα0 hα using hex
  -- solutions on nested intervals agree
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) := by
    intro n m hnm
    have hsub : Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ⊆ Icc (t₀ - (m + 1)) (t₀ + (m + 1)) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact unique_symm hc t₀ (by positivity) (hα n)
      (fun t ht => ((hα m) t (hsub ht)).mono hsub) ((hα0 n).trans (hα0 m).symm)
  set N : ℝ → ℕ := fun t => ⌈|t - t₀|⌉₊ with hN
  refine ⟨fun t => α (N t) t, by simp only [hN, sub_self, abs_zero, Nat.ceil_zero]; exact hα0 0,
    fun t => ?_⟩
  -- near `t`, the glued function equals `α (N t + 1)`
  have hNt : |t - t₀| ≤ N t := Nat.le_ceil _
  have hloc : ∀ u ∈ Ioo (t₀ - (N t + 1)) (t₀ + (N t + 1)), α (N u) u = α (N t + 1) u := by
    intro u hu
    have hu' : |u - t₀| < N t + 1 := by rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
    have hNu : N u ≤ N t + 1 := by
      have : (⌈|u - t₀|⌉₊ : ℝ) ≤ N t + 1 := by
        have h1 : ⌈|u - t₀|⌉₊ ≤ N t + 1 := Nat.ceil_le.mpr (by push_cast; linarith)
        exact_mod_cast h1
      exact_mod_cast this
    have hmem : u ∈ Icc (t₀ - ((N u : ℝ) + 1)) (t₀ + ((N u : ℝ) + 1)) := by
      have h1 : |u - t₀| ≤ N u := Nat.le_ceil _
      rw [abs_le] at h1
      constructor <;> linarith [h1.1, h1.2]
    exact hagree (N u) (N t + 1) hNu hmem
  have hNt' := abs_le.mp hNt
  have hl1 : t₀ - ((N t : ℝ) + 1) < t := by linarith [hNt'.1]
  have hr1 : t < t₀ + ((N t : ℝ) + 1) := by linarith [hNt'.2]
  have hl2 : t₀ - ((↑(N t + 1) : ℝ) + 1) < t := by push_cast; linarith [hNt'.1]
  have hr2 : t < t₀ + ((↑(N t + 1) : ℝ) + 1) := by push_cast; linarith [hNt'.2]
  have hmem : t ∈ Icc (t₀ - ((↑(N t + 1) : ℝ) + 1)) (t₀ + ((↑(N t + 1) : ℝ) + 1)) :=
    ⟨hl2.le, hr2.le⟩
  have hd := (hα (N t + 1) t hmem).hasDerivAt (Icc_mem_nhds hl2 hr2)
  have hev : (fun u => α (N u) u) =ᶠ[𝓝 t] α (N t + 1) := by
    filter_upwards [Ioo_mem_nhds hl1 hr1] with u hu using hloc u hu
  have hval : α (N t) t = α (N t + 1) t := hloc t ⟨hl1, hr1⟩
  show HasDerivAt (fun t => α (N t) t) (c.field t (α (N t) t)) t
  rw [hval]
  exact hd.congr_of_eventuallyEq hev

end LinCoeff

/-- The planar system of the scalar equation `y'' = p y' + q y + r`. -/
def secondOrder (p q r : ℝ → ℝ) : LinCoeff :=
  ⟨fun _ => 0, fun _ => 1, q, p, fun _ => 0, r⟩

/-- **Global existence for `y'' = p y' + q y + r`** with continuous `p`, `q`, `r`, and any initial
data at `t₀`. -/
theorem exists_secondOrder {p q r : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) (t₀ y₀ y₁ : ℝ) :
    ∃ y y' : ℝ → ℝ, y t₀ = y₀ ∧ y' t₀ = y₁ ∧
      ∀ t, HasDerivAt y (y' t) t ∧ HasDerivAt y' (p t * y' t + q t * y t + r t) t := by
  have hc : (secondOrder p q r).Cont :=
    ⟨continuous_const, continuous_const, hq, hp, continuous_const, hr⟩
  obtain ⟨α, hα0, hα⟩ := LinCoeff.exists_global hc t₀ (y₀, y₁)
  refine ⟨fun t => (α t).1, fun t => (α t).2, by simp [hα0], by simp [hα0], fun t => ⟨?_, ?_⟩⟩
  · have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t)
    have e : (ContinuousLinearMap.fst ℝ ℝ ℝ) ((secondOrder p q r).field t (α t)) = (α t).2 := by
      simp only [ContinuousLinearMap.coe_fst', LinCoeff.field, secondOrder]; ring
    rw [e] at h
    exact h
  · have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hα t)
    have e : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((secondOrder p q r).field t (α t)) =
        p t * (α t).2 + q t * (α t).1 + r t := by
      simp only [ContinuousLinearMap.coe_snd', LinCoeff.field, secondOrder]; ring
    rw [e] at h
    exact h

end ThermoBlowup
