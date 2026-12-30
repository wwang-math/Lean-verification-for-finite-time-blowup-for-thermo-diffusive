/-
# Global existence for globally Lipschitz ODEs

Mathlib's Picard–Lindelöf theorem gives local solutions. For a field `F t x` on `ℝ × E` that is
continuous in `t`, uniformly `K`-Lipschitz in `x` and of linear growth `‖F t x‖ ≤ K‖x‖ + B`,
the step length can be chosen independently of the initial value, so local solutions glue to a
solution on all of `ℝ` (`LipField.exists_global`). This is the nonlinear counterpart of
`LinearODE.lean`; it is used, after truncating the nonlinearity, for the transfer across the
reaction interval (`ZoneTransfer.lean`).
-/
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.Compact

open Real Set Filter Topology Metric
open scoped NNReal

namespace ThermoBlowup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A field `F t x`, continuous in `t`, `K`-Lipschitz in `x`, with `‖F t x‖ ≤ K‖x‖ + B`. -/
structure LipField (F : ℝ → E → E) (K B : ℝ) : Prop where
  cont : ∀ x, Continuous fun t => F t x
  hK : 0 ≤ K
  hB : 0 ≤ B
  lip : ∀ t x y, dist (F t x) (F t y) ≤ K * dist x y
  bound : ∀ t x, ‖F t x‖ ≤ K * ‖x‖ + B

namespace LipField

variable {F : ℝ → E → E} {K B : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The time-reversed field `-F(-u)`. -/
lemma rev (hF : LipField F K B) : LipField (fun u x => -F (-u) x) K B where
  cont x := (hF.cont x).comp continuous_neg |>.neg
  hK := hF.hK
  hB := hF.hB
  lip t x y := by rw [dist_neg_neg]; exact hF.lip (-t) x y
  bound t x := by rw [norm_neg]; exact hF.bound (-t) x

/-- **Local existence** on `[s, s + δ]` for a step `δ` controlled by `K` and `B` only. -/
lemma exists_local (hF : LipField F K B) {s δ : ℝ} (hδ : 0 < δ) (hδK : δ * K ≤ 1 / 2)
    (hδB : δ * B ≤ 1 / 2) (x : E) :
    ∃ α : ℝ → E, α s = x ∧
      ∀ t ∈ Icc s (s + δ), HasDerivWithinAt α (F t (α t)) (Icc s (s + δ)) t := by
  have hs : s ∈ Icc s (s + δ) := left_mem_Icc.mpr (by linarith)
  have hK0 := hF.hK
  have hB0 := hF.hB
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  let t₀ : Icc s (s + δ) := ⟨s, hs⟩
  let a : ℝ≥0 := ⟨‖x‖ + 1, by positivity⟩
  let L : ℝ≥0 := ⟨K * (2 * ‖x‖ + 1) + B, by positivity⟩
  let K' : ℝ≥0 := ⟨K, hK0⟩
  have hf : IsPicardLindelof F t₀ x a 0 L K' := {
    lipschitzOnWith := fun t _ => LipschitzOnWith.of_dist_le_mul fun y _ z _ => hF.lip t y z
    continuousOn := fun y _ => (hF.cont y).continuousOn
    norm_le := fun t _ y hy => by
      have h1 := hF.bound t y
      have hy' : ‖y‖ ≤ 2 * ‖x‖ + 1 := by
        have h2 : dist y x ≤ ‖x‖ + 1 := hy
        rw [dist_eq_norm] at h2
        have h3 := norm_le_insert' y x
        linarith
      have h4 : K * ‖y‖ ≤ K * (2 * ‖x‖ + 1) := mul_le_mul_of_nonneg_left hy' hK0
      show ‖F t y‖ ≤ K * (2 * ‖x‖ + 1) + B
      linarith
    mul_max_le := by
      show (K * (2 * ‖x‖ + 1) + B) * max (s + δ - s) (s - s) ≤ ‖x‖ + 1 - 0
      rw [show s + δ - s = δ by ring, sub_self, max_eq_left hδ.le]
      nlinarith }
  obtain ⟨α, hα0, hα⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨α, hα0, hα⟩

omit [CompleteSpace E] in
/-- Gluing two solutions at a common point. -/
lemma glue {f : ℝ → E → E} {α β : ℝ → E} {a c e : ℝ} (hac : a ≤ c) (hce : c ≤ e)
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
lemma exists_forward (hF : LipField F K B) (s : ℝ) {T : ℝ} (hT : 0 < T) (x : E) :
    ∃ α : ℝ → E, α s = x ∧
      ∀ t ∈ Icc s (s + T), HasDerivWithinAt α (F t (α t)) (Icc s (s + T)) t := by
  have hK0 := hF.hK
  have hB0 := hF.hB
  set N : ℕ := ⌈2 * T * (K + B)⌉₊ + 1 with hN
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hNge : 2 * T * (K + B) ≤ N := by
    have := Nat.le_ceil (2 * T * (K + B))
    have h2 : (⌈2 * T * (K + B)⌉₊ : ℝ) ≤ N := by rw [hN]; push_cast; linarith
    linarith
  set δ := T / N with hδ
  have hδ0 : 0 < δ := div_pos hT hNpos
  have hδK : δ * K ≤ 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith
  have hδB : δ * B ≤ 1 / 2 := by
    rw [hδ, div_mul_eq_mul_div, div_le_iff₀ hNpos]; nlinarith
  have hNδ : (N : ℝ) * δ = T := by rw [hδ]; field_simp
  have key : ∀ n : ℕ, n + 1 ≤ N → ∃ α : ℝ → E, α s = x ∧
      ∀ t ∈ Icc s (s + (n + 1) * δ),
        HasDerivWithinAt α (F t (α t)) (Icc s (s + (n + 1) * δ)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨α, hα0, hα⟩ := hF.exists_local hδ0 hδK hδB (s := s) x
      refine ⟨α, hα0, ?_⟩
      simp only [CharP.cast_eq_zero, zero_add, one_mul]
      exact hα
    | succ n ih =>
      intro hn
      obtain ⟨α, hα0, hα⟩ := ih (by omega)
      set c₁ := s + (n + 1) * δ with hc₁
      have hsc : s ≤ c₁ := le_add_of_nonneg_right (by positivity)
      obtain ⟨β, hβ0, hβ⟩ := hF.exists_local hδ0 hδK hδB (s := c₁) (α c₁)
      have hglue := glue (f := F) hsc (by linarith : c₁ ≤ c₁ + δ) hα hβ hβ0.symm
      refine ⟨fun t => if t ≤ c₁ then α t else β t, by simp [hsc, hα0], ?_⟩
      have e : s + ((↑(n + 1) : ℝ) + 1) * δ = c₁ + δ := by rw [hc₁]; push_cast; ring
      rw [e]
      exact hglue
  obtain ⟨α, hα0, hα⟩ := key (N - 1) (by omega)
  have e : s + (((N - 1 : ℕ) : ℝ) + 1) * δ = s + T := by
    rw [Nat.cast_sub hN1]; push_cast; rw [← hNδ]; ring
  rw [e] at hα
  exact ⟨α, hα0, hα⟩

/-- **Existence on `[t₀ - T, t₀ + T]`.** -/
lemma exists_symm (hF : LipField F K B) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) (x : E) :
    ∃ α : ℝ → E, α t₀ = x ∧
      ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt α (F t (α t)) (Icc (t₀ - T) (t₀ + T)) t := by
  obtain ⟨αp, hαp0, hαp⟩ := hF.exists_forward t₀ hT x
  obtain ⟨αr, hαr0, hαr⟩ := hF.rev.exists_forward (-t₀) hT x
  have hαm : ∀ t ∈ Icc (t₀ - T) t₀,
      HasDerivWithinAt (fun t => αr (-t)) (F t (αr (-t))) (Icc (t₀ - T) t₀) t := by
    intro t ht
    have hmaps : MapsTo (fun t : ℝ => -t) (Icc (t₀ - T) t₀) (Icc (-t₀) (-t₀ + T)) :=
      fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h1 := (hαr (-t) (hmaps ht)).scomp t ((hasDerivAt_neg t).hasDerivWithinAt) hmaps
    have e : ((-1 : ℝ) • (-F (-(-t)) (αr (-t)))) = F t (αr (-t)) := by
      rw [neg_neg, neg_one_smul, neg_neg]
    rw [e] at h1
    exact h1
  have hglue := glue (f := F) (by linarith : t₀ - T ≤ t₀) (by linarith : t₀ ≤ t₀ + T)
    hαm hαp (by show αr (-t₀) = αp t₀; rw [hαr0, hαp0])
  exact ⟨fun t => if t ≤ t₀ then αr (-t) else αp t, by simp [hαr0], hglue⟩

omit [CompleteSpace E] in
/-- Uniqueness on `[t₀ - T, t₀ + T]`. -/
lemma unique_symm (hF : LipField F K B) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) {α β : ℝ → E}
    (hα : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt α (F t (α t)) (Icc (t₀ - T) (t₀ + T)) t)
    (hβ : ∀ t ∈ Icc (t₀ - T) (t₀ + T), HasDerivWithinAt β (F t (β t)) (Icc (t₀ - T) (t₀ + T)) t)
    (h0 : α t₀ = β t₀) : EqOn α β (Icc (t₀ - T) (t₀ + T)) := by
  let K' : ℝ≥0 := ⟨K, hF.hK⟩
  have hint : ∀ t ∈ Ioo (t₀ - T) (t₀ + T), Icc (t₀ - T) (t₀ + T) ∈ 𝓝 t := fun t ht =>
    Icc_mem_nhds ht.1 ht.2
  refine ODE_solution_unique_of_mem_Icc (v := F) (s := fun _ => univ) (K := K')
    (fun t _ => LipschitzOnWith.of_dist_le_mul fun y _ z _ => hF.lip t y z)
    (show t₀ ∈ Ioo (t₀ - T) (t₀ + T) from ⟨by linarith, by linarith⟩)
    (fun t ht => (hα t ht).continuousWithinAt)
    (fun t ht => (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (hint t ht))
    (fun _ _ => mem_univ _)
    (fun t ht => (hβ t ht).continuousWithinAt)
    (fun t ht => (hβ t (Ioo_subset_Icc_self ht)).hasDerivAt (hint t ht))
    (fun _ _ => mem_univ _) h0

/-- **Global existence**: a solution on all of `ℝ` with `α t₀ = x₀`. -/
theorem exists_global (hF : LipField F K B) (t₀ : ℝ) (x : E) :
    ∃ α : ℝ → E, α t₀ = x ∧ ∀ t, HasDerivAt α (F t (α t)) t := by
  have hex : ∀ n : ℕ, ∃ α : ℝ → E, α t₀ = x ∧ ∀ t ∈ Icc (t₀ - (n + 1)) (t₀ + (n + 1)),
      HasDerivWithinAt α (F t (α t)) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) t :=
    fun n => hF.exists_symm t₀ (by positivity) x
  choose α hα0 hα using hex
  have hagree : ∀ n m : ℕ, n ≤ m → EqOn (α n) (α m) (Icc (t₀ - (n + 1)) (t₀ + (n + 1))) := by
    intro n m hnm
    have hsub : Icc (t₀ - (n + 1)) (t₀ + (n + 1)) ⊆ Icc (t₀ - (m + 1)) (t₀ + (m + 1)) := by
      have : (n : ℝ) ≤ m := by exact_mod_cast hnm
      exact Icc_subset_Icc (by linarith) (by linarith)
    exact hF.unique_symm t₀ (by positivity) (hα n)
      (fun t ht => ((hα m) t (hsub ht)).mono hsub) ((hα0 n).trans (hα0 m).symm)
  set N : ℝ → ℕ := fun t => ⌈|t - t₀|⌉₊ with hN
  refine ⟨fun t => α (N t) t, by simp only [hN, sub_self, abs_zero, Nat.ceil_zero]; exact hα0 0,
    fun t => ?_⟩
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
  show HasDerivAt (fun t => α (N t) t) (F t (α (N t) t)) t
  rw [hval]
  exact hd.congr_of_eventuallyEq hev

end LipField

end ThermoBlowup
