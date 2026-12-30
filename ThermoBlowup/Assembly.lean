/-
# Theorem `assemblev3:theorem`, Step 1: the assembled profile at a fixed `β`

At the zero of the five matching equations of the actual regional maps (`input_matching`), the
cold solution on `[0, ℓ]` (with `f = βνU`), the middle solution on `[ℓ, R]` (in the physical
variable, `η = c₀ + P(ξ - 1)`, `f = F(η)`, `w = w_* - F(η) + D(η)`, `w_* = log(νP²/2)`) and the hot
solution on `[R, ∞)` glue to a solution of

  `νf'' - aξf' + (μ - e^w)f = 0`, `w'' - aξw' + Le^wf - 2a = 0`, `f(0) = βν`, `f'(0) = w'(0) = 0`

on the whole half-line: the first four matching equations make the values and first derivatives
of both functions agree at the two interfaces (`match_cold_middle`, `match_middle_hot`), and the
same differential equations on both sides make the second derivatives agree (`PhysODE.glue`).
The fuel is positive, the fifth equation is exactly the vanishing of the localized centroid
`∫_0^2(ξ - 1)Le^wf` (the change of variables `ξ - 1 = (η - c₀)/P` in the middle piece,
`centroid_split`), and `P²/(50ξ²) ≤ e^w ≤ 6P²/ξ²` on `[R, ∞)`.
-/
import ThermoBlowup.InputMatch

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### The physical system and gluing -/

/-- The steady system `νf'' - aξf' + (μ - e^w)f = 0`, `w'' - aξw' + Le^wf - 2a = 0` at `ξ`, in
first-order form. -/
def PhysODE (a μ ν : ℝ) (f f' w w' : ℝ → ℝ) (ξ : ℝ) : Prop :=
  HasDerivAt f (f' ξ) ξ ∧ HasDerivAt f' ((a * ξ * f' ξ - (μ - exp (w ξ)) * f ξ) / ν) ξ ∧
    HasDerivAt w (w' ξ) ξ ∧ HasDerivAt w' (a * ξ * w' ξ - 1 / ν * exp (w ξ) * f ξ + 2 * a) ξ

lemma PhysODE.congr {a μ ν ξ : ℝ} {f f' w w' g g' v v' : ℝ → ℝ}
    (h : PhysODE a μ ν f f' w w' ξ) (hf : g =ᶠ[𝓝 ξ] f) (hf' : g' =ᶠ[𝓝 ξ] f')
    (hw : v =ᶠ[𝓝 ξ] w) (hw' : v' =ᶠ[𝓝 ξ] w') : PhysODE a μ ν g g' v v' ξ := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have e1 := hf.eq_of_nhds
  have e2 := hf'.eq_of_nhds
  have e3 := hw.eq_of_nhds
  have e4 := hw'.eq_of_nhds
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e2]; exact h1.congr_of_eventuallyEq hf
  · rw [e1, e2, e3]; exact h2.congr_of_eventuallyEq hf'
  · rw [e4]; exact h3.congr_of_eventuallyEq hw
  · rw [e1, e3, e4]; exact h4.congr_of_eventuallyEq hw'

/-- Two one-sided pieces with the same derivative at the joint give the derivative. -/
lemma hasDerivAt_glue {g g₁ g₂ : ℝ → ℝ} {D l₀ x₀ b : ℝ} (hl : l₀ < x₀) (hb : x₀ < b)
    (h₁ : HasDerivAt g₁ D x₀) (h₂ : HasDerivAt g₂ D x₀) (e₁ : EqOn g g₁ (Icc l₀ x₀))
    (e₂ : EqOn g g₂ (Icc x₀ b)) : HasDerivAt g D x₀ := by
  have k₁ : HasDerivWithinAt g D (Icc l₀ x₀) x₀ :=
    h₁.hasDerivWithinAt.congr e₁ (e₁ (right_mem_Icc.2 hl.le))
  have k₂ : HasDerivWithinAt g D (Icc x₀ b) x₀ :=
    h₂.hasDerivWithinAt.congr e₂ (e₂ (left_mem_Icc.2 hb.le))
  apply (k₁.union k₂).hasDerivAt
  have : Ioo l₀ b ⊆ Icc l₀ x₀ ∪ Icc x₀ b := fun x hx => by
    rcases le_total x x₀ with h | h
    · exact Or.inl ⟨hx.1.le, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  exact mem_of_superset (Ioo_mem_nhds hl hb) this

/-- **Gluing**: two solutions of the system whose values agree at `x₀` glue to a solution at
`x₀` (the second derivatives agree because the equations do). -/
lemma PhysODE.glue {a μ ν l₀ x₀ b : ℝ} {f f' w w' f₁ f₁' w₁ w₁' f₂ f₂' w₂ w₂' : ℝ → ℝ}
    (hl : l₀ < x₀) (hb : x₀ < b) (h₁ : PhysODE a μ ν f₁ f₁' w₁ w₁' x₀)
    (h₂ : PhysODE a μ ν f₂ f₂' w₂ w₂' x₀)
    (e1 : EqOn f f₁ (Icc l₀ x₀)) (e1' : EqOn f' f₁' (Icc l₀ x₀)) (e1w : EqOn w w₁ (Icc l₀ x₀))
    (e1w' : EqOn w' w₁' (Icc l₀ x₀)) (e2 : EqOn f f₂ (Icc x₀ b)) (e2' : EqOn f' f₂' (Icc x₀ b))
    (e2w : EqOn w w₂ (Icc x₀ b)) (e2w' : EqOn w' w₂' (Icc x₀ b)) :
    PhysODE a μ ν f f' w w' x₀ := by
  obtain ⟨a1, a2, a3, a4⟩ := h₁
  obtain ⟨b1, b2, b3, b4⟩ := h₂
  have m1 : x₀ ∈ Icc l₀ x₀ := right_mem_Icc.2 hl.le
  have m2 : x₀ ∈ Icc x₀ b := left_mem_Icc.2 hb.le
  have v1 := e1 m1; have v1' := e1' m1; have v1w := e1w m1; have v1w' := e1w' m1
  have v2 := e2 m2; have v2' := e2' m2; have v2w := e2w m2; have v2w' := e2w' m2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have k₁ : HasDerivAt f₁ (f' x₀) x₀ := by rw [v1']; exact a1
    have k₂ : HasDerivAt f₂ (f' x₀) x₀ := by rw [v2']; exact b1
    exact hasDerivAt_glue hl hb k₁ k₂ e1 e2
  · have k₁ : HasDerivAt f₁' ((a * x₀ * f' x₀ - (μ - exp (w x₀)) * f x₀) / ν) x₀ := by
      rw [v1, v1', v1w]; exact a2
    have k₂ : HasDerivAt f₂' ((a * x₀ * f' x₀ - (μ - exp (w x₀)) * f x₀) / ν) x₀ := by
      rw [v2, v2', v2w]; exact b2
    exact hasDerivAt_glue hl hb k₁ k₂ e1' e2'
  · have k₁ : HasDerivAt w₁ (w' x₀) x₀ := by rw [v1w']; exact a3
    have k₂ : HasDerivAt w₂ (w' x₀) x₀ := by rw [v2w']; exact b3
    exact hasDerivAt_glue hl hb k₁ k₂ e1w e2w
  · have k₁ : HasDerivAt w₁' (a * x₀ * w' x₀ - 1 / ν * exp (w x₀) * f x₀ + 2 * a) x₀ := by
      rw [v1, v1w, v1w']; exact a4
    have k₂ : HasDerivAt w₂' (a * x₀ * w' x₀ - 1 / ν * exp (w x₀) * f x₀ + 2 * a) x₀ := by
      rw [v2, v2w, v2w']; exact b4
    exact hasDerivAt_glue hl hb k₁ k₂ e1w' e2w'

set_option maxHeartbeats 4000000 in
/-- **The middle problem in the physical variable**: with `η = c + P(ξ - 1)`, `f = F(η)`,
`w = log(νP²/2) - F(η) + D(η)` (so `e^w = νP²q`, `q = e^{D - F}/2`), the reaction-interval
system for `(F, D)` is exactly the physical system. -/
lemma middle_phys {ν a P μ c Z : ℝ} {F F' D D' : ℝ → ℝ} (hP : 0 < P) (hν : 0 < ν)
    (hsol : ZoneSol ν a P μ c (Icc (-Z) Z) F F' D D') {ξ : ℝ}
    (hξ : c + P * (ξ - 1) ∈ Icc (-Z) Z) :
    PhysODE a μ ν (fun ξ => F (c + P * (ξ - 1))) (fun ξ => P * F' (c + P * (ξ - 1)))
      (fun ξ => log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1)))
      (fun ξ => P * (-F' (c + P * (ξ - 1)) + D' (c + P * (ξ - 1)))) ξ := by
  obtain ⟨h1, h2, h3, h4⟩ := hsol _ hξ
  have hη : HasDerivAt (fun ξ => c + P * (ξ - 1)) P ξ := by
    have := ((hasDerivAt_id ξ).sub_const 1).const_mul P |>.const_add c
    simpa using this
  have hxi : zXi P c (c + P * (ξ - 1)) = ξ := by
    unfold zXi; field_simp; ring
  have hexp : exp (log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1))) =
      ν * P ^ 2 / 2 * exp (D (c + P * (ξ - 1)) - F (c + P * (ξ - 1))) := by
    rw [show log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1)) =
        log (ν * P ^ 2 / 2) + (D (c + P * (ξ - 1)) - F (c + P * (ξ - 1))) by ring,
      exp_add, exp_log (by positivity)]
  have hF : HasDerivAt (fun ξ => F (c + P * (ξ - 1))) (P * F' (c + P * (ξ - 1))) ξ :=
    (h1.comp ξ hη).congr_deriv (mul_comm _ _)
  have hD : HasDerivAt (fun ξ => D (c + P * (ξ - 1))) (P * D' (c + P * (ξ - 1))) ξ :=
    (h3.comp ξ hη).congr_deriv (mul_comm _ _)
  have hF' := (h2.comp ξ hη).const_mul P
  have hw := ((hF.const_sub (log (ν * P ^ 2 / 2))).fun_add hD)
  have hw' := (((h2.comp ξ hη).fun_neg.fun_add (h4.comp ξ hη)).const_mul P)
  refine ⟨hF, ?_, ?_, ?_⟩
  · refine hF'.congr_deriv ?_
    show P * (zRhsF ν a P μ c (c + P * (ξ - 1)) (F (c + P * (ξ - 1))) (F' (c + P * (ξ - 1)))
        (D (c + P * (ξ - 1))) * P) = (a * ξ * (P * F' (c + P * (ξ - 1))) -
        (μ - exp (log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1)))) *
          F (c + P * (ξ - 1))) / ν
    rw [hexp]
    unfold zRhsF zEpsN zDel
    rw [hxi]
    generalize F (c + P * (ξ - 1)) = x₁
    generalize F' (c + P * (ξ - 1)) = x₂
    generalize D (c + P * (ξ - 1)) = x₃
    field_simp
    ring
  · refine hw.congr_deriv ?_
    ring
  · refine hw'.congr_deriv ?_
    show P * (-(zRhsF ν a P μ c (c + P * (ξ - 1)) (F (c + P * (ξ - 1))) (F' (c + P * (ξ - 1)))
        (D (c + P * (ξ - 1))) * P) + zRhsD ν a P μ c (c + P * (ξ - 1)) (F (c + P * (ξ - 1)))
        (F' (c + P * (ξ - 1))) (D' (c + P * (ξ - 1))) * P) =
      a * ξ * (P * (-F' (c + P * (ξ - 1)) + D' (c + P * (ξ - 1)))) -
        1 / ν * exp (log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1))) *
          F (c + P * (ξ - 1)) + 2 * a
    rw [hexp]
    unfold zRhsF zRhsD zEpsN zEps1 zDel zGam
    rw [hxi]
    generalize F (c + P * (ξ - 1)) = x₁
    generalize F' (c + P * (ξ - 1)) = x₂
    generalize D (c + P * (ξ - 1)) = x₃
    generalize D' (c + P * (ξ - 1)) = x₄
    field_simp
    ring


/-! ### Three pieces -/

/-- Three functions glued at `ℓ` and `R`. -/
noncomputable def glue3 (ℓ R : ℝ) (u v w : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  if ξ ≤ ℓ then u ξ else if ξ ≤ R then v ξ else w ξ

section Glue3

variable {ℓ R : ℝ} {u v w : ℝ → ℝ}

lemma glue3_left {ξ : ℝ} (h : ξ ≤ ℓ) : glue3 ℓ R u v w ξ = u ξ := by
  unfold glue3; rw [if_pos h]

lemma glue3_mid {ξ : ℝ} (h1 : ℓ < ξ) (h2 : ξ ≤ R) : glue3 ℓ R u v w ξ = v ξ := by
  unfold glue3; rw [if_neg (not_le.2 h1), if_pos h2]

lemma glue3_right {ξ : ℝ} (hℓR : ℓ ≤ R) (h : R < ξ) : glue3 ℓ R u v w ξ = w ξ := by
  unfold glue3; rw [if_neg (not_le.2 (lt_of_le_of_lt hℓR h)), if_neg (not_le.2 h)]

lemma glue3_eqOn_left (l₀ : ℝ) : EqOn (glue3 ℓ R u v w) u (Icc l₀ ℓ) := fun _ hξ =>
  glue3_left hξ.2

lemma glue3_eqOn_mid (huv : u ℓ = v ℓ) : EqOn (glue3 ℓ R u v w) v (Icc ℓ R) := by
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with h | h
  · rw [← h, glue3_left le_rfl, huv]
  · exact glue3_mid h hξ.2

lemma glue3_eqOn_right (hℓR : ℓ ≤ R) (huv : u ℓ = v ℓ) (hvw : v R = w R) (b : ℝ) :
    EqOn (glue3 ℓ R u v w) w (Icc R b) := by
  intro ξ hξ
  rcases eq_or_lt_of_le hξ.1 with h | h
  · rw [← h]
    rcases eq_or_lt_of_le hℓR with h' | h'
    · rw [glue3_left (le_of_eq h'.symm), ← h', huv, h', hvw]
    · rw [glue3_mid h' le_rfl, hvw]
  · exact glue3_right hℓR h

end Glue3

/-- **The glued profile solves the system on the half-line.** -/
theorem glue3_phys {a μ ν ℓ R : ℝ} (hℓ : 0 < ℓ) (hℓR : ℓ < R)
    {c c' cw cw' m m' mw mw' h h' hw hw' : ℝ → ℝ}
    (hc : ∀ ξ ∈ Icc 0 ℓ, PhysODE a μ ν c c' cw cw' ξ)
    (hm : ∀ ξ ∈ Icc ℓ R, PhysODE a μ ν m m' mw mw' ξ)
    (hh : ∀ ξ ≥ R, PhysODE a μ ν h h' hw hw' ξ)
    (mℓ : c ℓ = m ℓ ∧ c' ℓ = m' ℓ ∧ cw ℓ = mw ℓ ∧ cw' ℓ = mw' ℓ)
    (mR : m R = h R ∧ m' R = h' R ∧ mw R = hw R ∧ mw' R = hw' R) :
    ∀ ξ ≥ 0, PhysODE a μ ν (glue3 ℓ R c m h) (glue3 ℓ R c' m' h') (glue3 ℓ R cw mw hw)
      (glue3 ℓ R cw' mw' hw') ξ := by
  intro ξ hξ
  obtain ⟨m1, m2, m3, m4⟩ := mℓ
  obtain ⟨r1, r2, r3, r4⟩ := mR
  rcases lt_trichotomy ξ ℓ with h1 | h1 | h1
  · -- the cold region
    have hev : ∀ g₁ g₂ g₃ : ℝ → ℝ, glue3 ℓ R g₁ g₂ g₃ =ᶠ[𝓝 ξ] g₁ := fun g₁ g₂ g₃ => by
      filter_upwards [Iio_mem_nhds h1] with x hx
      exact glue3_left hx.le
    exact (hc ξ ⟨hξ, h1.le⟩).congr (hev _ _ _) (hev _ _ _) (hev _ _ _) (hev _ _ _)
  · -- the cold interface
    subst h1
    exact PhysODE.glue (l₀ := ξ - 1) (b := R) (by linarith) hℓR (hc ξ ⟨hξ, le_rfl⟩)
      (hm ξ ⟨le_rfl, hℓR.le⟩) (glue3_eqOn_left _) (glue3_eqOn_left _) (glue3_eqOn_left _)
      (glue3_eqOn_left _) (glue3_eqOn_mid m1) (glue3_eqOn_mid m2) (glue3_eqOn_mid m3)
      (glue3_eqOn_mid m4)
  · rcases lt_trichotomy ξ R with h2 | h2 | h2
    · -- the middle region
      have hev : ∀ g₁ g₂ g₃ : ℝ → ℝ, glue3 ℓ R g₁ g₂ g₃ =ᶠ[𝓝 ξ] g₂ := fun g₁ g₂ g₃ => by
        filter_upwards [Ioo_mem_nhds h1 h2] with x hx
        exact glue3_mid hx.1 hx.2.le
      exact (hm ξ ⟨h1.le, h2.le⟩).congr (hev _ _ _) (hev _ _ _) (hev _ _ _) (hev _ _ _)
    · -- the hot interface
      subst h2
      have e : ∀ g₁ g₂ g₃ : ℝ → ℝ, g₁ ℓ = g₂ ℓ → EqOn (glue3 ℓ ξ g₁ g₂ g₃) g₂ (Icc ℓ ξ) :=
        fun g₁ g₂ g₃ hg => glue3_eqOn_mid hg
      exact PhysODE.glue (l₀ := ℓ) (b := ξ + 1) h1 (by linarith) (hm ξ ⟨h1.le, le_rfl⟩)
        (hh ξ le_rfl) (e _ _ _ m1) (e _ _ _ m2) (e _ _ _ m3) (e _ _ _ m4)
        (glue3_eqOn_right hℓR.le m1 r1 _) (glue3_eqOn_right hℓR.le m2 r2 _)
        (glue3_eqOn_right hℓR.le m3 r3 _) (glue3_eqOn_right hℓR.le m4 r4 _)
    · -- the hot region
      have hev : ∀ g₁ g₂ g₃ : ℝ → ℝ, glue3 ℓ R g₁ g₂ g₃ =ᶠ[𝓝 ξ] g₃ := fun g₁ g₂ g₃ => by
        filter_upwards [Ioi_mem_nhds h2] with x hx
        exact glue3_right hℓR.le hx
      exact (hh ξ h2.le).congr (hev _ _ _) (hev _ _ _) (hev _ _ _) (hev _ _ _)

/-- **Integrals of glued functions** split at the interfaces. -/
theorem glue3_integral {ℓ R : ℝ} (h0ℓ : 0 ≤ ℓ) (hℓR : ℓ ≤ R) (hR2 : R ≤ 2) {u v w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 ℓ)) (hv : ContinuousOn v (Icc ℓ R))
    (hw : ContinuousOn w (Icc R 2)) (huv : u ℓ = v ℓ) (hvw : v R = w R) :
    ∫ ξ in (0 : ℝ)..2, glue3 ℓ R u v w ξ =
      (∫ ξ in (0 : ℝ)..ℓ, u ξ) + (∫ ξ in ℓ..R, v ξ) + ∫ ξ in R..2, w ξ := by
  have e1 : EqOn (glue3 ℓ R u v w) u (Icc 0 ℓ) := glue3_eqOn_left 0
  have e2 : EqOn (glue3 ℓ R u v w) v (Icc ℓ R) := glue3_eqOn_mid huv
  have e3 : EqOn (glue3 ℓ R u v w) w (Icc R 2) := glue3_eqOn_right hℓR huv hvw 2
  have i1 : IntervalIntegrable (glue3 ℓ R u v w) volume 0 ℓ :=
    (hu.congr e1).intervalIntegrable_of_Icc h0ℓ
  have i2 : IntervalIntegrable (glue3 ℓ R u v w) volume ℓ R :=
    (hv.congr e2).intervalIntegrable_of_Icc hℓR
  have i3 : IntervalIntegrable (glue3 ℓ R u v w) volume R 2 :=
    (hw.congr e3).intervalIntegrable_of_Icc hR2
  rw [← intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
    ← intervalIntegral.integral_add_adjacent_intervals i1 i2]
  have c1 : ∫ ξ in (0 : ℝ)..ℓ, glue3 ℓ R u v w ξ = ∫ ξ in (0 : ℝ)..ℓ, u ξ :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le h0ℓ]; exact e1)
  have c2 : ∫ ξ in ℓ..R, glue3 ℓ R u v w ξ = ∫ ξ in ℓ..R, v ξ :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hℓR]; exact e2)
  have c3 : ∫ ξ in R..2, glue3 ℓ R u v w ξ = ∫ ξ in R..2, w ξ :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le hR2]; exact e3)
  rw [c1, c2, c3]



/-! ### The interfaces -/

set_option maxHeartbeats 4000000 in
/-- **The hot interface**: the middle solution starts from the hot edge data (`u₊`, `p₊`, `A`,
`2 log λ`), so in the physical variable its values and first derivatives agree with those of the
hot solution at `R` (`η(R) = Z`, `w_+ = w_* - A + 2 log λ`). -/
lemma match_middle_hot {C₀ c₀ β ν a μ lam s : ℝ} (h : HotReg C₀ c₀ β ν a μ lam s) :
    (zoneAt C₀ c₀ β ν a μ lam s).1 (c₀ + Pstar a * (hotR c₀ β a - 1)) =
        (hotSol C₀ c₀ β ν a μ lam s).1 (hotR c₀ β a) ∧
      Pstar a * (zoneAt C₀ c₀ β ν a μ lam s).2.1 (c₀ + Pstar a * (hotR c₀ β a - 1)) =
        (hotSol C₀ c₀ β ν a μ lam s).2.1 (hotR c₀ β a) ∧
      log (ν * Pstar a ^ 2 / 2) - (zoneAt C₀ c₀ β ν a μ lam s).1 (c₀ + Pstar a * (hotR c₀ β a - 1)) +
          (zoneAt C₀ c₀ β ν a μ lam s).2.2.1 (c₀ + Pstar a * (hotR c₀ β a - 1)) =
        (hotSol C₀ c₀ β ν a μ lam s).2.2.1 (hotR c₀ β a) ∧
      Pstar a * (-(zoneAt C₀ c₀ β ν a μ lam s).2.1 (c₀ + Pstar a * (hotR c₀ β a - 1)) +
          (zoneAt C₀ c₀ β ν a μ lam s).2.2.2 (c₀ + Pstar a * (hotR c₀ β a - 1))) =
        (hotSol C₀ c₀ β ν a μ lam s).2.2.2 (hotR c₀ β a) := by
  obtain ⟨hν1, -, ha5, hP2, -, -, hA0, -, -, -, -, -⟩ := h.facts
  have hP0 : 0 < Pstar a := by nlinarith
  have hν0 : 0 < ν := by linarith
  have h' := h
  obtain ⟨-, -, -, -, -, -, -, hlam, -⟩ := h'
  have hl0 : 0 < lam := by linarith [(abs_le.mp hlam).1]
  have hη : c₀ + Pstar a * (hotR c₀ β a - 1) = cutZ β := by
    unfold hotR; field_simp; ring
  rw [hη]
  have hz := zoneAt_spec h
  unfold ZoneOut at hz
  obtain ⟨-, z1, z2, z3, z4, -⟩ := hz
  obtain ⟨-, hf, hw, -⟩ := hotSol_spec h
  have hzA : zA lam (cutZ β) s = hotA β lam s := rfl
  rw [hzA] at z1 z2 z4
  set A := hotA β lam s with hAdef
  set fR := (hotSol C₀ c₀ β ν a μ lam s).1 (hotR c₀ β a) with hfR
  have hu : hotU C₀ c₀ β ν a μ lam s = -(hotSol C₀ c₀ β ν a μ lam s).2.1 (hotR c₀ β a) /
      (Pstar a * fR) := rfl
  have hp : hotPp C₀ c₀ β ν a μ lam s =
      (hotSol C₀ c₀ β ν a μ lam s).2.2.2 (hotR c₀ β a) / Pstar a := rfl
  refine ⟨by rw [z1, hf], ?_, ?_, ?_⟩
  · rw [z2, hu, hf]
    field_simp
  · rw [z1, z3, hw]
    unfold hotwp hotq
    rw [← hAdef]
    have e : ν * Pstar a ^ 2 * (lam ^ 2 * exp (-A) / 2) = ν * Pstar a ^ 2 / 2 * lam ^ 2 * exp (-A) :=
      by ring
    rw [e, Real.log_mul (by positivity) (exp_pos _).ne', Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_exp]
    push_cast; ring
  · rw [z2, z4, hp]
    field_simp
    ring

/-- `-U_K'(ξ_z) = √(a/ν)·b·g(b)` and the cold flux normalization
`e^Λ = βν(-U_K'(ξ_z))/P` (`inputv3:flux-normalization`). -/
lemma cold_flux_normalization {K K' : ℝ → ℝ → ℝ} {β ν c₀ a z : ℝ} (hβ : 0 < β) (hν : 0 < ν)
    (ha : 0 < a) (hxi : 0 < xiM c₀ a z) (hk : 0 < -UKc' K K' ν c₀ a z (xiM c₀ a z)) :
    exp (LambdaM K K' β ν c₀ a z) = β * ν * (-UKc' K K' ν c₀ a z (xiM c₀ a z)) / Pstar a := by
  have hP := Pstar_pos ha
  have hr : 0 < √(a / ν) := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < bM ν c₀ a z := by unfold bM; positivity
  have hk' : -UKc' K K' ν c₀ a z (xiM c₀ a z) =
      √(a / ν) * (-K' (ColdFamily.sigmaOf K (bM ν c₀ a z)) (bM ν c₀ a z)) := by
    unfold UKc' bM; ring
  have hK0 : 0 < -K' (ColdFamily.sigmaOf K (bM ν c₀ a z)) (bM ν c₀ a z) := by
    rw [hk'] at hk; exact pos_of_mul_pos_right hk hr.le
  have hg : 0 < gK K K' (bM ν c₀ a z) := by unfold gK; exact div_pos hK0 hb
  unfold LambdaM
  rw [exp_add, exp_add, exp_sub, exp_add, exp_log hβ, exp_log ha, exp_log hP, exp_log hxi,
    exp_log hg, hk']
  unfold gK
  have hsq : √(a / ν) * √(a / ν) = a / ν := Real.mul_self_sqrt (by positivity)
  have hbM : bM ν c₀ a z = xiM c₀ a z * √(a / ν) := rfl
  rw [hbM]
  field_simp
  rw [show √(a / ν) ^ 2 = a / ν by rw [sq]; exact hsq]
  field_simp



/-! ### The pieces at a parameter point -/

section Pieces

variable (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5)

/-- The cold interface `ℓ = 1 - (Z + c₀)/P`. -/
noncomputable def aEll : ℝ := ellZ innerC0 (cutZ β) y.2.2.2.1

/-- The hot interface `R = 1 + (Z - c₀)/P`. -/
noncomputable def aR : ℝ := hotR innerC0 β y.2.2.2.1

/-- The cold solution `(U, U', w, w')` at `(a, z, θ = Zy₅)`. -/
noncomputable def cPiece : Fun4 :=
  coldSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)

/-- The hot solution `(f, f', w, w')` at `(a, μ_K(a, z), λ, s)`. -/
noncomputable def hPiece : Fun4 :=
  hotSol 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1

/-- The middle solution `(F, F', D, D')` at the hot edge data. -/
noncomputable def mPiece : Fun4 :=
  zoneAt 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1

end Pieces

set_option maxHeartbeats 8000000 in
/-- **The cold interface**: the four matching equations `G₁ = G₂ = G₃ = G₄ = 0` make the values
and first derivatives of `f = βνU` and `w` agree with those of the middle solution at `ℓ`
(`η(ℓ) = -Z`): `G₃` matches `w`, `G₄` matches `w'`, `G₂` matches `f'/f`, and `G₁ - G₂` matches
`f` through the flux normalization `e^Λ = βνk_ξ/P`. -/
lemma match_cold_middle {K K' : ℝ → ℝ → ℝ} {β ν : ℝ} {y : V5}
    (hG1 : (matchData K K' β ν).G1 y = 0) (hG2 : (matchData K K' β ν).G2 y = 0)
    (hG3 : (matchData K K' β ν).G3 y = 0) (hG4 : (matchData K K' β ν).G4 y = 0)
    (hβ : 0 < β) (hν : 0 < ν) (ha : 0 < y.2.2.2.1) (hlam : 0 < y.1)
    (hh : 0 < y.2.2.1 + cutZ β) (hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1)
    (hk : 0 < -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1 (xiM innerC0 y.2.2.2.1 y.2.2.1))
    (hU : 0 < (cPiece K K' β ν y).1 (aEll β y)) (hF : 0 < (mPiece K β ν y).1 (-cutZ β))
    (hF' : (mPiece K β ν y).2.1 (-cutZ β) < 0) (hl2 : 0 < 1 + (matchData K K' β ν).l2 y)
    (hθ : (cPiece K K' β ν y).2.2.1 (aEll β y) = cutZ β * y.2.2.2.2) :
    β * ν * (cPiece K K' β ν y).1 (aEll β y) =
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) ∧
      β * ν * (cPiece K K' β ν y).2.1 (aEll β y) =
        Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) ∧
      (cPiece K K' β ν y).2.2.1 (aEll β y) =
        log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
          (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) +
          (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) ∧
      (cPiece K K' β ν y).2.2.2 (aEll β y) =
        Pstar y.2.2.2.1 * (-(mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1)) +
          (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1))) := by
  have hP := Pstar_pos ha
  have hη : innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1) = -cutZ β := by
    unfold aEll ellZ; field_simp; ring
  rw [hη]
  -- names for the edge values
  obtain ⟨U₀, hU₀⟩ : ∃ v, v = (cPiece K K' β ν y).1 (aEll β y) := ⟨_, rfl⟩
  obtain ⟨U₁, hU₁⟩ : ∃ v, v = (cPiece K K' β ν y).2.1 (aEll β y) := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ v, v = (cPiece K K' β ν y).2.2.1 (aEll β y) := ⟨_, rfl⟩
  obtain ⟨W₁, hW₁⟩ : ∃ v, v = (cPiece K K' β ν y).2.2.2 (aEll β y) := ⟨_, rfl⟩
  obtain ⟨F₀, hF₀⟩ : ∃ v, v = (mPiece K β ν y).1 (-cutZ β) := ⟨_, rfl⟩
  obtain ⟨F₁, hF₁⟩ : ∃ v, v = (mPiece K β ν y).2.1 (-cutZ β) := ⟨_, rfl⟩
  obtain ⟨D₀, hD₀⟩ : ∃ v, v = (mPiece K β ν y).2.2.1 (-cutZ β) := ⟨_, rfl⟩
  obtain ⟨D₁, hD₁⟩ : ∃ v, v = (mPiece K β ν y).2.2.2 (-cutZ β) := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ v, v = -UKc' K K' ν innerC0 y.2.2.2.1 y.2.2.1
      (xiM innerC0 y.2.2.2.1 y.2.2.1) := ⟨_, rfl⟩
  rw [← hU₀, ← hU₁, ← hW₀, ← hW₁, ← hF₀, ← hF₁, ← hD₀, ← hD₁]
  rw [← hU₀] at hU; rw [← hF₀] at hF; rw [← hF₁] at hF'; rw [← hW₀] at hθ; rw [← hkdef] at hk
  -- the matching data in these names
  set M := matchData K K' β ν with hM
  have el1 : M.l1 y = log (U₀ / (k * (y.2.2.1 + cutZ β) / Pstar y.2.2.2.1)) := by
    rw [hU₀, hkdef]; rfl
  have el2 : M.l2 y = (y.2.2.1 + cutZ β) * (-U₁ / U₀) / Pstar y.2.2.2.1 - 1 := by
    rw [hU₀, hU₁]; rfl
  have el3 : M.l3 y = W₁ / Pstar y.2.2.2.1 - 1 := by rw [hW₁]; rfl
  have ee1 : M.e1 y = F₀ - (innerC0 + y.1 * (cutZ β + y.2.1)) := by rw [hF₀]; rfl
  have ee2 : M.e2 y = -F₁ / y.1 - 1 := by rw [hF₁]; rfl
  have ede : M.de y = D₀ - 2 * log y.1 := by rw [hD₀]; rfl
  have edEta : M.dEta y = D₁ := by rw [hD₁]; rfl
  have eΛ : exp (M.Λ y.2.2.2.1 y.2.2.1) = β * ν * k / Pstar y.2.2.2.1 := by
    rw [hkdef]
    exact cold_flux_normalization hβ hν ha hxi (by rw [← hkdef]; exact hk)
  have efzo : M.fzo y = F₀ := by
    show innerC0 + y.1 * (cutZ β + y.2.1) + M.e1 y = F₀
    rw [ee1]; ring
  have efzoEta : M.fzoEta y = F₁ := by
    show -(y.1 * (1 + M.e2 y)) = F₁
    rw [ee2]; field_simp; ring
  have euzo : M.uzo y = -F₁ / F₀ := by
    show -M.fzoEta y / M.fzo y = _
    rw [efzoEta, efzo]
  have eupo : M.upo y = -U₁ / U₀ / Pstar y.2.2.2.1 := by
    show (1 + M.l2 y) / (y.2.2.1 + cutZ β) = _
    rw [el2]; field_simp; ring
  have efpo : M.fpo y = β * ν * U₀ := by
    show exp (M.Λ y.2.2.2.1 y.2.2.1) * (y.2.2.1 + cutZ β) * exp (M.l1 y) = _
    rw [eΛ, el1, exp_log (by positivity)]
    field_simp
  have hup : 0 < M.upo y := by
    show 0 < (1 + M.l2 y) / (y.2.2.1 + cutZ β)
    exact div_pos hl2 hh
  have huz : 0 < M.uzo y := by rw [euzo]; exact div_pos (by linarith) hF
  -- `G₂ = 0`
  have h2 : M.uzo y = M.upo y := by
    have := Real.eq_one_of_pos_of_log_eq_zero (div_pos huz hup) hG2
    field_simp at this; linarith
  -- `G₁ = 0`
  have h1 : M.fzo y = M.fpo y := by
    have hpos : 0 < M.fzo y * M.uzo y / (M.fpo y * M.upo y) := by
      rw [efzo, efpo]; exact div_pos (mul_pos hF huz) (mul_pos (by positivity) hup)
    have := Real.eq_one_of_pos_of_log_eq_zero hpos hG1
    rw [h2] at this
    have hfp : 0 < M.fpo y := by rw [efpo]; positivity
    field_simp at this
    nlinarith
  rw [efzo, efpo] at h1
  rw [euzo, eupo] at h2
  -- `G₃ = 0`, `G₄ = 0`
  have h3 : W₀ = log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - F₀ + D₀ := by
    have e : M.G3 y = cutZ β * y.2.2.2.2 - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - M.fzo y +
        (2 * log y.1 + M.de y)) := rfl
    rw [e, efzo, ede] at hG3
    linarith
  have h4 : W₁ = Pstar y.2.2.2.1 * (-F₁ + D₁) := by
    have e : M.G4 y = -M.fzoEta y + M.dEta y - (1 + M.l3 y) := rfl
    rw [e, efzoEta, edEta, el3] at hG4
    field_simp at hG4
    linarith
  refine ⟨h1.symm, ?_, h3, h4⟩
  -- `f'` from `f'/f` and `f`
  have hF0 : F₀ ≠ 0 := hF.ne'
  field_simp at h2
  rw [h1] at h2
  have hU0 : U₀ ≠ 0 := hU.ne'
  field_simp at h2
  nlinarith



/-- **The middle centroid in the physical variable** (`inputv3:reaction-normalization` and the
change of variables `ξ - 1 = (η - c₀)/P`, `dξ = dη/P`): both powers of `P` cancel exactly. -/
lemma middle_centroid {ν P c Z : ℝ} {F D : ℝ → ℝ} (hP : 0 < P) (hν : 0 < ν) :
    ∫ ξ in (1 - (Z + c) / P)..(1 + (Z - c) / P), (ξ - 1) * (1 / ν *
        exp (log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1))) *
          F (c + P * (ξ - 1))) =
      ∫ η in (-Z)..Z, (η - c) * (exp (D η - F η) * F η / 2) := by
  have e : ∀ ξ : ℝ, (ξ - 1) * (1 / ν *
        exp (log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1))) *
          F (c + P * (ξ - 1))) =
      (fun η => P * ((η - c) * (exp (D η - F η) * F η / 2))) (P * ξ + (c - P)) := by
    intro ξ
    simp only
    have hη : P * ξ + (c - P) = c + P * (ξ - 1) := by ring
    rw [hη]
    rw [show log (ν * P ^ 2 / 2) - F (c + P * (ξ - 1)) + D (c + P * (ξ - 1)) =
        log (ν * P ^ 2 / 2) + (D (c + P * (ξ - 1)) - F (c + P * (ξ - 1))) by ring,
      exp_add, exp_log (by positivity)]
    field_simp
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_comp_mul_add (fun η => P * ((η - c) * (exp (D η - F η) * F η / 2)))
    hP.ne' (c - P)]
  have h1 : P * (1 - (Z + c) / P) + (c - P) = -Z := by field_simp; ring
  have h2 : P * (1 + (Z - c) / P) + (c - P) = Z := by field_simp; ring
  rw [h1, h2, intervalIntegral.integral_const_mul, smul_eq_mul]
  field_simp



/-! ### The assembled profile -/

section Profile

variable (K K' : ℝ → ℝ → ℝ) (β ν : ℝ) (y : V5)

/-- The assembled fuel `f` (`βνU` on `[0, ℓ]`, `F(η)` on `[ℓ, R]`, the hot fuel on `[R, ∞)`). -/
noncomputable def asmF : ℝ → ℝ :=
  glue3 (aEll β y) (aR β y) (fun ξ => β * ν * (cPiece K K' β ν y).1 ξ)
    (fun ξ => (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) (hPiece K β ν y).1

/-- Its derivative `f'`. -/
noncomputable def asmF' : ℝ → ℝ :=
  glue3 (aEll β y) (aR β y) (fun ξ => β * ν * (cPiece K K' β ν y).2.1 ξ)
    (fun ξ => Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
    (hPiece K β ν y).2.1

/-- The assembled temperature `w` (`w_* - F(η) + D(η)` on `[ℓ, R]`). -/
noncomputable def asmW : ℝ → ℝ :=
  glue3 (aEll β y) (aR β y) (cPiece K K' β ν y).2.2.1
    (fun ξ => log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
      (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
      (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
    (hPiece K β ν y).2.2.1

/-- Its derivative `w'`. -/
noncomputable def asmW' : ℝ → ℝ :=
  glue3 (aEll β y) (aR β y) (cPiece K K' β ν y).2.2.2
    (fun ξ => Pstar y.2.2.2.1 * (-(mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
      (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))
    (hPiece K β ν y).2.2.2

end Profile

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Theorem `assemblev3:theorem`, Step 1 (matching, positivity, the centroid)**: for every
sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, at the zero `y = (λ, s, z, a, θ/Z)` of the
five matching equations of the actual regional maps, the cold, middle and hot solutions glue to
a solution `(f, w)` of `νf'' - aξf' + (μ - e^w)f = 0`, `w'' - aξw' + Le^wf - 2a = 0` on
`[0, ∞)` (`μ = μ_K(a, z)`, `L = ν⁻¹`) with `f(0) = βν`, `f'(0) = w'(0) = 0`, positive fuel,
vanishing localized centroid `∫_0^2(ξ - 1)Le^wf = 0`, and `P²/(50ξ²) ≤ e^w ≤ 6P²/ξ²` on
`[R, ∞)` (so `w → -∞` logarithmically). -/
theorem assembled_profile (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∃ y ∈ (matchData K K' β ν).box,
      (matchData K K' β ν).Gt y = 0 ∧
      (∀ ξ ≥ 0, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (asmF K K' β ν y)
        (asmF' K K' β ν y) (asmW K K' β ν y) (asmW' K K' β ν y) ξ) ∧
      asmF K K' β ν y 0 = β * ν ∧ asmF' K K' β ν y 0 = 0 ∧ asmW' K K' β ν y 0 = 0 ∧
      (∀ ξ ≥ 0, 0 < asmF K K' β ν y ξ) ∧
      (∫ ξ in (0 : ℝ)..2, (ξ - 1) * (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ)) =
        0 ∧
      (∀ ξ ≥ aR β y, Pstar y.2.2.2.1 ^ 2 / (50 * ξ ^ 2) ≤ exp (asmW K K' β ν y ξ) ∧
        exp (asmW K K' β ν y ξ) ≤ 6 * Pstar y.2.2.2.1 ^ 2 / ξ ^ 2) := by
  obtain ⟨βM, hM⟩ := input_matching hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βE, hE⟩ := hF.cold_region_edge innerC0 (10 ^ 4)
  refine ⟨max (max βM βI) βE, ?_⟩
  intro β hβ ν hν
  have hβM : βM ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβE : βE ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨⟨y, ⟨hy, hG⟩, -⟩, -, -, -⟩ := hM β hβM ν hν
  have I := hI β hβI ν hν
  refine ⟨y, hy, hG, ?_⟩
  have S := I.S
  have hb := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZ := S.Z_pos
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy
  have ha0 : 0 < y.2.2.2.1 := S.a_pos ha
  have hP : 0 < Pstar y.2.2.2.1 := Pstar_pos ha0
  have hμ := I.hμ _ ha _ hz
  have hreg := I.hotBox.reg ha hμ.1 hμ.2 h1 h2
  -- the hot and middle pieces
  obtain ⟨hHode, -, -, -, -, -, hHE, hHpos, -⟩ := hotSol_spec hreg
  have hMid := zoneAt_spec hreg
  unfold ZoneOut at hMid
  obtain ⟨hMsol, -, -, -, -, hMpt, -, -⟩ := hMid
  -- the cold piece
  obtain ⟨-, haw, hzw, hq, -, -, -, -⟩ := I.cold_point ha hz hθw
  obtain ⟨hCsol, -⟩ := coldSol_spec (hE β hβE ν hν _ _ _ haw hzw hq)
  obtain ⟨hCode, hU0, hU'0, hw'0, hwℓ, -, hCfuel, -, -⟩ := hCsol
  -- the interfaces
  have hPc := (S.hPwin _ ha).1
  have hbig := S.hbig
  have hZP : cutZ β + 2 ≤ Pstar y.2.2.2.1 := by
    have h7 : cutZ β ≤ cutZ β ^ 7 := by
      calc cutZ β = cutZ β ^ 1 := (pow_one _).symm
        _ ≤ cutZ β ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
    have h3 := S.hPc₁
    have hac := S.ac_ge
    have hZ1 := S.Z_one
    have h70 : (0 : ℝ) ≤ cutZ β ^ 7 := by positivity
    have h4 : β * 10 ^ 6 ≤ β * mAc K K' β ν := mul_le_mul_of_nonneg_left hac hb.le
    linarith
  have hc := innerC0_bounds
  have hℓ0 : 0 < aEll β y := by
    unfold aEll ellZ
    have : (cutZ β + innerC0) / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    linarith
  have hℓR : aEll β y < aR β y := by
    unfold aEll ellZ aR hotR
    have : -(cutZ β + innerC0) / Pstar y.2.2.2.1 < (cutZ β - innerC0) / Pstar y.2.2.2.1 :=
      div_lt_div_of_pos_right (by linarith) hP
    rw [neg_div] at this; linarith
  have hR2 : aR β y ≤ 2 := by
    unfold aR hotR
    have : (cutZ β - innerC0) / Pstar y.2.2.2.1 ≤ 1 := by rw [div_le_one hP]; linarith
    linarith
  have hηℓ : innerC0 + Pstar y.2.2.2.1 * (aEll β y - 1) = -cutZ β := by
    unfold aEll ellZ; field_simp; ring
  have hηR : innerC0 + Pstar y.2.2.2.1 * (aR β y - 1) = cutZ β := by
    unfold aR hotR; field_simp; ring
  have hηmem : ∀ ξ ∈ Icc (aEll β y) (aR β y),
      innerC0 + Pstar y.2.2.2.1 * (ξ - 1) ∈ Icc (-cutZ β) (cutZ β) := by
    intro ξ hξ
    constructor
    · rw [← hηℓ]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.1 1) hP.le; linarith
    · rw [← hηR]
      have := mul_le_mul_of_nonneg_left (sub_le_sub_right hξ.2 1) hP.le; linarith
  -- the matching equations
  have hG4 : (matchData K K' β ν).G4 y = 0 := congrArg Prod.fst hG
  have hG5 : (matchData K K' β ν).G5 y = 0 := congrArg (fun v : V5 => v.2.1) hG
  have hG2Z : cutZ β * (matchData K K' β ν).G2 y = 0 := congrArg (fun v : V5 => v.2.2.1) hG
  have hG1 : (matchData K K' β ν).G1 y = 0 := congrArg (fun v : V5 => v.2.2.2.1) hG
  have hG3Z : (matchData K K' β ν).G3 y / cutZ β = 0 := congrArg (fun v : V5 => v.2.2.2.2) hG
  have hG2 : (matchData K K' β ν).G2 y = 0 := by
    rcases mul_eq_zero.mp hG2Z with h | h
    · linarith
    · exact h
  have hG3 : (matchData K K' β ν).G3 y = 0 := by
    rcases div_eq_zero_iff.mp hG3Z with h | h
    · exact h
    · linarith
  -- positivity at the cold interface
  have hlam0 : 0 < y.1 := by linarith [h1.1]
  have hhz : 0 < y.2.2.1 + cutZ β := by linarith [hz.1, S.Z_ge]
  have hxi : 0 < xiM innerC0 y.2.2.2.1 y.2.2.1 := by
    unfold xiM
    have h3 : -1 / Pstar y.2.2.2.1 ≤ (y.2.2.1 - innerC0) / Pstar y.2.2.2.1 :=
      div_le_div_of_nonneg_right (by linarith [hz.1]) hP.le
    have h4 : 1 / Pstar y.2.2.2.1 < 1 := by rw [div_lt_one hP]; linarith
    rw [neg_div] at h3
    linarith
  have h400 : (400 : ℝ) ≤ y.2.2.2.1 := by linarith [S.ac_ge, ha.1]
  have hk := (ColdFamily.edge_ivp_regime hF (c₀ := innerC0) (a := y.2.2.2.1) (z := y.2.2.1)
    (T := 0) hν h400 hzw le_rfl (by positivity)).1
  have hUℓ : 0 < (cPiece K K' β ν y).1 (aEll β y) := (hCfuel _ ⟨hℓ0.le, le_rfl⟩).1
  obtain ⟨hFm, hF'm, -⟩ := hMpt (-cutZ β) ⟨le_rfl, by linarith⟩
  have hl2 : 0 < 1 + (matchData K K' β ν).l2 y := by
    obtain ⟨-, c2, -, -⟩ := I.hcoldV _ _ _ haw hzw hq
    have h3 := S.aZP_le ha
    have hsm := S.small
    have hZ5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ S.Z_one
    have hε0 := S.ε_pos
    have h5 : mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) ≤
        mAc K K' β ν * cutZ β ^ 2 / Pstar (mAc K K' β ν) * cutZ β ^ 5 :=
      le_mul_of_one_le_right hε0.le hZ5
    have e : 100 * y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1 =
        100 * (y.2.2.2.1 * cutZ β / Pstar y.2.2.2.1) := by ring
    rw [e] at c2
    have := abs_le.mp c2
    show 0 < 1 + cL2 K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)
    nlinarith
  obtain ⟨mℓ1, mℓ2, mℓ3, mℓ4⟩ := match_cold_middle hG1 hG2 hG3 hG4 hb hν0 ha0 hlam0 hhz hxi hk
    hUℓ hFm hF'm hl2 hwℓ
  obtain ⟨mR1, mR2, mR3, mR4⟩ := match_middle_hot hreg
  -- the system on each piece
  have hcold : ∀ ξ ∈ Icc 0 (aEll β y), PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν
      (fun ξ => β * ν * (cPiece K K' β ν y).1 ξ) (fun ξ => β * ν * (cPiece K K' β ν y).2.1 ξ)
      (cPiece K K' β ν y).2.2.1 (cPiece K K' β ν y).2.2.2 ξ := by
    intro ξ hξ
    obtain ⟨c1, c2, c3, c4⟩ := hCode ξ hξ
    unfold cPiece
    refine ⟨c1.const_mul (β * ν), ?_, c3, ?_⟩
    · refine (c2.const_mul (β * ν)).congr_deriv ?_
      unfold mMu; field_simp
    · refine c4.congr_deriv ?_
      field_simp
  have hmid : ∀ ξ ∈ Icc (aEll β y) (aR β y), PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν
      (fun ξ => (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => Pstar y.2.2.2.1 * (mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))
      (fun ξ => Pstar y.2.2.2.1 * (-(mPiece K β ν y).2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y).2.2.2 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))) ξ :=
    fun ξ hξ => middle_phys hP hν0 hMsol (hηmem ξ hξ)
  have hhot : ∀ ξ ≥ aR β y, PhysODE y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) ν (hPiece K β ν y).1
      (hPiece K β ν y).2.1 (hPiece K β ν y).2.2.1 (hPiece K β ν y).2.2.2 ξ :=
    fun ξ hξ => hHode ξ hξ
  have key := glue3_phys hℓ0 hℓR hcold hmid hhot ⟨mℓ1, mℓ2, mℓ3, mℓ4⟩ ⟨mR1, mR2, mR3, mR4⟩
  refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- the initial values
  · show glue3 (aEll β y) (aR β y) (fun ξ => β * ν * (cPiece K K' β ν y).1 ξ) _ _ 0 = β * ν
    rw [glue3_left hℓ0.le]
    show β * ν * (coldSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)).1 0 = β * ν
    rw [hU0, mul_one]
  · show glue3 (aEll β y) (aR β y) (fun ξ => β * ν * (cPiece K K' β ν y).2.1 ξ) _ _ 0 = 0
    rw [glue3_left hℓ0.le]
    show β * ν * (coldSol K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2)).2.1 0 = 0
    rw [hU'0, mul_zero]
  · show glue3 (aEll β y) (aR β y) (cPiece K K' β ν y).2.2.2 _ _ 0 = 0
    rw [glue3_left hℓ0.le]
    exact hw'0
  -- positivity
  · intro ξ hξ
    show 0 < glue3 (aEll β y) (aR β y) (fun ξ => β * ν * (cPiece K K' β ν y).1 ξ)
      (fun ξ => (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) (hPiece K β ν y).1 ξ
    rcases le_or_gt ξ (aEll β y) with h | h
    · rw [glue3_left h]
      exact mul_pos (mul_pos hb hν0) (hCfuel ξ ⟨hξ, h⟩).1
    · rcases le_or_gt ξ (aR β y) with h' | h'
      · rw [glue3_mid h h']
        exact (hMpt _ (hηmem ξ ⟨h.le, h'⟩)).1
      · rw [glue3_right hℓR.le h']
        exact hHpos ξ h'.le
  -- the centroid
  · have hint : (fun ξ => (ξ - 1) * (1 / ν * exp (asmW K K' β ν y ξ) * asmF K K' β ν y ξ)) =
        glue3 (aEll β y) (aR β y)
          (fun ξ => (ξ - 1) * (1 / ν * exp ((cPiece K K' β ν y).2.2.1 ξ) *
            (β * ν * (cPiece K K' β ν y).1 ξ)))
          (fun ξ => (ξ - 1) * (1 / ν * exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
            (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
            (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) *
              (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))))
          (fun ξ => (ξ - 1) * (1 / ν * exp ((hPiece K β ν y).2.2.1 ξ) *
            (hPiece K β ν y).1 ξ)) := by
      funext ξ
      unfold asmF asmW glue3
      split_ifs <;> rfl
    -- continuity of the three integrands
    have cc : ContinuousOn (fun ξ => (ξ - 1) * (1 / ν * exp ((cPiece K K' β ν y).2.2.1 ξ) *
        (β * ν * (cPiece K K' β ν y).1 ξ))) (Icc 0 (aEll β y)) := by
      intro ξ hξ
      obtain ⟨c1, -, c3, -⟩ := hcold ξ hξ
      exact ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul
        c3.continuousAt.rexp).mul c1.continuousAt)).continuousWithinAt
    have cm : ContinuousOn (fun ξ => (ξ - 1) * (1 / ν * exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
        (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
        (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) *
          (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))) (Icc (aEll β y) (aR β y)) := by
      intro ξ hξ
      obtain ⟨m1, -, m3, -⟩ := hmid ξ hξ
      exact ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul
        m3.continuousAt.rexp).mul m1.continuousAt)).continuousWithinAt
    have ch : ContinuousOn (fun ξ => (ξ - 1) * (1 / ν * exp ((hPiece K β ν y).2.2.1 ξ) *
        (hPiece K β ν y).1 ξ)) (Icc (aR β y) 2) := by
      intro ξ hξ
      obtain ⟨h1', -, h3', -⟩ := hhot ξ hξ.1
      exact ((continuousAt_id.sub continuousAt_const).mul ((continuousAt_const.mul
        h3'.continuousAt.rexp).mul h1'.continuousAt)).continuousWithinAt
    have hsplit := glue3_integral hℓ0.le hℓR.le hR2 cc cm ch
      (by beta_reduce; rw [mℓ1, mℓ3])
      (by
        beta_reduce
        have r1 : (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aR β y - 1)) =
            (hPiece K β ν y).1 (aR β y) := mR1
        have r3 : log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
            (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (aR β y - 1)) +
            (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (aR β y - 1)) =
            (hPiece K β ν y).2.2.1 (aR β y) := mR3
        rw [r3, r1])
    -- the three pieces
    have icold : (∫ ξ in (0 : ℝ)..aEll β y, (ξ - 1) * (1 / ν * exp ((cPiece K K' β ν y).2.2.1 ξ) *
        (β * ν * (cPiece K K' β ν y).1 ξ))) =
        cG K K' ν innerC0 β y.2.2.2.1 y.2.2.1 (cutZ β * y.2.2.2.2) := by
      unfold cG
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro ξ _
      simp only [cPiece]
      field_simp
    have imid : (∫ ξ in (aEll β y)..(aR β y), (ξ - 1) * (1 / ν *
        exp (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) -
          (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)) +
          (mPiece K β ν y).2.2.1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1))) *
          (mPiece K β ν y).1 (innerC0 + Pstar y.2.2.2.1 * (ξ - 1)))) =
        zMid 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
      unfold aEll ellZ aR hotR
      rw [middle_centroid hP hν0]
      rfl
    have ihot : (∫ ξ in (aR β y)..2, (ξ - 1) * (1 / ν * exp ((hPiece K β ν y).2.2.1 ξ) *
        (hPiece K β ν y).1 ξ)) =
        hotCent 1000 innerC0 β ν y.2.2.2.1 (mMu K ν y.2.2.2.1 y.2.2.1) y.1 y.2.1 := by
      unfold hotCent
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro ξ _
      simp only [hPiece]
      ring
    have hG5' : mG5 K K' β ν y = 0 := by
      have e : (matchData K K' β ν).G5 y = mG5 K K' β ν y := by
        show y.1 * (y.2.1 - innerC0) + innerC0 +
          (mG5 K K' β ν y - (y.1 * (y.2.1 - innerC0) + innerC0)) = _
        ring
      rw [← e]; exact hG5
    rw [hint]
    refine hsplit.trans ?_
    rw [icold, imid, ihot]
    exact hG5'
  -- the hot temperature
  · intro ξ hξ
    have e : asmW K K' β ν y ξ = (hPiece K β ν y).2.2.1 ξ :=
      glue3_eqOn_right hℓR.le mℓ3 mR3 ξ ⟨hξ, le_rfl⟩
    rw [e]
    exact hHE ξ hξ

end ThermoBlowup
