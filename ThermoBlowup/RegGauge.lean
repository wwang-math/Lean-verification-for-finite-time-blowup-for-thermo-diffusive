/-
Copyright (c) 2026. All rights reserved.

# The `C¹` normalization of the five modes

The columns of `FiveModeData` carry the norm `max(‖φ_u‖, ‖φ_v‖) = 1` for the weak and the fast mode, with
an arbitrary sign for every `β`. Here they are rescaled by a real factor `g_i(β)`.

* **`IsNamed.smooth_gauge`**: there are factors `g_i(β) ≠ 0`, equal to one for `amp`, `1`, `2` and with
  `g_i²(‖φ_{i,u}‖² + ‖φ_{i,v}‖²) = 1` for `weak`, `fast`, such that `g_iφ_i` (in `𝒟₀`), `g_i⁻¹ψ_i` (in the
  dual of `𝓗₀`) and `λ_i` are `C¹` in `β` near every large `β₀`; they are eigenvectors and eigenrows of the
  realization of `𝓛_β` on `𝓗₀` with `g_i⁻¹ψ_i(g_iφ_i) = 1`; `g_i` is locally bounded.
-/
import ThermoBlowup.RegSign

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- Composition of a fixed map with a `C¹` family. -/
lemma contDiffAt_const_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {N : ℝ → E →L[ℂ] F} {t : ℝ} (hN : ContDiffAt ℝ 1 N t) (T : F →L[ℂ] G) :
    ContDiffAt ℝ 1 (fun s => T.comp (N s)) t :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := E) (F := F) (G := G)).contDiff.restrict_scalars
    ℝ).contDiffAt.comp t (contDiffAt_const.prodMk hN)

/-- Products with `C¹` real scalars, written with complex scalars. -/
lemma contDiffAt_ofReal_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℝ → ℝ}
    {w : ℝ → E} {t : ℝ} (hr : ContDiffAt ℝ 1 r t) (hw : ContDiffAt ℝ 1 w t) :
    ContDiffAt ℝ 1 (fun s => ((r s : ℝ) : ℂ) • w s) t := by
  have h1 : ContDiffAt ℝ 1 (fun s => ((r s : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t hr
  exact h1.smul hw

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

lemma hilbSq_pos (PF : ProfileFamily ν ω βmin) (i : ModeIdx) (β : ℝ) : 0 < hilbSq PF i β := by
  unfold hilbSq
  by_cases h : βmin ≤ β
  · rw [dite_eq_left h]
    have h1 := phi_ne_zero (PF.five β h) i
    by_contra h2
    push Not at h2
    have e1 := sq_nonneg ‖((PF.five β h).phi i : H2Space (refA ν β)).1‖
    have e2 := sq_nonneg ‖((PF.five β h).phi i : H2Space (refA ν β)).2‖
    have e3 : ‖((PF.five β h).phi i : H2Space (refA ν β)).1‖ ^ 2 = 0 := by linarith
    have e4 : ‖((PF.five β h).phi i : H2Space (refA ν β)).2‖ ^ 2 = 0 := by linarith
    exact h1 (Prod.ext (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e3))
      (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp e4)))
  · rw [dite_eq_right h]; exact one_pos

set_option maxHeartbeats 2000000 in
/-- **The `C¹` normalization of the five modes.** -/
theorem _root_.ThermoBlowup.Modes.IsNamed.smooth_gauge (h : IsNamed PF lam) :
    ∃ (β₁ : ℝ) (g : ModeIdx → ℝ → ℝ), βmin ≤ β₁ ∧
      (∀ i, (i = .amp ∨ i = .frame1 ∨ i = .frame2) → ∀ β, g i β = 1) ∧
      (∀ i β, g i β ≠ 0) ∧
      (∀ i, (i = .weak ∨ i = .fast) → ∀ β, g i β ^ 2 * hilbSq PF i β = 1) ∧
      ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i, ContDiffAt ℝ 1 (lam i) β₀ ∧
        ∃ (Φ : ℝ → dom0Submodule (PF.coupled β₀ h₀).ha) (Ψ : ℝ → H2Space (refA ν β₀) →L[ℂ] ℂ),
          ContDiffAt ℝ 1 Φ β₀ ∧ ContDiffAt ℝ 1 Ψ β₀ ∧
          (∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
            dom0Incl (PF.coupled β₀ h₀).ha (Φ β) =
              (g i β : ℂ) • colIn (PF.five β hβ) i (refA ν β₀) ∧
            ∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
              Ψ β U₀ = (g i β : ℂ)⁻¹ * (PF.five β hβ).psi i U) ∧
          (∀ᶠ β in 𝓝 β₀, βmin ≤ β →
            fixedOp (PF.coupled β₀ h₀) β (dom0ToDom (PF.coupled β₀ h₀).ha (Φ β)) =
              (lam i β : ℂ) • dom0Incl (PF.coupled β₀ h₀).ha (Φ β) ∧
            Ψ β (dom0Incl (PF.coupled β₀ h₀).ha (Φ β)) = 1 ∧
            ∀ W : (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha),
              Ψ β (fixedOp (PF.coupled β₀ h₀) β W) = (lam i β : ℂ) * Ψ β (W : H2Space (refA ν β₀))) ∧
          ∃ B : ℝ, ∀ᶠ β in 𝓝 β₀, |g i β| ≤ B := by
  obtain ⟨β₁, hβ₁, h1⟩ := h.kap_spec
  obtain ⟨β₂, hβ₂, h2⟩ := h.kap_cocycle
  obtain ⟨β₃, h3⟩ := h.columns_fixed
  -- the signs
  have hsig : ∀ i, ∃ σ : ℝ → ℝ, (∀ β, σ β = 1 ∨ σ β = -1) ∧
      ∀ t, β₂ + 1 < t → GoodAt (kap PF i) σ t := by
    intro i
    refine exists_global_sign (fun t ht => (h2 i).1 t (by linarith)) fun t ht => ?_
    filter_upwards [(h2 i).2 t (by linarith)] with s hs _
    exact hs
  choose σ hσ1 hσ2 using hsig
  classical
  obtain ⟨g, hg⟩ : ∃ g : ModeIdx → ℝ → ℝ, g = fun i β => if i = .weak ∨ i = .fast then
    σ i β / Real.sqrt (hilbSq PF i β) else 1 := ⟨_, rfl⟩
  have hgn : ∀ i, (i = .amp ∨ i = .frame1 ∨ i = .frame2) → ∀ β, g i β = 1 := by
    intro i hi β
    rw [hg]
    refine ite_eq_right ?_
    rintro (h3 | h3) <;> rcases hi with hi | hi | hi <;> rw [hi] at h3 <;> cases h3
  have hgw : ∀ i, (i = .weak ∨ i = .fast) → ∀ β, g i β = σ i β / Real.sqrt (hilbSq PF i β) := by
    intro i hi β
    rw [hg]
    exact ite_eq_left hi
  have hall : ∀ i : ModeIdx, (i = .amp ∨ i = .frame1 ∨ i = .frame2) ∨ (i = .weak ∨ i = .fast) := by
    intro i
    cases i
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr rfl)
  have hsq : ∀ i β, 0 < Real.sqrt (hilbSq PF i β) := fun i β => Real.sqrt_pos.mpr (hilbSq_pos PF i β)
  have hσ0 : ∀ i β, σ i β ≠ 0 := by
    intro i β
    rcases hσ1 i β with e | e <;> rw [e] <;> norm_num
  have hg0 : ∀ i β, g i β ≠ 0 := by
    intro i β
    rcases hall i with hi | hi
    · rw [hgn i hi]; exact one_ne_zero
    · rw [hgw i hi]; exact div_ne_zero (hσ0 i β) (hsq i β).ne'
  refine ⟨max β₁ (max (β₂ + 1) β₃), g, hβ₁.trans (le_max_left _ _), hgn, hg0, fun i hi β => ?_,
    fun β₀ h₀ hβ₀ i => ?_⟩
  · rw [hgw i hi, div_pow, Real.sq_sqrt (hilbSq_pos PF i β).le]
    have e : σ i β ^ 2 = 1 := by rw [sq]; exact sq_of_sign (hσ1 i β)
    rw [e]; exact div_mul_cancel₀ _ (hilbSq_pos PF i β).ne'
  simp only [max_lt_iff] at hβ₀
  obtain ⟨b1, b2, b3⟩ := hβ₀
  obtain ⟨hlam, P, hP1, -, hP3, hK1, hK2, hK3, hK4, ⟨B, hK5⟩, hK6⟩ := h1 β₀ h₀ b1 i
  refine ⟨hlam, ?_⟩
  -- the ratio `g/κ` is `C¹`
  obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ → ℝ, ContDiffAt ℝ 1 r β₀ ∧
      ∀ᶠ β in 𝓝 β₀, g i β = r β * kap PF i β₀ β := by
    rcases hall i with hi | hi
    · refine ⟨fun β => (kap PF i β₀ β)⁻¹, (hK4 hi).inv (by rw [hK2]; exact one_ne_zero), ?_⟩
      filter_upwards [hK3] with β hβ
      rw [hgn i hi, inv_mul_cancel₀ hβ]
    · obtain ⟨c, hc, hgood⟩ := hσ2 i β₀ b2
      have hD0 : kap PF i β₀ β₀ ^ 2 * hilbSq PF i β₀ ≠ 0 := by
        rw [hK2, one_pow, one_mul]; exact (hilbSq_pos PF i β₀).ne'
      refine ⟨fun β => c * (Real.sqrt (kap PF i β₀ β ^ 2 * hilbSq PF i β))⁻¹,
        contDiffAt_const.mul ((hK6.sqrt hD0).inv ?_), ?_⟩
      · rw [Real.sqrt_ne_zero (by have := hilbSq_pos PF i β₀; positivity)]; exact hD0
      · filter_upwards [hgood, hK3] with β q1 q2
        rw [hgw i hi, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
        have q3 : |kap PF i β₀ β| = c * σ i β * kap PF i β₀ β := by
          rcases sign_mul hc (hσ1 i β) with e | e
          · rw [e, one_mul] at q1 ⊢; exact abs_of_pos q1
          · rw [e] at q1 ⊢; rw [abs_of_neg (by linarith)]; ring
        have q4 : c * c = 1 := sq_of_sign hc
        have q5 := (hsq i β).ne'
        rw [q3, div_eq_iff q5]
        have q6 : c * σ i β * kap PF i β₀ β ≠ 0 := q1.ne'
        have q7 : c ≠ 0 := by rcases hc with e | e <;> rw [e] <;> norm_num
        have q8 := hσ0 i β
        have q9 : σ i β * σ i β = 1 := sq_of_sign (hσ1 i β)
        rw [mul_inv, mul_inv, mul_inv]
        have e1 : σ i β = (σ i β)⁻¹ := (inv_eq_of_mul_eq_one_left q9).symm
        have e2 : (c * (c⁻¹ * (σ i β)⁻¹ * (kap PF i β₀ β)⁻¹ * (Real.sqrt (hilbSq PF i β))⁻¹)) *
            kap PF i β₀ β * Real.sqrt (hilbSq PF i β) = (c * c⁻¹) * (σ i β)⁻¹ *
            ((kap PF i β₀ β)⁻¹ * kap PF i β₀ β) *
            ((Real.sqrt (hilbSq PF i β))⁻¹ * Real.sqrt (hilbSq PF i β)) := by ring
        rw [e2, mul_inv_cancel₀ q7, inv_mul_cancel₀ q2, inv_mul_cancel₀ q5, one_mul, mul_one, mul_one]
        exact e1
  -- the functional at `β₀`
  obtain ⟨L, -, hL1, -⟩ := hP3.self_of_nhds h₀
  have hφ0 : ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) = colIn (PF.five β₀ h₀) i (refA ν β₀) :=
    phi_eq_toX2 _ i
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → dom0Submodule (PF.coupled β₀ h₀).ha,
      Φ = fun β => ((r β : ℝ) : ℂ) • P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := ⟨_, rfl⟩
  have hΦ1 : ContDiffAt ℝ 1 Φ β₀ := by
    rw [hΦ]; exact contDiffAt_ofReal_smul hr1 (contDiffAt_clm_apply hP1 contDiffAt_const)
  have hΦ2 : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, dom0Incl (PF.coupled β₀ h₀).ha (Φ β) =
      (g i β : ℂ) • colIn (PF.five β hβ) i (refA ν β₀) := by
    filter_upwards [hr2, hK1] with β q1 q2 hβ
    rw [hΦ]
    show dom0Incl (PF.coupled β₀ h₀).ha (((r β : ℝ) : ℂ) • P β _) = _
    rw [map_smul, q2 hβ, smul_smul, q1, Complex.ofReal_mul]
  obtain ⟨m, hm⟩ : ∃ m : ℝ → ℂ, m = fun β => L (dom0Incl (PF.coupled β₀ h₀).ha (Φ β)) := ⟨_, rfl⟩
  have hm1 : ContDiffAt ℝ 1 m β₀ := by
    rw [hm]
    exact ((L.comp (dom0Incl (PF.coupled β₀ h₀).ha)).restrictScalars ℝ).contDiff.contDiffAt.comp β₀ hΦ1
  have hm0 : m β₀ ≠ 0 := by
    rw [hm]
    show L (dom0Incl (PF.coupled β₀ h₀).ha (Φ β₀)) ≠ 0
    rw [hΦ2.self_of_nhds h₀, map_smul, hL1, smul_eq_mul, mul_one]
    exact Complex.ofReal_ne_zero.mpr (hg0 i β₀)
  -- the functionals `g⁻¹Ψ_β` on the whole fixed space
  have hfun : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∃ Ψ : H2Space (refA ν β₀) →L[ℂ] ℂ,
      (∀ V, (m β)⁻¹ * L (dom0Incl (PF.coupled β₀ h₀).ha (P β V)) = (g i β : ℂ)⁻¹ * Ψ V) ∧
      Ψ (colIn (PF.five β hβ) i (refA ν β₀)) = 1 ∧
      (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
        Ψ U₀ = (PF.five β hβ).psi i U) ∧
      ∀ W : (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha),
        Ψ (fixedOp (PF.coupled β₀ h₀) β W) = (lam i β : ℂ) * Ψ (W : H2Space (refA ν β₀)) := by
    filter_upwards [hΦ2, hP3, hm1.continuousAt.eventually_ne hm0] with β q1 q2 q3 hβ
    obtain ⟨Ψ, p1, p2, p3, -, p5⟩ := q2 hβ
    refine ⟨Ψ, fun V => ?_, p2, p3, p5⟩
    have e1 : m β = (g i β : ℂ) * L (colIn (PF.five β hβ) i (refA ν β₀)) := by
      rw [hm]
      show L (dom0Incl (PF.coupled β₀ h₀).ha (Φ β)) = _
      rw [q1 hβ, map_smul, smul_eq_mul]
    rw [p1, map_smul, smul_eq_mul]
    have e2 : L (colIn (PF.five β hβ) i (refA ν β₀)) ≠ 0 := by
      intro h0; rw [e1, h0, mul_zero] at q3; exact q3 rfl
    rw [e1, mul_inv]
    have e3 : (g i β : ℂ)⁻¹ * (L (colIn (PF.five β hβ) i (refA ν β₀)))⁻¹ *
        (Ψ V * L (colIn (PF.five β hβ) i (refA ν β₀))) =
        (g i β : ℂ)⁻¹ * Ψ V * ((L (colIn (PF.five β hβ) i (refA ν β₀)))⁻¹ *
          L (colIn (PF.five β hβ) i (refA ν β₀))) := by ring
    rw [e3, inv_mul_cancel₀ e2, mul_one]
  refine ⟨Φ, fun β => (m β)⁻¹ • L.comp ((dom0Incl (PF.coupled β₀ h₀).ha).comp (P β)), hΦ1,
    (hm1.inv hm0).smul (contDiffAt_const_comp (contDiffAt_const_comp hP1 _) L), ?_, ?_, ?_⟩
  · filter_upwards [hΦ2, hfun] with β q1 q2 hβ
    obtain ⟨Ψ, p1, p2, p3, p4⟩ := q2 hβ
    refine ⟨q1 hβ, fun U₀ U hU => ?_⟩
    show (m β)⁻¹ * L (dom0Incl (PF.coupled β₀ h₀).ha (P β U₀)) = _
    rw [p1, p3 U₀ U hU]
  · filter_upwards [hΦ2, hfun, Ioi_mem_nhds b3] with β q1 q2 q3 hβ
    obtain ⟨Ψ, p1, p2, p3, p4⟩ := q2 hβ
    obtain ⟨W, w1, -, w3⟩ := h3 β₀ b3.le β hβ (le_of_lt q3) (PF.coupled β₀ h₀) i
    have w1' : (W : H2Space (refA ν β₀)) = colIn (PF.five β hβ) i (refA ν β₀) := w1
    have e0 : dom0ToDom (PF.coupled β₀ h₀).ha (Φ β) = (g i β : ℂ) • W := by
      apply Subtype.ext
      show dom0Incl (PF.coupled β₀ h₀).ha (Φ β) = (g i β : ℂ) • (W : H2Space (refA ν β₀))
      rw [q1 hβ, w1']
    have hv : ∀ V : H2Space (refA ν β₀),
        ((m β)⁻¹ • L.comp ((dom0Incl (PF.coupled β₀ h₀).ha).comp (P β))) V = (g i β : ℂ)⁻¹ * Ψ V :=
      fun V => p1 V
    refine ⟨?_, ?_, fun V => ?_⟩
    · rw [e0, map_smul, w3, q1 hβ, w1', smul_comm]
    · rw [hv, q1 hβ, map_smul, p2, smul_eq_mul, mul_one,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hg0 i β))]
    · rw [hv, hv, p4]; ring
  · have q1 := hr1.continuousAt.abs
    refine ⟨(|r β₀| + 1) * |B|, ?_⟩
    filter_upwards [hr2, hK5, q1.eventually (gt_mem_nhds (show |r β₀| < |r β₀| + 1 by linarith))]
      with β p1 p2 p3
    rw [p1, abs_mul]
    exact mul_le_mul (le_of_lt p3) (p2.trans (le_abs_self B)) (abs_nonneg _) (by positivity)

end Family

end ThermoBlowup.Reg
