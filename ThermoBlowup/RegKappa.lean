/-
Copyright (c) 2026. All rights reserved.

# The normalizing factors of the columns

* `column_norm_lower`: a column of norm one in `X²_β` has norm bounded below in the fixed space;
* `kap`, `hilbSq`: the factor `κ(β)` with `Π⁰_{i,β}φ_{i,β₀} = κ(β)φ_{i,β}`, and the Hilbert norm of a column;
* **`IsNamed.kap_spec`**: `κ(β₀) = 1`, `κ ≠ 0` near `β₀`, `κ` is bounded; `κ` is `C¹` for the modes
  `amp`, `1`, `2`, and `κ²‖φ_{i,β}‖²_{X²_β}` is `C¹` for every mode.
-/
import ThermoBlowup.RegFunctionals

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- Polynomially bounded continuous functions lie in every Gaussian space. -/
lemma memLp_poly {b : ℝ} (hb : 0 < b) {A : ℝ} {k : ℕ} {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0))
    (hbd : ∀ x, 0 < x → ‖g x‖ ≤ A * (1 + x) ^ k) : MemLp g 2 (ouMeasure b) :=
  (memLp_of_envelope hb hg fun x hx => by
    have h1 := hbd x hx
    have h2 : 1 ≤ Real.exp (b * x ^ 2 / 8) := Real.one_le_exp (by positivity)
    exact h1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans h1) h2)).1

/-- **Norms in nearby Gaussian spaces**: a function of norm one in `L²(e^{−ax²/2})` that is bounded by
`A(1 + x)^k` has norm at least `c(a₀, A, k) > 0` in `L²(e^{−a₀x²/2})` for `a` near `a₀`. -/
lemma column_norm_lower {a₀ : ℝ} (ha₀ : 0 < a₀) (A : ℝ) (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ,
    |a - a₀| ≤ 1 → |a - a₀| ≤ a₀ / 2 → ∀ g : ℝ → ℂ, ContinuousOn g (Ici 0) →
      (∀ x, 0 < x → ‖g x‖ ≤ A * (1 + x) ^ k) → ‖R10.toLpOU a g‖ = 1 → c ≤ ‖R10.toLpOU a₀ g‖ := by
  have ha4 : 0 < a₀ / 4 := by linarith
  have := isFiniteMeasure_ouMeasure ha4
  -- the moment against the weak weight
  have hM1 : IntegrableOn (fun x => ouW (a₀ / 4) x * (|A| * (1 + x) ^ k) ^ 2) (Ioi 0) := by
    have h1 : MemLp (fun x : ℝ => (|A| * (1 + x) ^ k) ^ 2) 2 (ouMeasure (a₀ / 4)) :=
      memLp_of_poly_growth ha4 (by fun_prop) (C := |A| ^ 2) (k := 2 * k) fun x hx => by
        rw [abs_of_nonneg (by positivity)]; exact le_of_eq (by ring)
    exact integrableOn_ouW_mul ha4 (h1.integrable one_le_two)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x in Ioi 0, ouW (a₀ / 4) x * (|A| * (1 + x) ^ k) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    exact setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (ouW_pos _ x).le (sq_nonneg _)
  -- the cut
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ Real.exp (-(a₀ * R ^ 2 / 8)) * M ≤ 1 / 2 := by
    have h1 : Tendsto (fun R : ℝ => Real.exp (-(a₀ * R ^ 2 / 8)) * M) atTop (𝓝 (0 * M)) := by
      refine Tendsto.mul_const M (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_)
      exact ((tendsto_pow_atTop (two_ne_zero)).const_mul_atTop ha₀).atTop_div_const (by norm_num)
    rw [zero_mul] at h1
    obtain ⟨R₁, h2⟩ := eventually_atTop.mp ((h1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by
      norm_num))).and (eventually_ge_atTop 0))
    exact ⟨R₁, (h2 R₁ le_rfl).2, (h2 R₁ le_rfl).1.le⟩
  refine ⟨Real.sqrt (Real.exp (-(R ^ 2 / 2)) / 2), Real.sqrt_pos.mpr (by positivity),
    fun a h1 h2 g hg hbd hn => ?_⟩
  have ha : 0 < a := by have := (abs_le.mp h2).1; linarith
  have hm := memLp_poly ha hg hbd
  have hm0 := memLp_poly ha₀ hg hbd
  have e1 := norm_toLpOU_sq hm
  have e0 := norm_toLpOU_sq hm0
  rw [hn, one_pow, integral_ouMeasure_real] at e1
  rw [integral_ouMeasure_real] at e0
  -- the pointwise comparison of the weights
  have hw : ∀ x, 0 < x → ouW a x ≤ Real.exp (R ^ 2 / 2) * ouW a₀ x +
      Real.exp (-(a₀ * R ^ 2 / 8)) * ouW (a₀ / 4) x := by
    intro x hx
    have p1 := ouW_pos a₀ x
    have p2 := ouW_pos (a₀ / 4) x
    rcases le_or_gt x R with hxR | hxR
    · have q1 : ouW a x ≤ Real.exp (R ^ 2 / 2) * ouW a₀ x := by
        unfold ouW
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have q2 : x ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hx.le hxR 2
        have q3 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le h1) (sq_nonneg x)
        linarith
      have q4 : 0 ≤ Real.exp (-(a₀ * R ^ 2 / 8)) * ouW (a₀ / 4) x := by positivity
      linarith
    · have q1 : ouW a x ≤ Real.exp (-(a₀ * R ^ 2 / 8)) * ouW (a₀ / 4) x := by
        unfold ouW
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have q2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR0 hxR.le 2
        have q3 := mul_le_mul_of_nonneg_left q2 ha₀.le
        have q4 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le h2) (sq_nonneg x)
        linarith
      have q4 : 0 ≤ Real.exp (R ^ 2 / 2) * ouW a₀ x := by positivity
      linarith
  have i1 : IntegrableOn (fun x => ouW a x * ‖g x‖ ^ 2) (Ioi 0) := by
    have := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    unfold ouMeasure at this
    rw [integrable_withDensity_iff (measurable_ouDensity a)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at this
    refine this.congr (ae_of_all _ fun x => ?_)
    show ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a x)).toReal = _
    rw [ENNReal.toReal_ofReal (ouW_pos _ x).le]; ring
  have i0 : IntegrableOn (fun x => ouW a₀ x * ‖g x‖ ^ 2) (Ioi 0) := by
    have := (memLp_two_iff_integrable_sq_norm hm0.aestronglyMeasurable).mp hm0
    unfold ouMeasure at this
    rw [integrable_withDensity_iff (measurable_ouDensity a₀)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at this
    refine this.congr (ae_of_all _ fun x => ?_)
    show ‖g x‖ ^ 2 * (ENNReal.ofReal (ouW a₀ x)).toReal = _
    rw [ENNReal.toReal_ofReal (ouW_pos _ x).le]; ring
  have hle : ∫ x in Ioi 0, ouW a x * ‖g x‖ ^ 2 ≤ ∫ x in Ioi 0,
      (Real.exp (R ^ 2 / 2) * (ouW a₀ x * ‖g x‖ ^ 2) +
        Real.exp (-(a₀ * R ^ 2 / 8)) * (ouW (a₀ / 4) x * (|A| * (1 + x) ^ k) ^ 2)) := by
    refine setIntegral_mono_on i1 ((i0.const_mul _).add (hM1.const_mul _)) measurableSet_Ioi
      fun x hx => ?_
    have hx0 : (0 : ℝ) < x := hx
    have p2 := ouW_pos (a₀ / 4) x
    have q1 := mul_le_mul_of_nonneg_right (hw x hx0) (sq_nonneg ‖g x‖)
    have q2 : ‖g x‖ ^ 2 ≤ (|A| * (1 + x) ^ k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((hbd x hx0).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) 2
    have q3 : Real.exp (-(a₀ * R ^ 2 / 8)) * ouW (a₀ / 4) x * ‖g x‖ ^ 2 ≤
        Real.exp (-(a₀ * R ^ 2 / 8)) * ouW (a₀ / 4) x * (|A| * (1 + x) ^ k) ^ 2 :=
      mul_le_mul_of_nonneg_left q2 (by positivity)
    rw [add_mul] at q1
    linarith
  rw [integral_add (i0.const_mul _) (hM1.const_mul _), integral_const_mul, integral_const_mul, ← hM,
    ← e1, ← e0] at hle
  have h3 : 1 / 2 ≤ Real.exp (R ^ 2 / 2) * ‖R10.toLpOU a₀ g‖ ^ 2 := by linarith
  refine Real.sqrt_le_left (norm_nonneg _) |>.mpr ?_
  have e : Real.exp (-(R ^ 2 / 2)) * Real.exp (R ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h4 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-(R ^ 2 / 2))).le
  rw [← mul_assoc, e, one_mul] at h4
  linarith

/-- Application of `ℂ`-linear maps depending `C¹` on a real parameter. -/
lemma contDiffAt_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {N : ℝ → E →L[ℂ] F} {w : ℝ → E} {t : ℝ}
    (hN : ContDiffAt ℝ 1 N t) (hw : ContDiffAt ℝ 1 w t) : ContDiffAt ℝ 1 (fun s => N s (w s)) t :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := F)).contDiff.restrict_scalars
    ℝ).contDiffAt.comp t (hN.prodMk hw)

/-- Composition of a `C¹` family of functionals with a fixed map. -/
lemma contDiffAt_comp_const {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {N : ℝ → F →L[ℂ] G} {t : ℝ} (hN : ContDiffAt ℝ 1 N t) (T : E →L[ℂ] F) :
    ContDiffAt ℝ 1 (fun s => (N s).comp T) t :=
  ((isBoundedBilinearMap_comp (𝕜 := ℂ) (E := E) (F := F) (G := G)).contDiff.restrict_scalars
    ℝ).contDiffAt.comp t (hN.prodMk contDiffAt_const)

section Column

variable {ν β a b : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- The representatives of a column in any Gaussian space. -/
lemma ouRep_colIn (S : FiveModeData ν β a ω D) (i : ModeIdx)
    (hb : 0 < b) {u₁ u₂ v₁ v₂ : ℝ → ℝ} (h1 : ClassicalNeumann (S.phiU i) u₁ u₂)
    (h2 : ClassicalNeumann (S.phiV i) v₁ v₂) (x : ℝ) (hx : 0 ≤ x) :
    ouRep hb (colIn S i b).1 x = (S.phiU i x : ℂ) ∧ ouRep hb (colIn S i b).2 x = (S.phiV i x : ℂ) := by
  have e1 : (colIn S i b).1 = h1.toH hb := toLpOU_eq_toH hb h1 fun x hx => rfl
  have e2 : (colIn S i b).2 = h2.toH hb := toLpOU_eq_toH hb h2 fun x hx => rfl
  rw [e1, e2]
  exact ⟨(classicalNeumann_ouRep_eq hb h1).1 x hx, (classicalNeumann_ouRep_eq hb h2).1 x hx⟩

/-- A column with classical derivatives belongs to the domain in any Gaussian space. -/
lemma colIn_mem_dom (S : FiveModeData ν β a ω D) (i : ModeIdx)
    (hb : 0 < b) {u₁ u₂ v₁ v₂ : ℝ → ℝ} (h1 : ClassicalNeumann (S.phiU i) u₁ u₂)
    (h2 : ClassicalNeumann (S.phiV i) v₁ v₂) :
    colIn S i b ∈ (ouDomain hb).prod (ouDomain hb) := by
  have e1 : (colIn S i b).1 = h1.toH hb := toLpOU_eq_toH hb h1 fun x hx => rfl
  have e2 : (colIn S i b).2 = h2.toH hb := toLpOU_eq_toH hb h2 fun x hx => rfl
  refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
  · rw [e1]; exact h1.mem_ouDomain hb
  · rw [e2]; exact h2.mem_ouDomain hb

/-- The representatives of a multiple of a column. -/
lemma ouRep_smul_colIn (S : FiveModeData ν β a ω D) (i : ModeIdx)
    (hb : 0 < b) {u₁ u₂ v₁ v₂ : ℝ → ℝ} (h1 : ClassicalNeumann (S.phiU i) u₁ u₂)
    (h2 : ClassicalNeumann (S.phiV i) v₁ v₂) (t : ℂ) (x : ℝ) (hx : 0 ≤ x) :
    ouRep hb (t • colIn S i b).1 x = t * (S.phiU i x : ℂ) ∧
      ouRep hb (t • colIn S i b).2 x = t * (S.phiV i x : ℂ) := by
  obtain ⟨q1, q2⟩ := ouRep_smul_dom hb t ⟨_, colIn_mem_dom S i hb h1 h2⟩ hx
  obtain ⟨q3, q4⟩ := ouRep_colIn S i hb h1 h2 x hx
  exact ⟨q1.trans (congrArg (t * ·) q3), q2.trans (congrArg (t * ·) q4)⟩

/-- The raw pin only sees the values on `(0, ∞)`. -/
lemma pinRawC_congr {ω : ℝ → ℝ} {P : ℝ} {V V' : ℝ → ℂ} (h : ∀ x, 0 < x → V x = V' x) :
    R10.pinRawC ω P V = R10.pinRawC ω P V' := by
  unfold R10.pinRawC
  refine congrArg _ (setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_)
  show (ω (innerC0 + P * (x - 1)) : ℂ) * V x = (ω (innerC0 + P * (x - 1)) : ℂ) * V' x
  rw [h x hx]

/-- **The pin of a frame column is one in every Gaussian space.** -/
lemma pinH_colIn (S : FiveModeData ν β a ω D) {i : ModeIdx} (hi : i = .frame1 ∨ i = .frame2)
    (hb : 0 < b) {u₁ u₂ v₁ v₂ : ℝ → ℝ} (h1 : ClassicalNeumann (S.phiU i) u₁ u₂)
    (h2 : ClassicalNeumann (S.phiV i) v₁ v₂) (hP : 0 < Dyn.refP ν β) (hω : Continuous ω)
    (hωs : ∀ η, 1 ≤ |η| → ω η = 0) : pinH ω ν β b (colIn S i b) = 1 := by
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 := ⟨hP, hω, hωs⟩
  unfold pinH
  rw [dite_eq_left hcond]
  have hf2 : (colIn S i b).2 ∈ formDomain hb :=
    mem_formDomain_of_ouDomain hb ⟨_, (Submodule.mem_prod.mp (colIn_mem_dom S i hb h1 h2)).2⟩
  rw [← R10.pinX_eq_pinCLM (ha := hb) hcond.1 hcond.2.1 hcond.2.2 hf2]
  have q3 := pin_frame S hi
  have q4 : R10.pinRawX hb ω (Dyn.refP ν β) (colIn S i b) =
      R10.pinRawX D.ha ω (Dyn.refP ν β) (S.phi i : H2Space a) := by
    have q5 : ∀ x, 0 < x → ouRep hb (colIn S i b).2 x = ouRep D.ha (S.phi i : H2Space a).2 x := by
      intro x hx
      rw [(ouRep_colIn S i hb h1 h2 x hx.le).2, (ouRep_phi S i hx.le).2]
    exact pinRawC_congr q5
  rw [← q3]
  unfold R10.pinX
  rw [q4]

end Column

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

open Classical in
/-- The factor `κ(β) = ψ_{i,β}(φ_{i,β₀})`, for which `Π⁰_{i,β}φ_{i,β₀} = κ(β)φ_{i,β}`. -/
noncomputable def kap (PF : ProfileFamily ν ω βmin) (i : ModeIdx) (β₀ β : ℝ) : ℝ :=
  if h : βmin ≤ β₀ ∧ βmin ≤ β then
    ((PF.five β h.2).psi i (colIn (PF.five β₀ h.1) i (refA ν β))).re else 0

open Classical in
/-- The square of the Hilbert norm `‖φ_{i,u}‖² + ‖φ_{i,v}‖²` of a column in `X²_β`. -/
noncomputable def hilbSq (PF : ProfileFamily ν ω βmin) (i : ModeIdx) (β : ℝ) : ℝ :=
  if h : βmin ≤ β then ‖((PF.five β h).phi i : H2Space (refA ν β)).1‖ ^ 2 +
    ‖((PF.five β h).phi i : H2Space (refA ν β)).2‖ ^ 2 else 1

set_option maxHeartbeats 4000000 in
/-- **The normalizing factors**: near every large `β₀` the `C¹` family `Π⁰_{i,β} ∈ ℬ(𝓗₀, 𝒟₀)` of Riesz
projections satisfies `Π⁰_{i,β}φ_{i,β₀} = κ(β)φ_{i,β}` with `κ(β₀) = 1`, `κ` nonzero near `β₀`; `κ` is `C¹`
for the modes normalized by a value or by the pin, and `κ²‖φ_{i,β}‖²` (Hilbert norm of `X²_β`) is `C¹` for
every mode. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.kap_spec (h : IsNamed PF lam) :
    ∃ β₁ : ℝ, βmin ≤ β₁ ∧ ∀ β₀ (h₀ : βmin ≤ β₀), β₁ < β₀ → ∀ i : ModeIdx,
      ContDiffAt ℝ 1 (lam i) β₀ ∧
      ∃ P : ℝ → H2Space (refA ν β₀) →L[ℂ] dom0Submodule (PF.coupled β₀ h₀).ha,
        ContDiffAt ℝ 1 P β₀ ∧
        (∀ U, dom0Incl (PF.coupled β₀ h₀).ha (P β₀ U) =
          rieszP (PF.coupled β₀ h₀).res ((PF.five β₀ h₀).eig i : ℂ) ((PF.five β₀ h₀).rad i) U) ∧
        (∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∃ Ψ : H2Space (refA ν β₀) →L[ℂ] ℂ,
          (∀ U₀, dom0Incl (PF.coupled β₀ h₀).ha (P β U₀) =
            Ψ U₀ • colIn (PF.five β hβ) i (refA ν β₀)) ∧
          Ψ (colIn (PF.five β hβ) i (refA ν β₀)) = 1 ∧
          (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
            Ψ U₀ = (PF.five β hβ).psi i U) ∧
          (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
            SameFn (dom0Incl (PF.coupled β₀ h₀).ha (P β U₀))
              (rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig i : ℂ) ((PF.five β hβ).rad i) U)) ∧
          ∀ W : (ouDomain (PF.coupled β₀ h₀).ha).prod (ouDomain (PF.coupled β₀ h₀).ha),
            Ψ (fixedOp (PF.coupled β₀ h₀) β W) = (lam i β : ℂ) * Ψ (W : H2Space (refA ν β₀))) ∧
        (∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
          dom0Incl (PF.coupled β₀ h₀).ha (P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))) =
            (kap PF i β₀ β : ℂ) • colIn (PF.five β hβ) i (refA ν β₀)) ∧
        kap PF i β₀ β₀ = 1 ∧ (∀ᶠ β in 𝓝 β₀, kap PF i β₀ β ≠ 0) ∧
        ((i = .amp ∨ i = .frame1 ∨ i = .frame2) → ContDiffAt ℝ 1 (kap PF i β₀) β₀) ∧
        (∃ B : ℝ, ∀ᶠ β in 𝓝 β₀, |kap PF i β₀ β| ≤ B) ∧
        ContDiffAt ℝ 1 (fun β => kap PF i β₀ β ^ 2 * hilbSq PF i β) β₀ := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := h.local_projections
  obtain ⟨β₂, h2⟩ := h.columns_transfer
  obtain ⟨β₃, h3⟩ := h.columns_classical
  obtain ⟨C, n, β₄, hC, h4⟩ := h.mode_bounds
  obtain ⟨β₅, ⟨hAc, -, -⟩, h5⟩ := scale_locally_bounded hνI
  obtain ⟨β₆, h6⟩ := pinH_C1 hνI PF.hwPin
  obtain ⟨β₇, h7⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max β₁ (max (max β₂ β₃) (max (max β₄ β₅) (max β₆ β₇))), hβ₁.trans (le_max_left _ _),
    fun β₀ h₀ hβ₀ i => ?_⟩
  simp only [max_lt_iff] at hβ₀
  obtain ⟨b1, ⟨b2, b3⟩, ⟨b4, b5⟩, b6, b7⟩ := hβ₀
  obtain ⟨hlam, P, hP1, hP2, hP3⟩ := h1 β₀ h₀ b1 i
  have ha₀ : 0 < refA ν β₀ := (PF.coupled β₀ h₀).ha
  have ha₀1 : 1 ≤ refA ν β₀ := le_trans (by norm_num) (h7 β₀ b7.le ν hνI).ha
  have hmin : βmin < β₀ := lt_of_le_of_lt hβ₁ b1
  have hac : ContinuousAt (refA ν) β₀ := (hAc.contDiffAt (Ici_mem_nhds b5)).continuousAt
  -- the base column
  have hφ0 : ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) = colIn (PF.five β₀ h₀) i (refA ν β₀) :=
    phi_eq_toX2 _ i
  -- `Π⁰φ_{β₀} = κφ_β`
  have hkapv : ∀ β (hβ : βmin ≤ β), ((kap PF i β₀ β : ℝ) : ℂ) =
      (PF.five β hβ).psi i (colIn (PF.five β₀ h₀) i (refA ν β)) := by
    intro β hβ
    unfold kap
    rw [dite_eq_left ⟨h₀, hβ⟩]
    exact (psi_toX2_real (PF.five β hβ) i _ _).symm
  have hsameβ : ∀ β (hβ : βmin ≤ β), SameFn ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))
      (colIn (PF.five β₀ h₀) i (refA ν β)) := by
    intro β hβ
    rw [hφ0]
    obtain ⟨q1, q2, -⟩ := (h2 β₀ h₀ b2.le (refA ν β₀) ha₀).1 i
    obtain ⟨q3, q4, -⟩ := (h2 β₀ h₀ b2.le (refA ν β) (PF.coupled β hβ).ha).1 i
    exact sameFn_toX2 q1 q2 q3 q4
  have hK1 : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
      dom0Incl (PF.coupled β₀ h₀).ha (P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))) =
        (kap PF i β₀ β : ℂ) • colIn (PF.five β hβ) i (refA ν β₀) := by
    filter_upwards [hP3] with β g1 hβ
    obtain ⟨Ψ, q1, -, q3, -⟩ := g1 hβ
    rw [q1, q3 _ _ (hsameβ β hβ), hkapv β hβ]
  have hK2 : kap PF i β₀ β₀ = 1 := by
    have q := hkapv β₀ h₀
    rw [← hφ0, (PF.five β₀ h₀).hbiorth, ite_eq_left rfl] at q
    exact_mod_cast q
  -- the curve `w_β = Π⁰_{i,β}φ_{i,β₀}` in the fixed domain
  obtain ⟨w, hw⟩ : ∃ w : ℝ → dom0Submodule (PF.coupled β₀ h₀).ha,
      w = fun β => P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := ⟨_, rfl⟩
  have hwC : ContDiffAt ℝ 1 w β₀ := by
    rw [hw]; exact contDiffAt_clm_apply hP1 contDiffAt_const
  have hwv : ∀ β, w β = P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := fun β => by rw [hw]
  have hw0 : dom0Incl (PF.coupled β₀ h₀).ha (w β₀) =
      ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀)) := by
    rw [hwv, hP2, (PF.five β₀ h₀).hpsi_riesz, (PF.five β₀ h₀).hbiorth, ite_eq_left rfl, one_smul]
  have hIC : ContDiffAt ℝ 1 (fun β => dom0Incl (PF.coupled β₀ h₀).ha (w β)) β₀ :=
    ((dom0Incl (PF.coupled β₀ h₀).ha).restrictScalars ℝ).contDiff.contDiffAt.comp β₀ hwC
  -- `κ ≠ 0` near `β₀`
  have hK3 : ∀ᶠ β in 𝓝 β₀, kap PF i β₀ β ≠ 0 := by
    have q1 : ∀ᶠ β in 𝓝 β₀, dom0Incl (PF.coupled β₀ h₀).ha (w β) ≠ 0 := by
      refine hIC.continuousAt.eventually_ne ?_
      rw [hw0]; exact phi_ne_zero _ i
    filter_upwards [q1, hK1, Ioi_mem_nhds hmin] with β g1 g2 g3 g4
    have g3' : βmin ≤ β := le_of_lt g3
    apply g1
    rw [hwv, g2 g3', g4, Complex.ofReal_zero, zero_smul]
  -- the polynomial envelope of the columns near `β₀`
  obtain ⟨A, hA0, hA⟩ := h5 β₀ b5 C n 1
  have henv : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ x, 0 ≤ x →
      |(PF.five β hβ).phiU i x| ≤ A * (1 + x) ^ 1 ∧ |(PF.five β hβ).phiV i x| ≤ A * (1 + x) ^ 1 := by
    filter_upwards [hA, Ioi_mem_nhds b4] with β g1 g2 hβ x hx
    have q1 := (h4 β hβ (le_of_lt g2) i x hx).1
    rw [pow_one] at g1 ⊢
    have q2 := mul_le_mul_of_nonneg_right g1 (show 0 ≤ 1 + x by linarith)
    have q3 := abs_nonneg ((PF.five β hβ).phiU i x)
    have q4 := abs_nonneg ((PF.five β hβ).phiV i x)
    exact ⟨by linarith, by linarith⟩
  -- the modes normalized by a linear functional
  have hK4 : (i = .amp ∨ i = .frame1 ∨ i = .frame2) → ContDiffAt ℝ 1 (kap PF i β₀) β₀ := by
    intro hi
    -- a `C¹` family of functionals on `𝒟₀` with value one on the columns
    have key : ∀ (N : ℝ → dom0Submodule (PF.coupled β₀ h₀).ha →L[ℂ] ℂ), ContDiffAt ℝ 1 N β₀ →
        (∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ z : dom0Submodule (PF.coupled β₀ h₀).ha, ∀ t : ℂ,
          dom0Incl (PF.coupled β₀ h₀).ha z = t • colIn (PF.five β hβ) i (refA ν β₀) → N β z = t) →
        ContDiffAt ℝ 1 (kap PF i β₀) β₀ := by
      intro N hN hN1
      have q1 : ContDiffAt ℝ 1 (fun β => N β (w β)) β₀ := contDiffAt_clm_apply hN hwC
      have q2 : ContDiffAt ℝ 1 (fun β => (N β (w β)).re) β₀ :=
        Complex.reCLM.contDiff.contDiffAt.comp β₀ q1
      refine q2.congr_of_eventuallyEq ?_
      filter_upwards [hN1, hK1, Ioi_mem_nhds hmin] with β g1 g2 g3
      have g3' : βmin ≤ β := le_of_lt g3
      rw [g1 g3' (w β) (kap PF i β₀ β) (by rw [hwv]; exact g2 g3'), Complex.ofReal_re]
    rcases hi with hi | hi
    · -- the amplitude column: `φ_u(0) = 1`
      refine key (fun _ => dom0EvU ha₀ le_rfl) contDiffAt_const ?_
      filter_upwards [Ioi_mem_nhds b3] with β g1 hβ z t hz
      obtain ⟨c1, c2⟩ := h3 β hβ (le_of_lt g1) i
      have q1 : dom0EvU ha₀ le_rfl z = ouRep ha₀ (t • colIn (PF.five β hβ) i (refA ν β₀)).1 0 := by
        rw [dom0EvU_apply, hz]
      rw [q1, (ouRep_smul_colIn (PF.five β hβ) i ha₀ c1 c2 t 0 le_rfl).1]
      have hamp : (PF.five β hβ).phiU i 0 = 1 := by
        rw [phiU_of_nonneg _ i le_rfl, hi]; exact (PF.five β hβ).2.2.2.hnorm_amp
      rw [hamp, Complex.ofReal_one, mul_one]
    · -- the frame columns: `ℓφ_j = 1`
      refine key (fun β => (pinH ω ν β (refA ν β₀)).comp (dom0Incl (PF.coupled β₀ h₀).ha))
        (contDiffAt_comp_const ((h6 β₀ b6).2 (refA ν β₀) ha₀) _) ?_
      filter_upwards [Ioi_mem_nhds b3, Ioi_mem_nhds b6] with β g1 g2 hβ z t hz
      obtain ⟨c1, c2⟩ := h3 β hβ (le_of_lt g1) i
      show pinH ω ν β (refA ν β₀) (dom0Incl (PF.coupled β₀ h₀).ha z) = t
      rw [hz, map_smul, pinH_colIn (PF.five β hβ) hi ha₀ c1 c2 (h6 β g2).1 PF.hwPin.1.continuous
        PF.hwPin.2.1, smul_eq_mul, mul_one]
  -- boundedness of `κ`
  have hK5 : ∃ B : ℝ, ∀ᶠ β in 𝓝 β₀, |kap PF i β₀ β| ≤ B := by
    by_cases hi : i = .amp ∨ i = .frame1 ∨ i = .frame2
    · have q1 := (hK4 hi).continuousAt.abs
      exact ⟨|kap PF i β₀ β₀| + 1, (q1.eventually (gt_mem_nhds (by linarith))).mono fun β hβ => hβ.le⟩
    · have hi' : i = .weak ∨ i = .fast := by
        cases i
        · exact Or.inl rfl
        · exact absurd (Or.inl rfl) hi
        · exact absurd (Or.inr (Or.inl rfl)) hi
        · exact absurd (Or.inr (Or.inr rfl)) hi
        · exact Or.inr rfl
      obtain ⟨c, hc, hlow⟩ := column_norm_lower ha₀ A 1
      have q1 := hIC.continuousAt.norm
      refine ⟨(‖dom0Incl (PF.coupled β₀ h₀).ha (w β₀)‖ + 1) / c, ?_⟩
      have q2 : ∀ᶠ β in 𝓝 β₀, |refA ν β - refA ν β₀| < min 1 (refA ν β₀ / 2) := by
        have q3 : ContinuousAt (fun β => |refA ν β - refA ν β₀|) β₀ :=
          (hac.sub continuousAt_const).abs
        refine q3.eventually (gt_mem_nhds ?_)
        show |refA ν β₀ - refA ν β₀| < _
        rw [sub_self, abs_zero]; exact lt_min one_pos (by linarith)
      filter_upwards [q1.eventually (gt_mem_nhds (show ‖dom0Incl (PF.coupled β₀ h₀).ha (w β₀)‖ <
        ‖dom0Incl (PF.coupled β₀ h₀).ha (w β₀)‖ + 1 by linarith)), q2, hK1, henv, Ioi_mem_nhds hmin,
        Ioi_mem_nhds b3] with β g1 g2 g3 g4 g5 g6
      have hβ : βmin ≤ β := le_of_lt g5
      obtain ⟨c1, c2⟩ := h3 β hβ (le_of_lt g6) i
      have hnorm : ‖((PF.five β hβ).phi i : H2Space (refA ν β))‖ = 1 := by
        rcases hi' with hi' | hi'
        · subst hi'; exact (PF.five β hβ).2.2.2.hnorm_weak
        · subst hi'; exact (PF.five β hβ).2.2.2.hnorm_fast
      rw [phi_eq_toX2 (PF.five β hβ) i, Prod.norm_def] at hnorm
      have hcont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ContinuousOn (fun x => (g x : ℂ)) (Ici 0) :=
        fun hg => Complex.continuous_ofReal.comp_continuousOn hg
      have g2' := lt_min_iff.mp g2
      have hbig : c ≤ ‖colIn (PF.five β hβ) i (refA ν β₀)‖ := by
        rcases max_choice ‖(toX2 (refA ν β) ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i)).1‖
          ‖(toX2 (refA ν β) ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i)).2‖ with q4 | q4
        · rw [q4] at hnorm
          have q5 := hlow (refA ν β) g2'.1.le g2'.2.le (fun x => ((PF.five β hβ).phiU i x : ℂ))
            (hcont c1.cont0) (fun x hx => by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact (g4 hβ x hx.le).1) hnorm
          exact q5.trans (norm_fst_le (colIn (PF.five β hβ) i (refA ν β₀)))
        · rw [q4] at hnorm
          have q5 := hlow (refA ν β) g2'.1.le g2'.2.le (fun x => ((PF.five β hβ).phiV i x : ℂ))
            (hcont c2.cont0) (fun x hx => by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact (g4 hβ x hx.le).2) hnorm
          exact q5.trans (norm_snd_le (colIn (PF.five β hβ) i (refA ν β₀)))
      have q6 := g3 hβ
      rw [← hwv] at q6
      rw [q6, norm_smul, Complex.norm_real, Real.norm_eq_abs] at g1
      rw [le_div_iff₀ hc]
      exact (mul_le_mul_of_nonneg_left hbig (abs_nonneg _)).trans g1.le
  refine ⟨hlam, P, hP1, hP2, hP3, hK1, hK2, hK3, hK4, hK5, ?_⟩
  -- the Hilbert norm of the column with the moving weight
  obtain ⟨B, hB⟩ := hK5
  have hrep : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ x, 0 ≤ x →
      ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).1 x =
        ((kap PF i β₀ β * (PF.five β hβ).phiU i x : ℝ) : ℂ) ∧
      ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).2 x =
        ((kap PF i β₀ β * (PF.five β hβ).phiV i x : ℝ) : ℂ) := by
    filter_upwards [hK1, Ioi_mem_nhds b3] with β g1 g2 hβ x hx
    obtain ⟨c1, c2⟩ := h3 β hβ (le_of_lt g2) i
    rw [hwv, g1 hβ]
    obtain ⟨q1, q2⟩ := ouRep_smul_colIn (PF.five β hβ) i ha₀ c1 c2 (kap PF i β₀ β : ℂ) x hx
    rw [q1, q2, Complex.ofReal_mul, Complex.ofReal_mul]
    exact ⟨rfl, rfl⟩
  have hAd : ContDiffAt ℝ 1 (refA ν) β₀ := hAc.contDiffAt (Ici_mem_nhds b5)
  have hw' := eventually_of_contDiffAt_one hwC
  have hdomw : ∀ β, dom0Incl (PF.coupled β₀ h₀).ha (w β) ∈ (ouDomain ha₀).prod (ouDomain ha₀) :=
    fun β => (dom0ToDom ha₀ (w β)).2
  -- the first component
  have hN1 : ContDiffAt ℝ 1 (fun β => ∫ x in Ioi 0, ouW (refA ν β) x *
      ‖ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).1 x‖ ^ 2) β₀ := by
    refine weighted_norm_C1 ha₀ hAd rfl (W := fun β => (dom0Incl (PF.coupled β₀ h₀).ha (w β)).1)
      (((ContinuousLinearMap.fst ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))).restrictScalars
        ℝ).contDiff.contDiffAt.comp β₀ hIC) (A := |B| * A) (k := 1) ?_
    filter_upwards [hrep, henv, hB, hw', Ioi_mem_nhds hmin] with β g1 g2 g3 g4 g5
    have hβ : βmin ≤ β := le_of_lt g5
    have hf := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (hdomw β)).1⟩
    refine ⟨?_, (ouRep_spec ha₀ hf).1, fun x hx => ?_, fun x hx => ?_⟩
    · have q1 := (ouRep_spec ha₀ hf).2.1
      have q2 : MemLp (ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).1) 2 (ouMeasure (refA ν β₀)) :=
        (memLp_congr_ae q1).mp (Lp.memLp _)
      rw [R10.toLpOU_eq_of_memLp q2]
      exact Lp.ext (q1.trans q2.coeFn_toLp.symm)
    · rw [(g1 hβ x hx.le).1, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (g3.trans (le_abs_self B)) (g2 hβ x hx.le).1 (abs_nonneg _) (abs_nonneg _)
    · exact ((dom0EvU ha₀ hx.le).continuous.continuousAt).comp g4.1.continuousAt
  have hN2 : ContDiffAt ℝ 1 (fun β => ∫ x in Ioi 0, ouW (refA ν β) x *
      ‖ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).2 x‖ ^ 2) β₀ := by
    refine weighted_norm_C1 ha₀ hAd rfl (W := fun β => (dom0Incl (PF.coupled β₀ h₀).ha (w β)).2)
      (((ContinuousLinearMap.snd ℂ (HSpace (refA ν β₀)) (HSpace (refA ν β₀))).restrictScalars
        ℝ).contDiff.contDiffAt.comp β₀ hIC) (A := |B| * A) (k := 1) ?_
    filter_upwards [hrep, henv, hB, hw', Ioi_mem_nhds hmin] with β g1 g2 g3 g4 g5
    have hβ : βmin ≤ β := le_of_lt g5
    have hf := mem_formDomain_of_ouDomain ha₀ ⟨_, (Submodule.mem_prod.mp (hdomw β)).2⟩
    refine ⟨?_, (ouRep_spec ha₀ hf).1, fun x hx => ?_, fun x hx => ?_⟩
    · have q1 := (ouRep_spec ha₀ hf).2.1
      have q2 : MemLp (ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).2) 2 (ouMeasure (refA ν β₀)) :=
        (memLp_congr_ae q1).mp (Lp.memLp _)
      rw [R10.toLpOU_eq_of_memLp q2]
      exact Lp.ext (q1.trans q2.coeFn_toLp.symm)
    · rw [(g1 hβ x hx.le).2, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
      exact mul_le_mul (g3.trans (le_abs_self B)) (g2 hβ x hx.le).2 (abs_nonneg _) (abs_nonneg _)
    · exact ((dom0EvV ha₀ hx.le).continuous.continuousAt).comp g4.1.continuousAt
  refine (hN1.add hN2).congr_of_eventuallyEq ?_
  filter_upwards [hrep, henv, Ioi_mem_nhds hmin, Ioi_mem_nhds b3] with β g1 g2 g3 g4
  have hβ : βmin ≤ β := le_of_lt g3
  obtain ⟨c1, c2⟩ := h3 β hβ (le_of_lt g4) i
  have hcont : ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → ContinuousOn (fun x => (g x : ℂ)) (Ici 0) :=
    fun hg => Complex.continuous_ofReal.comp_continuousOn hg
  unfold hilbSq
  rw [dite_eq_left hβ, phi_eq_toX2 (PF.five β hβ) i]
  have m1 : MemLp (fun x => ((PF.five β hβ).phiU i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_poly (PF.coupled β hβ).ha (hcont c1.cont0) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (g2 hβ x hx.le).1
  have m2 : MemLp (fun x => ((PF.five β hβ).phiV i x : ℂ)) 2 (ouMeasure (refA ν β)) :=
    memLp_poly (PF.coupled β hβ).ha (hcont c2.cont0) fun x hx => by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (g2 hβ x hx.le).2
  show kap PF i β₀ β ^ 2 * (‖R10.toLpOU (refA ν β) (fun x => ((PF.five β hβ).phiU i x : ℂ))‖ ^ 2 +
    ‖R10.toLpOU (refA ν β) (fun x => ((PF.five β hβ).phiV i x : ℂ))‖ ^ 2) = _
  rw [norm_toLpOU_sq m1, norm_toLpOU_sq m2, integral_ouMeasure_real, integral_ouMeasure_real, mul_add,
    ← integral_const_mul, ← integral_const_mul]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    show kap PF i β₀ β ^ 2 * (ouW (refA ν β) x * ‖((PF.five β hβ).phiU i x : ℂ)‖ ^ 2) =
      ouW (refA ν β) x * ‖ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).1 x‖ ^ 2
    rw [(g1 hβ x hx0).1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    ring
  · refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
    show kap PF i β₀ β ^ 2 * (ouW (refA ν β) x * ‖((PF.five β hβ).phiV i x : ℂ)‖ ^ 2) =
      ouW (refA ν β) x * ‖ouRep ha₀ (dom0Incl (PF.coupled β₀ h₀).ha (w β)).2 x‖ ^ 2
    rw [(g1 hβ x hx0).2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs]
    ring

end Family

end ThermoBlowup.Reg
