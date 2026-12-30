/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:reg`: `C¹` dependence of the profile objects on the parameter

* **`IsNamed.rc9_reg_family`**: Lemma `rc9:reg` (paper 30117), all four parts, for the constructed family;
* **`IsNamed.rc9_reg`**: the statement `rc9_reg_statement` of the statement layer for this family.
-/
import ThermoBlowup.RegGauge

open Set Filter Topology MeasureTheory Metric
open scoped Real ComplexConjugate

namespace ThermoBlowup.Reg

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol

/-- The representatives of the derivative of a multiple of a column. -/
lemma ouRepD_smul_colIn {ν β a b : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a ω D) (i : ModeIdx) (hb : 0 < b) {u₁ u₂ v₁ v₂ : ℝ → ℝ}
    (h1 : ClassicalNeumann (S.phiU i) u₁ u₂) (h2 : ClassicalNeumann (S.phiV i) v₁ v₂) (t : ℂ)
    (x : ℝ) (hx : 0 < x) :
    ouRepD hb (t • colIn S i b).1 x = t * (u₁ x : ℂ) ∧
      ouRepD hb (t • colIn S i b).2 x = t * (v₁ x : ℂ) := by
  have e1 : (colIn S i b).1 = h1.toH hb := toLpOU_eq_toH hb h1 fun x hx => rfl
  have e2 : (colIn S i b).2 = h2.toH hb := toLpOU_eq_toH hb h2 fun x hx => rfl
  have q1 : ouRepD hb (t • (colIn S i b).1) x = t * ouRepD hb (colIn S i b).1 x := by
    rw [e1]
    exact CentralSp.ouRepD_smul_of_ouDomain hb t ⟨_, h1.mem_ouDomain hb⟩ hx.le
  have q2 : ouRepD hb (t • (colIn S i b).2) x = t * ouRepD hb (colIn S i b).2 x := by
    rw [e2]
    exact CentralSp.ouRepD_smul_of_ouDomain hb t ⟨_, h2.mem_ouDomain hb⟩ hx.le
  refine ⟨q1.trans ?_, q2.trans ?_⟩
  · rw [e1, (classicalNeumann_ouRep_eq hb h1).2 x hx]
  · rw [e2, (classicalNeumann_ouRep_eq hb h2).2 x hx]

/-- The profile heat source `E = e^{w₀}` in `L^∞([0, ∞))`. -/
noncomputable def refELinf (ν β : ℝ) : BoundedContinuousFunction (Ici (0 : ℝ)) ℝ :=
  ProfileC1.refEBcf canonK canonK' ν β

/-- The scalars and the heat source are `C¹`. -/
theorem scalars_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) : ∃ β₁ : ℝ,
    ContDiffOn ℝ 1 (refA ν) (Ioi β₁) ∧ ContDiffOn ℝ 1 (refMu ν) (Ioi β₁) ∧
      ContDiffOn ℝ 1 (Dyn.refP ν) (Ioi β₁) ∧ (∀ β, β₁ < β → 0 < deriv (refA ν) β) ∧
      ContDiffOn ℝ 1 (refELinf ν) (Ioi β₁) ∧
      ∀ β, β₁ < β → ∀ x : Ici (0 : ℝ), refELinf ν β x = Real.exp (Dyn.profW ν β x) := by
  obtain ⟨β₁, ⟨h1, h2, h3⟩, -⟩ := scale_locally_bounded hν
  obtain ⟨β₂, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₃, h5⟩ := ProfileC1.assemblev3_step8_Linfty_C1 canonColdFamily
  obtain ⟨q1, -, q2⟩ := h5 ν hν
  have s1 : Ioi (max β₁ (max β₂ β₃)) ⊆ Ici β₁ := fun β hβ => by
    have hβ' : max β₁ (max β₂ β₃) < β := hβ
    exact le_of_lt ((le_max_left _ _).trans_lt hβ')
  have s3 : Ioi (max β₁ (max β₂ β₃)) ⊆ Ici β₃ := fun β hβ => by
    have hβ' : max β₁ (max β₂ β₃) < β := hβ
    exact le_of_lt (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hβ')
  refine ⟨max β₁ (max β₂ β₃), h1.mono s1, h2.mono s1, h3.mono s1, fun β hβ => ?_, q1.mono s3,
    fun β hβ x => ?_⟩
  · simp only [max_lt_iff] at hβ
    have F := h4 β hβ.2.1.le ν hν
    obtain ⟨a', g1, g2, -⟩ := F.hda
    have e : deriv (refA ν) β = a' := g1.deriv
    rw [e]
    have hβ0 : 0 < β := by linarith [F.hβ]
    by_contra h6
    have := mul_nonpos_of_nonneg_of_nonpos hβ0.le (not_lt.mp h6)
    linarith
  · simp only [max_lt_iff] at hβ
    have q3 := (q2 β hβ.2.2.le x).1
    have q4 : ProfileC1.refE canonK canonK' ν β x = Real.exp (Dyn.profW ν β x) := by
      unfold ProfileC1.refE Dyn.profW
      rw [abs_of_nonneg x.2]; rfl
    exact q3.trans q4

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The joint pin functional `(β, Y) ↦ ℓ_βY` on `ℝ × C([1/2, 2])²`. -/
noncomputable def pinJoint (ω : ℝ → ℝ) (ν : ℝ)
    (p : ℝ × (C(Icc (1 / 2 : ℝ) 2, ℝ) × C(Icc (1 / 2 : ℝ) 2, ℝ))) : ℝ :=
  pinFnAt ω ν p.1 (IccExtend (by norm_num : (1 / 2 : ℝ) ≤ 2) p.2.1)
    (IccExtend (by norm_num : (1 / 2 : ℝ) ≤ 2) p.2.2)

/-- `(β, Y) ↦ ℓ_βY` is `C¹`. -/
lemma pinJoint_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ β₁ : ℝ, ContDiffOn ℝ 1 (pinJoint ω ν) (Ioi β₁ ×ˢ univ) ∧
      ∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
        ContDiffOn ℝ 1 (fun β => pinFnAt ω ν β Yu Yv) (Ioi β₁) := by
  obtain ⟨β₁, L, h1, -, -, h2⟩ := pin_family_C1 hν hω
  refine ⟨β₁, ?_, fun Yu Yv hY => ?_⟩
  · have c1 : ContDiffOn ℝ 1 (fun p : ℝ × (C(Icc (1 / 2 : ℝ) 2, ℝ) × C(Icc (1 / 2 : ℝ) 2, ℝ)) =>
        L p.1 p.2.2) (Ioi β₁ ×ˢ univ) := by
      have d1 : ContDiffOn ℝ 1 (fun p : ℝ × (C(Icc (1 / 2 : ℝ) 2, ℝ) × C(Icc (1 / 2 : ℝ) 2, ℝ)) =>
          L p.1) (Ioi β₁ ×ˢ univ) := h1.comp contDiff_fst.contDiffOn fun p hp => hp.1
      exact d1.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
    refine c1.congr fun p hp => ?_
    unfold pinJoint
    have hc : ContinuousOn (IccExtend (by norm_num : (1 / 2 : ℝ) ≤ 2) p.2.2) (Icc (1 / 2) 2) :=
      (p.2.2.continuous.Icc_extend').continuousOn
    rw [h2 p.1 hp.1 _ _ hc]
    congr 1
    ext x
    rw [resK_apply hc, IccExtend_val]
  · have c1 : ContDiffOn ℝ 1 (fun β => L β (resK (1 / 2) 2 Yv)) (Ioi β₁) :=
      h1.clm_apply contDiffOn_const
    exact c1.congr fun β hβ => h2 β hβ Yu Yv hY

set_option maxHeartbeats 2000000 in
/-- **Lemma `rc9:reg`** (paper 30117) for the constructed family. There is `β_*` such that, on
`(β_*, ∞)`:

(a) `a`, `μ`, `P` are `C¹` and `ȧ > 0`;

(b) `(β, x) ↦ (f, f', w₀, w₀')` is continuous on `(β_*, ∞) × [0, ∞)` with its parameter derivative;
`|F_a| + |Ḟ_a| ≤ C_I(1 + x)³` on compact intervals `I`; `β ↦ F_{a,β}` is `C¹` into
`L²(e^{−a_*x²/2}dx)²` for every `a_* > 0`; `β ↦ E_β = e^{w₀}` is `C¹` into `L^∞`;

(c) near every `β₀` and for each of the five modes there is a `C¹` map `β ↦ Π⁰_{i,β} ∈ ℬ(𝓗₀, 𝒟₀)` which
agrees with the Riesz projection of `𝓛_β` on `X_β²` for `λ_i(β)` on `𝓗₀ ∩ X_β²`; `λ_i` is `C¹`; the
eigenfunctions `Π⁰_{i,β}φ_{i,β₀}` and their first derivatives are bounded by `C(1 + x)`, uniformly near
`β₀`;

(d) `β ↦ ℓ_βY` is `C¹` for `Y` continuous on `[1/2, 2]`, and `(β, Y) ↦ ℓ_βY` is `C¹` on
`(β_*, ∞) × C([1/2, 2])²`. -/
theorem _root_.ThermoBlowup.Modes.IsNamed.rc9_reg_family (h : IsNamed PF lam) :
    ∃ βs : ℝ, βmin ≤ βs ∧
      -- (a)
      (ContDiffOn ℝ 1 (refA ν) (Ioi βs) ∧ ContDiffOn ℝ 1 (refMu ν) (Ioi βs) ∧
        ContDiffOn ℝ 1 (Dyn.refP ν) (Ioi βs) ∧ ∀ β, βs < β → 0 < deriv (refA ν) β) ∧
      -- (b)
      (JointC1 βs (Dyn.profF ν) ∧ JointC1 βs (Dyn.profF' ν) ∧ JointC1 βs (Dyn.profW ν) ∧
        JointC1 βs (Dyn.profW' ν)) ∧
      (∀ β₁ β₂ : ℝ, βs < β₁ → ∃ CI : ℝ, ∀ β ∈ Icc β₁ β₂, ∀ x, 0 ≤ x →
        |refFaU ν β x| + |refFaV ν β x| + |refFaDotU ν β x| + |refFaDotV ν β x| ≤ CI * (1 + x) ^ 3) ∧
      (∀ b : ℝ, 0 < b → ContDiffOn ℝ 1 (fun β => refColAt ν β b) (Ioi βs) ∧
        ∀ β, βs < β → HasDerivAt (fun t => refColAt ν t b)
          ((β⁻¹ : ℝ) • toX2 b (refFaDotU ν β) (refFaDotV ν β)) β) ∧
      (ContDiffOn ℝ 1 (refELinf ν) (Ioi βs) ∧
        ∀ β, βs < β → ∀ x : Ici (0 : ℝ), refELinf ν β x = Real.exp (Dyn.profW ν β x)) ∧
      -- (c)
      (∀ β₀ (h₀ : βmin ≤ β₀), βs < β₀ → ∀ i : ModeIdx, ContDiffAt ℝ 1 (lam i) β₀ ∧
        ∃ P : ℝ → H2Space (refA ν β₀) →L[ℂ] dom0Submodule (PF.coupled β₀ h₀).ha,
          ContDiffAt ℝ 1 P β₀ ∧ ∃ C : ℝ, ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β,
            (∀ (U₀ : H2Space (refA ν β₀)) (U : H2Space (refA ν β)), SameFn U₀ U →
              SameFn (dom0Incl (PF.coupled β₀ h₀).ha (P β U₀))
                (rieszP (PF.coupled β hβ).res ((PF.five β hβ).eig i : ℂ) ((PF.five β hβ).rad i) U)) ∧
            ∀ x, 0 < x → ∀ φ : H2Space (refA ν β₀), φ = dom0Incl (PF.coupled β₀ h₀).ha
                (P β ((PF.five β₀ h₀).phi i : H2Space (refA ν β₀))) →
              ‖ouRep (PF.coupled β₀ h₀).ha φ.1 x‖ + ‖ouRep (PF.coupled β₀ h₀).ha φ.2 x‖ ≤ C * (1 + x) ∧
              ‖ouRepD (PF.coupled β₀ h₀).ha φ.1 x‖ + ‖ouRepD (PF.coupled β₀ h₀).ha φ.2 x‖ ≤
                C * (1 + x)) ∧
      -- (d)
      ContDiffOn ℝ 1 (pinJoint ω ν) (Ioi βs ×ˢ univ) ∧
      ∀ Yu Yv : ℝ → ℝ, ContinuousOn Yv (Icc (1 / 2) 2) →
        ContDiffOn ℝ 1 (fun β => pinFnAt ω ν β Yu Yv) (Ioi βs) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₁, a1, a2, a3, a4, a5, a6⟩ := scalars_C1 hνI
  obtain ⟨β₂, b1, b2, b3, b4⟩ := profile_joint hνI
  obtain ⟨CF, β₃, hCF, c1, -, -, c4⟩ := scaling_column_C1 hνI
  obtain ⟨β₄, hβ₄, d1⟩ := h.kap_spec
  obtain ⟨β₅, e1⟩ := h.columns_classical
  obtain ⟨CM, nM, β₆, hCM, f1⟩ := h.mode_bounds
  obtain ⟨β₇, -, g1⟩ := scale_locally_bounded hνI
  obtain ⟨β₈, k1, k2⟩ := pinJoint_C1 hνI PF.hwPin
  obtain ⟨β₉, n1⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨B, hB⟩ : ∃ B, B = max (max (max β₁ β₂) (max β₃ β₄)) (max (max β₅ β₆) (max β₇ (max β₈ β₉))) :=
    ⟨_, rfl⟩
  have hBs : ∀ β, B < β → ((β₁ < β ∧ β₂ < β) ∧ β₃ < β ∧ β₄ < β) ∧ (β₅ < β ∧ β₆ < β) ∧ β₇ < β ∧
      β₈ < β ∧ β₉ < β := by
    intro β hβ
    rw [hB] at hβ
    simp only [max_lt_iff] at hβ
    exact hβ
  have hBl : β₁ ≤ B ∧ β₂ ≤ B ∧ β₄ ≤ B ∧ β₈ ≤ B := by
    rw [hB]
    exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
  have hB0 : ∀ β, B < β → 0 < β := fun β hβ => by linarith [(n1 β (hBs β hβ).2.2.2.2.le ν hνI).hβ]
  obtain ⟨l1, l2, l4, l8⟩ := hBl
  have s1 : Ioi B ⊆ Ioi β₁ := Ioi_subset_Ioi l1
  refine ⟨B, hβ₄.trans l4, ⟨a1.mono s1, a2.mono s1, a3.mono s1, fun β hβ => a4 β (s1 hβ)⟩,
    ⟨b1.mono l2, b2.mono l2, b3.mono l2, b4.mono l2⟩, fun β₁' β₂' hβ' => ?_, fun b hb => ⟨?_, ?_⟩,
    ⟨a5.mono s1, fun β hβ => a6 β (s1 hβ)⟩, fun β₀ h₀ hβ₀ i => ?_,
    k1.mono (prod_mono (Ioi_subset_Ioi l8) Subset.rfl),
    fun Yu Yv hY => (k2 Yu Yv hY).mono (Ioi_subset_Ioi l8)⟩
  · -- the envelope on a compact interval
    have hsub : Icc β₁' β₂' ⊆ Ioi β₁ := fun β hβ => l1.trans_lt (lt_of_lt_of_le hβ' hβ.1)
    have hc : ContinuousOn (fun β => CF * refA ν β ^ 7 * Dyn.refP ν β ^ 3) (Icc β₁' β₂') :=
      (continuousOn_const.mul ((a1.continuousOn.mono hsub).pow 7)).mul ((a3.continuousOn.mono hsub).pow 3)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨M, fun β hβ x hx => (c1 β (hBs β (lt_of_lt_of_le hβ' hβ.1)).1.2.1 x hx).trans ?_⟩
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM β hβ)) (by positivity)
  · intro β hβ
    have hnb : Ioi B ∈ 𝓝 β := Ioi_mem_nhds hβ
    refine (contDiffAt_one_of_eventually (f' := fun t => ((t⁻¹ : ℝ) • toX2 b (refFaDotU ν t)
      (refFaDotV ν t))) (eventually_of_mem hnb fun t ht => (c4 b hb t (hBs t ht).1.2.1).1)
      (eventually_of_mem hnb fun t ht => ?_)).contDiffWithinAt
    exact (continuousAt_inv₀ (hB0 t ht).ne').smul (c4 b hb t (hBs t ht).1.2.1).2
  · exact fun β hβ => (c4 b hb β (hBs β hβ).1.2.1).1
  · -- the projections and the eigenfunctions
    obtain ⟨p1, P, p2, -, p3, p4, -, -, -, ⟨M, p5⟩, -⟩ := d1 β₀ h₀ (hBs β₀ hβ₀).1.2.2 i
    have ha₀ : 0 < refA ν β₀ := (PF.coupled β₀ h₀).ha
    obtain ⟨A₁, hA₁, g2⟩ := g1 β₀ (hBs β₀ hβ₀).2.2.1 CM nM 1
    obtain ⟨A₃, hA₃, g3⟩ := g1 β₀ (hBs β₀ hβ₀).2.2.1 CM nM 3
    refine ⟨p1, P, p2, |M| * (A₁ + A₃), ?_⟩
    filter_upwards [p3, p4, p5, g2, g3, Ioi_mem_nhds hβ₀] with β q1 q2 q3 q4 q5 q6 hβ
    obtain ⟨Ψ, -, -, -, r1, -⟩ := q1 hβ
    refine ⟨r1, fun x hx φ hφ => ?_⟩
    obtain ⟨c1', c2'⟩ := e1 β hβ (hBs β q6).2.1.1.le i
    obtain ⟨m1, m2⟩ := f1 β hβ (hBs β q6).2.1.2.le i x hx.le
    rw [hφ, q2 hβ]
    obtain ⟨t1, t2⟩ := ouRep_smul_colIn (PF.five β hβ) i ha₀ c1' c2' (kap PF i β₀ β : ℂ) x hx.le
    obtain ⟨t3, t4⟩ := ouRepD_smul_colIn (PF.five β hβ) i ha₀ c1' c2' (kap PF i β₀ β : ℂ) x hx
    rw [t1, t2, t3, t4]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [pow_one] at q4
    have hx1 : 0 ≤ 1 + x := by linarith
    have u0 : |kap PF i β₀ β| ≤ |M| := q3.trans (le_abs_self M)
    have fin : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → s + t ≤ (A₁ + A₃) * (1 + x) →
        |kap PF i β₀ β| * s + |kap PF i β₀ β| * t ≤ |M| * (A₁ + A₃) * (1 + x) := by
      intro s t hs ht hst
      calc |kap PF i β₀ β| * s + |kap PF i β₀ β| * t = |kap PF i β₀ β| * (s + t) := by ring
        _ ≤ |M| * ((A₁ + A₃) * (1 + x)) := mul_le_mul u0 hst (by linarith) (abs_nonneg _)
        _ = |M| * (A₁ + A₃) * (1 + x) := by ring
    have v1 := mul_le_mul_of_nonneg_right q4 hx1
    have v2 := mul_le_mul_of_nonneg_right q5 hx1
    have v3 : 0 ≤ A₁ * (1 + x) := mul_nonneg hA₁ hx1
    have v4 : 0 ≤ A₃ * (1 + x) := mul_nonneg hA₃ hx1
    have v5 : (A₁ + A₃) * (1 + x) = A₁ * (1 + x) + A₃ * (1 + x) := by ring
    exact ⟨fin (abs_nonneg _) (abs_nonneg _) (by linarith), fin (abs_nonneg _) (abs_nonneg _) (by linarith)⟩

/-- **The statement `rc9_reg_statement` holds for the constructed family.** -/
theorem _root_.ThermoBlowup.Modes.IsNamed.rc9_reg (h : IsNamed PF lam) : rc9_reg_statement PF := by
  obtain ⟨βs, hβs, ⟨a1, a2, a3, a4⟩, -, b2, -, -, c, -, d⟩ := h.rc9_reg_family
  refine ⟨βs + 1, by linarith, fun β₁ β₂ hβ₁ _ => ?_⟩
  have hsub : Icc β₁ β₂ ⊆ Ioi βs := fun β hβ => by
    have : βs < β := by linarith [hβ.1]
    exact this
  have D : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ 1 g (Ioi βs) → (∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ g β) ∧
      ContinuousOn g (Icc β₁ β₂) ∧ ContinuousOn (deriv g) (Icc β₁ β₂) := by
    intro g hg
    exact ⟨fun β hβ => (hg.differentiableOn one_ne_zero β (hsub hβ)).differentiableAt
        (Ioi_mem_nhds (hsub hβ)), hg.continuousOn.mono hsub,
      (hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).mono hsub⟩
  obtain ⟨A1, A2, A3⟩ := D a1
  obtain ⟨M1, M2, M3⟩ := D a2
  obtain ⟨P1, P2, P3⟩ := D a3
  obtain ⟨CI, hCI⟩ := b2 β₁ β₂ (by linarith)
  have E : ∀ i : ModeIdx, ∀ β ∈ Icc β₁ β₂, DifferentiableAt ℝ (fun β' =>
      if hβ' : βmin ≤ β' then (PF.five β' hβ').eig i else 0) β := by
    intro i β hβ
    have hβ1 : βs < β := hsub hβ
    have h1 := ((c β (hβs.trans hβ1.le) hβ1 i).1).differentiableAt one_ne_zero
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hβ1] with t ht
    have ht' : βmin ≤ t := hβs.trans (le_of_lt ht)
    show (if hβ' : βmin ≤ t then (PF.five t hβ').eig i else 0) = _
    rw [dite_eq_left ht', h.eig_eq]
  exact ⟨fun β hβ => ⟨⟨_, a4 β (hsub hβ), (A1 β hβ).hasDerivAt⟩, M1 β hβ, P1 β hβ⟩, A2, A3, M2, M3, P2, P3,
    ⟨CI, fun β hβ x hx => hCI β hβ x hx⟩, fun i => ⟨E i, fun β hβ => (E i β hβ).continuousAt.continuousWithinAt⟩,
    fun Yu Yv hY => ⟨(D (d Yu Yv hY)).1, (D (d Yu Yv hY)).2.2⟩⟩

end Family

end ThermoBlowup.Reg
