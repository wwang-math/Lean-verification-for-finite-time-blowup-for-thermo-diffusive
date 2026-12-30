/-
Copyright (c) 2026. All rights reserved.

# The unstable part of the augmented state

* `SmoothModes.PhiA`: the augmented columns `Φ_j = (φ_j − k_jF_a, k_j)`, `k_j = Pc_j/(λ_j + P)`, `c_j = ℓφ_j`;
* **`pplus_family`**: equation `(uc8:Pplus)` with the norm bounds of Lemma `uc8:exactODE`.
-/
import ThermoBlowup.ExactUnstable

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

section Defs

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The pin value `c_j = ℓφ_j` of the normalized column. -/
noncomputable def SmoothModes.cPin (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) : ℂ :=
  pinH ω ν β₀ (refA ν β₀) (G.phi j h₀)

/-- The filter component `k_j = Pc_j/(λ_j + P)`. -/
noncomputable def SmoothModes.kA (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) : ℂ :=
  (Dyn.refP ν β₀ : ℂ) * G.cPin j h₀ / ((lam j β₀ : ℂ) + (Dyn.refP ν β₀ : ℂ))

/-- The augmented column `Φ_j = (φ_j − k_jF_a, k_j)`. -/
noncomputable def SmoothModes.PhiA (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀) :
    AugSpace (refA ν β₀) :=
  (G.phi j h₀ - G.kA j h₀ • refColAt ν β₀ (refA ν β₀), G.kA j h₀)

end Defs

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The functional `pinH` is the pin on the domain. -/
lemma pinH_eq_pinX {β a : ℝ} (ha : 0 < a) (hω : IsPinWeight ω) (hP : 0 < Dyn.refP ν β)
    {U : H2Space a} (hU : U ∈ (ouDomain ha).prod (ouDomain ha)) :
    pinH ω ν β a U = R10.pinX ha ω (Dyn.refP ν β) (profW' ν β) U := by
  have hcond : 0 < Dyn.refP ν β ∧ Continuous ω ∧ ∀ η, 1 ≤ |η| → ω η = 0 :=
    ⟨hP, hω.1.continuous, hω.2.1⟩
  have hf2 : U.2 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hU).2⟩
  unfold pinH
  rw [dite_eq_left hcond]
  exact (R10.pinX_eq_pinCLM (ha := ha) hcond.1 hcond.2.1 hcond.2.2 hf2).symm

lemma pinCoeff_eq {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (j : ModeIdx) :
    R10.pinX D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a) = (S.pinCoeff j : ℂ) :=
  pinX_real D.ha ω (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a) fun x hx => (S.hphi_real j x hx).2

lemma SmoothModes.cPin_eq (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (hb : G.βs < β₀) (hP : 0 < Dyn.refP ν β₀) :
    G.cPin j h₀ = (G.g j β₀ : ℂ) * ((PF.five β₀ h₀).pinCoeff j : ℂ) := by
  unfold SmoothModes.cPin
  rw [G.phi_eq j h₀ hb, map_smul, pinH_eq_pinX (PF.coupled β₀ h₀).ha PF.hwPin hP
    ((PF.five β₀ h₀).phi j).2, pinCoeff_eq, smul_eq_mul]

lemma SmoothModes.kA_eq (h : IsNamed PF lam) (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ}
    (h₀ : βmin ≤ β₀) (hb : G.βs < β₀) (hP : 0 < Dyn.refP ν β₀) :
    G.kA j h₀ = (G.g j β₀ : ℂ) * ((PF.five β₀ h₀).kMode j : ℂ) := by
  unfold SmoothModes.kA FiveModeData.kMode
  rw [G.cPin_eq j h₀ hb hP, h.eig_eq β₀ h₀ j]
  push_cast
  ring

lemma SmoothModes.PhiA_eq (h : IsNamed PF lam) (G : SmoothModes PF lam) (j : ModeIdx) {β₀ : ℝ}
    (h₀ : βmin ≤ β₀) (hb : G.βs < β₀) (hP : 0 < Dyn.refP ν β₀) :
    G.PhiA j h₀ = (G.g j β₀ : ℂ) • (PF.five β₀ h₀).PhiAug j := by
  unfold SmoothModes.PhiA FiveModeData.PhiAug
  rw [G.kA_eq h j h₀ hb hP, G.phi_eq j h₀ hb]
  refine Prod.ext ?_ ?_
  · show (G.g j β₀ : ℂ) • ((PF.five β₀ h₀).phi j : H2Space (refA ν β₀)) -
        ((G.g j β₀ : ℂ) * ((PF.five β₀ h₀).kMode j : ℂ)) • refColAt ν β₀ (refA ν β₀) =
      (G.g j β₀ : ℂ) • (((PF.five β₀ h₀).phi j : H2Space (refA ν β₀)) -
        ((PF.five β₀ h₀).kMode j : ℂ) • refColAt ν β₀ (refA ν β₀))
    rw [smul_sub, smul_smul]
  · rfl

/-- `P⁺(R − kF_a, k) = Σ_jψ_j(R)Φ_j`. -/
theorem SmoothModes.projUnstable_eq (h : IsNamed PF lam) (G : SmoothModes PF lam) {β₀ : ℝ}
    (h₀ : βmin ≤ β₀) (hb : G.βs < β₀) (hP : 0 < Dyn.refP ν β₀) (R : H2Space (refA ν β₀)) (k : ℂ) :
    (PF.five β₀ h₀).projUnstable (R - k • refColAt ν β₀ (refA ν β₀), k) =
      ∑ j ∈ unstableModes, G.psi j h₀ R • G.PhiA j h₀ := by
  unfold FiveModeData.projUnstable
  rw [sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [G.PhiA_eq h j h₀ hb hP, G.psi_eq j h₀ hb, smul_smul]
  have e1 : (PF.five β₀ h₀).PsiAug j (R - k • refColAt ν β₀ (refA ν β₀), k) =
      (PF.five β₀ h₀).psi j R := by
    show (PF.five β₀ h₀).psi j ((R - k • refColAt ν β₀ (refA ν β₀)) + k • refColAt ν β₀ (refA ν β₀)) = _
    rw [sub_add_cancel]
  rw [ContinuousLinearMap.smulRight_apply, e1]
  congr 1
  have := Complex.ofReal_ne_zero.mpr (G.g_ne j β₀)
  field_simp

/-- The `𝒴` norm of a multiple of an augmented column. -/
lemma y0C2_smul_le {a : ℝ} (ha : 0 < a) (Pr : CoupledProfile) {P M : ℝ} (hP : 0 < P) (t l : ℂ)
    {X : AugSpace a} (hX : X.1 ∈ (ouDomain ha).prod (ouDomain ha)) :
    R10.y0C2Norm ha Pr P M ((t • X).1, (t • X).2, l * (t • X).2) ≤
      ‖t‖ * R10.y0C2Norm ha Pr P M (X.1, X.2, l * X.2) := by
  unfold R10.y0C2Norm
  have h1 := R10.y0Norm_smul_le (Pr := Pr) (P := P) (M := M) hP t (R10.pairFormDomain.of_ouDomain hX)
  have e1 : (t • X).1 = t • X.1 := rfl
  have e2 : (t • X).2 = t * X.2 := rfl
  show R10.y0Norm ha Pr P M (t • X).1 + ‖(t • X).2‖ + ‖l * (t • X).2‖ ≤
    ‖t‖ * (R10.y0Norm ha Pr P M X.1 + ‖X.2‖ + ‖l * X.2‖)
  rw [e1, e2, norm_mul, norm_mul, norm_mul, norm_mul]
  nlinarith [h1]

/-- The frame part of `(uc8:Pplus)` at one parameter, from the bounds of the pinned columns. -/
lemma pplus_frame (h : IsNamed PF lam) (G : SmoothModes PF lam) {β : ℝ} (h₀ : βmin ≤ β) (hb : G.βs < β)
    {j : ModeIdx} (hj : j = .frame1 ∨ j = .frame2) {P M N₁ : ℝ} (hP0 : 0 < P) (hP : P = Dyn.refP ν β)
    (hFd : refColAt ν β (refA ν β) ∈ (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha))
    (w3 : ‖((PF.five β h₀).phi j : H2Space (refA ν β))‖ ≤ N₁ * √P)
    (w4 : R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
      (((PF.five β h₀).phi j : H2Space (refA ν β)) - ((P : ℂ) * 1 / ((lam j β : ℂ) + (P : ℂ))) •
        refColAt ν β (refA ν β), (P : ℂ) * 1 / ((lam j β : ℂ) + (P : ℂ)),
        (lam j β : ℂ) * ((P : ℂ) * 1 / ((lam j β : ℂ) + (P : ℂ)))) ≤ N₁)
    (R : H2Space (refA ν β)) {aj : ℂ}
    (haj : aj = pinH ω ν β (refA ν β)
      (rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R)) :
    (G.cPin j h₀ ≠ 0 ∧ aj = G.cPin j h₀ * G.psi j h₀ R) ∧
      R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
          (((aj / G.cPin j h₀) • G.PhiA j h₀).1, ((aj / G.cPin j h₀) • G.PhiA j h₀).2,
            (lam j β : ℂ) * ((aj / G.cPin j h₀) • G.PhiA j h₀).2) ≤ ‖aj‖ * N₁ ∧
      ‖rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R‖ ≤
          ‖aj‖ * (N₁ * √P) := by
  have hω := PF.hwPin
  have hP0' : 0 < Dyn.refP ν β := hP ▸ hP0
  have hriesz : rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R =
      (PF.five β h₀).psi j R • ((PF.five β h₀).phi j : H2Space (refA ν β)) :=
    (PF.five β h₀).hpsi_riesz j R
  have hgne : (G.g j β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne j β)
  have hpin : R10.pinX (PF.coupled β h₀).ha ω (Dyn.refP ν β) (profW' ν β)
      ((PF.five β h₀).phi j : H2Space (refA ν β)) = 1 := pin_frame (PF.five β h₀) hj
  have hpc : (((PF.five β h₀).pinCoeff j : ℝ) : ℂ) = 1 := by rw [← pinCoeff_eq, hpin]
  have hc : G.cPin j h₀ = (G.g j β : ℂ) := by rw [G.cPin_eq j h₀ hb hP0', hpc, mul_one]
  have haj1 : aj = (PF.five β h₀).psi j R := by
    rw [haj, hriesz, map_smul, pinH_eq_pinX (PF.coupled β h₀).ha hω hP0' ((PF.five β h₀).phi j).2,
      hpin, smul_eq_mul, mul_one]
  have e1 : (aj / G.cPin j h₀) • G.PhiA j h₀ = aj • (PF.five β h₀).PhiAug j := by
    rw [G.PhiA_eq h j h₀ hb hP0', hc, smul_smul]
    congr 1
    field_simp
  have hk : ((PF.five β h₀).kMode j : ℂ) = (P : ℂ) * 1 / ((lam j β : ℂ) + (P : ℂ)) := by
    unfold FiveModeData.kMode
    rw [h.eig_eq β h₀ j, ← hP]
    push_cast
    rw [hpc]
  refine ⟨⟨by rw [hc]; exact hgne, by rw [hc, G.psi_eq j h₀ hb, haj1, mul_inv_cancel_left₀ hgne]⟩, ?_, ?_⟩
  · rw [e1]
    refine (y0C2_smul_le (PF.coupled β h₀).ha (PF.coupled β h₀).prof hP0 aj (lam j β : ℂ)
      (X := (PF.five β h₀).PhiAug j) ?_).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    · exact Submodule.sub_mem _ ((PF.five β h₀).phi j).2 (Submodule.smul_mem _ _ hFd)
    · show R10.y0C2Norm _ _ P M (((PF.five β h₀).phi j : H2Space (refA ν β)) -
        ((PF.five β h₀).kMode j : ℂ) • refColAt ν β (refA ν β), ((PF.five β h₀).kMode j : ℂ),
        (lam j β : ℂ) * ((PF.five β h₀).kMode j : ℂ)) ≤ _
      rw [hk]
      exact w4
  · rw [hriesz, norm_smul, ← haj1]
    exact mul_le_mul_of_nonneg_left w3 (norm_nonneg _)

/-- The fast part of `(uc8:Pplus)` at one parameter, from the bounds of the fast column. -/
lemma pplus_fast (G : SmoothModes PF lam) {β : ℝ} (h₀ : βmin ≤ β) (hb : G.βs < β)
    (hG : G.g .fast β ^ 2 * (‖((PF.five β h₀).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
      ‖((PF.five β h₀).phi .fast : H2Space (refA ν β)).2‖ ^ 2) = 1)
    {P M C₂ Fn Λ : ℝ} (hP1 : 1 ≤ P) (hP : P = Dyn.refP ν β) (hC₂0 : 0 ≤ C₂)
    (hFd : refColAt ν β (refA ν β) ∈ (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha))
    (hFY : R10.y0Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M (refColAt ν β (refA ν β)) ≤ Fn * P)
    (hΛ : 0 ≤ Λ) (hl0 : 0 ≤ lam .fast β) (hl1 : lam .fast β ≤ Λ * P ^ 2)
    (u1 : R10.y0Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M (G.phi .fast h₀) ≤ C₂ * P)
    (u3 : ‖(P : ℂ) / ((lam .fast β : ℂ) + (P : ℂ)) *
      R10.pinX (PF.coupled β h₀).ha ω P (profW' ν β) (G.phi .fast h₀)‖ ≤ C₂ / P)
    (R : H2Space (refA ν β)) {zf : ℂ} (hzf : zf = G.psi .fast h₀ R) :
    R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
        ((zf • G.PhiA .fast h₀).1, (zf • G.PhiA .fast h₀).2,
          (lam .fast β : ℂ) * (zf • G.PhiA .fast h₀).2) ≤
        ‖zf‖ * (C₂ * P + C₂ * Fn + C₂ + Λ * C₂ * P) ∧
      ‖(rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast) R).1‖ ^ 2 +
        ‖(rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ)
          ((PF.five β h₀).rad .fast) R).2‖ ^ 2 = ‖zf‖ ^ 2 := by
  have hω := PF.hwPin
  have hP0 : 0 < P := by linarith
  have hP0' : 0 < Dyn.refP ν β := hP ▸ hP0
  have hgf : (G.g .fast β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne .fast β)
  have hzf' : zf = (G.g .fast β : ℂ)⁻¹ * (PF.five β h₀).psi .fast R := by
    rw [hzf, G.psi_eq .fast h₀ hb]
  have hRf : rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast) R =
      zf • G.phi .fast h₀ := by
    rw [(PF.five β h₀).hpsi_riesz .fast R, hzf', G.phi_eq .fast h₀ hb, smul_smul]
    congr 1
    field_simp
  have hφn : ‖(G.phi .fast h₀).1‖ ^ 2 + ‖(G.phi .fast h₀).2‖ ^ 2 = 1 := by
    rw [← hG, G.phi_eq .fast h₀ hb]
    show ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
      ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).2‖ ^ 2 = _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  have hφD : G.phi .fast h₀ ∈ (ouDomain (PF.coupled β h₀).ha).prod (ouDomain (PF.coupled β h₀).ha) :=
    (dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀)).2
  have hcf : G.cPin .fast h₀ = R10.pinX (PF.coupled β h₀).ha ω P (profW' ν β) (G.phi .fast h₀) := by
    unfold SmoothModes.cPin
    rw [hP]
    exact pinH_eq_pinX (PF.coupled β h₀).ha hω hP0' hφD
  have hkf : ‖G.kA .fast h₀‖ ≤ C₂ / P := by
    refine le_trans (le_of_eq ?_) u3
    congr 1
    unfold SmoothModes.kA
    rw [hcf, ← hP]
    ring
  have hlkf : ‖(lam .fast β : ℂ) * G.kA .fast h₀‖ ≤ Λ * C₂ * P := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
    calc lam .fast β * ‖G.kA .fast h₀‖ ≤ (Λ * P ^ 2) * (C₂ / P) :=
          mul_le_mul hl1 hkf (norm_nonneg _) (by positivity)
      _ = Λ * C₂ * P := by field_simp
  have hφfd : R10.pairFormDomain (PF.coupled β h₀).ha (G.phi .fast h₀) :=
    R10.pairFormDomain.of_ouDomain hφD
  have hFfd : R10.pairFormDomain (PF.coupled β h₀).ha (refColAt ν β (refA ν β)) :=
    R10.pairFormDomain.of_ouDomain hFd
  have hYf : R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
      ((G.PhiA .fast h₀).1, (G.PhiA .fast h₀).2, (lam .fast β : ℂ) * (G.PhiA .fast h₀).2) ≤
      C₂ * P + C₂ * Fn + C₂ + Λ * C₂ * P := by
    unfold R10.y0C2Norm
    show R10.y0Norm _ _ P M (G.phi .fast h₀ - G.kA .fast h₀ • refColAt ν β (refA ν β)) +
      ‖G.kA .fast h₀‖ + ‖(lam .fast β : ℂ) * G.kA .fast h₀‖ ≤ _
    have q1 := R10.y0Norm_sub_le (Pr := (PF.coupled β h₀).prof) (P := P) (M := M) hP0 hφfd
      (hFfd.smul (G.kA .fast h₀))
    have q2 := R10.y0Norm_smul_le (Pr := (PF.coupled β h₀).prof) (P := P) (M := M) hP0
      (G.kA .fast h₀) hFfd
    have q3 : ‖G.kA .fast h₀‖ * R10.y0Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
        (refColAt ν β (refA ν β)) ≤ C₂ / P * (Fn * P) :=
      mul_le_mul hkf hFY (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
    have q4 : C₂ / P * (Fn * P) = C₂ * Fn := by field_simp
    have q5 : C₂ / P ≤ C₂ := div_le_self hC₂0 hP1
    rw [q4] at q3
    linarith
  refine ⟨?_, ?_⟩
  · have hdom : (G.PhiA .fast h₀).1 ∈ (ouDomain (PF.coupled β h₀).ha).prod
        (ouDomain (PF.coupled β h₀).ha) :=
      Submodule.sub_mem _ hφD (Submodule.smul_mem _ _ hFd)
    exact (y0C2_smul_le (PF.coupled β h₀).ha (PF.coupled β h₀).prof hP0 zf (lam .fast β : ℂ)
      hdom).trans (mul_le_mul_of_nonneg_left hYf (norm_nonneg _))
  · rw [hRf]
    show ‖zf • (G.phi .fast h₀).1‖ ^ 2 + ‖zf • (G.phi .fast h₀).2‖ ^ 2 = _
    rw [norm_smul, norm_smul, mul_pow, mul_pow, ← mul_add, hφn, mul_one]

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:exactODE`, equation `(uc8:Pplus)` and the norms of the components**, for the constructed
family. With `c_j = ℓφ_j`, `𝔞_j = ℓ(Π_jR) = c_jψ_j(R)` (`j ∈ {1, 2}`) and `𝔷_f = ψ_f(R)` in the normalization
`‖φ_f‖ = 1` (Hilbert norm):

* `P⁺(W, k) = Σ_{j=1,2}(𝔞_j/c_j)Φ_j + 𝔷_fΦ_f`, `W = R − kF_a`;
* `‖(𝔞_j/c_j)Φ_j‖_𝒴 ≤ Nϖ_ja|𝔞_j|`, `‖𝔷_fΦ_f‖_𝒴 ≤ NP|𝔷_f|`;
* `‖Π_jR‖ ≤ N√P|𝔞_j|`, `‖Π_fR‖ = |𝔷_f|`. -/
theorem pplus_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ},
      IsNamed PF lam → ∀ (G : SmoothModes PF lam),
      (∀ β (hβ : βmin ≤ β), G.g .fast β ^ 2 *
        (‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
          ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ^ 2) = 1) →
      ∀ (N₀ : PosPoly) (M : ℝ), 0 ≤ M → ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, G.βs ≤ β₁ ∧
      ∀ β, β₁ < β → ∀ (h₀ : βmin ≤ β) (R : H2Space (refA ν β)) (k : ℂ) (N P : ℝ)
        (aj : ModeIdx → ℂ) (zf : ℂ),
        N = C * refA ν β ^ n → P = Dyn.refP ν β →
        (∀ j, aj j = pinH ω ν β (refA ν β)
          (rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R)) →
        zf = G.psi .fast h₀ R →
        (∀ j ∈ frameModes, G.cPin j h₀ ≠ 0 ∧ aj j = G.cPin j h₀ * G.psi j h₀ R) ∧
        (PF.five β h₀).projUnstable (R - k • refColAt ν β (refA ν β), k) =
          ∑ j ∈ frameModes, (aj j / G.cPin j h₀) • G.PhiA j h₀ + zf • G.PhiA .fast h₀ ∧
        (∀ j ∈ frameModes, 1 ≤ frameVarpi ν β (lam j β) N₀ ∧
          R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
            (((aj j / G.cPin j h₀) • G.PhiA j h₀).1, ((aj j / G.cPin j h₀) • G.PhiA j h₀).2,
              (lam j β : ℂ) * ((aj j / G.cPin j h₀) • G.PhiA j h₀).2) ≤
            N * frameVarpi ν β (lam j β) N₀ * refA ν β * ‖aj j‖ ∧
          ‖rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R‖ ≤
            N * √P * ‖aj j‖) ∧
        R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
            ((zf • G.PhiA .fast h₀).1, (zf • G.PhiA .fast h₀).2,
              (lam .fast β : ℂ) * (zf • G.PhiA .fast h₀).2) ≤ N * P * ‖zf‖ ∧
        ‖(rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast) R).1‖ ^ 2 +
          ‖(rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ)
            ((PF.five β h₀).rad .fast) R).2‖ ^ 2 = ‖zf‖ ^ 2 := by
  obtain ⟨ε₁, hε₁, hF⟩ := uc8_pinned_family
  obtain ⟨ε₂, hε₂, hQ⟩ := uc8_fastcol_family
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨l, hl, h1⟩ := hF hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_left ε₁ ε₂]))
  obtain ⟨Ω₁, lF, hlF, h2⟩ := hQ hL1 (lt_of_lt_of_le hL2 (by linarith [min_le_right ε₁ ε₂]))
  intro ω βmin PF lam h G hG N₀ M hM
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨K₁, h1'⟩ := h1 hω N₀ 0 1 M le_rfl le_rfl hM
  obtain ⟨C₁, n₁, hC₁, β₁, b1⟩ := h1' K₁ le_rfl
  obtain ⟨C₂, hC₂, h2'⟩ := h2 hω
  obtain ⟨K₂, hK₂, h2''⟩ := h2' 0 2 M le_rfl le_rfl hM
  obtain ⟨β₂, b2⟩ := h2'' K₂ le_rfl
  obtain ⟨C₃, hC₃, β₃, b3⟩ := frame_norms_family hω.1.continuous hω.2.1 hω.2.2 (H := 0) (J := 1)
    (Mo := M) (K := max 2900 M) le_rfl le_rfl (by simp) (le_max_right _ _)
  obtain ⟨β₄, b4⟩ := h.named.eq_frame hl
  obtain ⟨β₅, b5⟩ := h.named.eq_fast hlF
  obtain ⟨hΛ0, β₆, b6⟩ := hlF.bounds hνI
  obtain ⟨β₇, b7⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨β₈, b8⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = max (2 * Ω₁) 100 := ⟨_, rfl⟩
  have hΛ1 : 0 ≤ Λ := by rw [hΛ]; exact le_trans (by norm_num) (le_max_right _ _)
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₃0 : 0 ≤ C₃ := by linarith
  have hrest : 0 ≤ 2 * C₂ + C₂ * C₃ + Λ * C₂ := by positivity
  refine ⟨C₁ + (2 * C₂ + C₂ * C₃ + Λ * C₂), n₁ + 11, by linarith,
    max (max G.βs (max β₁ β₂)) (max (max β₃ β₄) (max β₅ (max β₆ (max β₇ β₈)))),
    (le_max_left _ _).trans (le_max_left _ _), fun β hβ h₀ R k N P aj zf hN hP haj hzf => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨hb, g1, g2⟩, ⟨g3, g4⟩, g5, g6, g7, g8⟩ := hβ
  have hfac := b7 β g7.le ν hνI
  have ha1 : (1 : ℝ) ≤ refA ν β := by
    have : (50000 : ℝ) ≤ refA ν β := hfac.ha
    linarith
  have hP1 : (1 : ℝ) ≤ P := by
    have : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
    rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have hP0' : 0 < Dyn.refP ν β := hP ▸ hP0
  have han : ∀ m : ℕ, (1 : ℝ) ≤ refA ν β ^ m := fun m => one_le_pow₀ ha1
  have hN1 : C₁ * refA ν β ^ n₁ ≤ N := by
    rw [hN, pow_add]
    have h3 : refA ν β ^ n₁ ≤ refA ν β ^ n₁ * refA ν β ^ 11 :=
      le_mul_of_one_le_right (by linarith [han n₁]) (han 11)
    exact mul_le_mul (by linarith) h3 (by linarith [han n₁]) (by linarith)
  have hN2 : (2 * C₂ + C₂ * C₃ + Λ * C₂) * refA ν β ^ 11 ≤ N := by
    rw [hN, pow_add]
    have h3 : refA ν β ^ 11 ≤ refA ν β ^ n₁ * refA ν β ^ 11 :=
      le_mul_of_one_le_left (by linarith [han 11]) (han n₁)
    exact mul_le_mul (by linarith) h3 (by linarith [han 11]) (by linarith)
  have hN0 : 0 ≤ N := le_trans (mul_nonneg (by linarith) (by linarith [han n₁])) hN1
  obtain ⟨hFd, -, -⟩ := b8 β g8.le ν hνI (PF.coupled β h₀).ha
  -- the frame modes
  have key : ∀ (j : ModeIdx) (i : ℕ), i ∈ ({1, 2} : Finset ℕ) → (j = .frame1 ∨ j = .frame2) →
      lam j β = l i β →
      (G.cPin j h₀ ≠ 0 ∧ aj j = G.cPin j h₀ * G.psi j h₀ R) ∧
      1 ≤ frameVarpi ν β (lam j β) N₀ ∧
      R10.y0C2Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M
          (((aj j / G.cPin j h₀) • G.PhiA j h₀).1, ((aj j / G.cPin j h₀) • G.PhiA j h₀).2,
            (lam j β : ℂ) * ((aj j / G.cPin j h₀) • G.PhiA j h₀).2) ≤
          N * frameVarpi ν β (lam j β) N₀ * refA ν β * ‖aj j‖ ∧
      ‖rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig j : ℂ) ((PF.five β h₀).rad j) R‖ ≤
          N * √P * ‖aj j‖ := by
    intro j i hi hj hlj
    obtain ⟨w1, w2⟩ := b1 β g1.le (PF.coupled β h₀) i hi
    have hpin : R10.pinX (PF.coupled β h₀).ha ω (Dyn.refP ν β) (profW' ν β)
        ((PF.five β h₀).phi j : H2Space (refA ν β)) = 1 := pin_frame (PF.five β h₀) hj
    have hne : ((PF.five β h₀).phi j : H2Space (refA ν β)) ≠ 0 := by
      intro h0
      have := (PF.five β h₀).hbiorth j j
      rw [h0, map_zero, ite_eq_left rfl] at this
      exact zero_ne_one this
    have heig : (PF.coupled β h₀).linOp ((PF.five β h₀).phi j) =
        (l i β : ℂ) • ((PF.five β h₀).phi j : H2Space (refA ν β)) := by
      rw [(PF.five β h₀).hphi_eig j, h.eig_eq β h₀ j, hlj]
    obtain ⟨-, -, ⟨-, w3, -⟩, -, -, -, w4, -⟩ := w2 _ heig hne P (C₁ * refA ν β ^ n₁) 1
      ((P : ℂ) * 1 / ((l i β : ℂ) + (P : ℂ))) _ _ _ _ _ _ (refColAt ν β (refA ν β)) hP rfl rfl
      (by rw [hP]; exact hpin.symm) rfl rfl rfl rfl rfl rfl rfl
    rw [norm_one] at w3 w4
    rw [mul_one (C₁ * refA ν β ^ n₁ * √P)] at w3
    rw [mul_one (C₁ * refA ν β ^ n₁)] at w4
    rw [← hlj] at w1 w4
    obtain ⟨v1, v2, v3⟩ := pplus_frame h G h₀ hb hj hP0 hP hFd w3 w4 R (haj j)
    have h5 : 1 ≤ frameVarpi ν β (lam j β) N₀ * refA ν β := one_le_mul_of_one_le_of_one_le w1 ha1
    refine ⟨v1, w1, v2.trans ?_, v3.trans ?_⟩
    · calc ‖aj j‖ * (C₁ * refA ν β ^ n₁) ≤ ‖aj j‖ * (N * (frameVarpi ν β (lam j β) N₀ * refA ν β)) := by
            refine mul_le_mul_of_nonneg_left (hN1.trans ?_) (norm_nonneg _)
            exact le_mul_of_one_le_right hN0 h5
        _ = _ := by ring
    · calc ‖aj j‖ * (C₁ * refA ν β ^ n₁ * √P) ≤ ‖aj j‖ * (N * √P) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN1 (Real.sqrt_nonneg _)) (norm_nonneg _)
        _ = _ := by ring
  obtain ⟨le1, le2⟩ := b4 β g4.le
  have k1 := key .frame1 1 (by simp) (Or.inl rfl) le1
  have k2 := key .frame2 2 (by simp) (Or.inr rfl) le2
  clear key
  have hfr : ∀ j ∈ frameModes, j = .frame1 ∨ j = .frame2 := fun j hj => by
    unfold frameModes at hj; simpa using hj
  -- the fast mode
  have hφn : ‖(G.phi .fast h₀).1‖ ^ 2 + ‖(G.phi .fast h₀).2‖ ^ 2 ≤ 1 := by
    refine le_of_eq ?_
    rw [← hG β h₀, G.phi_eq .fast h₀ hb]
    show ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
      ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).2‖ ^ 2 = _
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
    ring
  have heigf : (PF.coupled β h₀).linOp (dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀)) =
      (lF β : ℂ) • G.phi .fast h₀ := by
    rw [G.op_phi .fast h₀ hb, b5 β g5.le]
  obtain ⟨-, -, -, -, -, -, -, u1, -, u3⟩ := b2 β g2.le (PF.coupled β h₀)
    (dom0ToDom (PF.coupled β h₀).ha (G.phiD .fast h₀)) heigf hφn P _ _ _ _ _ _ hP rfl rfl rfl rfl rfl rfl
  obtain ⟨g61, g62⟩ := b6 β g6.le
  rw [← b5 β g5.le, ← hP] at g61 g62
  rw [← b5 β g5.le] at u3
  have hl0 : 0 ≤ lam .fast β := le_trans (by positivity) g61
  have hFY : R10.y0Norm (PF.coupled β h₀).ha (PF.coupled β h₀).prof P M (refColAt ν β (refA ν β)) ≤
      C₃ * refA ν β ^ 11 * P := by
    rw [hP]
    exact (b3 β g3.le ν PF.hν1 PF.hν2 (PF.coupled β h₀)).1
  obtain ⟨y1, y2⟩ := pplus_fast G h₀ hb (hG β h₀) hP1 hP hC₂0 hFd hFY hΛ1 hl0
    (by rw [hΛ]; exact g62) u1 u3 R hzf
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, y1.trans ?_, y2⟩
  · rcases hfr j hj with rfl | rfl
    · exact k1.1
    · exact k2.1
  · rw [G.projUnstable_eq h h₀ hb hP0' R k]
    have q1 : (aj .frame1 / G.cPin .frame1 h₀) = G.psi .frame1 h₀ R := by
      rw [k1.1.2, mul_div_cancel_left₀ _ k1.1.1]
    have q2 : (aj .frame2 / G.cPin .frame2 h₀) = G.psi .frame2 h₀ R := by
      rw [k2.1.2, mul_div_cancel_left₀ _ k2.1.1]
    have hu : unstableModes = insert .fast frameModes := by
      unfold unstableModes frameModes; decide
    have hnot : ModeIdx.fast ∉ frameModes := by unfold frameModes; decide
    rw [hu, Finset.sum_insert hnot, add_comm, hzf]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rcases hfr j hj with rfl | rfl
    · rw [q1]
    · rw [q2]
  · rcases hfr j hj with rfl | rfl
    · exact k1.2
    · exact k2.2
  · have q6 : (2 * C₂ + C₂ * C₃ + Λ * C₂) * refA ν β ^ 11 * P ≤ N * P :=
      mul_le_mul_of_nonneg_right hN2 hP0.le
    have x1 : 1 ≤ refA ν β ^ 11 * P := one_le_mul_of_one_le_of_one_le (han 11) hP1
    have x2 : P ≤ refA ν β ^ 11 * P := le_mul_of_one_le_left hP0.le (han 11)
    have x3 : refA ν β ^ 11 ≤ refA ν β ^ 11 * P := le_mul_of_one_le_right (by linarith [han 11]) hP1
    have y1 := mul_le_mul_of_nonneg_left x2 hC₂0
    have y2 := mul_le_mul_of_nonneg_left x1 hC₂0
    have y3 := mul_le_mul_of_nonneg_left x3 (mul_nonneg hC₂0 hC₃0)
    have y4 := mul_le_mul_of_nonneg_left x2 (mul_nonneg hΛ1 hC₂0)
    have e : (2 * C₂ + C₂ * C₃ + Λ * C₂) * refA ν β ^ 11 * P = C₂ * (refA ν β ^ 11 * P) +
      C₂ * (refA ν β ^ 11 * P) + C₂ * C₃ * (refA ν β ^ 11 * P) + Λ * C₂ * (refA ν β ^ 11 * P) := by ring
    rw [e] at q6
    have e2 : C₂ * (C₃ * refA ν β ^ 11) = C₂ * C₃ * refA ν β ^ 11 := by ring
    rw [e2]
    calc ‖zf‖ * (C₂ * P + C₂ * C₃ * refA ν β ^ 11 + C₂ + Λ * C₂ * P) ≤ ‖zf‖ * (N * P) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ = _ := by ring

end ThermoBlowup.Exact
