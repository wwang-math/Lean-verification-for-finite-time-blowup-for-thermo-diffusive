/-
Copyright (c) 2026. All rights reserved.

# The frozen augmented operator of a named profile family

* `IsNamed.centralPair`: the central modes of the family with their dual rows;
* `IsNamed.frozen`: Lemma `fimiv7:spectral` for the family's own columns, rows and resolvent;
* `IsNamed.unstable_riesz`: `P⁺ = Σ_jΦ_jΨ_j` is the Riesz projection of `B` for the disc `|z − λ_f| < λ_f`;
* `trick_five`, **`IsNamed.uc8_trick`**: the resolvent form `(uc8:trickformula)` of the stable semigroup.
-/
import ThermoBlowup.ModesFamily

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Modes

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol ThermoBlowup.CentralCol

/-- The rows of a five-mode package are left eigenrows. -/
lemma psi_linOp {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D)
    (j : ModeIdx) (u : (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.psi j (D.linOp u) = (S.eig j : ℂ) * S.psi j (u : H2Space a) := by
  have hRcj := D.hres_diff.continuousOn.mono (S.hcirc j)
  obtain ⟨hm, h1⟩ := rieszP_T_comm D.hres (S.hrad_pos j).le (S.hcirc j) hRcj u
  have h2 : (⟨rieszP D.res (S.eig j : ℂ) (S.rad j) u, hm⟩ :
      (ouDomain D.ha).prod (ouDomain D.ha)) = S.psi j u • S.phi j :=
    Subtype.ext (S.hpsi_riesz j u)
  rw [h2, map_smul, S.hphi_eig, S.hpsi_riesz j] at h1
  have h3 := congrArg (S.psi j) h1
  rw [map_smul, map_smul, map_smul, S.hbiorth] at h3
  simp only [smul_eq_mul, ↓reduceIte, mul_one] at h3
  rw [← h3]; ring

lemma isModeSystem_five {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a ω D) : IsModeSystem D.linOp S.eig S.phi S.psi :=
  ⟨S.hphi_eig, psi_linOp S, fun i => by rw [S.hbiorth]; exact ite_eq_left rfl⟩

/-- The eigenvectors are not zero. -/
lemma phi_ne_zero {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a ω D) (i : ModeIdx) : (S.phi i : H2Space a) ≠ 0 := by
  intro h
  have h1 := S.hbiorth i i
  rw [h, map_zero, ite_eq_left rfl] at h1
  exact zero_ne_one h1

/-- The frozen augmented operator in components:
`B(w, κ) = (𝒜(w + κF_a) − (Pℓw)F_a, Pℓw)`. -/
lemma augLinOp_apply {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a ω D) (r : augDom D.ha) (w : H2Space a) (κ : ℂ)
    (hw : (r : AugSpace a).1 = w) (hκ : (r : AugSpace a).2 = κ)
    (hρ : w + κ • refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha)) :
    S.augLinOp r = (S.artOp ⟨w + κ • refColAt ν β a, hρ⟩ -
      ((Dyn.refP ν β : ℂ) * S.ellCLM w) • refColAt ν β a, (Dyn.refP ν β : ℂ) * S.ellCLM w) := by
  subst hw hκ
  exact frozenBComplex_apply _ _ _ _ r

/-- The resolvent form of the stable semigroup (Lemma `uc8:trick`) for one five-mode package. -/
theorem trick_five {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a ω D) {lf : ℝ} (hf0 : 0 < lf)
    (hS : sphere (lf : ℂ) lf ⊆ nonEig S.augLinOp)
    (hP : rieszP S.resB (lf : ℂ) lf = S.projUnstable)
    (hU : ∀ z : ℂ, -(a / 32) < z.re → lf < dist z (lf : ℂ) → z ∈ nonEig S.augLinOp)
    (r : augDom D.ha) (lamStar t : ℝ) (hl : 0 < lamStar) (ht : 0 ≤ t) (w : H2Space a) (κ : ℂ)
    (hw : (r : AugSpace a).1 = w) (hκ : (r : AugSpace a).2 = κ)
    (hρ : w + κ • refColAt ν β a ∈ (ouDomain D.ha).prod (ouDomain D.ha)) (j : ℂ)
    (hj : j = (lamStar : ℂ) * κ - (Dyn.refP ν β : ℂ) * S.ellCLM w) :
    S.augSemigroup t (S.projStable (r : AugSpace a)) =
      ∫ σ in Ioi (0 : ℝ), Real.exp (-(lamStar * σ)) • S.augSemigroup (t + σ) (S.projStable
        ((lamStar : ℂ) • (w + κ • refColAt ν β a) - S.artOp ⟨w + κ • refColAt ν β a, hρ⟩ -
          j • refColAt ν β a, j)) := by
  have ha0 : 0 < a := D.ha
  have key := trick_semigroup_of_riesz S.hresB hf0 hS (c := a / 32) hU
    (lam := lamStar) (by linarith) ht r
  rw [hP] at key
  have e2 : (lamStar : ℂ) • (r : AugSpace a) - S.augLinOp r =
      ((lamStar : ℂ) • (w + κ • refColAt ν β a) - S.artOp ⟨w + κ • refColAt ν β a, hρ⟩ -
          j • refColAt ν β a, j) := by
    rw [augLinOp_apply S r w κ hw hκ hρ, hj]
    refine Prod.ext ?_ ?_
    · show (lamStar : ℂ) • (r : AugSpace a).1 - _ = _
      rw [hw, sub_smul, smul_add, smul_smul]
      have h4 : ∀ x A y z : H2Space a, x - (A - z) = x + y - A - (y - z) := fun x A y z => by abel
      exact h4 _ _ _ _
    · show (lamStar : ℂ) • (r : AugSpace a).2 - _ = _
      rw [hκ, smul_eq_mul]
  rw [e2] at key
  exact key

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The central modes of a named profile family with their dual rows. -/
lemma IsNamed.centralPair (h : IsNamed PF lam) (β : ℝ) (hβ : βmin ≤ β) :
    CentralPair (PF.coupled β hβ) (lam .weak β) (lam .amp β) ((PF.five β hβ).phi .weak)
      ((PF.five β hβ).phi .amp) ((PF.five β hβ).psi .weak) ((PF.five β hβ).psi .amp) where
  eigS := by rw [← h.eig_eq β hβ]; exact (PF.five β hβ).hphi_eig _
  eigA := by rw [← h.eig_eq β hβ]; exact (PF.five β hβ).hphi_eig _
  normS := (PF.five β hβ).hnorm_weak
  normA := by
    apply Complex.ext
    · exact (PF.five β hβ).hnorm_amp
    · exact ((PF.five β hβ).hphi_real .amp 0 le_rfl).1
  rowS := by rw [← h.eig_eq β hβ]; exact psi_linOp _ _
  rowA := by rw [← h.eig_eq β hβ]; exact psi_linOp _ _
  SS := by rw [(PF.five β hβ).hbiorth]; exact ite_eq_left rfl
  AA := by rw [(PF.five β hβ).hbiorth]; exact ite_eq_left rfl

set_option maxHeartbeats 1000000 in
/-- **The spectral data of the frozen augmented operator of a named profile family** (Lemma
`fimiv7:spectral`) for its own columns, rows and resolvent. -/
theorem IsNamed.frozen (h : IsNamed PF lam) :
    ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      SpectrumAt (PF.coupled β hβ) (fun i => lam i β) ∧ refA ν β < Dyn.refP ν β ∧
      (PF.five β hβ).ellCLM (refColAt ν β (refA ν β)) = 1 ∧
      FrozenSpectralData (PF.coupled β hβ).linOp (PF.coupled β hβ).res (refA ν β / 32) (refA ν β)
        (Dyn.refP ν β) (PF.five β hβ).ellCLM ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩
        (PF.five β hβ).resB (fun i => lam i β) (PF.five β hβ).phi (PF.five β hβ).psi := by
  obtain ⟨β₁, h1⟩ := h.named.five
  obtain ⟨β₂, h2⟩ := refColAt_facts PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2
  obtain ⟨β₃, h3⟩ := refA_lt_refP
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨max β₁ (max β₂ β₃), fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨b1, b2, b3⟩ := hb
  have hS := (h1 β b1).2 (PF.coupled β hβ)
  obtain ⟨-, haP⟩ := h3 β b3 ν hνI
  have hℓ : (PF.five β hβ).ellCLM (refColAt ν β (refA ν β)) = 1 :=
    (h2 β b2 ν hνI (PF.coupled β hβ).ha).2.2 (PF.five β hβ).hP_pos
  refine ⟨hS, haP, hℓ, ?_⟩
  obtain ⟨-, -, key⟩ := frozenSpectral_of_modes (PF.coupled β hβ) haP (lam := fun i => lam i β)
    hS.weak_neg hS.amp_pos hS.frame1_gt hS.frame12 hS.frame2_fast hS.spec hS.circ
    (F := ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩) hℓ (r₀ := refA ν β / 32)
    hS.weak_lt hS.amp_lt le_rfl
  have hres := (PF.five β hβ).hresB.resolvent
  have hB : (PF.five β hβ).augLinOp = frozenBComplex (artificialLin (PF.coupled β hβ).linOp
      (PF.coupled β hβ).res 0 (refA ν β / 32) (refA ν β : ℂ)) (PF.five β hβ).ellCLM
      ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩ (Dyn.refP ν β : ℂ) := by
    rw [← h.rad_eq β hβ]; rfl
  rw [hB] at hres
  have hM := isModeSystem_five (PF.five β hβ)
  have e : (PF.five β hβ).eig = fun i => lam i β := funext fun i => h.eig_eq β hβ i
  rw [e] at hM
  exact key _ hres _ _ hM

set_option maxHeartbeats 1000000 in
/-- **The stable projection of a named profile family**: `P^+` is the Riesz projection of `B` for the disc
`|z − λ_f| < λ_f`, every eigenvalue of `B` outside this disc has `Re z ≤ −a/32`, and the circle contains no
eigenvalue. -/
theorem IsNamed.unstable_riesz (h : IsNamed PF lam) :
    ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      0 < lam .fast β ∧
      sphere (lam .fast β : ℂ) (lam .fast β) ⊆ nonEig (PF.five β hβ).augLinOp ∧
      rieszP (PF.five β hβ).resB (lam .fast β : ℂ) (lam .fast β) = (PF.five β hβ).projUnstable ∧
      ∀ z : ℂ, -(refA ν β / 32) < z.re → lam .fast β < dist z (lam .fast β : ℂ) →
        z ∈ nonEig (PF.five β hβ).augLinOp := by
  obtain ⟨β₀, h1⟩ := h.frozen
  refine ⟨β₀, fun β hβ hb => ?_⟩
  obtain ⟨hS, haP, hℓ, F⟩ := h1 β hβ hb
  have hB : (PF.five β hβ).augLinOp = frozenBComplex (artificialLin (PF.coupled β hβ).linOp
      (PF.coupled β hβ).res 0 (refA ν β / 32) (refA ν β : ℂ)) (PF.five β hβ).ellCLM
      ⟨refColAt ν β (refA ν β), (PF.five β hβ).hFa_dom⟩ (Dyn.refP ν β : ℂ) := by
    rw [← h.rad_eq β hβ]; rfl
  obtain ⟨u1, u2, u3⟩ := F.unstable
  have ha0 : 0 < refA ν β := (PF.coupled β hβ).ha
  have hf0 : 0 < lam .fast β := by linarith [hS.frame1_gt, hS.frame12, hS.frame2_fast]
  refine ⟨hf0, by rw [hB]; exact u1, ?_, fun z hz hd => ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    rw [u3 x]
    unfold FiveModeData.projUnstable
    rw [sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hk : modeK (PF.five β hβ).ellCLM (Dyn.refP ν β) (fun i => lam i β) (PF.five β hβ).phi j =
        ((PF.five β hβ).kMode j : ℂ) := by
      unfold modeK FiveModeData.kMode
      rw [ellCLM_phi, h.eig_eq β hβ]
      push_cast; rfl
    rw [hk, augRow_apply]
    show _ = (PF.five β hβ).psi j (x.1 + x.2 • refColAt ν β (refA ν β)) • (PF.five β hβ).PhiAug j
    rw [map_add, map_smul, smul_eq_mul]
    rfl
  · by_contra hne
    rw [hB] at hne
    obtain ⟨j, hj, hzj⟩ := (F.spec_right z hz.le).mp hne
    have h2 := u2 j hj
    rw [← hzj] at h2
    linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:trick`, the formula `(uc8:trickformula)`**, for the frozen augmented operator of a named
profile family: for every `r = (w, κ)` in the domain of `B`, `λ_* > 0` and `t ≥ 0`, with `ρ = w + κF_a` and
`j = λ_*κ − Pℓw`,
`e^{tB}P^−r = ∫_0^∞ e^{−λ_*σ}e^{(t+σ)B}P^−[((λ_* − 𝒜)ρ, 0) + (−F_aj, j)]dσ`. This is the statement
`uc8_trick_statement` of the dynamic chapter. -/
theorem IsNamed.uc8_trick (h : IsNamed PF lam) : uc8_trick_statement PF := by
  obtain ⟨β₀, h1⟩ := h.unstable_riesz
  refine ⟨max βmin β₀, le_max_left _ _, fun β hβ hb => ?_⟩
  obtain ⟨hf0, hS, hP, hU⟩ := h1 β hβ ((le_max_right _ _).trans hb)
  intro a P D S r lamStar t hl ht
  exact trick_five (PF.five β hβ) hf0 hS hP hU r lamStar t hl ht _ _ rfl rfl _ _ rfl

end Family

end ThermoBlowup.Modes
