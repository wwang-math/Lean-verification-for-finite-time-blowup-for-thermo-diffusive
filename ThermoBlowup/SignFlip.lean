import ThermoBlowup.ExactModes
import ThermoBlowup.ExactPplus

/-!
# Sign changes of the weak and the fast column

The five-mode package fixes the weak and the fast column only up to a sign, separately for every `β`.
`FiveModeData.flip`, `ProfileFamily.flip`: the package and the family with the weak and the fast column multiplied by
signs `σ_i(β) ∈ {1, −1}`. All spectral objects (eigenvalues, circles, projections, the artificial and the augmented
operator, the semigroup, the split and the causal kernel, `σ`, `δ_G`) are unchanged.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn

/-- Admissible signs: `±1`, and `1` for the amplitude mode and the two frame modes. -/
structure IsSign (σ : ModeIdx → ℝ) : Prop where
  pm : ∀ i, σ i = 1 ∨ σ i = -1
  amp : σ .amp = 1
  frame1 : σ .frame1 = 1
  frame2 : σ .frame2 = 1

lemma IsSign.sq {σ : ModeIdx → ℝ} (h : IsSign σ) (i : ModeIdx) : σ i * σ i = 1 := by
  rcases h.pm i with h | h <;> rw [h] <;> norm_num

lemma IsSign.abs {σ : ModeIdx → ℝ} (h : IsSign σ) (i : ModeIdx) : |σ i| = 1 := by
  rcases h.pm i with h | h <;> rw [h] <;> norm_num

lemma IsSign.sqC {σ : ModeIdx → ℝ} (h : IsSign σ) (i : ModeIdx) : ((σ i : ℝ) : ℂ) * ((σ i : ℝ) : ℂ) = 1 := by
  rw [← Complex.ofReal_mul, h.sq, Complex.ofReal_one]

namespace FiveModeData

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- The package with the columns multiplied by signs. -/
noncomputable def flip (S : FiveModeData ν β a wPin D) (σ : ModeIdx → ℝ) (hσ : IsSign σ) :
    FiveModeData ν β a wPin D :=
  ⟨S.1, S.2.1, S.2.2.1, {
    eig := S.eig
    rad := S.rad
    hrad_pos := S.hrad_pos
    hcirc := S.hcirc
    hdisj := S.2.2.2.hdisj
    centralRad := S.centralRad
    hcentralRad_pos := S.2.2.2.hcentralRad_pos
    hcentralCirc := S.2.2.2.hcentralCirc
    hcentral_in := S.2.2.2.hcentral_in
    hcentral_out := S.2.2.2.hcentral_out
    hcentral_split := S.2.2.2.hcentral_split
    hspec_only := S.2.2.2.hspec_only
    phi := fun i => ((σ i : ℝ) : ℂ) • S.phi i
    hphi_eig := fun i => by
      rw [map_smul, S.hphi_eig i, Submodule.coe_smul, smul_comm]
    psi := fun i => ((σ i : ℝ) : ℂ) • S.psi i
    hpsi_riesz := fun i U => by
      rw [S.hpsi_riesz i U, smul_apply, Submodule.coe_smul, smul_eq_mul, smul_smul]
      congr 1
      have h1 := hσ.sqC i
      calc S.psi i U = (((σ i : ℝ) : ℂ) * ((σ i : ℝ) : ℂ)) * S.psi i U := by rw [h1, one_mul]
        _ = _ := by ring
    hbiorth := fun i j => by
      rw [smul_apply, Submodule.coe_smul, map_smul, S.hbiorth i j, smul_eq_mul, smul_eq_mul]
      by_cases h : i = j
      · subst h
        rw [ite_eq_left rfl, mul_one, hσ.sqC]
      · rw [ite_eq_right h, mul_zero, mul_zero]
    hnorm_weak := by
      rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hσ.abs, one_mul]
      exact S.2.2.2.hnorm_weak
    hnorm_amp := by
      rw [hσ.amp, Complex.ofReal_one, one_smul]; exact S.2.2.2.hnorm_amp
    hnorm_frame1 := by
      rw [hσ.frame1, Complex.ofReal_one, one_smul]; exact S.2.2.2.hnorm_frame1
    hnorm_frame2 := by
      rw [hσ.frame2, Complex.ofReal_one, one_smul]; exact S.2.2.2.hnorm_frame2
    hnorm_fast := by
      rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hσ.abs, one_mul]
      exact S.2.2.2.hnorm_fast
    hphi_real := fun i => by
      rcases hσ.pm i with h | h
      · rw [h, Complex.ofReal_one, one_smul]; exact S.2.2.2.hphi_real i
      · intro x hx
        obtain ⟨h1, h2⟩ := S.2.2.2.hphi_real i x hx
        obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
        have f1 := mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩
        have f2 := mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩
        rw [h, Submodule.coe_smul]
        constructor
        · rw [Prod.smul_fst, ouRep_smul_of_mem D.ha _ f1 (smul_mem_formDomain D.ha _ f1) hx,
            Complex.im_ofReal_mul]
          exact mul_eq_zero_of_right _ h1
        · rw [Prod.smul_snd, ouRep_smul_of_mem D.ha _ f2 (smul_mem_formDomain D.ha _ f2) hx,
            Complex.im_ofReal_mul]
          exact mul_eq_zero_of_right _ h2
    heig_weak_neg := S.2.2.2.heig_weak_neg
    heig_pos := S.2.2.2.heig_pos
    resB := S.resB
    ωB := S.ωB
    θB := S.θB
    MB := S.MB
    hresB := S.hresB }⟩

variable (S : FiveModeData ν β a wPin D) {σ : ModeIdx → ℝ} (hσ : IsSign σ)

lemma flip_eig (i : ModeIdx) : (S.flip σ hσ).eig i = S.eig i := rfl
lemma flip_rad (i : ModeIdx) : (S.flip σ hσ).rad i = S.rad i := rfl
lemma flip_centralRad : (S.flip σ hσ).centralRad = S.centralRad := rfl

lemma flip_phi (i : ModeIdx) :
    ((S.flip σ hσ).phi i : H2Space a) = ((σ i : ℝ) : ℂ) • (S.phi i : H2Space a) := rfl

lemma flip_psi (i : ModeIdx) (U : H2Space a) :
    (S.flip σ hσ).psi i U = ((σ i : ℝ) : ℂ) * S.psi i U := rfl

lemma flip_projCentral : (S.flip σ hσ).projCentral = S.projCentral := rfl
lemma flip_projComp : (S.flip σ hσ).projComp = S.projComp := rfl
lemma flip_artOp : (S.flip σ hσ).artOp = S.artOp := rfl
lemma flip_augLinOp : (S.flip σ hσ).augLinOp = S.augLinOp := rfl
lemma flip_augSemigroup (t : ℝ) : (S.flip σ hσ).augSemigroup t = S.augSemigroup t := rfl
lemma flip_ellCLM : (S.flip σ hσ).ellCLM = S.ellCLM := rfl
lemma flip_resB : (S.flip σ hσ).resB = S.resB := rfl

lemma flip_rep (i : ModeIdx) {x : ℝ} (hx : 0 ≤ x) :
    ouRep D.ha ((S.flip σ hσ).phi i : H2Space a).1 x = ((σ i : ℝ) : ℂ) * ouRep D.ha (S.phi i : H2Space a).1 x ∧
      ouRep D.ha ((S.flip σ hσ).phi i : H2Space a).2 x =
        ((σ i : ℝ) : ℂ) * ouRep D.ha (S.phi i : H2Space a).2 x := by
  obtain ⟨p1, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have f1 := mem_formDomain_of_ouDomain D.ha ⟨_, p1⟩
  have f2 := mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩
  rw [flip_phi]
  exact ⟨ouRep_smul_of_mem D.ha _ f1 (smul_mem_formDomain D.ha _ f1) hx,
    ouRep_smul_of_mem D.ha _ f2 (smul_mem_formDomain D.ha _ f2) hx⟩

lemma flip_phiU (i : ModeIdx) (x : ℝ) : (S.flip σ hσ).phiU i x = σ i * S.phiU i x := by
  unfold phiU
  rw [(flip_rep S hσ i (abs_nonneg x)).1, Complex.re_ofReal_mul]

lemma flip_phiV (i : ModeIdx) (x : ℝ) : (S.flip σ hσ).phiV i x = σ i * S.phiV i x := by
  unfold phiV
  rw [(flip_rep S hσ i (abs_nonneg x)).2, Complex.re_ofReal_mul]

lemma flip_pinCoeff (i : ModeIdx) : (S.flip σ hσ).pinCoeff i = σ i * S.pinCoeff i := by
  unfold pinCoeff
  obtain ⟨-, p2⟩ := Submodule.mem_prod.mp (S.phi i).2
  have f2 := mem_formDomain_of_ouDomain D.ha ⟨_, p2⟩
  rw [flip_phi, R10.pinX_smul S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 _ f2, Complex.re_ofReal_mul]

lemma flip_chiU (i : ModeIdx) (x : ℝ) : (S.flip σ hσ).chiU i x = σ i * S.chiU i x := by
  unfold chiU
  rw [flip_phiU, flip_pinCoeff]; ring

lemma flip_chiV (i : ModeIdx) (x : ℝ) : (S.flip σ hσ).chiV i x = σ i * S.chiV i x := by
  unfold chiV
  rw [flip_phiV, flip_pinCoeff]; ring

lemma flip_psiFn (i : ModeIdx) (u v : ℝ → ℝ) : (S.flip σ hσ).psiFn i u v = σ i * S.psiFn i u v := by
  unfold psiFn
  rw [flip_psi, Complex.re_ofReal_mul]

lemma flip_kMode (i : ModeIdx) : (S.flip σ hσ).kMode i = σ i * S.kMode i := by
  unfold kMode
  rw [flip_pinCoeff, flip_eig]; ring

lemma flip_sigmaRow : (S.flip σ hσ).sigmaRow = S.sigmaRow := by
  refine ContinuousLinearMap.ext fun U => ?_
  show (((S.flip σ hσ).pinCoeff .weak : ℝ) : ℂ) * (S.flip σ hσ).psi .weak U +
      (((S.flip σ hσ).pinCoeff .amp : ℝ) : ℂ) * (S.flip σ hσ).psi .amp U =
    ((S.pinCoeff .weak : ℝ) : ℂ) * S.psi .weak U + ((S.pinCoeff .amp : ℝ) : ℂ) * S.psi .amp U
  rw [flip_pinCoeff, flip_pinCoeff, flip_psi, flip_psi]
  have h1 := hσ.sqC .weak
  have h2 := hσ.sqC .amp
  push_cast
  linear_combination ((S.pinCoeff .weak : ℝ) : ℂ) * S.psi .weak U * h1 +
    ((S.pinCoeff .amp : ℝ) : ℂ) * S.psi .amp U * h2

lemma flip_sigmaFn (u v : ℝ → ℝ) : (S.flip σ hσ).sigmaFn u v = S.sigmaFn u v := by
  unfold sigmaFn
  rw [flip_pinCoeff, flip_pinCoeff, flip_psiFn, flip_psiFn]
  linear_combination S.pinCoeff .weak * S.psiFn .weak u v * hσ.sq .weak +
    S.pinCoeff .amp * S.psiFn .amp u v * hσ.sq .amp

lemma flip_deltaG : (S.flip σ hσ).deltaG = S.deltaG := by
  unfold deltaG; rw [flip_sigmaFn]

lemma flip_PhiAug (j : ModeIdx) : (S.flip σ hσ).PhiAug j = ((σ j : ℝ) : ℂ) • S.PhiAug j := by
  unfold PhiAug
  rw [flip_phi, flip_kMode]
  refine Prod.ext ?_ ?_
  · show _ = ((σ j : ℝ) : ℂ) • ((S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a)
    push_cast
    module
  · show (((σ j * S.kMode j : ℝ)) : ℂ) = ((σ j : ℝ) : ℂ) * ((S.kMode j : ℝ) : ℂ)
    push_cast; ring

lemma flip_PsiAug (j : ModeIdx) (x : AugSpace a) :
    (S.flip σ hσ).PsiAug j x = ((σ j : ℝ) : ℂ) * S.PsiAug j x := rfl

lemma flip_Psi_smul_Phi (j : ModeIdx) (x : AugSpace a) :
    (S.flip σ hσ).PsiAug j x • (S.flip σ hσ).PhiAug j = S.PsiAug j x • S.PhiAug j := by
  rw [flip_PsiAug, flip_PhiAug, smul_smul]
  congr 1
  have h := hσ.sqC j
  linear_combination S.PsiAug j x * h

lemma flip_projUnstable : (S.flip σ hσ).projUnstable = S.projUnstable := by
  refine ContinuousLinearMap.ext fun x => ?_
  unfold projUnstable
  rw [sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun j _ => flip_Psi_smul_Phi S hσ j x

lemma flip_projStable : (S.flip σ hσ).projStable = S.projStable := by
  unfold projStable; rw [flip_projUnstable]

lemma flip_splitKernel (t : ℝ) (x : AugSpace a) : (S.flip σ hσ).splitKernel t x = S.splitKernel t x := by
  unfold splitKernel
  rw [flip_projStable]
  have e : ∀ j, (Real.exp ((S.flip σ hσ).eig j * t) : ℂ) • ((S.flip σ hσ).PsiAug j x • (S.flip σ hσ).PhiAug j) =
      (Real.exp (S.eig j * t) : ℂ) • (S.PsiAug j x • S.PhiAug j) := fun j => by rw [flip_Psi_smul_Phi]; rfl
  simp only [e]
  rfl

lemma flip_causalKernel (t : ℝ) (x : AugSpace a) : (S.flip σ hσ).causalKernel t x = S.causalKernel t x := by
  unfold causalKernel; rw [flip_projStable]; rfl

lemma flip_modeRedInv (j : ModeIdx) : (S.flip σ hσ).modeRedInv j = S.modeRedInv j := rfl

end FiveModeData

namespace ProfileFamily

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}

/-- The family with the weak and the fast column multiplied by signs `σ_i(β)`. -/
noncomputable def flip (PF : ProfileFamily ν wPin βmin) (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β)) :
    ProfileFamily ν wPin βmin :=
  ⟨PF.1, PF.2.1, PF.2.2.1, PF.2.2.2.1, fun β hβ => ⟨PF.coupled β hβ, (PF.five β hβ).flip (σ β) (hσ β)⟩⟩

variable (PF : ProfileFamily ν wPin βmin) {σ : ℝ → ModeIdx → ℝ} (hσ : ∀ β, IsSign (σ β))

lemma flip_coupled (β : ℝ) (hβ : βmin ≤ β) : (PF.flip σ hσ).coupled β hβ = PF.coupled β hβ := rfl
lemma flip_five (β : ℝ) (hβ : βmin ≤ β) :
    (PF.flip σ hσ).five β hβ = (PF.five β hβ).flip (σ β) (hσ β) := rfl

/-- Restriction of a family to larger parameters. -/
noncomputable def restrict (PF : ProfileFamily ν wPin βmin) {β₁ : ℝ} (h : βmin ≤ β₁) :
    ProfileFamily ν wPin β₁ :=
  ⟨lt_of_lt_of_le PF.1 h, PF.2.1, PF.2.2.1, PF.2.2.2.1, fun β hβ => PF.2.2.2.2 β (h.trans hβ)⟩

lemma restrict_five {β₁ : ℝ} (h : βmin ≤ β₁) (β : ℝ) (hβ : β₁ ≤ β) :
    (PF.restrict h).five β hβ = PF.five β (h.trans hβ) := rfl

end ProfileFamily

end ThermoBlowup.Dyn
