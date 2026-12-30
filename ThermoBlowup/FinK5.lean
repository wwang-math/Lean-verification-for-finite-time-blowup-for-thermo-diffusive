/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track K (Part 5): Sign-Flip Transfers, `canonEpsStar` Discharges for `Φ.PF`,
`ct17_norms_final`, and `central_impulse_moments_final`

Provides:
1. **General `SignFlip` invariance lemmas (`PF → PF.flip σ hσ`)** for every kernel, spectral,
   column, and qualitative hypothesis in `NEEDS.md` Table 1 and `FinStmt1.KernelWindow`.
2. **All `canonEpsStar`-window discharges for `Φ.PF`** (`Φ : FinalData ν wPin`):
   - `centralpinv4_theorem_final`, `centralpinv4_theorem_all_final`
   - `frozenallv4_eig_loc_final`, `frozenallv4_five_final`
   - `prelowv4_lambda2_asymp_final`, `centralspacev4_hot_final` (stated for `C.H = H`, NO `Hmax`!)
   - `prelowv4_circle_final_proved`
   - `profileHypH1_H9_final`, `qualHypQ_final`, `qualHypQ'_final`,
     `isMainsecBound_final`, `profileMainsecBounds_final`, `satisfies_hyp_final`
   - `originInputs_final`
3. **Non-kernel direct K3 consumers for `Φ.PF`**:
   - `filteredprepv6_pinned_final`, `filteredprepv6_pinned_exists_cut_final`
   - `filteredprepv6_columns_final`, `filteredprepv6_rawreserve_final`,
     `filteredprepv6_compatibility_final`
   - `fimiv7_P32_final` (stated for `C.H = H`, `K_need ≤ C.Kin`)
   - `uc8_trick_final`, `uc8_laplace_final`, `evo_origin_final`
4. **K4 parts**:
   - `ct17_norms_final : ct17_norms Φ.PF C`
   - `central_impulse_moments_final : central_impulse_moments Φ.PF C` (valid on all of `canonEpsStar`).
-/
import ThermoBlowup.FinStmt1
import ThermoBlowup.DynPF7

open Real Set Filter Topology MeasureTheory Metric Complex
open ThermoBlowup
open ThermoBlowup.Dyn
open ThermoBlowup.Dyn.PF
open ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.K

/-! ### Section 1: General `SignFlip` invariance lemmas (`PF → PF.flip σ hσ`) -/

section SignFlipInvariance

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
  (σ : ℝ → ModeIdx → ℝ) (hσ : ∀ β, IsSign (σ β))

lemma flip_augYNorm {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {τ : ModeIdx → ℝ} (hτ : IsSign τ) (M : ℝ) (out : AugSpace a) :
    (S.flip τ hτ).augYNorm M out = S.augYNorm M out := rfl

lemma flip_augYNormWithDeriv {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {τ : ModeIdx → ℝ} (hτ : IsSign τ) (M : ℝ) (out : AugSpace a) (kDeriv : ℂ) :
    (S.flip τ hτ).augYNormWithDeriv M out kDeriv = S.augYNormWithDeriv M out kDeriv := rfl

lemma flip_fieldKernelA {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {τ : ModeIdx → ℝ} (hτ : IsSign τ) (t : ℝ) (g : H2Space a) :
    (S.flip τ hτ).fieldKernelA t g = S.fieldKernelA t g := by
  unfold FiveModeData.fieldKernelA
  rw [S.flip_splitKernel]

lemma flip_splitKernel_smul {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (t : ℝ) (c : ℂ) (x : AugSpace a) :
    S.splitKernel t (c • x) = c • S.splitKernel t x := by
  unfold FiveModeData.splitKernel
  split_ifs
  · rw [map_smul, map_smul]
  · rw [smul_neg, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  · simp

lemma flip_augYNorm_sign {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    (M : ℝ) {s : ℝ} (hs : s = 1 ∨ s = -1) (out : AugSpace a)
    (hdom : R10.pairFormDomain D.ha out.1) :
    S.augYNorm M (((s : ℝ) : ℂ) • out) = S.augYNorm M out := by
  have habs : ‖((s : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  have h1 : S.augYNorm M (((s : ℝ) : ℂ) • out) ≤ S.augYNorm M out := by
    have h := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) ((s : ℝ) : ℂ) hdom
    rw [habs, one_mul] at h
    exact h
  have hsq : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul]; rcases hs with rfl | rfl <;> simp
  have hdom' : R10.pairFormDomain D.ha (((s : ℝ) : ℂ) • out).1 := hdom.smul _
  have h2 : S.augYNorm M out ≤ S.augYNorm M (((s : ℝ) : ℂ) • out) := by
    have h := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) ((s : ℝ) : ℂ) hdom'
    rw [habs, one_mul, smul_smul, hsq, one_smul] at h
    exact h
  exact le_antisymm h1 h2

lemma flip_centralpinv4_theorem {M : ℝ} (h : ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem PF M) :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem (PF.flip σ hσ) M := by
  obtain ⟨N, βstar, hβmin, hbd⟩ := h
  refine ⟨N, βstar, hβmin, fun β hβ hβs i hi => ?_⟩
  obtain ⟨hp, hy⟩ := hbd β hβ hβs i hi
  change |((PF.five β hβ).flip (σ β) (hσ β)).pinCoeff i| ≤ _ ∧
    y0FnNorm (refA ν β) (refP ν β) M (profEvalE ν β)
      (((PF.five β hβ).flip (σ β) (hσ β)).chiU i)
      (((PF.five β hβ).flip (σ β) (hσ β)).chiV i) ≤ _
  rw [FiveModeData.flip_pinCoeff, abs_mul, (hσ β).abs, one_mul]
  refine ⟨hp, ?_⟩
  have hU : ((PF.five β hβ).flip (σ β) (hσ β)).chiU i = fun x => σ β i * (PF.five β hβ).chiU i x :=
    funext fun x => (PF.five β hβ).flip_chiU (hσ β) i x
  have hV : ((PF.five β hβ).flip (σ β) (hσ β)).chiV i = fun x => σ β i * (PF.five β hβ).chiV i x :=
    funext fun x => (PF.five β hβ).flip_chiV (hσ β) i x
  rw [hU, hV, y0FnNorm_const_mul, (hσ β).abs, one_mul]
  exact hy

lemma flip_centralpinv4_theorem_all (h : ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem_all PF) :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem_all (PF.flip σ hσ) :=
  fun M hM => flip_centralpinv4_theorem PF σ hσ (h M hM)

lemma flip_frozenallv4_eig_loc (h : ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc PF) :
    ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc (PF.flip σ hσ) := h

lemma flip_frozenallv4_five (h : ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five PF) :
    ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five (PF.flip σ hσ) := h

lemma flip_frozenallv4_kernel (h : ThermoBlowup.Dyn.VIIB.Need.frozenallv4_kernel PF) :
    ThermoBlowup.Dyn.VIIB.Need.frozenallv4_kernel (PF.flip σ hσ) := by
  obtain ⟨N, βstar, hβmin, hbd⟩ := h
  refine ⟨N, βstar, hβmin, fun β hβ hβs g => ?_⟩
  have hfk : ∀ t, ((PF.five β hβ).flip (σ β) (hσ β)).fieldKernelA t g = (PF.five β hβ).fieldKernelA t g :=
    fun t => flip_fieldKernelA (PF.five β hβ) (hσ β) t g
  change IntegrableOn (fun t : ℝ => ‖((PF.five β hβ).flip (σ β) (hσ β)).fieldKernelA t g‖) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), ‖((PF.five β hβ).flip (σ β) (hσ β)).fieldKernelA t g‖) ≤ N.eval (refA ν β) * ‖g‖
  simp only [hfk]
  exact hbd β hβ hβs g

lemma flip_prelowv4_lambda2_asymp (h : ThermoBlowup.Dyn.VIIA.Need.prelowv4_lambda2_asymp PF) :
    ThermoBlowup.Dyn.VIIA.Need.prelowv4_lambda2_asymp (PF.flip σ hσ) := h

lemma flip_centralspacev4_hot {C : CutsData}
    (h : ThermoBlowup.Dyn.VIIA.Need.centralspacev4_hot PF C) :
    ThermoBlowup.Dyn.VIIA.Need.centralspacev4_hot (PF.flip σ hσ) C := by
  obtain ⟨N, β₀, hβmin, hbd⟩ := h
  refine ⟨N, β₀, hβmin, fun β hβ hβ0 i hi x hx => ?_⟩
  change (1 + x) ^ (-C.Jsp) * |((PF.five β hβ).flip (σ β) (hσ β)).chiU i x| ≤ _
  rw [FiveModeData.flip_chiU, abs_mul, (hσ β).abs, one_mul]
  exact hbd β hβ hβ0 i hi x hx

lemma flip_prelowv4_circle_final {C : CutsData} (h : prelowv4_circle_final PF C) :
    prelowv4_circle_final (PF.flip σ hσ) C := h

lemma flip_allpairv4_burning_kernel {C : CutsData}
    (h : ThermoBlowup.Dyn.V.Need.allpairv4_burning_kernel PF C) :
    ThermoBlowup.Dyn.V.Need.allpairv4_burning_kernel (PF.flip σ hσ) C := by
  obtain ⟨cKer, βKer, Nburn, Nord, hc, hβmin, hall⟩ := h
  refine ⟨cKer, βKer, Nburn, Nord, hc, hβmin, fun βs hβKer hβs => ?_⟩
  obtain ⟨Kburn, Kord, hnn, hburn, hord, mb, mo, hmeas⟩ := hall βs hβKer hβs
  refine ⟨Kburn, Kord, hnn, fun T r hr1 hr2 => ?_, fun T r hr1 hr2 => ?_,
    mb, mo, fun s₀ s₁ s r h1 h2 h3 h4 => ?_⟩
  · change (PF.five βs hβs).augYNorm C.M (((PF.five βs hβs).flip (σ βs) (hσ βs)).splitKernel T _) ≤ _
    rw [(PF.five βs hβs).flip_splitKernel (hσ βs)]
    exact hburn T r hr1 hr2
  · change (PF.five βs hβs).augYNorm C.M (((PF.five βs hβs).flip (σ βs) (hσ βs)).splitKernel T _) ≤ _
    rw [(PF.five βs hβs).flip_splitKernel (hσ βs)]
    exact hord T r hr1 hr2
  · have heq : (fun t => ((PF.flip σ hσ).five βs hβs).augYNorm C.M
        (((PF.flip σ hσ).five βs hβs).splitKernel (s - t)
          ((R10.toLpOU (refA ν βs) (fun x => (-(r t x) : ℂ)),
            R10.toLpOU (refA ν βs) (fun x => (ν⁻¹ * r t x : ℂ))), 0))) =
        fun t => (PF.five βs hβs).augYNorm C.M
          ((PF.five βs hβs).splitKernel (s - t)
            ((R10.toLpOU (refA ν βs) (fun x => (-(r t x) : ℂ)),
              R10.toLpOU (refA ν βs) (fun x => (ν⁻¹ * r t x : ℂ))), 0)) :=
      funext fun t => by
        change (PF.five βs hβs).augYNorm C.M (((PF.five βs hβs).flip (σ βs) (hσ βs)).splitKernel (s - t) _) = _
        rw [(PF.five βs hβs).flip_splitKernel (hσ βs)]
    rw [heq]
    exact hmeas s₀ s₁ s r h1 h2 h3 h4

lemma flip_allpairv4_kernel_final {C : CutsData} (h : allpairv4_kernel_final PF C) :
    allpairv4_kernel_final (PF.flip σ hσ) C := by
  obtain ⟨cKer, βKer, Nprep, Nburn, Nord, hc, hβmin, hall⟩ := h
  refine ⟨cKer, βKer, Nprep, Nburn, Nord, hc, hβmin, fun β hβ hβk => ?_⟩
  obtain ⟨KY, KX, KB, KO, hnn, hprep, hburn, hord, hdom, m1, m2, m3, m4, hmeas⟩ := hall β hβ hβk
  refine ⟨KY, KX, KB, KO, hnn, fun T gu gv h1 h2 h3 hfin => ?_, fun T r hr1 hr2 => ?_,
    fun T gu gv h1 h2 h3 => ?_, fun T src => ?_, m1, m2, m3, m4, fun s₀ s₁ s Gu Gv h1 h2 h3 h4 h5 => ?_⟩
  · change (PF.five β hβ).augYNorm C.M (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _) ≤ _ ∧
        ‖(((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _).1‖ ≤ _
    rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    exact hprep T gu gv h1 h2 h3 hfin
  · change (PF.five β hβ).augYNorm C.M (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _) +
        ‖(((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _).1‖ ≤ _
    rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    exact hburn T r hr1 hr2
  · change (PF.five β hβ).augYNorm C.M (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _) +
        ‖(((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _).1‖ ≤ _
    rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    exact hord T gu gv h1 h2 h3
  · change R10.pairFormDomain (PF.coupled β hβ).ha (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel T _).1
    rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    exact hdom T src
  · have heq1 : (fun t => ((PF.flip σ hσ).five β hβ).augYNorm C.M
        (((PF.flip σ hσ).five β hβ).splitKernel (s - t)
          ((R10.toLpOU (refA ν β) (fun x => (Gu t x : ℂ)),
            R10.toLpOU (refA ν β) (fun x => (Gv t x : ℂ))), 0))) =
        fun t => (PF.five β hβ).augYNorm C.M
          ((PF.five β hβ).splitKernel (s - t)
            ((R10.toLpOU (refA ν β) (fun x => (Gu t x : ℂ)),
              R10.toLpOU (refA ν β) (fun x => (Gv t x : ℂ))), 0)) :=
      funext fun t => by
        change (PF.five β hβ).augYNorm C.M (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel (s - t) _) = _
        rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    have heq2 : (fun t => ‖(((PF.flip σ hσ).five β hβ).splitKernel (s - t)
          ((R10.toLpOU (refA ν β) (fun x => (Gu t x : ℂ)),
            R10.toLpOU (refA ν β) (fun x => (Gv t x : ℂ))), 0)).1‖) =
        fun t => ‖((PF.five β hβ).splitKernel (s - t)
            ((R10.toLpOU (refA ν β) (fun x => (Gu t x : ℂ)),
              R10.toLpOU (refA ν β) (fun x => (Gv t x : ℂ))), 0)).1‖ :=
      funext fun t => by
        change ‖(((PF.five β hβ).flip (σ β) (hσ β)).splitKernel (s - t) _).1‖ = _
        rw [(PF.five β hβ).flip_splitKernel (hσ β)]
    rw [heq1, heq2]
    exact hmeas s₀ s₁ s Gu Gv h1 h2 h3 h4 h5

lemma flip_artificialv4_fullkernel_final {C : CutsData} (h : artificialv4_fullkernel_final PF C) :
    artificialv4_fullkernel_final (PF.flip σ hσ) C := h

lemma flip_artificialv4_opnorm_kernel {C : CutsData}
    (h : ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel PF C) :
    ThermoBlowup.Dyn.VIIA.Need.artificialv4_opnorm_kernel (PF.flip σ hσ) C := by
  obtain ⟨σk, β₀, NqFam, hσk, hβmin, hall⟩ := h
  refine ⟨σk, β₀, NqFam, hσk, hβmin, fun β hβ hβ0 => ?_⟩
  obtain ⟨kY, kX, hnn, hmom, hbd⟩ := hall β hβ hβ0
  refine ⟨kY, kX, hnn, hmom, fun τ g gu gv h1 h2 hfin h3 h4 => ?_⟩
  change (PF.five β hβ).augYNorm C.M (((PF.five β hβ).flip (σ β) (hσ β)).splitKernel τ (g, 0)) ≤ _ ∧
      ‖(((PF.five β hβ).flip (σ β) (hσ β)).splitKernel τ (g, 0)).1‖ ≤ _
  rw [(PF.five β hβ).flip_splitKernel (hσ β)]
  exact hbd τ g gu gv h1 h2 hfin h3 h4

lemma flip_artificialv4_fullkernel_VIIB {C : CutsData}
    (h : ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel PF C) :
    ThermoBlowup.Dyn.VIIB.Need.artificialv4_fullkernel (PF.flip σ hσ) C := by
  intro hν1 hν2
  obtain ⟨c, b, N, βstar, hc, hb, hβmin, hall⟩ := h hν1 hν2
  refine ⟨c, b, N, βstar, hc, hb, hβmin, fun β hβ hβs => ?_⟩
  have h1 := hall β hβ hβs
  have hsk : ((PF.flip σ hσ).five β hβ).splitKernel = (PF.five β hβ).splitKernel :=
    funext fun t => funext fun x => (PF.five β hβ).flip_splitKernel (hσ β) t x
  have hfk : ((PF.flip σ hσ).five β hβ).fieldKernelA = (PF.five β hβ).fieldKernelA :=
    funext fun t => funext fun g => flip_fieldKernelA (PF.five β hβ) (hσ β) t g
  dsimp only at h1 ⊢
  rw [hsk, hfk]
  exact h1

lemma flip_QualHypQ {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a wPin D)
    {τ : ModeIdx → ℝ} (hτ : IsSign τ) {j : ModeIdx} (h : QualHypQ S j) :
    QualHypQ (S.flip τ hτ) j := by
  obtain ⟨Cφ, hCφ⟩ := h
  refine ⟨Cφ, fun x hx => ?_⟩
  have hU : (S.flip τ hτ).phiU j = fun y => τ j * S.phiU j y :=
    funext fun y => S.flip_phiU hτ j y
  have hV : (S.flip τ hτ).phiV j = fun y => τ j * S.phiV j y :=
    funext fun y => S.flip_phiV hτ j y
  rw [hU, hV, deriv_const_mul_field, deriv_const_mul_field]
  simp only [abs_mul, hτ.abs, one_mul]
  exact hCφ x hx

lemma flip_qualHypQ_family
    (h : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β → ∀ j : ModeIdx, QualHypQ (PF.five β hβ) j) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β → ∀ j : ModeIdx, QualHypQ ((PF.flip σ hσ).five β hβ) j := by
  obtain ⟨βstar, hβ, hQ⟩ := h
  exact ⟨βstar, hβ, fun β hβm hβs j => flip_QualHypQ (PF.five β hβm) (hσ β) (hQ β hβm hβs j)⟩

lemma flip_qualHypQ'_family
    (h : ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β → QualHypQ' (PF.coupled β hβ)) :
    ∃ βstar : ℝ, βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β → QualHypQ' ((PF.flip σ hσ).coupled β hβ) := h

lemma flip_IsMainsecBound {C : CutsData} {Ncent : PosPoly} {βcent : ℝ}
    (h : IsMainsecBound PF C Ncent βcent) :
    IsMainsecBound (PF.flip σ hσ) C Ncent βcent := by
  refine ⟨h.1, fun β hβ hβc => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, hcen, hfast⟩ := h.2 β hβ hβc
  refine ⟨h1, h2, h3, h4, h5, h6, fun i hi => ?_, ?_⟩
  · change refP ν β * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        (((PF.five β hβ).flip (σ β) (hσ β)).chiU i)
        (((PF.five β hβ).flip (σ β) (hσ β)).chiV i) ≤ _ ∧
      refP ν β * |((PF.five β hβ).flip (σ β) (hσ β)).pinCoeff i| ≤ _
    have hU : ((PF.five β hβ).flip (σ β) (hσ β)).chiU i = fun x => σ β i * (PF.five β hβ).chiU i x :=
      funext fun x => (PF.five β hβ).flip_chiU (hσ β) i x
    have hV : ((PF.five β hβ).flip (σ β) (hσ β)).chiV i = fun x => σ β i * (PF.five β hβ).chiV i x :=
      funext fun x => (PF.five β hβ).flip_chiV (hσ β) i x
    rw [hU, hV, y0FnNorm_const_mul, FiveModeData.flip_pinCoeff, abs_mul, (hσ β).abs, one_mul, one_mul]
    exact hcen i hi
  · change 8 * y0FnNorm (refA ν β) (refP ν β) C.M (profEvalE ν β)
        (((PF.five β hβ).flip (σ β) (hσ β)).chiU .fast)
        (((PF.five β hβ).flip (σ β) (hσ β)).chiV .fast) ≤ _
    have hU : ((PF.five β hβ).flip (σ β) (hσ β)).chiU .fast = fun x => σ β .fast * (PF.five β hβ).chiU .fast x :=
      funext fun x => (PF.five β hβ).flip_chiU (hσ β) .fast x
    have hV : ((PF.five β hβ).flip (σ β) (hσ β)).chiV .fast = fun x => σ β .fast * (PF.five β hβ).chiV .fast x :=
      funext fun x => (PF.five β hβ).flip_chiV (hσ β) .fast x
    rw [hU, hV, y0FnNorm_const_mul, (hσ β).abs, one_mul]
    exact hfast

lemma flip_ProfileMainsecBounds {C : CutsData} (h : ProfileMainsecBounds PF C) :
    ProfileMainsecBounds (PF.flip σ hσ) C := by
  obtain ⟨Ncent, βcent, hM⟩ := h
  exact ⟨Ncent, βcent, flip_IsMainsecBound PF σ hσ hM⟩

lemma flip_satisfies_hyp_family {C : CutsData}
    (h : (∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh ∧
        (∀ j : ModeIdx, QualHypQ (PF.five β hβ) j) ∧
        QualHypQ' (PF.coupled β hβ)) ∧
      ProfileMainsecBounds PF C) :
    (∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ βmin ≤ βstar ∧
      ∀ β (hβ : βmin ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh ∧
        (∀ j : ModeIdx, QualHypQ ((PF.flip σ hσ).five β hβ) j) ∧
        QualHypQ' ((PF.flip σ hσ).coupled β hβ)) ∧
    ProfileMainsecBounds (PF.flip σ hσ) C := by
  obtain ⟨⟨Np, ch, Cf, cf, ηh, βstar, hch, hCf, hcf, hβ, hall⟩, hMain⟩ := h
  refine ⟨⟨Np, ch, Cf, cf, ηh, βstar, hch, hCf, hcf, hβ, fun β hβm hβs => ?_⟩,
    flip_ProfileMainsecBounds PF σ hσ hMain⟩
  obtain ⟨hH, hQ, hQ'⟩ := hall β hβm hβs
  exact ⟨hH, fun j => flip_QualHypQ (PF.five β hβm) (hσ β) (hQ j), hQ'⟩

lemma flip_ct17_norms {C : CutsData} (h : ct17_norms PF C) :
    ct17_norms (PF.flip σ hσ) C := h

end SignFlipInvariance

/-! ### Section 2: `canonEpsStar`-window discharges for `Φ.PF` (`NEEDS.md` Table 1) -/

section CanonEpsStarDischarges

variable {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)

theorem centralpinv4_theorem_final (M : ℝ) :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem Φ.PF M :=
  flip_centralpinv4_theorem Φ.base Φ.σ Φ.hσ
    (canonPF_centralpinv4_theorem Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin M)

theorem centralpinv4_theorem_all_final :
    ThermoBlowup.Dyn.VI.Need.centralpinv4_theorem_all Φ.PF :=
  flip_centralpinv4_theorem_all Φ.base Φ.σ Φ.hσ
    (canonPF_centralpinv4_theorem_all_VI3 Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

theorem frozenallv4_eig_loc_final :
    ThermoBlowup.Dyn.VIIA.Need.frozenallv4_eig_loc Φ.PF :=
  flip_frozenallv4_eig_loc Φ.base Φ.σ Φ.hσ
    (canonPF_frozenallv4_eig_loc Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

theorem frozenallv4_five_final :
    ThermoBlowup.Dyn.VIIB.Need.frozenallv4_five Φ.PF :=
  flip_frozenallv4_five Φ.base Φ.σ Φ.hσ
    (canonPF_frozenallv4_five Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

theorem prelowv4_lambda2_asymp_final :
    ThermoBlowup.Dyn.VIIA.Need.prelowv4_lambda2_asymp Φ.PF :=
  flip_prelowv4_lambda2_asymp Φ.base Φ.σ Φ.hσ
    (canonPF_prelowv4_lambda2_asymp_VIIA4 Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

/-- **`VIIA.Need.centralspacev4_hot` for `Φ.PF`** parameterized by `C.H = H` and a lower bound
`K_need ≤ C.Kin` (no `C.H ≤ Hmax` upper bound; `ROUND12_OVERVIEW.md` §3, `NEEDS.md` Table 1). -/
theorem centralspacev4_hot_final {H : ℝ} (hH : 6 ≤ H) :
    ∃ K_need : ℝ, 20 ≤ K_need ∧
      ∀ C : CutsData, C.H = H → K_need ≤ C.Kin →
        ThermoBlowup.Dyn.VIIA.Need.centralspacev4_hot Φ.PF C := by
  obtain ⟨K_need, hK20, hhot⟩ :=
    canonPF_centralspacev4_hot_of_large_Kin Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin hH
  exact ⟨K_need, hK20, fun C hCH hKin =>
    flip_centralspacev4_hot Φ.base Φ.σ Φ.hσ (hhot C hCH.le hKin)⟩

/-- **Repaired `prelowv4_circle_final` for `Φ.PF`** (valid on all of `canonEpsStar`). -/
theorem prelowv4_circle_final_proved (C : CutsData) :
    prelowv4_circle_final Φ.PF C := by
  refine flip_prelowv4_circle_final Φ.base Φ.σ Φ.hσ ?_
  obtain ⟨ε, N₀, β₀, hε, hε4, hβ, hall⟩ :=
    canonPF_prelowv4_circle_bounds_of_isPrepFinite Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin C
  refine ⟨ε, N₀, β₀, hε, hε4, hβ, fun β hβm hβ0 j hj => ?_⟩
  obtain ⟨hs, hζ⟩ := hall β hβm hβ0 j hj
  exact ⟨hs, fun ζ hζm => ⟨(hζ ζ hζm).1,
    fun g gu gv _ _ hfin h1 h2 => (hζ ζ hζm).2 g gu gv h1 h2 hfin⟩⟩

/-- Standing profile hypotheses `(H1)–(H9)` for `Φ.PF`. -/
theorem profileHypH1_H9_final (C : CutsData) :
    ∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ Φ.β₁ ≤ βstar ∧
      ∀ β ≥ βstar, ProfileHypH1_H9 ν β C Np ch Cf cf ηh := by
  obtain ⟨Np, ch, Cf, cf, ηh, βH, hch, hCf, hcf, _, hH⟩ := canonPF'_profileHypH1_H9 C
  exact ⟨Np, ch, Cf, cf, ηh, max Φ.β₁ βH, hch, hCf, hcf, le_max_left _ _,
    fun β hβ => hH ν ⟨Φ.hν1, Φ.hν2.le⟩ β
      (max_le (Φ.hβ₁.trans ((le_max_left _ _).trans hβ)) ((le_max_right _ _).trans hβ))⟩

/-- Qualitative hypothesis `(Q)` for all five modes of `Φ.PF`. -/
theorem qualHypQ_final :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        ∀ j : ModeIdx, QualHypQ (Φ.PF.five β hβ) j :=
  flip_qualHypQ_family Φ.base Φ.σ Φ.hσ
    (canonPF_qualHypQ Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

/-- Qualitative hypothesis `(Q')` for `Φ.PF`. -/
theorem qualHypQ'_final :
    ∃ βstar : ℝ, Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        QualHypQ' (Φ.PF.coupled β hβ) :=
  flip_qualHypQ'_family Φ.base Φ.σ Φ.hσ
    (canonPF_qualHypQ' Φ.hL1 Φ.hL2 Φ.hwPin Φ.hβ₁ Φ.hpin)

theorem isMainsecBound_final (C : CutsData) :
    ∃ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound Φ.PF C Ncent βcent := by
  obtain ⟨Ncent, βcent, hM⟩ := canonPF_isMainsecBound Φ.hL1 Φ.hL2 Φ.hwPin C Φ.hβ₁ Φ.hpin
  exact ⟨Ncent, βcent, flip_IsMainsecBound Φ.base Φ.σ Φ.hσ hM⟩

theorem profileMainsecBounds_final (C : CutsData) :
    ProfileMainsecBounds Φ.PF C :=
  flip_ProfileMainsecBounds Φ.base Φ.σ Φ.hσ
    (canonPF_profileMainsecBounds Φ.hL1 Φ.hL2 Φ.hwPin C Φ.hβ₁ Φ.hpin)

/-- Complete standing-hypothesis package (`(H1)–(H9)`, `(Q)` for all 5 modes, `(Q')`, and
`ProfileMainsecBounds`) for `Φ.PF`. -/
theorem satisfies_hyp_final (C : CutsData) :
    (∃ (Np : PosPoly) (ch Cf cf ηh βstar : ℝ),
      0 < ch ∧ 0 < Cf ∧ 0 < cf ∧ Φ.β₁ ≤ βstar ∧
      ∀ β (hβ : Φ.β₁ ≤ β), βstar ≤ β →
        ProfileHypH1_H9 ν β C Np ch Cf cf ηh ∧
        (∀ j : ModeIdx, QualHypQ (Φ.PF.five β hβ) j) ∧
        QualHypQ' (Φ.PF.coupled β hβ)) ∧
    ProfileMainsecBounds Φ.PF C :=
  flip_satisfies_hyp_family Φ.base Φ.σ Φ.hσ
    (canonPF_satisfies_hyp_of_framePin_ne_zero Φ.hL1 Φ.hL2 Φ.hwPin C Φ.hβ₁ Φ.hpin)

theorem originInputs_final :
    ThermoBlowup.Dyn.VIIC.Need.OriginInputs ν Φ.β₁ :=
  canonPF_originInputs ν Φ.β₁

/-! ### Section 3: Non-kernel direct K3 consumers for `Φ.PF` -/

theorem filteredprepv6_pinned_final (C : CutsData) :
    ThermoBlowup.Dyn.VI.filteredprepv6_pinned_statement'' Φ.PF C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_pinned_of Φ.PF C (centralpinv4_theorem_all_final Φ)

theorem filteredprepv6_pinned_exists_cut_final (H : ℝ) :
    ∃ K₀ : ℝ, ∀ C : CutsData, C.H = H → K₀ ≤ C.Kin →
      filteredprepv6_pinned_statement' Φ.PF C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_pinned_exists_cut Φ.PF (centralpinv4_theorem_all_final Φ) H

theorem filteredprepv6_columns_final (C : CutsData) :
    filteredprepv6_columns_statement' Φ.PF C :=
  ThermoBlowup.Dyn.VI.filteredprepv6_columns_of Φ.PF C (centralpinv4_theorem_final Φ C.M)

theorem filteredprepv6_rawreserve_final (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    filteredprepv6_rawreserve_statement' Φ.PF ρ C χ :=
  ThermoBlowup.Dyn.VI.filteredprepv6_rawreserve_of Φ.PF ρ C χ

theorem filteredprepv6_compatibility_final (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    ThermoBlowup.Dyn.VI.filteredprepv6_compatibility_statement'' Φ.PF ρ C χ :=
  ThermoBlowup.Dyn.VI.filteredprepv6_compatibility_of Φ.PF ρ C χ (centralpinv4_theorem_final Φ C.M)

theorem fimiv7_P32_final {H : ℝ} (hH : 6 ≤ H) :
    ∃ K_need : ℝ, 20 ≤ K_need ∧
      ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ), C.H = H → K_need ≤ C.Kin →
        fimiv7_P32_statement' Φ.PF ρ C χ := by
  obtain ⟨K_need, hK20, hhot⟩ := centralspacev4_hot_final Φ hH
  exact ⟨K_need, hK20, fun ρ C χ hCH hKin =>
    ThermoBlowup.Dyn.VIIA.fimiv7_P32_of Φ.PF ρ C χ
      (filteredprepv6_rawreserve_final Φ ρ C χ)
      (filteredprepv6_columns_final Φ C)
      (hhot C hCH hKin)⟩

theorem uc8_trick_final :
    uc8_trick_statement' Φ.PF :=
  ThermoBlowup.Dyn.VIIB.uc8_trick_of Φ.PF (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)

theorem uc8_laplace_final :
    uc8_laplace_statement' Φ.PF :=
  ThermoBlowup.Dyn.VIIB.uc8_laplace_of Φ.PF (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)

theorem evo_origin_final (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    evo_origin_statement' Φ.PF ρ C χ :=
  ThermoBlowup.Dyn.VIIC.evo_origin_of Φ.PF ρ C χ (originInputs_final Φ)

/-! ### Section 4: K4 Part 1 (`ct17_norms_final`) and Central Impulse Moments (`central_impulse_moments_final`) -/

/-- **K4 Part 1 (`ct17_norms` for `Φ.PF`)**: `‖(-F_a, 1)‖_𝒴 ≤ N P`, `‖F_a‖_{X²} ≤ N √P`,
`‖F_a‖_{Y₀} ≤ N P`. Valid on all of `canonEpsStar`. -/
theorem ct17_norms_final (C : CutsData) :
    ct17_norms Φ.PF C := by
  obtain ⟨Ncol, βcol, hβcol_ge, hcol⟩ := filteredprepv6_columns_final Φ C
  obtain ⟨NFa, βFa, _, hFa_X2⟩ := canon_norm_Fa_le_sqrtP
  obtain ⟨βell, _, hell⟩ := ThermoBlowup.Dyn.VIIA.refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  let N : PosPoly := (Ncol.add NFa).add (PosPoly.const 2 two_pos)
  let βstar : ℝ := max (max βcol βFa) (max βell βB)
  refine ⟨N, βstar, le_trans hβcol_ge (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun β hβ hβs => ?_⟩
  have hβcol' : βcol ≤ β := le_trans (le_max_left _ _) ((le_max_left _ _).trans hβs)
  have hβFa' : βFa ≤ β := le_trans (le_max_right _ _) ((le_max_left _ _).trans hβs)
  have hβell' : βell ≤ β := le_trans (le_max_left _ _) ((le_max_right _ _).trans hβs)
  have hβB' : βB ≤ β := le_trans (le_max_right _ _) ((le_max_right _ _).trans hβs)
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  let Fa := refColAt ν β a
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν hνI
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hFa_y0fn : y0FnNorm a P C.M (profEvalE ν β) (refFaU ν β) (refFaV ν β) ≤ Ncol.eval a * P :=
    (hcol β hβ hβcol').2.2.2
  have hFa_ell_pair := hell S hβell'
  have hFa_y0 : R10.y0Norm D.ha D.prof P C.M Fa ≤ Ncol.eval a * P :=
    ThermoBlowup.Dyn.VIIA.refColAt_y0Norm_le_of S C hFa_y0fn hFa_ell_pair.1
  have hFa_norm : ‖Fa‖ ≤ NFa.eval a * √P := by
    have hFa_eq : Actual.Fa canonK canonK' ν β = Fa := (refColAt_eq_canonFa ν β).symm
    have h1 := hFa_X2 β hβFa' ν hνI
    rwa [hFa_eq] at h1
  have hN_eval : N.eval a = Ncol.eval a + NFa.eval a + 2 := by
    dsimp only [N]; rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_const]
  have hNcol_le : Ncol.eval a ≤ N.eval a := by
    rw [hN_eval]; linarith [NFa.eval_nonneg ha0.le]
  have hNFa_le : NFa.eval a ≤ N.eval a := by
    rw [hN_eval]; linarith [Ncol.eval_nonneg ha0.le]
  have haug : S.augYNorm C.M (-Fa, 1) ≤ N.eval a * P := by
    unfold FiveModeData.augYNorm R10.y0C2Norm
    dsimp only
    have hneg_y0 : R10.y0Norm D.ha D.prof P C.M (-Fa) ≤ R10.y0Norm D.ha D.prof P C.M Fa := by
      have hfd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
      have hsm := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := C.M) hP0 (-1 : ℂ) hfd
      simpa [norm_neg, norm_one] using hsm
    have hell_neg : (P : ℂ) * S.ellCLM (-Fa) = -(P : ℂ) := by
      rw [map_neg, hFa_ell_pair.2.2.2]; ring
    rw [hell_neg, norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
    have hNFa_nn : 0 ≤ NFa.eval a := NFa.eval_nonneg ha0.le
    rw [hN_eval]
    nlinarith only [hneg_y0, hFa_y0, hP1, hNFa_nn]
  exact ⟨haug,
    hFa_norm.trans (mul_le_mul_of_nonneg_right hNFa_le (Real.sqrt_nonneg _)),
    hFa_y0fn.trans (mul_le_mul_of_nonneg_right hNcol_le hP0.le)⟩

/-- Exact closed-form formula for `S.splitKernel u ((S.phi i : H2Space a), 0)` on central modes
`i ∈ centralModes` (self-contained copy of `DynVIIA5.fimiv7_Farow_central_splitKernel`). -/
private lemma central_splitKernel_formula {β a : ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hcent_eig : ∀ i ∈ centralModes,
      let ki : ℂ := ((refP ν β * S.pinCoeff i / (refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ SemigroupReal.augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec)
    (hPsi_formula : ∀ j ∈ unstableModes, ∀ W k,
      S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a))
    {i : ModeIdx} (hi : i ∈ centralModes) (u : ℝ) :
    let P := refP ν β
    let Fa := refColAt ν β a
    let ki : ℂ := ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ)
    let vec : AugSpace a := ((S.phi i : H2Space a) - ki • Fa, ki)
    S.splitKernel u ((S.phi i : H2Space a), 0) =
      if 0 < u then
        ((Real.exp (-(a * u)) : ℝ) : ℂ) • vec + (ki * (Real.exp (-(P * u)) : ℂ)) • (Fa, (-1 : ℂ))
      else 0 := by
  intro P Fa ki vec
  have hDense : Dense (SemigroupReal.augDom D.ha : Set (AugSpace a)) :=
    SemigroupReal.dense_prod_submodule (SemigroupReal.coupledDomain_dense D.ha) dense_univ
  have hPsi_phi : ∀ j ∈ unstableModes, S.PsiAug j ((S.phi i : H2Space a), 0) = 0 := fun j hj => by
    rw [hPsi_formula j hj, zero_mul, add_zero]
    have hne : j ≠ i := by fin_cases hj <;> fin_cases hi <;> decide
    have := S.hbiorth j i; simp [hne] at this; exact this
  have hsplit_vec : (((S.phi i : H2Space a), (0 : ℂ)) : AugSpace a) = vec + ki • (Fa, (-1 : ℂ)) := by
    refine Prod.ext ?_ ?_
    · dsimp only [vec]; simp
    · dsimp only [vec]; simp
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte]
    unfold FiveModeData.splitKernel
    simp only [hu, ↓reduceIte]
    have hPs_phi : S.projStable ((S.phi i : H2Space a), 0) = ((S.phi i : H2Space a), 0) := by
      have hPu : S.projUnstable ((S.phi i : H2Space a), 0) = 0 := by
        unfold FiveModeData.projUnstable
        rw [sum_apply]
        exact Finset.sum_eq_zero fun j hj => by
          rw [ContinuousLinearMap.smulRight_apply, hPsi_phi j hj, zero_smul]
      show ((S.phi i : H2Space a), 0) - S.projUnstable ((S.phi i : H2Space a), 0) = _
      rw [hPu, sub_zero]
    obtain ⟨hdomV, hV_eig⟩ := hcent_eig i hi
    obtain ⟨hdomF, hF_eig⟩ := hFa_eig
    have hsemV : S.augSemigroup u vec = ((Real.exp (-(a * u)) : ℝ) : ℂ) • vec := by
      have h := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense ⟨vec, hdomV⟩ hu.le
        (by show S.augLinOp ⟨vec, hdomV⟩ = ((-a : ℝ) : ℂ) • vec; rw [Complex.ofReal_neg]; exact hV_eig)
      rw [neg_mul] at h
      rw [← Complex.coe_algebraMap, algebraMap_smul]; exact h
    have hsemF : S.augSemigroup u (-Fa, (1 : ℂ)) = Real.exp (-(P * u)) • (-Fa, (1 : ℂ)) := by
      have h := SemigroupReal.semigroup_eigen_of_sectorial S.hresB hDense ⟨(-Fa, 1), hdomF⟩ hu.le
        (by show S.augLinOp ⟨(-Fa, 1), hdomF⟩ = ((-P : ℝ) : ℂ) • (-Fa, (1 : ℂ)); rw [Complex.ofReal_neg]; exact hF_eig)
      rw [neg_mul] at h; exact h
    have hpair_neg : (Fa, (-1 : ℂ)) = -((-Fa, (1 : ℂ)) : AugSpace a) := by ext <;> simp
    rw [hPs_phi, hsplit_vec, map_add, map_smul, hpair_neg, map_neg, hsemV, hsemF]
    congr 1
    rw [← smul_neg, ← hpair_neg, ← algebraMap_smul ℂ (Real.exp (-(P * u))), Complex.coe_algebraMap, smul_smul]
  · simp only [hu, ↓reduceIte]
    unfold FiveModeData.splitKernel
    simp only [hu, ↓reduceIte]
    split_ifs with hlt
    · rw [Finset.sum_eq_zero fun j hj => by rw [hPsi_phi j hj, zero_smul, smul_zero], neg_zero]
    · rfl

/-- Elementary integral bound `∫_{t > 0} t^q e^{-κ t} dt ≤ q! * 2^{q+1} / κ^{q+1}` for `κ > 0`. -/
private lemma integral_pow_mul_exp_neg_Ioi_le {κ : ℝ} (hκ : 0 < κ) (q : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (-(κ * t))) (Ioi 0) volume ∧
    (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(κ * t))) ≤
      (q.factorial : ℝ) * (2 : ℝ) ^ (q + 1) / κ ^ (q + 1) := by
  have hint := Wave2.integrableOn_pow_mul_exp_neg_Ioi hκ q
  refine ⟨hint, ?_⟩
  have hdom_int : IntegrableOn (fun t : ℝ =>
      ((q.factorial : ℝ) / (κ / 2) ^ q) * Real.exp (-((κ / 2) * t))) (Ioi 0) volume :=
    (Wave2.exp_neg_mul_integrableOn_Ioi (by linarith : 0 < κ / 2)).const_mul _
  have hle : (∫ t in Ioi (0 : ℝ), t ^ q * Real.exp (-(κ * t))) ≤
      ∫ t in Ioi (0 : ℝ), ((q.factorial : ℝ) / (κ / 2) ^ q) * Real.exp (-((κ / 2) * t)) := by
    refine setIntegral_mono_ae_restrict hint hdom_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := le_of_lt (mem_Ioi.mp ht)
    have h1 := pow_exp_le_factorial ht0 (by linarith : 0 < κ / 2) q
    have hexp : Real.exp (-(κ * t)) = Real.exp (-((κ / 2) * t)) * Real.exp (-((κ / 2) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  refine hle.trans_eq ?_
  rw [integral_const_mul]
  have hexp_int : (∫ t in Ioi (0 : ℝ), Real.exp (-((κ / 2) * t))) = 2 / κ := by
    have hcongr : (fun t : ℝ => Real.exp (-((κ / 2) * t))) = fun t : ℝ => Real.exp (-(κ / 2) * t) := by
      funext t; rw [neg_mul]
    rw [hcongr, integral_exp_mul_Ioi (by linarith : -(κ / 2) < 0) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hκ.ne']
  rw [hexp_int]
  rw [div_pow, pow_succ, pow_succ]
  field_simp [hκ.ne']

/-- Continuity of `t ↦ S.augYNorm M (f t)` along a continuous 2-parameter combination of
`pairFormDomain` vectors `v₁, v₂`. -/
private lemma continuous_augYNorm_two_comb {β a : ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (M : ℝ)
    {v₁ v₂ : AugSpace a} (hv₁ : R10.pairFormDomain D.ha v₁.1) (hv₂ : R10.pairFormDomain D.ha v₂.1)
    {c₁ c₂ : ℝ → ℂ} (hc₁ : Continuous c₁) (hc₂ : Continuous c₂) :
    Continuous (fun t : ℝ => S.augYNorm M (c₁ t • v₁ + c₂ t • v₂)) := by
  let L : ℝ := S.augYNorm M v₁ + S.augYNorm M v₂ + 1
  have hL0 : 0 < L := by
    have h1 := R10.y0C2Norm_nonneg D.ha D.prof (refP ν β) M (v₁.1, v₁.2, (refP ν β : ℂ) * S.ellCLM v₁.1)
    have h2 := R10.y0C2Norm_nonneg D.ha D.prof (refP ν β) M (v₂.1, v₂.2, (refP ν β : ℂ) * S.ellCLM v₂.1)
    change 0 ≤ S.augYNorm M v₁ at h1
    change 0 ≤ S.augYNorm M v₂ at h2
    linarith
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuous_iff.mp hc₁ t₀ (ε / (2 * L)) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.continuous_iff.mp hc₂ t₀ (ε / (2 * L)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht => ?_⟩
  have ht1 := h1 t (lt_of_lt_of_le ht (min_le_left _ _))
  have ht2 := h2 t (lt_of_lt_of_le ht (min_le_right _ _))
  rw [dist_eq_norm] at ht1 ht2
  let x := c₁ t • v₁ + c₂ t • v₂
  let y := c₁ t₀ • v₁ + c₂ t₀ • v₂
  have hx_fd : R10.pairFormDomain D.ha x.1 := (hv₁.smul _).add (hv₂.smul _)
  have hy_fd : R10.pairFormDomain D.ha y.1 := (hv₁.smul _).add (hv₂.smul _)
  have hxy_eq : x - y = (c₁ t - c₁ t₀) • v₁ + (c₂ t - c₂ t₀) • v₂ := by
    dsimp only [x, y]; rw [sub_smul, sub_smul]; abel
  have hyx_eq : y - x = (c₁ t₀ - c₁ t) • v₁ + (c₂ t₀ - c₂ t) • v₂ := by
    dsimp only [x, y]; rw [sub_smul, sub_smul]; abel
  have hdiff_le : ∀ (z₁ z₂ : AugSpace a), R10.pairFormDomain D.ha z₁.1 →
      R10.pairFormDomain D.ha z₂.1 →
      S.augYNorm M z₁ - S.augYNorm M z₂ ≤ S.augYNorm M (z₁ - z₂) := fun z₁ z₂ hz₁ hz₂ => by
    have hsplit : z₁ = (z₁ - z₂) + z₂ := (sub_add_cancel z₁ z₂).symm
    have hsub_fd : R10.pairFormDomain D.ha (z₁ - z₂).1 := hz₁.sub hz₂
    have hadd := ThermoBlowup.Dyn.VIIB.augYNorm_add_le S (M := M) (u := z₁ - z₂) (v := z₂) hsub_fd hz₂
    rw [← hsplit] at hadd; linarith
  have hbd_diff : S.augYNorm M ((c₁ t - c₁ t₀) • v₁ + (c₂ t - c₂ t₀) • v₂) ≤
      ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ + ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ := by
    have ha1 := ThermoBlowup.Dyn.VIIB.augYNorm_add_le S (M := M)
      (u := (c₁ t - c₁ t₀) • v₁) (v := (c₂ t - c₂ t₀) • v₂)
      (hv₁.smul (c₁ t - c₁ t₀)) (hv₂.smul (c₂ t - c₂ t₀))
    have hs1 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (c₁ t - c₁ t₀) hv₁
    have hs2 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (c₂ t - c₂ t₀) hv₂
    linarith
  have hbd_diff' : S.augYNorm M ((c₁ t₀ - c₁ t) • v₁ + (c₂ t₀ - c₂ t) • v₂) ≤
      ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ + ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ := by
    have ha1 := ThermoBlowup.Dyn.VIIB.augYNorm_add_le S (M := M)
      (u := (c₁ t₀ - c₁ t) • v₁) (v := (c₂ t₀ - c₂ t) • v₂)
      (hv₁.smul (c₁ t₀ - c₁ t)) (hv₂.smul (c₂ t₀ - c₂ t))
    have hs1 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (c₁ t₀ - c₁ t) hv₁
    have hs2 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (c₂ t₀ - c₂ t) hv₂
    rw [norm_sub_rev] at hs1 hs2
    linarith
  have hle_eps : ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ + ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ < ε := by
    have hv1_nn : 0 ≤ S.augYNorm M v₁ := R10.y0C2Norm_nonneg _ _ _ _ _
    have hv2_nn : 0 ≤ S.augYNorm M v₂ := R10.y0C2Norm_nonneg _ _ _ _ _
    have hp1 : ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ ≤ (ε / (2 * L)) * S.augYNorm M v₁ :=
      mul_le_mul_of_nonneg_right ht1.le hv1_nn
    have hp2 : ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ ≤ (ε / (2 * L)) * S.augYNorm M v₂ :=
      mul_le_mul_of_nonneg_right ht2.le hv2_nn
    have hsum : (ε / (2 * L)) * (S.augYNorm M v₁ + S.augYNorm M v₂) < ε := by
      have h1 : S.augYNorm M v₁ + S.augYNorm M v₂ < L := by dsimp only [L]; linarith
      calc (ε / (2 * L)) * (S.augYNorm M v₁ + S.augYNorm M v₂)
          < (ε / (2 * L)) * L := mul_lt_mul_of_pos_left h1 (by positivity)
        _ = ε / 2 := by field_simp [hL0.ne']
        _ < ε := by linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  have hupper : S.augYNorm M x - S.augYNorm M y ≤
      ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ + ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ :=
    (hdiff_le x y hx_fd hy_fd).trans (by rw [hxy_eq]; exact hbd_diff)
  have hlower : S.augYNorm M y - S.augYNorm M x ≤
      ‖c₁ t - c₁ t₀‖ * S.augYNorm M v₁ + ‖c₂ t - c₂ t₀‖ * S.augYNorm M v₂ :=
    (hdiff_le y x hy_fd hx_fd).trans (by rw [hyx_eq]; exact hbd_diff')
  exact ⟨by linarith, by linarith⟩

/-- Pure real-analysis exponential moment integration for central impulse envelopes. -/
private lemma central_impulse_integral_core {a P Nval : ℝ}
    (ha1 : 1 ≤ a) (hP1 : 1 ≤ P) (h2aP : 2 * a ≤ P) (hNval1 : 1 ≤ Nval) (q : ℕ)
    {fY fX : ℝ → ℝ} (hfY_nn : ∀ τ, 0 ≤ fY τ) (hfX_nn : ∀ τ, 0 ≤ fX τ)
    (hmeas_Y : AEStronglyMeasurable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ) volume)
    (hmeas_X : AEStronglyMeasurable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ) volume)
    (hpt : ∀ τ : ℝ,
      fY τ ≤ (if 0 < τ then
        (2 * (1 + a) * Nval * (Nval + 2) / P) * Real.exp (-(a * τ)) +
        (2 * Nval * (Nval + 2)) * Real.exp (-(P * τ)) else 0) ∧
      fX τ ≤ (if 0 < τ then
        (3 * Nval ^ 2) * Real.exp (-(a * τ)) +
        (2 * Nval ^ 2) * Real.exp (-(P * τ)) else 0)) :
    let Bq := ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * 16) * ((1 + a) * (Nval * (Nval + 2)))
    Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ) ∧
    Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ) ∧
    (∫ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ) ≤ Bq / (P * a ^ q) ∧
    (∫ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ) ≤ Bq / a ^ q := by
  intro Bq
  have ha0 : 0 < a := by linarith only [ha1]
  have hP0 : 0 < P := by linarith only [hP1]
  have hNval_pos : 0 < Nval := by linarith only [hNval1]
  have hκ1_pos : 0 < (3 / 4 : ℝ) * a := by positivity
  have hκ2_ge : P / 2 ≤ P - (1 / 4 : ℝ) * a := by linarith only [h2aP, ha0]
  have hκ2_pos : 0 < P - (1 / 4 : ℝ) * a := by linarith only [hκ2_ge, hP0]
  obtain ⟨hI1_on, hI1_bd⟩ := integral_pow_mul_exp_neg_Ioi_le hκ1_pos q
  obtain ⟨hI2_on, hI2_bd⟩ := integral_pow_mul_exp_neg_Ioi_le hκ2_pos q
  have hI1 : Integrable ((Ioi (0 : ℝ)).indicator (fun τ : ℝ => τ ^ q * Real.exp (-((3 / 4 : ℝ) * a * τ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hI1_on
  have hI2 : Integrable ((Ioi (0 : ℝ)).indicator (fun τ : ℝ => τ ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * τ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr hI2_on
  have hI1_le : (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun τ : ℝ => τ ^ q * Real.exp (-((3 / 4 : ℝ) * a * τ))) τ) ≤
      (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (a * a ^ q) := by
    rw [integral_indicator measurableSet_Ioi]
    refine hI1_bd.trans ?_
    have hpow : ((3 / 4 : ℝ) * a) ^ (q + 1) = (3 / 4 : ℝ) ^ (q + 1) * (a * a ^ q) := by
      rw [mul_pow, pow_succ']; ring
    rw [hpow]
    have h34 : (2 : ℝ) ^ (q + 1) / (3 / 4 : ℝ) ^ (q + 1) ≤ (4 : ℝ) ^ (q + 1) := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) (q + 1)
    calc (q.factorial : ℝ) * (2 : ℝ) ^ (q + 1) / ((3 / 4 : ℝ) ^ (q + 1) * (a * a ^ q))
        = (q.factorial : ℝ) * ((2 : ℝ) ^ (q + 1) / (3 / 4 : ℝ) ^ (q + 1)) / (a * a ^ q) := by ring
      _ ≤ (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (a * a ^ q) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h34 (Nat.cast_nonneg _)) (by positivity)
  have hI2_le : (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun τ : ℝ => τ ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * τ))) τ) ≤
      (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (P * a ^ q) := by
    rw [integral_indicator measurableSet_Ioi]
    refine hI2_bd.trans ?_
    have hPa_q : a ^ q ≤ P ^ q := pow_le_pow_left₀ ha0.le (by linarith only [h2aP, ha0]) q
    have hden : (P / 2) ^ (q + 1) ≤ (P - (1 / 4 : ℝ) * a) ^ (q + 1) :=
      pow_le_pow_left₀ (half_pos hP0).le hκ2_ge (q + 1)
    have hP2_eq : (P / 2) ^ (q + 1) = P * P ^ q / (2 : ℝ) ^ (q + 1) := by
      rw [div_pow, pow_succ']
    calc (q.factorial : ℝ) * (2 : ℝ) ^ (q + 1) / (P - (1 / 4 : ℝ) * a) ^ (q + 1)
        ≤ (q.factorial : ℝ) * (2 : ℝ) ^ (q + 1) / (P / 2) ^ (q + 1) :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos (half_pos hP0) _) hden
      _ = (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (P * P ^ q) := by
          rw [hP2_eq, div_div_eq_mul_div, mul_assoc, ← mul_pow]
          norm_num
      _ ≤ (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (P * a ^ q) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hPa_q hP0.le)
  let CY1 : ℝ := 2 * (1 + a) * Nval * (Nval + 2) / P
  let CY2 : ℝ := 2 * Nval * (Nval + 2)
  let domY : ℝ → ℝ := fun τ =>
    CY1 * (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((3 / 4 : ℝ) * a * t))) τ +
    CY2 * (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * t))) τ
  have hdomY_int : Integrable domY volume := (hI1.const_mul CY1).add (hI2.const_mul CY2)
  have hle_domY : ∀ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ ≤ domY τ := fun τ => by
    have h1 := (hpt τ).1
    by_cases hτ : 0 < τ
    · simp only [hτ, ↓reduceIte, domY, indicator_of_mem (mem_Ioi.mpr hτ), abs_of_pos hτ] at h1 ⊢
      have he1 : Real.exp (1 / 4 * a * τ) * Real.exp (-(a * τ)) = Real.exp (-((3 / 4 : ℝ) * a * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (1 / 4 * a * τ) * Real.exp (-(P * τ)) = Real.exp (-((P - (1 / 4 : ℝ) * a) * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc τ ^ q * Real.exp (1 / 4 * a * τ) * fY τ
          ≤ τ ^ q * Real.exp (1 / 4 * a * τ) * (CY1 * Real.exp (-(a * τ)) + CY2 * Real.exp (-(P * τ))) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = CY1 * (τ ^ q * (Real.exp (1 / 4 * a * τ) * Real.exp (-(a * τ)))) +
            CY2 * (τ ^ q * (Real.exp (1 / 4 * a * τ) * Real.exp (-(P * τ)))) := by ring
        _ = _ := by rw [he1, he2]
    · simp only [hτ, ↓reduceIte, domY, indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ),
        mul_zero, add_zero] at h1 ⊢
      have h0 : fY τ = 0 := le_antisymm h1 (hfY_nn τ)
      rw [h0, mul_zero]
  have hint_Y : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ) volume :=
    hdomY_int.mono' hmeas_Y (Eventually.of_forall fun τ => by
      have hnn : 0 ≤ |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fY τ :=
        mul_nonneg (by positivity) (hfY_nn τ)
      rw [Real.norm_of_nonneg hnn]; exact hle_domY τ)
  let CX1 : ℝ := 3 * Nval ^ 2
  let CX2 : ℝ := 2 * Nval ^ 2
  let domX : ℝ → ℝ := fun τ =>
    CX1 * (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((3 / 4 : ℝ) * a * t))) τ +
    CX2 * (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * t))) τ
  have hdomX_int : Integrable domX volume := (hI1.const_mul CX1).add (hI2.const_mul CX2)
  have hle_domX : ∀ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ ≤ domX τ := fun τ => by
    have h2 := (hpt τ).2
    by_cases hτ : 0 < τ
    · simp only [hτ, ↓reduceIte, domX, indicator_of_mem (mem_Ioi.mpr hτ), abs_of_pos hτ] at h2 ⊢
      have he1 : Real.exp (1 / 4 * a * τ) * Real.exp (-(a * τ)) = Real.exp (-((3 / 4 : ℝ) * a * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have he2 : Real.exp (1 / 4 * a * τ) * Real.exp (-(P * τ)) = Real.exp (-((P - (1 / 4 : ℝ) * a) * τ)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc τ ^ q * Real.exp (1 / 4 * a * τ) * fX τ
          ≤ τ ^ q * Real.exp (1 / 4 * a * τ) * (CX1 * Real.exp (-(a * τ)) + CX2 * Real.exp (-(P * τ))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = CX1 * (τ ^ q * (Real.exp (1 / 4 * a * τ) * Real.exp (-(a * τ)))) +
            CX2 * (τ ^ q * (Real.exp (1 / 4 * a * τ) * Real.exp (-(P * τ)))) := by ring
        _ = _ := by rw [he1, he2]
    · simp only [hτ, ↓reduceIte, domX, indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ),
        mul_zero, add_zero] at h2 ⊢
      have h0 : fX τ = 0 := le_antisymm h2 (hfX_nn τ)
      rw [h0, mul_zero]
  have hint_X : Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ) volume :=
    hdomX_int.mono' hmeas_X (Eventually.of_forall fun τ => by
      have hnn : 0 ≤ |τ| ^ q * Real.exp (1 / 4 * a * |τ|) * fX τ :=
        mul_nonneg (by positivity) (hfX_nn τ)
      rw [Real.norm_of_nonneg hnn]; exact hle_domX τ)
  refine ⟨hint_Y, hint_X, ?_, ?_⟩
  · have hmono := integral_mono hint_Y hdomY_int hle_domY
    rw [integral_add (hI1.const_mul CY1) (hI2.const_mul CY2), integral_const_mul, integral_const_mul] at hmono
    have hterm1 : CY1 * (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((3 / 4 : ℝ) * a * t))) τ) ≤
        (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (4 * (1 + a) * Nval * (Nval + 2)) / (P * a ^ q) := by
      have ha_inv : (1 + a) / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith only [ha1]
      calc CY1 * _ ≤ CY1 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (a * a ^ q)) :=
            mul_le_mul_of_nonneg_left hI1_le (by positivity)
        _ = (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (2 * ((1 + a) / a) * Nval * (Nval + 2)) / (P * a ^ q) := by
            dsimp only [CY1]; field_simp [hP0.ne', ha0.ne']
        _ ≤ (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (4 * (1 + a) * Nval * (Nval + 2)) / (P * a ^ q) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            have : 2 * ((1 + a) / a) ≤ 4 * (1 + a) := by nlinarith only [ha_inv, ha1]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hNval_pos.le) (by linarith)
    have hterm2 : CY2 * (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * t))) τ) ≤
        (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (2 * (1 + a) * Nval * (Nval + 2)) / (P * a ^ q) := by
      calc CY2 * _ ≤ CY2 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (P * a ^ q)) :=
            mul_le_mul_of_nonneg_left hI2_le (by positivity)
        _ = (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (2 * Nval * (Nval + 2)) / (P * a ^ q) := by
            dsimp only [CY2]; ring
        _ ≤ _ := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
            have hnn : 0 ≤ Nval * (Nval + 2) := by positivity
            nlinarith only [ha1, hnn]
    refine hmono.trans ((add_le_add hterm1 hterm2).trans ?_)
    dsimp only [Bq]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hfac_nn : 0 ≤ (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) := by positivity
    have hprod_nn : 0 ≤ (1 + a) * Nval * (Nval + 2) := by positivity
    nlinarith only [hfac_nn, hprod_nn]
  · have hmono := integral_mono hint_X hdomX_int hle_domX
    rw [integral_add (hI1.const_mul CX1) (hI2.const_mul CX2), integral_const_mul, integral_const_mul] at hmono
    have hterm1 : CX1 * (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((3 / 4 : ℝ) * a * t))) τ) ≤
        (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (3 * Nval ^ 2) / a ^ q := by
      calc CX1 * _ ≤ CX1 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (a * a ^ q)) :=
            mul_le_mul_of_nonneg_left hI1_le (by positivity)
        _ ≤ CX1 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / a ^ q) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (le_mul_of_one_le_left (by positivity) ha1)) (by positivity)
        _ = (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (3 * Nval ^ 2) / a ^ q := by
            dsimp only [CX1]; ring
    have hterm2 : CX2 * (∫ τ : ℝ, (Ioi (0 : ℝ)).indicator (fun t => t ^ q * Real.exp (-((P - (1 / 4 : ℝ) * a) * t))) τ) ≤
        (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (2 * Nval ^ 2) / a ^ q := by
      calc CX2 * _ ≤ CX2 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / (P * a ^ q)) :=
            mul_le_mul_of_nonneg_left hI2_le (by positivity)
        _ ≤ CX2 * ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) / a ^ q) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (le_mul_of_one_le_left (by positivity) hP1)) (by positivity)
        _ = (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * (2 * Nval ^ 2) / a ^ q := by
            dsimp only [CX2]; ring
    refine hmono.trans ((add_le_add hterm1 hterm2).trans ?_)
    dsimp only [Bq]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hfac_nn : 0 ≤ (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) := by positivity
    have hsq_le : Nval ^ 2 ≤ (1 + a) * (Nval * (Nval + 2)) := by
      nlinarith only [ha1, hNval1]
    nlinarith only [hfac_nn, hsq_le]

/-- Abstract-`S` core for `central_impulse_moments_final`, keeping `D` and `S` opaque so `whnf`
never unfolds `Φ.PF.five`. -/
private lemma central_impulse_moments_core {β a M Nval : ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D)
    (ha1 : 1 ≤ a) (hP1 : 1 ≤ refP ν β) (h2aP : 2 * a ≤ refP ν β) (hNval1 : 1 ≤ Nval)
    (hFa_eig : ∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ SemigroupReal.augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ)))
    (hcent_eig : ∀ i ∈ centralModes,
      let ki : ℂ := ((refP ν β * S.pinCoeff i / (refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ SemigroupReal.augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec)
    (hPsi_formula : ∀ j ∈ unstableModes, ∀ W k,
      S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a))
    (hFa_y0 : R10.y0Norm D.ha D.prof (refP ν β) M (refColAt ν β a) ≤ Nval * refP ν β)
    (hFa_X2 : ‖refColAt ν β a‖ ≤ Nval * √(refP ν β))
    (hFa_ell : S.ellCLM (refColAt ν β a) = 1)
    {i : ModeIdx} (hi : i ∈ centralModes)
    (hci_bd : |S.pinCoeff i| ≤ Nval / refP ν β)
    (hchi_eq : S.chiX2 i = (S.phi i : H2Space a) - ((S.pinCoeff i : ℝ) : ℂ) • refColAt ν β a)
    (hchi_y0 : R10.y0Norm D.ha D.prof (refP ν β) M (S.chiX2 i) ≤ Nval / refP ν β)
    (hphi_X2 : ‖(S.phi i : H2Space a)‖ ≤ Nval) (q : ℕ) :
    let P := refP ν β
    let Bq := ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * 16) * ((1 + a) * (Nval * (Nval + 2)))
    Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      S.augYNorm M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ∧
    Integrable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ∧
    (∫ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      S.augYNorm M (S.splitKernel τ ((S.phi i : H2Space a), 0))) ≤ Bq / (P * a ^ q) ∧
    (∫ τ : ℝ, |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) ≤ Bq / a ^ q := by
  intro P Bq
  let Fa := refColAt ν β a
  have ha0 : 0 < a := D.ha
  have hP0 : 0 < P := S.hP_pos
  have hPa_pos : 0 < P - a := by linarith only [h2aP, ha0]
  have hPa_ge : P / 2 ≤ P - a := by linarith only [h2aP]
  have hPa_neC : (P : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast hPa_pos.ne'
  have hNval_pos : 0 < Nval := by linarith only [hNval1]
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hchi_fd : R10.pairFormDomain D.ha (S.chiX2 i) := by
    rw [hchi_eq]; exact (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub (hFa_fd.smul _)
  let ki : ℝ := P * S.pinCoeff i / (P - a)
  let vec : AugSpace a := ((S.phi i : H2Space a) - (ki : ℂ) • Fa, (ki : ℂ))
  have hvec_fd : R10.pairFormDomain D.ha vec.1 :=
    (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub (hFa_fd.smul _)
  have hki_bd : |ki| ≤ 2 * Nval / P := by
    dsimp only [ki]
    rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hPa_pos]
    calc P * |S.pinCoeff i| / (P - a)
        ≤ P * (Nval / P) / (P / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hci_bd hP0.le) (half_pos hP0) hPa_ge
      _ = 2 * Nval / P := by field_simp [hP0.ne']
  have hvec1_eq : vec.1 = S.chiX2 i - (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) • Fa := by
    dsimp only [vec]; rw [hchi_eq]; dsimp only [ki]
    have hsc : ((S.pinCoeff i : ℝ) : ℂ) + ((a * S.pinCoeff i / (P - a) : ℝ) : ℂ) =
        ((P * S.pinCoeff i / (P - a) : ℝ) : ℂ) := by
      push_cast; field_simp [hPa_neC]; ring
    rw [sub_sub, ← add_smul, hsc]
  have hcoeff_bd : |a * S.pinCoeff i / (P - a)| ≤ 2 * a * Nval / P ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos ha0, abs_of_pos hPa_pos]
    calc a * |S.pinCoeff i| / (P - a)
        ≤ a * (Nval / P) / (P / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hci_bd ha0.le) (half_pos hP0) hPa_ge
      _ = 2 * a * Nval / P ^ 2 := by field_simp [hP0.ne']
  have hvec_augY : S.augYNorm M vec ≤ 2 * (1 + a) * Nval * (Nval + 2) / P := by
    have hvec_y0 : R10.y0Norm D.ha D.prof P M vec.1 ≤ (Nval + 2 * a * Nval ^ 2) / P := by
      rw [hvec1_eq]
      have h1 := R10.y0Norm_sub_le (Pr := D.prof) (P := P) (M := M) hP0 hchi_fd
        (hFa_fd.smul (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)))
      have h2 := R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := M) hP0
        (((a * S.pinCoeff i / (P - a) : ℝ) : ℂ)) hFa_fd
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      have h3 : |a * S.pinCoeff i / (P - a)| * R10.y0Norm D.ha D.prof P M Fa ≤ 2 * a * Nval ^ 2 / P := by
        calc |a * S.pinCoeff i / (P - a)| * R10.y0Norm D.ha D.prof P M Fa
            ≤ (2 * a * Nval / P ^ 2) * (Nval * P) :=
              mul_le_mul hcoeff_bd hFa_y0 (R10.y0Norm_nonneg _ _ _ _ _) (by positivity)
          _ = 2 * a * Nval ^ 2 / P := by field_simp [hP0.ne']
      have hsum : Nval / P + 2 * a * Nval ^ 2 / P = (Nval + 2 * a * Nval ^ 2) / P := by ring
      linarith only [h1, h2, h3, hchi_y0, hsum]
    have hell_vec : (P : ℂ) * S.ellCLM vec.1 = -(a : ℂ) * (ki : ℂ) := by
      dsimp only [vec]
      rw [map_sub, map_smul, ThermoBlowup.Dyn.VIIA.fiveMode_ellCLM_phi_eq_pinCoeff S i,
        hFa_ell, smul_eq_mul, mul_one]
      dsimp only [ki]; push_cast; field_simp [hPa_neC]; ring
    unfold FiveModeData.augYNorm R10.y0C2Norm
    dsimp only
    rw [hell_vec]
    have hvec2_norm : ‖vec.2‖ = |ki| := by
      dsimp only [vec]; rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hvec2_norm]
    simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hnum : (Nval + 2 * a * Nval ^ 2) / P + |ki| + a * |ki| ≤
        (Nval + 2 * a * Nval ^ 2 + 2 * Nval + 2 * a * Nval) / P := by
      have hki_a : a * |ki| ≤ 2 * a * Nval / P := by
        calc a * |ki| ≤ a * (2 * Nval / P) := mul_le_mul_of_nonneg_left hki_bd ha0.le
          _ = 2 * a * Nval / P := by ring
      have hadd : (Nval + 2 * a * Nval ^ 2) / P + 2 * Nval / P + 2 * a * Nval / P =
          (Nval + 2 * a * Nval ^ 2 + 2 * Nval + 2 * a * Nval) / P := by ring
      linarith only [hki_bd, hki_a, hadd]
    have hstep : R10.y0Norm D.ha D.prof P M vec.1 + |ki| + a * |ki| ≤
        (Nval + 2 * a * Nval ^ 2 + 2 * Nval + 2 * a * Nval) / P := by
      linarith only [hvec_y0, hnum]
    refine hstep.trans (div_le_div_of_nonneg_right ?_ hP0.le)
    nlinarith only [hNval1, ha1]
  have hFa1_augY : S.augYNorm M (Fa, (-1 : ℂ)) ≤ (Nval + 2) * P := by
    unfold FiveModeData.augYNorm R10.y0C2Norm
    dsimp only
    rw [hFa_ell, mul_one, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP0]
    linarith only [hFa_y0, hP1]
  have hkiFa_X2 : |ki| * ‖Fa‖ ≤ 2 * Nval ^ 2 := by
    have hsqP_le : √P ≤ P := Real.sqrt_le_iff.mpr ⟨hP0.le, by nlinarith only [hP1]⟩
    calc |ki| * ‖Fa‖ ≤ (2 * Nval / P) * (Nval * √P) :=
          mul_le_mul hki_bd hFa_X2 (norm_nonneg _) (by positivity)
      _ ≤ (2 * Nval / P) * (Nval * P) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqP_le hNval_pos.le) (by positivity)
      _ = 2 * Nval ^ 2 := by field_simp [hP0.ne']
  have hvec_X2 : ‖vec.1‖ ≤ 3 * Nval ^ 2 := by
    dsimp only [vec]
    calc ‖(S.phi i : H2Space a) - (ki : ℂ) • Fa‖
        ≤ ‖(S.phi i : H2Space a)‖ + ‖(ki : ℂ) • Fa‖ := norm_sub_le _ _
      _ = ‖(S.phi i : H2Space a)‖ + |ki| * ‖Fa‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ Nval + 2 * Nval ^ 2 := add_le_add hphi_X2 hkiFa_X2
      _ ≤ 3 * Nval ^ 2 := by nlinarith only [hNval1]
  have hformula : ∀ τ : ℝ, S.splitKernel τ ((S.phi i : H2Space a), 0) =
      if 0 < τ then ((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec +
        ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ)) else 0 :=
    central_splitKernel_formula S hFa_eig hcent_eig hPsi_formula hi
  have h0_augY : S.augYNorm M (0 : AugSpace a) = 0 := by
    unfold FiveModeData.augYNorm R10.y0C2Norm
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, mul_zero, norm_zero, add_zero]
    exact le_antisymm
      (by simpa [zero_smul] using R10.y0Norm_smul_le (Pr := D.prof) (P := P) (M := M) hP0 (0 : ℂ) hFa_fd)
      (R10.y0Norm_nonneg _ _ _ _ _)
  have haug_nn : ∀ v : AugSpace a, 0 ≤ S.augYNorm M v := fun v =>
    R10.y0C2Norm_nonneg D.ha D.prof P M (v.1, v.2, (P : ℂ) * S.ellCLM v.1)
  have hpt : ∀ τ : ℝ,
      S.augYNorm M (S.splitKernel τ ((S.phi i : H2Space a), 0)) ≤
        (if 0 < τ then
          (2 * (1 + a) * Nval * (Nval + 2) / P) * Real.exp (-(a * τ)) +
          (2 * Nval * (Nval + 2)) * Real.exp (-(P * τ))
        else 0) ∧
      ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖ ≤
        (if 0 < τ then
          (3 * Nval ^ 2) * Real.exp (-(a * τ)) +
          (2 * Nval ^ 2) * Real.exp (-(P * τ))
        else 0) := fun τ => by
    rw [hformula τ]
    by_cases hτ : 0 < τ
    · simp only [hτ, ↓reduceIte]
      have hd1 : R10.pairFormDomain D.ha (((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec).1 := hvec_fd.smul _
      have hd2 : R10.pairFormDomain D.ha (((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))).1 :=
        hFa_fd.smul _
      constructor
      · have hadd := ThermoBlowup.Dyn.VIIB.augYNorm_add_le S (M := M)
          (u := ((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec)
          (v := ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))) hd1 hd2
        have hs1 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (u := vec)
          ((Real.exp (-(a * τ)) : ℝ) : ℂ) hvec_fd
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hs1
        have hs2 := ThermoBlowup.Dyn.VIIB.augYNorm_smul_le S (M := M) (u := (Fa, (-1 : ℂ)))
          ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) hFa_fd
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)] at hs2
        have h1 : S.augYNorm M (((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec) ≤
            (2 * (1 + a) * Nval * (Nval + 2) / P) * Real.exp (-(a * τ)) := by
          calc _ ≤ Real.exp (-(a * τ)) * S.augYNorm M vec := hs1
            _ ≤ Real.exp (-(a * τ)) * (2 * (1 + a) * Nval * (Nval + 2) / P) :=
                mul_le_mul_of_nonneg_left hvec_augY (Real.exp_pos _).le
            _ = _ := by ring
        have h2 : S.augYNorm M (((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))) ≤
            (2 * Nval * (Nval + 2)) * Real.exp (-(P * τ)) := by
          calc _ ≤ |ki| * Real.exp (-(P * τ)) * S.augYNorm M (Fa, (-1 : ℂ)) := hs2
            _ ≤ (2 * Nval / P) * Real.exp (-(P * τ)) * ((Nval + 2) * P) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hki_bd (Real.exp_pos _).le) hFa1_augY
                  (haug_nn (Fa, (-1 : ℂ))) (by positivity)
            _ = (2 * Nval * (Nval + 2)) * Real.exp (-(P * τ)) := by field_simp [hP0.ne']
        linarith only [hadd, h1, h2]
      · calc ‖(((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec + ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))).1‖
            ≤ ‖((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec.1‖ + ‖((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • Fa‖ := norm_add_le _ _
          _ = Real.exp (-(a * τ)) * ‖vec.1‖ + |ki| * Real.exp (-(P * τ)) * ‖Fa‖ := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_smul, norm_mul,
                Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          _ ≤ (3 * Nval ^ 2) * Real.exp (-(a * τ)) + (2 * Nval ^ 2) * Real.exp (-(P * τ)) := by
              have h1 : Real.exp (-(a * τ)) * ‖vec.1‖ ≤ (3 * Nval ^ 2) * Real.exp (-(a * τ)) := by
                rw [mul_comm]; exact mul_le_mul_of_nonneg_right hvec_X2 (Real.exp_pos _).le
              have h2 : |ki| * Real.exp (-(P * τ)) * ‖Fa‖ ≤ (2 * Nval ^ 2) * Real.exp (-(P * τ)) := by
                calc |ki| * Real.exp (-(P * τ)) * ‖Fa‖ = (|ki| * ‖Fa‖) * Real.exp (-(P * τ)) := by ring
                  _ ≤ (2 * Nval ^ 2) * Real.exp (-(P * τ)) :=
                      mul_le_mul_of_nonneg_right hkiFa_X2 (Real.exp_pos _).le
              linarith
    · simp only [hτ, ↓reduceIte, Prod.fst_zero, norm_zero]
      exact ⟨by rw [h0_augY], le_rfl⟩
  have hcont_Y : Continuous (fun τ : ℝ => S.augYNorm M
      (((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec + ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ)))) :=
    continuous_augYNorm_two_comb S M (v₁ := vec) (v₂ := (Fa, (-1 : ℂ))) hvec_fd hFa_fd
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))
      (continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)))
  have hmeas_Y : AEStronglyMeasurable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      S.augYNorm M (S.splitKernel τ ((S.phi i : H2Space a), 0))) volume := by
    have heq : (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
        S.augYNorm M (S.splitKernel τ ((S.phi i : H2Space a), 0))) =
        (Ioi (0 : ℝ)).indicator (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
          S.augYNorm M (((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec +
            ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ)))) := by
      funext τ; rw [hformula τ]
      by_cases hτ : 0 < τ
      · simp only [hτ, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr hτ)]
      · simp only [hτ, ↓reduceIte, indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ), h0_augY, mul_zero]
    rw [heq]
    exact (((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      hcont_Y).aestronglyMeasurable.indicator measurableSet_Ioi
  have hmeas_X : AEStronglyMeasurable (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
      ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) volume := by
    have heq : (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
        ‖(S.splitKernel τ ((S.phi i : H2Space a), 0)).1‖) =
        (Ioi (0 : ℝ)).indicator (fun τ : ℝ => |τ| ^ q * Real.exp (1 / 4 * a * |τ|) *
          ‖(((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec +
            ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))).1‖) := by
      funext τ; rw [hformula τ]
      by_cases hτ : 0 < τ
      · simp only [hτ, ↓reduceIte, indicator_of_mem (mem_Ioi.mpr hτ)]
      · simp only [hτ, ↓reduceIte, indicator_of_notMem (show τ ∉ Ioi (0 : ℝ) from hτ),
          Prod.fst_zero, norm_zero, mul_zero]
    rw [heq]
    have hcont_X : Continuous (fun τ : ℝ =>
        ‖(((Real.exp (-(a * τ)) : ℝ) : ℂ) • vec +
          ((ki : ℂ) * (Real.exp (-(P * τ)) : ℂ)) • (Fa, (-1 : ℂ))).1‖) :=
      continuous_norm.comp (continuous_fst.comp
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).smul continuous_const).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg))).smul continuous_const)))
    exact (((continuous_abs.pow q).mul (Real.continuous_exp.comp (continuous_const.mul continuous_abs))).mul
      hcont_X).aestronglyMeasurable.indicator measurableSet_Ioi
  exact central_impulse_integral_core ha1 hP1 h2aP hNval1 q
    (fun τ => haug_nn _) (fun τ => norm_nonneg _) hmeas_Y hmeas_X hpt

set_option maxHeartbeats 800000 in
/-- **K4 Central Impulse Moments (`central_impulse_moments` for `Φ.PF`)**:
Exponential-weighted `L¹(ℝ)` moments of `S.splitKernel τ ((S.phi i : H2Space a), 0)` for
both central modes `i ∈ {.weak, .amp}` and all `q : ℕ`, with `σimp = 1 / 4`.
Valid on the full `canonEpsStar` window (no smaller diffusivity window needed). -/
theorem central_impulse_moments_final (C : CutsData) :
    central_impulse_moments Φ.PF C := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨Φ.hν1, Φ.hν2.le⟩
  obtain ⟨βspec, hβspec_ge, hspec⟩ := ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF
  obtain ⟨βell, _, hell⟩ := ThermoBlowup.Dyn.VIIA.refColAt_ouRep_and_ell_eq_one Φ.hwPin
  obtain ⟨Npin, βpin, hβpin_ge, hpin_all⟩ := centralpinv4_theorem_final Φ C.M
  obtain ⟨Ncol, βcol, hβcol_ge, hcol_all⟩ := filteredprepv6_columns_final Φ C
  obtain ⟨NFa, βFa, _, hFa_X2_all⟩ := canon_norm_Fa_le_sqrtP
  obtain ⟨KN_cm, DN_cm, βcm, hKNcm1, hcm_all⟩ :=
    Actual.family_central_modes_package canonColdFamily Φ.hν1 Φ.hν2 C.hM_pos
      Φ.hwPin.1.continuous Φ.hwPin.2.1 Φ.hwPin.2.2
  obtain ⟨βB, _, hB⟩ := canon_scale_bridge (Kc := 10) (by norm_num)
  let Ncm : PosPoly := PosPoly.oneAddPow KN_cm (by linarith only [hKNcm1]) DN_cm
  let Nbase : PosPoly := ((Npin.add Ncol).add NFa).add (Ncm.add (PosPoly.const 1 one_pos))
  let Nimp : ℕ → PosPoly := fun q =>
    let Cq : ℝ := (q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * 16
    (PosPoly.const Cq (by positivity)).mul ((PosPoly.linear 1 1 one_pos zero_le_one).mul
      (Nbase.mul (Nbase.add (PosPoly.const 2 two_pos))))
  let β₀ : ℝ := max (max (max βspec βell) (max βpin βcol)) (max (max βFa βcm) (max βB 5))
  refine ⟨1 / 4, β₀, Nimp, by norm_num,
    le_trans hβspec_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))),
    lt_of_lt_of_le (by norm_num : (4 : ℝ) < 5)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))),
    fun β hβ hβ0 => ?_⟩
  have hβspec' : βspec ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ0)
  have hβell' : βell ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _) |>.trans hβ0)
  have hβpin' : βpin ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ0)
  have hβcol' : βcol ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _) |>.trans hβ0)
  have hβFa' : βFa ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβ0)
  have hβcm' : βcm ≤ β := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _) |>.trans hβ0)
  have hβB' : βB ≤ β := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans hβ0)
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  let Fa := refColAt ν β a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha50, hP8, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hB β hβB' ν hνI
  obtain ⟨_, _, _, _, h2aP_act, _, _, _, _, _, _, _, _, _, hφX_cm, _, _, _, _⟩ := hcm_all β hβcm'
  have ha0 : 0 < a := D.ha
  have ha1 : 1 ≤ a := by linarith only [ha50]
  have hP0 : 0 < P := S.hP_pos
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have h2aP : 2 * a ≤ P := h2aP_act
  obtain ⟨_, hFa_eig, hcent_eig, hspec_unst⟩ := hspec β hβ hβspec'
  have hPsi_formula : ∀ j ∈ unstableModes, ∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j Fa :=
    fun j hj => (hspec_unst j hj).2.2.2.1
  have hFa_ell_pair := hell S hβell'
  have hFa_y0 : R10.y0Norm D.ha D.prof P C.M Fa ≤ Nbase.eval a * P := by
    have h1 := ThermoBlowup.Dyn.VIIA.refColAt_y0Norm_le_of S C (hcol_all β hβ hβcol').2.2.2 hFa_ell_pair.1
    have hNcol_le : Ncol.eval a ≤ Nbase.eval a := by
      dsimp only [Nbase]
      simp only [PosPoly.eval_add, PosPoly.eval_const]
      linarith [Npin.eval_nonneg ha0.le, NFa.eval_nonneg ha0.le, Ncm.eval_nonneg ha0.le]
    exact h1.trans (mul_le_mul_of_nonneg_right hNcol_le hP0.le)
  have hFa_X2 : ‖Fa‖ ≤ Nbase.eval a * √P := by
    have h1 : ‖Fa‖ ≤ NFa.eval a * √P := by
      have hFa_eq : Actual.Fa canonK canonK' ν β = Fa := (refColAt_eq_canonFa ν β).symm
      have h := hFa_X2_all β hβFa' ν hνI
      rwa [hFa_eq] at h
    have hNFa_le : NFa.eval a ≤ Nbase.eval a := by
      dsimp only [Nbase]
      simp only [PosPoly.eval_add, PosPoly.eval_const]
      linarith [Npin.eval_nonneg ha0.le, Ncol.eval_nonneg ha0.le, Ncm.eval_nonneg ha0.le]
    exact h1.trans (mul_le_mul_of_nonneg_right hNFa_le (Real.sqrt_nonneg _))
  have hFa_fd : R10.pairFormDomain D.ha Fa := R10.pairFormDomain.of_ouDomain S.hFa_dom
  have hNbase_ge1 : 1 ≤ Nbase.eval a := by
    dsimp only [Nbase]
    simp only [PosPoly.eval_add, PosPoly.eval_const]
    linarith [Npin.eval_nonneg ha0.le, Ncol.eval_nonneg ha0.le, NFa.eval_nonneg ha0.le, Ncm.eval_nonneg ha0.le]
  have hsub_rep : ∀ {u v : HSpace a}, u ∈ formDomain D.ha → v ∈ formDomain D.ha →
      ∀ x ≥ 0, ouRep D.ha (u - v) x = ouRep D.ha u x - ouRep D.ha v x := fun {u v} hu hv x hx => by
    have hneg : -v = (-1 : ℂ) • v := by simp
    have hup : R10.pairFormDomain D.ha (u, u) := ⟨hu, hu⟩
    have hvp : R10.pairFormDomain D.ha (v, v) := ⟨hv, hv⟩
    have hv' : (-1 : ℂ) • v ∈ formDomain D.ha := (hvp.smul (-1 : ℂ)).1
    have huv' : u + (-1 : ℂ) • v ∈ formDomain D.ha := (hup.add (hvp.smul (-1 : ℂ))).1
    rw [sub_eq_add_neg, hneg, ouRep_add_of_mem D.ha hu hv' huv' hx,
      ouRep_smul_of_mem D.ha (-1 : ℂ) hv hv' hx]
    ring
  dsimp only
  intro i hi q
  obtain ⟨hci_raw, hchi_y0fn⟩ := hpin_all β hβ hβpin' i hi
  have hNpin_le : Npin.eval a ≤ Nbase.eval a := by
    dsimp only [Nbase]
    simp only [PosPoly.eval_add, PosPoly.eval_const]
    linarith [Ncol.eval_nonneg ha0.le, NFa.eval_nonneg ha0.le, Ncm.eval_nonneg ha0.le]
  have hci_bd : |S.pinCoeff i| ≤ Nbase.eval a / P :=
    hci_raw.trans (div_le_div_of_nonneg_right hNpin_le hP0.le)
  have hchi_eq : S.chiX2 i = (S.phi i : H2Space a) - ((S.pinCoeff i : ℝ) : ℂ) • Fa := by
    unfold FiveModeData.chiX2 R10.pinProj
    have hpin : R10.pinX D.ha wPin P (profW' ν β) (S.phi i : H2Space a) = ((S.pinCoeff i : ℝ) : ℂ) := by
      rw [R10.pinX_eq_pinCLM S.hP_pos S.hwPin.1.continuous S.hwPin.2.1 (R10.pairFormDomain.of_ouDomain (S.phi i).2).2]
      exact ThermoBlowup.Dyn.VIIA.fiveMode_ellCLM_phi_eq_pinCoeff S i
    rw [hpin]
  have hchi_fd : R10.pairFormDomain D.ha (S.chiX2 i) := by
    rw [hchi_eq]; exact (R10.pairFormDomain.of_ouDomain (S.phi i).2).sub (hFa_fd.smul _)
  have hchi_y0 : R10.y0Norm D.ha D.prof P C.M (S.chiX2 i) ≤ Nbase.eval a / P := by
    have hrep : ∀ x ≥ 0, ouRep D.ha (S.chiX2 i).1 x = (S.chiU i x : ℂ) ∧
        ouRep D.ha (S.chiX2 i).2 x = (S.chiV i x : ℂ) := fun x hx => by
      have hφ_fd : R10.pairFormDomain D.ha (S.phi i : H2Space a) :=
        R10.pairFormDomain.of_ouDomain (S.phi i).2
      have hreal := S.hphi_real i x hx
      rw [hchi_eq]
      constructor
      · rw [Prod.fst_sub,
          hsub_rep hφ_fd.1 (hFa_fd.smul _).1 x hx, Prod.smul_fst,
          ouRep_smul_of_mem D.ha _ hFa_fd.1 (hFa_fd.smul _).1 hx, (hFa_ell_pair.1 x hx).1]
        have h1 : ouRep D.ha (S.phi i : H2Space a).1 x = (S.phiU i x : ℂ) := by
          unfold FiveModeData.phiU; rw [abs_of_nonneg hx]
          exact Complex.ext rfl (by simp [hreal.1])
        rw [h1]; unfold FiveModeData.chiU; push_cast; ring
      · rw [Prod.snd_sub,
          hsub_rep hφ_fd.2 (hFa_fd.smul _).2 x hx, Prod.smul_snd,
          ouRep_smul_of_mem D.ha _ hFa_fd.2 (hFa_fd.smul _).2 hx, (hFa_ell_pair.1 x hx).2]
        have h2 : ouRep D.ha (S.phi i : H2Space a).2 x = (S.phiV i x : ℂ) := by
          unfold FiveModeData.phiV; rw [abs_of_nonneg hx]
          exact Complex.ext rfl (by simp [hreal.2])
        rw [h2]; unfold FiveModeData.chiV; push_cast; ring
    rw [ThermoBlowup.Dyn.VIIA.y0Norm_eq_y0FnNorm hchi_fd hrep]
    exact hchi_y0fn.trans (div_le_div_of_nonneg_right hNpin_le hP0.le)
  have hphi_X2 : ‖(S.phi i : H2Space a)‖ ≤ Nbase.eval a := by
    have hi_cases : i = .weak ∨ i = .amp := by simpa [centralModes] using hi
    rcases hi_cases with rfl | rfl
    · rw [S.hnorm_weak]; exact hNbase_ge1
    · have hphiA_eq : (S.phi .amp : H2Space a) =
          (Canon.phiA canonK canonK' ν β D.hν1 D.hν2 D.ha).1 := by
        change ((Φ.σ β .amp : ℝ) : ℂ) • ((Φ.base.five β hβ).phi .amp : H2Space a) = _
        rw [(Φ.hσ β).amp, Complex.ofReal_one, one_smul]
        have hsc : ((canonPF' Φ.hL1 Φ.hL2 Φ.hwPin).five β (Φ.hβ₁.trans hβ)).toDynScale .amp = 1 := rfl
        have hbase_amp : ((Φ.base.five β hβ).phi .amp : H2Space a) =
            (((canonPF' Φ.hL1 Φ.hL2 Φ.hwPin).five β (Φ.hβ₁.trans hβ)).phi .amp : H2Space a) := by
          show ((((canonPF' Φ.hL1 Φ.hL2 Φ.hwPin).five β (Φ.hβ₁.trans hβ)).toDynScale .amp : ℝ) : ℂ) • _ = _
          rw [hsc, Complex.ofReal_one, one_smul]
        rw [hbase_amp]
        have hcan := canonPF'_phi_eq_canon (hL1 := Φ.hL1) (hL2 := Φ.hL2) (hwPin := Φ.hwPin)
          (β := β) (hβ := Φ.hβ₁.trans hβ)
        exact congrArg Subtype.val hcan.2.1
      rw [hphiA_eq]
      have h1 : ‖(Canon.phiA canonK canonK' ν β D.hν1 D.hν2 D.ha).1‖ ≤
          KN_cm * (a + 1) ^ DN_cm := hφX_cm 1
      have h2 : KN_cm * (a + 1) ^ DN_cm = Ncm.eval a := by
        dsimp only [Ncm]; rw [PosPoly.eval_oneAddPow, add_comm 1 a]
      have hNcm_le : Ncm.eval a ≤ Nbase.eval a := by
        dsimp only [Nbase]
        simp only [PosPoly.eval_add, PosPoly.eval_const]
        linarith [Npin.eval_nonneg ha0.le, Ncol.eval_nonneg ha0.le, NFa.eval_nonneg ha0.le]
      exact h1.trans (h2.le.trans hNcm_le)
  have hNimp_eval : (Nimp q).eval a =
      ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * 16) * ((1 + a) * (Nbase.eval a * (Nbase.eval a + 2))) := by
    have h1 : (Nimp q).eval a =
        ((PosPoly.const ((q.factorial : ℝ) * (4 : ℝ) ^ (q + 1) * 16) (by positivity)).mul
          ((PosPoly.linear 1 1 one_pos zero_le_one).mul
            (Nbase.mul (Nbase.add (PosPoly.const 2 two_pos))))).eval a := rfl
    rw [h1, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_mul, PosPoly.eval_linear,
      PosPoly.eval_mul, PosPoly.eval_add Nbase (PosPoly.const 2 two_pos), PosPoly.eval_const]
    ring
  have hcore := central_impulse_moments_core S (M := C.M) (Nval := Nbase.eval a)
    ha1 hP1 h2aP hNbase_ge1 hFa_eig hcent_eig hPsi_formula hFa_y0 hFa_X2
    hFa_ell_pair.2.2.2 hi hci_bd hchi_eq hchi_y0 hphi_X2 q
  rw [hNimp_eval]
  exact hcore

end CanonEpsStarDischarges

end ThermoBlowup.Dyn.Final.K
