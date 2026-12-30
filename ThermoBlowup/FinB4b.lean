/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track B (Part 4b): B2 Headline `uc8:forcing` (`uc8_forcing_final`)

Lightweight instantiation wrapper combining `FinB4b1.uc8_forcing_frame_core` and
`FinB4b2.uc8_forcing_fast_core`, exporting `uc8_forcing_final_of`, `uc8_forcing_final_at`,
`uc8_forcing_final`, and `uc8_forcing_final_at_kernelEpsStar`.
-/
import ThermoBlowup.FinB3b
import ThermoBlowup.FinB4a
import ThermoBlowup.FinB4b1
import ThermoBlowup.FinB4b2

open Real Set
open ThermoBlowup.Dyn ThermoBlowup.Dyn.VIIB ThermoBlowup.Dyn.Final

namespace ThermoBlowup.Dyn.Final.B

section ForcingFinal

/-- Full `_of` interface for `uc8:forcing` (`uc8_forcing_statement'`), combining
`FinB4b1.uc8_forcing_frame_core` and `FinB4b2.uc8_forcing_fast_core`. -/
theorem uc8_forcing_final_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hspec : fimiv7_spectral_statement' PF)
    (hres : ∀ C', fimiv7_residues_final_statement PF C')
    (hP32 : fimiv7_P32_statement' PF ρ C χ)
    (hpin6 : filteredprepv6_pinned_statement' PF C)
    (hfive : Need.frozenallv4_five PF)
    (hkern : Need.frozenallv4_kernel PF)
    (hfk : ∀ C', Need.artificialv4_fullkernel PF C')
    (hfast : ∀ M₀ > 0, fasttransferv4_contour_boundedM_final PF M₀)
    (hpair : Need.uc8_pairings_PF PF C)
    (hprof : Need.profile_H1_H9_Q PF)
    (hrows : S.unstableparamv4_rows_at PF C) :
    uc8_forcing_statement' PF ρ C χ := by
  intro hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨N₁, β₁, hβ₁, hframe⟩ :=
    uc8_forcing_frame_core PF ρ C χ hres hP32 hpin6 hfive
      (fun h1 h2 Np' ch Cf cf ηh Ht hch hCf hcf hHt =>
        uc8_E3frame_continuous_final_of PF hspec hres hfive hkern hfk hfast h1 h2 Np' ch Cf cf ηh Ht hch hCf hcf hHt)
      (fun h1 h2 Np' ch Cf cf ηh hch hCf hcf =>
        uc8_fast_continuous_final_of PF C hfive (hfast 1 one_pos) h1 h2 Np' ch Cf cf ηh hch hCf hcf)
      (fun h1 h2 => by
        obtain ⟨_, _, _, βf, _, _, hβf, hf⟩ := hfast 1 one_pos h1 h2
        exact ⟨βf, hβf, fun β hβ hge =>
          ⟨(hf β hβ hge).2.2.1.2.1, (hf β hβ hge).2.2.1.2.2.1, (hf β hβ hge).2.2.1.2.2.2.1⟩⟩)
      hpair hprof
      (fun h1 h2 => by obtain ⟨βr, hβr, hid, _, _, _⟩ := hrows h1 h2; exact ⟨βr, hβr, hid⟩)
      (fun h1 h2 => by obtain ⟨βr, hβr, _, _, ⟨N, βC, hβC, hall⟩, _⟩ := hrows h1 h2; exact ⟨N, βC, hβr.trans hβC, hall⟩)
      hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨N₂, β₂, hβ₂, hfast_b⟩ :=
    uc8_forcing_fast_core PF ρ C χ hres hP32 hpin6 hfive
      (fun h1 h2 Np' ch Cf cf ηh Ht hch hCf hcf hHt =>
        uc8_E3frame_continuous_final_of PF hspec hres hfive hkern hfk hfast h1 h2 Np' ch Cf cf ηh Ht hch hCf hcf hHt)
      (fun h1 h2 Np' ch Cf cf ηh hch hCf hcf =>
        uc8_fast_continuous_final_of PF C hfive (hfast 1 one_pos) h1 h2 Np' ch Cf cf ηh hch hCf hcf)
      (fun h1 h2 => by
        obtain ⟨_, _, _, βf, _, _, hβf, hf⟩ := hfast 1 one_pos h1 h2
        exact ⟨βf, hβf, fun β hβ hge =>
          ⟨(hf β hβ hge).2.2.1.2.1, (hf β hβ hge).2.2.1.2.2.1, (hf β hβ hge).2.2.1.2.2.2.1⟩⟩)
      hpair hprof
      (fun h1 h2 => by obtain ⟨βr, hβr, hid, _, _, _⟩ := hrows h1 h2; exact ⟨βr, hβr, hid⟩)
      (fun h1 h2 => by obtain ⟨βr, hβr, _, _, ⟨N, βC, hβC, hall⟩, _⟩ := hrows h1 h2; exact ⟨N, βC, hβr.trans hβC, hall⟩)
      hν23 hν1 hρ hpν hχ M₀ Ng Nδ Nn Np Cstar S0 Ccap H' sp hCs hS0 hCc hH'
  obtain ⟨βsc, _, hsc⟩ := ref_profile_scales (by linarith only [hν23]) hν1
  obtain ⟨_, _, _, βsp, _, hsp⟩ :=
    chart_speed_bounds_explicit (by linarith only [hν23]) hν1 hρ hpν C.hKminus_pos C.hKmp M₀ Ng
  refine ⟨PosPoly.add N₁ N₂, max (max β₁ β₂) (max βsc βsp),
    hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₀ hNp hH1 hH2 hCut hH3 hST hβ => ?_⟩
  have hβ₁_le : β₁ ≤ y.β s₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ₂_le : β₂ ≤ y.β s₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ_mono : MonotoneOn y.β (Icc s₀ s) := beta_monoOn_of_chartGaugeH1 hCtx hs₁ hH1
  have hβs_ge : y.β s₀ ≤ y.β s := hβ_mono ⟨le_rfl, hs₀⟩ ⟨hs₀, le_rfl⟩ hs₀
  have hsc_s := hsc (y.β s) ((((le_max_left _ _).trans (le_max_right _ _)).trans hβ₀).trans hβs_ge)
  have hsp_s := hsp y (Icc s₀ s₁) s₀ s hH1 s ⟨hs₀, le_rfl⟩
    ((((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀).trans hβs_ge)
  have ha0 : 0 < refA ν (y.β s) := by linarith only [hsc_s.1]
  have hP0 : 0 < refP ν (y.β s) := by linarith only [hsc_s.2.2.2.2.1]
  have hμ0 : 0 < (y.state s).mu ν := hsc_s.2.2.2.2.2.2.2.2.2.2.1
  have he_nn : 0 ≤ (y.state s).speedE ν ρ := (hH1 s ⟨hs₀, le_rfl⟩).2.2.1
  have hε_nn : 0 ≤ (y.state s).eps ν ρ := add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ0.le)
  have hβpos : 0 < y.β s := lt_trans zero_lt_one (hCtx.β_gt_one s ⟨hs₀, hs₁⟩)
  have hΔpos : 0 < deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) :=
    mul_pos (M₀.eval_pos ha0.le) (Real.rpow_pos_of_pos hβpos _)
  have hΔb_nn : 0 ≤ deltaFlat ρ (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
    unfold deltaFlat; positivity
  have hρ0 : (0 : ℝ) < (ρ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hBpos : 0 < (y.state s).B ρ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (div_pos hβpos (mul_pos hρ0 hKp0)) _) hsp_s.2.2.2.1
  have hcalS_nn : 0 ≤ ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by
    unfold ambientS; positivity
  have hfrak_nn : 0 ≤ sp.frakC (refA ν (y.β s)) := by
    unfold SharpTubeParams.frakC
    have := sp.CP.eval_nonneg ha0.le; have := sp.CG.eval_nonneg ha0.le
    have := sp.K1.eval_nonneg ha0.le; have := sp.Xstar.eval_nonneg ha0.le; positivity
  have hN1_le : N₁.eval (refA ν (y.β s)) ≤ (PosPoly.add N₁ N₂).eval (refA ν (y.β s)) := by
    rw [PosPoly.eval_add]; linarith only [N₂.eval_nonneg ha0.le]
  have hN2_le : N₂.eval (refA ν (y.β s)) ≤ (PosPoly.add N₁ N₂).eval (refA ν (y.β s)) := by
    rw [PosPoly.eval_add]; linarith only [N₁.eval_nonneg ha0.le]
  constructor
  · intro j hj
    have h1 := hframe F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₁_le hNp hH1 hH2 hCut hH3 hST hβ j hj
    have hϖ_nn : 0 ≤ frameVarpi ν (y.β s) ((PF.five (y.β s) hβ).eig j) Np :=
      Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _
    have hPω_nn : 0 ≤ (refP ν (y.β s)) ^ (omega0 ρ) := Real.rpow_nonneg hP0.le _
    have hbr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        ((y.state s).B ρ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))⁻¹ +
        ((y.state s).speedE ν ρ + (y.state s).mu ν) * √(refP ν (y.β s)) /
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        (y.state s).speedE ν ρ * refP ν (y.β s) +
        (y.state s).speedE ν ρ * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) /
          deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        (y.state s).eps ν ρ := by positivity
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        hN1_le hϖ_nn) hPω_nn) hbr_nn) hfrak_nn) ha0.le) hΔb_nn)
  · have h2 := hfast_b F₀ T₀ F T τmax y s₀ s s₁ hCtx hF₀ hT₀ hs₀ hs₁ hβ₂_le hNp hH1 hH2 hCut hH3 hST hβ
    have hbr_nn : 0 ≤ deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        ((y.state s).B ρ * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s))⁻¹ +
        ((y.state s).speedE ν ρ + (y.state s).mu ν) / deltaScale M₀ ρ (refA ν (y.β s)) (y.β s) +
        (y.state s).speedE ν ρ +
        (y.state s).speedE ν ρ * ambientS (refP ν (y.β s)) (deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) /
          (refP ν (y.β s) * deltaScale M₀ ρ (refA ν (y.β s)) (y.β s)) := by positivity
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN2_le hbr_nn) hfrak_nn) hP0.le) hΔpos.le)

/-- Fixed-`C` instantiation of `uc8:forcing` given `hker, hν, hP32, hpin6, hrows`. -/
theorem uc8_forcing_final_at {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hP32 : fimiv7_P32_statement' Φ.PF ρ C χ)
    (hpin6 : filteredprepv6_pinned_statement' Φ.PF C)
    (hrows : S.unstableparamv4_rows_at Φ.PF C) :
    uc8_forcing_statement' Φ.PF ρ C χ :=
  uc8_forcing_final_of Φ.PF ρ C χ
    (ThermoBlowup.Dyn.VIIA.fimiv7_spectral_proved Φ.PF)
    (fun C' => K.fimiv7_residues_final Φ hker hν C')
    hP32 hpin6
    (K.frozenallv4_five_final Φ)
    (hker.frozenKer hν defaultCutsData)
    (fun C' => hker.artFullVIIB hν C')
    (fun _ hM₀ => fasttransferv4_contour_boundedM_final_proved Φ hM₀)
    (S.uc8_pairings_PF_final Φ C)
    (S.profile_H1_H9_Q_final Φ)
    hrows

/-- **B2 Headline: Proposition `uc8:forcing` (`uc8_forcing_statement' Φ.PF ρ C χ`,
paper line 27774)** in exact paper cut order (`6 ≤ H → ∃ K₀, ∀ ρ C χ, C.H = H → K₀ ≤ C.Kin → ...`),
discharged from any `hker : KernelWindow wPin ε` and `hν : ν⁻¹ < 1 + ε` (zero Track A hypotheses). -/
theorem uc8_forcing_final {ν ε : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hker : KernelWindow wPin ε) (hν : ν⁻¹ < 1 + ε)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      uc8_forcing_statement' Φ.PF ρ C χ := by
  obtain ⟨K_p32, _, hP32⟩ := K.fimiv7_P32_final Φ hH
  obtain ⟨K_pin, hpin6⟩ := K.filteredprepv6_pinned_exists_cut_final Φ H
  obtain ⟨K_rows, hrows⟩ := unstableparamv4_rows_at_final Φ hH
  refine ⟨max (max K_p32 K_pin) K_rows, fun ρ C χ hCH hKin => ?_⟩
  exact uc8_forcing_final_at Φ hker hν ρ C χ
    (hP32 ρ C χ hCH (((le_max_left _ _).trans (le_max_left _ _)).trans hKin))
    (hpin6 C hCH (((le_max_right _ _).trans (le_max_left _ _)).trans hKin))
    (hrows C hCH ((le_max_right _ _).trans hKin))

/-- `uc8_forcing_final` specialized at `K.kernelEpsStar`. -/
theorem uc8_forcing_final_at_kernelEpsStar {ν : ℝ} {wPin : ℝ → ℝ}
    (Φ : FinalData ν wPin) (hν : ν⁻¹ < 1 + K.kernelEpsStar)
    {H : ℝ} (hH : 6 ≤ H) :
    ∃ K₀ : ℝ, ∀ (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ),
      C.H = H → K₀ ≤ C.Kin →
      uc8_forcing_statement' Φ.PF ρ C χ :=
  uc8_forcing_final Φ (K.kernelWindow_at_kernelEpsStar Φ.hwPin) hν hH

end ForcingFinal

end ThermoBlowup.Dyn.Final.B
