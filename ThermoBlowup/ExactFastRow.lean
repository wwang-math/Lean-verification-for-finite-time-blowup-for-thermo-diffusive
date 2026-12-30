/-
Copyright (c) 2026. All rights reserved.

# The contour of the fast eigenvalue and the row and reduced resolvent of the fast mode

* `cauchyRes_indep`: two circles about the same simple pole give the same Riesz projection and the same
  reduced resolvent;
* `fast_contour_family`: for every realization of the constructed family there is a circle about the fast
  eigenvalue on which `‖(z − 𝓛)⁻¹‖ ≤ CP⁻²`, with `‖Π_f‖ ≤ C`;
* **`fast_row_family`**: `‖ψ_f‖ ≤ C`, `‖S_f‖ ≤ CP⁻²`, `‖Π_f‖ ≤ C` for the fast mode in the Hilbert
  normalization (first two assertions of Lemma `uc8:fast`).
-/
import ThermoBlowup.ExactGaugeDeriv
import ThermoBlowup.ReactDot

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Exact

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold

section Indep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ} {R : ℂ → E →L[ℂ] E}

/-- **The Riesz projection and the reduced resolvent at a simple pole do not depend on the circle.** -/
theorem cauchyRes_indep (H : IsResolventOn T U R) (hU : IsOpen U) (hRd : DifferentiableOn ℂ R U)
    (hcpt : ∀ z, IsCompactOperator (R z)) {c₁ c₂ : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hS₁ : sphere c₁ r₁ ⊆ U) (hS₂ : sphere c₂ r₂ ⊆ U)
    (hk₁ : Module.finrank ℂ (LinearMap.range (rieszP R c₁ r₁ : E →ₗ[ℂ] E)) = 1)
    (hk₂ : Module.finrank ℂ (LinearMap.range (rieszP R c₂ r₂ : E →ₗ[ℂ] E)) = 1) {lam : ℂ}
    (h₁ : dist lam c₁ < r₁) (h₂ : dist lam c₂ < r₂)
    (hd₁ : ∀ z, dist z c₁ < r₁ → z ≠ lam → z ∈ U) (hd₂ : ∀ z, dist z c₂ < r₂ → z ≠ lam → z ∈ U) :
    rieszP R c₁ r₁ = rieszP R c₂ r₂ ∧ cauchyRes R c₁ r₁ lam = cauchyRes R c₂ r₂ lam := by
  have honly : ∀ {c : ℂ} {r : ℝ}, (∀ z, dist z c < r → z ≠ lam → z ∈ U) →
      ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ c < r → μ = lam := by
    intro c r hd u μ hu0 hu hμ
    by_contra hne
    have h3 := H.left μ (hd μ hμ hne) u
    rw [hu, sub_self, map_zero] at h3
    exact hu0 h3.symm
  have k1 : ContinuousAt (cauchyRes R c₁ r₁) lam :=
    (differentiableAt_cauchyRes hr₁.le (hRd.continuousOn.mono hS₁)
      (by rw [mem_sphere]; exact h₁.ne)).continuousAt
  have k2 : ContinuousAt (cauchyRes R c₂ r₂) lam :=
    (differentiableAt_cauchyRes hr₂.le (hRd.continuousOn.mono hS₂)
      (by rw [mem_sphere]; exact h₂.ne)).continuousAt
  have hev : ∀ᶠ z in 𝓝[≠] lam, rieszP R c₁ r₁ - rieszP R c₂ r₂ =
      (z - lam) • (cauchyRes R c₂ r₂ z - cauchyRes R c₁ r₁ z) := by
    have b1 : ∀ᶠ z in 𝓝[≠] lam, dist z c₁ < r₁ :=
      nhdsWithin_le_nhds ((isOpen_ball (x := c₁) (ε := r₁)).mem_nhds h₁)
    have b2 : ∀ᶠ z in 𝓝[≠] lam, dist z c₂ < r₂ :=
      nhdsWithin_le_nhds ((isOpen_ball (x := c₂) (ε := r₂)).mem_nhds h₂)
    filter_upwards [b1, b2, self_mem_nhdsWithin] with z q1 q2 q3
    have hz : z - lam ≠ 0 := sub_ne_zero.mpr q3
    have e1 := resolvent_laurent H hU hRd hcpt hr₁ hS₁ hk₁ (honly hd₁) q1 (hd₁ z q1 q3) q3
    have e2 := resolvent_laurent H hU hRd hcpt hr₂ hS₂ hk₂ (honly hd₂) q2 (hd₂ z q2 q3) q3
    have e3 : (z - lam)⁻¹ • (rieszP R c₁ r₁ - rieszP R c₂ r₂) =
        cauchyRes R c₂ r₂ z - cauchyRes R c₁ r₁ z := by
      rw [smul_sub]
      linear_combination (norm := module) (-1 : ℂ) • e1 + e2
    rw [← e3, smul_smul, mul_inv_cancel₀ hz, one_smul]
  have hP : rieszP R c₁ r₁ = rieszP R c₂ r₂ := by
    have t1 : Tendsto (fun z => (z - lam) • (cauchyRes R c₂ r₂ z - cauchyRes R c₁ r₁ z)) (𝓝[≠] lam)
        (𝓝 ((lam - lam) • (cauchyRes R c₂ r₂ lam - cauchyRes R c₁ r₁ lam))) :=
      (((continuousAt_id.sub continuousAt_const).smul (k2.sub k1)).tendsto).mono_left nhdsWithin_le_nhds
    rw [sub_self, zero_smul] at t1
    have t2 := tendsto_const_nhds.congr' hev
    exact sub_eq_zero.mp (tendsto_nhds_unique t2 t1)
  refine ⟨hP, ?_⟩
  have hev2 : ∀ᶠ z in 𝓝[≠] lam, cauchyRes R c₁ r₁ z = cauchyRes R c₂ r₂ z := by
    filter_upwards [hev, self_mem_nhdsWithin] with z q1 q3
    have hz : z - lam ≠ 0 := sub_ne_zero.mpr q3
    rw [hP, sub_self] at q1
    exact (sub_eq_zero.mp ((smul_eq_zero.mp q1.symm).resolve_left hz)).symm
  exact tendsto_nhds_unique ((k1.tendsto).mono_left nhdsWithin_le_nhds)
    (((k2.tendsto).mono_left nhdsWithin_le_nhds).congr' (hev2.mono fun z q => q.symm))

end Indep

set_option maxHeartbeats 1600000 in
/-- **The contour of the fast eigenvalue** (`fasttransferv4:contour`) for every realization of the
constructed family. -/
theorem fast_contour_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {Ω : ℝ} {l : ℝ → ℝ}, FastEigenvalue ν Ω l → ∃ C β₀ : ℝ, 0 < C ∧ ∀ β ≥ β₀,
        ∀ D : ProfileCoupledData ν β (refA ν β), ∃ (c : ℂ) (r : ℝ), 0 < r ∧
          sphere c r ⊆ nonEig D.linOp ∧ dist (l β : ℂ) c ≤ r / 2 ∧
          (∀ z, dist z c < r → z ≠ (l β : ℂ) → z ∈ nonEig D.linOp) ∧
          (∀ z ∈ sphere c r, ‖D.res z‖ ≤ C / Dyn.refP ν β ^ 2) ∧ ‖rieszP D.res c r‖ ≤ C ∧
          Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
            H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 := by
  obtain ⟨ε_star, hε, h5⟩ := SpecChain.fasttransferv4_theorem_family canonColdFamily
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  intro Ω l hl
  obtain ⟨hν1, hν2, Ω₁, ρ, C, CN, Cp, β₀, hΩ₁, hρ, hρ4, hC, hCN, -, hinner, hall⟩ :=
    h5 (c_strip := 1 / 4) (A₀ := 2) hL1 hL2 (by norm_num) le_rfl le_rfl
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨β₁, h1⟩ := hl.eig
  obtain ⟨β₂, h2⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have t1 : ∀ᶠ β in atTop, 2 * CN * (refA ν β ^ 44 / Dyn.refP ν β) < ρ / 2 := by
    have := (pow_div_scale hνI 44).const_mul (2 * CN)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by linarith))
  have t2 : ∀ᶠ β in atTop, refA ν β / Dyn.refP ν β < min (Ω₁ / 16) 1 := by
    have := pow_div_scale hνI 1
    simp only [pow_one] at this
    exact this.eventually (gt_mem_nhds (lt_min (by linarith) one_pos))
  obtain ⟨β₃, h3⟩ := eventually_atTop.mp (t1.and t2)
  refine ⟨max C (4 * C), max (max β₀ β₁) (max β₂ β₃), lt_max_of_lt_left hC, fun β hβ D => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b0, b1⟩, b2, b3⟩ := hβ
  obtain ⟨ha, Pr, R, Ps, lf, hPs, hE, hμ, -, hF, HR, ⟨ξm, hξm, hmax, hPseq⟩, hlf0, hlf1, hlf2, -, hsph,
    hres, hPf, -, hrank, hu, -⟩ := hall β b0
  have hfac := h2 β b2 ν hνI
  have hP8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := hfac.hPb
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have ha5 : (50000 : ℝ) ≤ refA ν β := hfac.ha
  have hPseq' : Ps = ThermoBlowup.refP canonK canonK' ν β := by
    rw [hPseq]; unfold ThermoBlowup.refP asmP; rw [refWmax_eq hξm hmax]
  obtain ⟨hs1, hs2⟩ := hfac.hP
  rw [← hPseq'] at hs1 hs2
  have hs1' : Dyn.refP ν β / 2 ≤ Ps := hs1
  have hop : D.linOp = coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) :=
    linOp_eq_of_profile hν1 hν2 hν0 ha Pr hE hμ hF D
  rw [← hop] at HR hsph
  obtain ⟨q1, q2⟩ := h3 β b3
  -- the size of the scale
  have hPs1 : 1 ≤ Ps := by linarith
  have hPa : refA ν β < Ω₁ / 16 * Dyn.refP ν β ∧ refA ν β < Dyn.refP ν β := by
    rw [div_lt_iff₀ hP0] at q2
    constructor
    · exact q2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hP0.le)
    · have := mul_le_mul_of_nonneg_right (min_le_right (Ω₁ / 16) 1) hP0.le
      linarith
  have hPsa : refA ν β ≤ Ω₁ / 8 * Ps ^ 2 := by
    have h6 : Dyn.refP ν β ≤ 2 * Ps := by linarith
    have h7 : Ps ≤ Ps ^ 2 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h6 (by linarith : 0 ≤ Ω₁ / 16)
    have h9 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ Ω₁ / 8)
    linarith [hPa.1]
  have hP2 : 0 < Ps ^ 2 := by positivity
  -- the spectrum in the disc
  obtain ⟨-, hl3, hspec⟩ := h1 β b1
  obtain ⟨hspec1, -⟩ := hspec D
  have hdisc : ∀ z : ℂ, dist z ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) < ρ * Ps ^ 2 → 3 * refA ν β ≤ z.re := by
    intro z hz
    have h6 : |z.re - Ps ^ 2 * Ω₁| ≤ dist z ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) := by
      rw [dist_eq_norm]
      have := Complex.abs_re_le_norm (z - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ))
      rwa [Complex.sub_re, Complex.ofReal_re] at this
    have h7 := (abs_lt.mp (h6.trans_lt hz)).1
    have h8 : ρ * Ps ^ 2 ≤ Ω₁ / 4 * Ps ^ 2 := mul_le_mul_of_nonneg_right hρ4.le hP2.le
    linarith
  have hr0 : 0 < ρ * Ps ^ 2 := by positivity
  -- the eigenvalue of the theorem is `l β`
  have hdist : |lf - Ps ^ 2 * Ω₁| ≤ ρ * Ps ^ 2 / 2 := by
    have h6 : |lf - Ps ^ 2 * Ω₁| = |lf / Ps ^ 2 - Ω₁| * Ps ^ 2 := by
      rw [← abs_of_pos hP2, ← abs_mul, abs_of_pos hP2, sub_mul, div_mul_cancel₀ _ hP2.ne', mul_comm Ω₁]
    have h7 : |lf / Ps ^ 2 - Ω₁| ≤ ρ / 2 := by
      refine hlf1.trans (le_trans ?_ q1.le)
      rw [div_le_iff₀ (by linarith)]
      have h8 : 2 * CN * (refA ν β ^ 44 / Dyn.refP ν β) * Ps =
          CN * refA ν β ^ 44 * (2 * Ps / Dyn.refP ν β) := by field_simp
      show CN * refA ν β ^ 44 ≤ _
      rw [h8]
      refine le_mul_of_one_le_right (mul_nonneg hCN.le (pow_nonneg (by linarith) _)) ?_
      rw [le_div_iff₀ hP0]; linarith
    rw [h6]
    calc |lf / Ps ^ 2 - Ω₁| * Ps ^ 2 ≤ ρ / 2 * Ps ^ 2 := mul_le_mul_of_nonneg_right h7 hP2.le
      _ = ρ * Ps ^ 2 / 2 := by ring
  have hdl : ∀ m : ℝ, dist (m : ℂ) ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) = |m - Ps ^ 2 * Ω₁| := fun m => by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hlfin : dist (lf : ℂ) ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) < ρ * Ps ^ 2 := by
    rw [hdl]; linarith
  -- the Riesz projections agree
  have hcong : rieszP D.res ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) (ρ * Ps ^ 2) =
      rieszP R ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) (ρ * Ps ^ 2) := rieszP_congr hr0.le fun z hz =>
    D.hres.eq_of_isResolventOn HR (hsph hz)
  have hlf : lf = l β := by
    obtain ⟨u₀, hu0, hu1, -⟩ := hu
    rw [← hop] at hu1
    have hne : (lf : ℂ) ∉ nonEig D.linOp := fun h6 => hu0 (h6 u₀ hu1)
    have h7 := (hspec1 _ (hdisc _ hlfin)).mp hne
    exact Complex.ofReal_injective h7
  refine ⟨((Ps ^ 2 * Ω₁ : ℝ) : ℂ), ρ * Ps ^ 2, hr0, hsph, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hlf, hdl]; exact hdist
  · intro z hz hzl
    by_contra h7
    exact hzl ((hspec1 z (hdisc z hz)).mp h7)
  · intro z hz
    rw [D.hres.eq_of_isResolventOn HR (hsph hz)]
    refine (hres z hz).trans ?_
    rw [div_le_div_iff₀ hP2 (by positivity)]
    have h6 : Dyn.refP ν β ^ 2 ≤ 4 * Ps ^ 2 := by nlinarith
    calc C * Dyn.refP ν β ^ 2 ≤ C * (4 * Ps ^ 2) := mul_le_mul_of_nonneg_left h6 hC.le
      _ = 4 * C * Ps ^ 2 := by ring
      _ ≤ max C (4 * C) * Ps ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) hP2.le
  · rw [hcong]; exact hPf.trans (le_max_left _ _)
  · rw [hcong]; exact hrank

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The Riesz projection of a mode has rank one. -/
lemma finrank_mode {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (i : ModeIdx) :
    Module.finrank ℂ (LinearMap.range (rieszP D.res (S.eig i : ℂ) (S.rad i) :
      H2Space a →ₗ[ℂ] H2Space a)) = 1 := by
  have h1 : LinearMap.range (rieszP D.res (S.eig i : ℂ) (S.rad i) : H2Space a →ₗ[ℂ] H2Space a) =
      Submodule.span ℂ {(S.phi i : H2Space a)} := by
    apply le_antisymm
    · rintro _ ⟨U, rfl⟩
      show rieszP D.res (S.eig i : ℂ) (S.rad i) U ∈ _
      rw [S.hpsi_riesz]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨S.phi i, ?_⟩
      show rieszP D.res (S.eig i : ℂ) (S.rad i) (S.phi i) = _
      rw [S.hpsi_riesz, S.hbiorth, ite_eq_left rfl, one_smul]
  rw [h1]
  exact finrank_span_singleton (phi_ne_zero S i)

set_option maxHeartbeats 1600000 in
/-- **The row and the reduced resolvent of the fast mode** (Lemma `uc8:fast`, first two assertions): in the
Hilbert normalization `‖φ_f‖ = 1`, `‖ψ_f‖ ≤ C`, `‖S_f‖ ≤ CP⁻²` and `‖Π_f‖ ≤ C`. -/
theorem fast_row_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ},
      IsNamed PF lam → ∀ G : SmoothModes PF lam,
      (∀ β (hβ : βmin ≤ β), G.g .fast β ^ 2 * (‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
        ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ^ 2) = 1) →
      ∃ C β₀ : ℝ, 0 < C ∧ G.βs ≤ β₀ ∧ ∀ β, β₀ < β → ∀ h₀ : βmin ≤ β,
        ‖G.psi .fast h₀‖ ≤ C ∧ ‖G.redS .fast h₀‖ ≤ C / Dyn.refP ν β ^ 2 ∧
        ‖rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast)‖ ≤ C := by
  obtain ⟨ε_star, hε, h1⟩ := fast_contour_family
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  intro ω βmin PF lam h G hG
  obtain ⟨Ω, hl⟩ := h.named.fast
  obtain ⟨C, β₁, hC, h2⟩ := h1 hL1 hL2 hl
  refine ⟨2 * C, max G.βs β₁, by linarith, le_max_left _ _, fun β hβ h₀ => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨hb, b1⟩ := hβ
  obtain ⟨c, r, hr, hS, hd, hdisc, hres, hP, hrank⟩ := h2 β b1.le (PF.coupled β h₀)
  rw [← h.eig_eq β h₀ .fast] at hd hdisc
  have hd' : dist ((PF.five β h₀).eig .fast : ℂ) c < r := by linarith
  obtain ⟨e1, e2⟩ := cauchyRes_indep (PF.coupled β h₀).hres (PF.coupled β h₀).hres_open
    (PF.coupled β h₀).hres_diff (PF.coupled β h₀).hres_cpt ((PF.five β h₀).hrad_pos .fast) hr
    (sphere_sub (PF.five β h₀) .fast) hS (finrank_mode (PF.five β h₀) .fast) hrank
    (by rw [dist_self]; exact (PF.five β h₀).hrad_pos .fast) hd'
    (fun z hz => disc_sub (PF.five β h₀) .fast z hz.le) hdisc
  have hM : 0 ≤ C / Dyn.refP ν β ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun U => ?_
    have h5 : rieszP (PF.coupled β h₀).res ((PF.five β h₀).eig .fast : ℂ) ((PF.five β h₀).rad .fast) U =
        G.psi .fast h₀ U • G.phi .fast h₀ := by
      rw [(PF.five β h₀).hpsi_riesz, G.psi_eq .fast h₀ hb, G.phi_eq .fast h₀ hb, smul_smul]
      congr 1
      have := Complex.ofReal_ne_zero.mpr (G.g_ne .fast β)
      field_simp
    have h6 : ‖G.psi .fast h₀ U‖ * ‖G.phi .fast h₀‖ ≤ C * ‖U‖ := by
      rw [← norm_smul, ← h5, e1]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    have h7 : 1 / 2 ≤ ‖G.phi .fast h₀‖ := by
      have h8 := hG β h₀
      have h9 : ‖(G.phi .fast h₀).1‖ ^ 2 + ‖(G.phi .fast h₀).2‖ ^ 2 = 1 := by
        rw [← h8, G.phi_eq .fast h₀ hb]
        show ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).1‖ ^ 2 +
          ‖(G.g .fast β : ℂ) • ((PF.five β h₀).phi .fast : H2Space (refA ν β)).2‖ ^ 2 = _
        rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]
        ring
      have k1 := norm_fst_le (G.phi .fast h₀)
      have k2 := norm_snd_le (G.phi .fast h₀)
      by_contra h10
      push Not at h10
      have k3 : ‖(G.phi .fast h₀).1‖ ^ 2 < (1 / 2) ^ 2 :=
        pow_lt_pow_left₀ (k1.trans_lt h10) (norm_nonneg _) two_ne_zero
      have k4 : ‖(G.phi .fast h₀).2‖ ^ 2 < (1 / 2) ^ 2 :=
        pow_lt_pow_left₀ (k2.trans_lt h10) (norm_nonneg _) two_ne_zero
      linarith
    have h8 := mul_le_mul_of_nonneg_left h7 (norm_nonneg (G.psi .fast h₀ U))
    linarith
  · unfold SmoothModes.redS
    rw [e2]
    refine (norm_cauchyRes_le hr hM hres hd).trans (le_of_eq (by ring))
  · rw [e1]; linarith

end ThermoBlowup.Exact
