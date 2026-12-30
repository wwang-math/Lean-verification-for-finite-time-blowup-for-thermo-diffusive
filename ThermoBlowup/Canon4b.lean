/-
Copyright (c) 2026. All rights reserved.

# Track R — Weak Gauge, Amplitude Diagonal, Rows, and Functional (`Canon4b.lean`)

Proves the rigid Rule-5 canonical versions of Items 2, 3, 4, and 5b of `TRACK_R_rigid_statements.md`
for the named objects in `ThermoBlowup.Canon`:

- **Item 3** (`weakgaugev4_theorem_canon`): `C¹` regularity, realness, unit moving Gaussian norm,
  continuous sign, rank-1 factorization, and all three terms of `weakgaugev4:bounds` for
  `Canon.phiSdom`, `Canon.psiSdom`.
- **Item 4** (`ampdiagv4_cold_canon`, `ampdiagv4_theorem_canon`): cold fuel derivative bound on
  `[0, stripX (Canon.Ps) (-100 log (Canon.Ps))]`, sharp diagonal pairing bound
  `‖Canon.psiA (β₀ • deriv Canon.phiAdom β₀)‖ ≤ C_diag (a₀+1)^k_diag μ P_b`, exact cancellation
  `(β₀ • deriv Canon.ellAdom β₀) φ_amp + ψ_amp φ̇_amp = 0`, and dual bound.
- **Item 5b** (`centralgraphv4_rows_canon`): `centralgraphv4:offrow` and `centralgraphv4:rowformula`
  for `Canon.psiSdom`, `Canon.ellAdom`, and every differentiable rescaling; unconditional bounds
  `‖β₀ • deriv Canon.psiSdom β₀‖, ‖β₀ • deriv Canon.ellAdom β₀‖ ≤ C_row (a₀ + 1)^k_row`;
  Gaussian density derivative convention and `ax2Op` graph moment correction bounds.
- **Item 2** (`ampparamv4_functional_canon`): `ContDiffOn ℝ 1 (Canon.ellAdom ...)`, fixed-space
  eigenrow identification with `Canon.ellChiAmp` (globally for all `a₁ / 2 < Canon.a β₀`, and
  cross-parameter equality `Canon.ellAdom ... t = Canon.ellChiAmp ... t a₀` on `ball β₀ δ`),
  moving-weight density representation `ampparamv4:rowconvention` on all compactly supported inputs,
  eigenvalue gap, and unconditional `ampparamv4:oneconnection` for `Canon.phiSdom` and every
  differentiable rescaling `t ↦ κ t • Canon.phiSdom ... t` with `κ β₀ = 1` (zero numerator hypotheses).

Every existential binder in every headline theorem is strictly a constant (`ℝ`/`ℕ`), a proof, or
the local ball radius `δ : ℝ`.
-/
import ThermoBlowup.Canon4
import ThermoBlowup.Wave2_W4
import ThermoBlowup.Wave2_W10
import ThermoBlowup.Wave2_W12

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.Canon

open Wave2

/-! ### Section 1: Item 3 — `weakgaugev4:theorem` (`Canon.phiSdom`, `Canon.psiSdom`) -/

section WeakGaugeCanon

variable {K K' : ℝ → ℝ → ℝ}

/-- Opaque `Prop`-valued bundle for `weakgaugev4:theorem` on `Canon.phiSdom`, `Canon.psiSdom`,
and companion `Canon.phiAdom`, `Canon.ellAdom` (reused in `Canon4b`, `Canon5`, `Canon6`). -/
structure CanonWeakGaugeAt (K K' : ℝ → ℝ → ℝ) {ν N₀ : ℝ}
    (C_red C_rhs C_proj C_wg C_col : ℝ) (k_red k_rhs k_proj k_wg k_col : ℕ)
    (β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hproj : CanonProjAt K K' (N₀ := N₀) C_red C_rhs C_proj k_red k_rhs k_proj β₀ hν1 hν2 ha₀ δ
  hphiS_cd : ContDiffOn ℝ 1 (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hpsiS_cd : ContDiffOn ℝ 1 (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ)
  hphiS_0 : Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ β₀ =
    dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀)
  hpsiS_0 : Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ β₀ =
    Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  hball : ∀ t ∈ ball β₀ δ,
    dom0StarL ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
      Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t ∧
    Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
      (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
    Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) =
      Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t ∧
    Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) = 1 ∧
    0 < (inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).1
          (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)).1 +
        inner ℂ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)).2
          (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)).2).re ∧
    (∀ g : H2 (Canon.a K K' ν β₀),
      Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) =
      Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g) ∧
    Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
      (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) = 1 ∧
    (∀ g : H2 (Canon.a K K' ν β₀),
      dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
        Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g •
          dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t))
  hcancel_S :
    (β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)
        (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) +
      Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
        (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)) = 0
  hwg_bd :
    ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)‖ +
    ‖Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
      (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ +
    ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤
      C_wg * (Canon.a K K' ν β₀ + 1) ^ k_wg
  hcol_A_bd :
    ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)‖ ≤
      C_col * (Canon.a K K' ν β₀ + 1) ^ k_col

/-- Shrinking a `CanonDomPertAt` bundle to any smaller radius `0 < δ' ≤ δ`. -/
lemma CanonDomPertAt.mono {ν N₀ β₀ δ δ' : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha₀ : 0 < Canon.a K K' ν β₀}
    (P : CanonDomPertAt K K' (N₀ := N₀) β₀ hν1 hν2 ha₀ δ) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    CanonDomPertAt K K' (N₀ := N₀) β₀ hν1 hν2 ha₀ δ' :=
  have hsub : ball β₀ δ' ⊆ ball β₀ δ := Metric.ball_subset_ball hle
  ⟨hδ', P.ha800, P.hA_cd.mono hsub, P.hMu_cd.mono hsub, P.hL_cd.mono hsub,
    fun t ht => P.hLdot t (hsub ht),
    fun z hz => ⟨(P.hRdom z hz).1.mono hsub, fun t ht => (P.hRdom z hz).2 t (hsub ht)⟩,
    P.hPiS_cd.mono hsub, P.hPiA_cd.mono hsub, P.hPiC_cd.mono hsub,
    fun t ht => P.hball_spec t (hsub ht),
    P.hPiS_0, P.hPiA_0, P.hPiC_0, P.hPiS_fac0, P.hPiA_fac0,
    P.hlamS_cd.mono hsub, P.hlamA_cd.mono hsub, P.hphiA_cd.mono hsub, P.hellA_cd.mono hsub,
    P.hphiA_0, P.hellA_0, fun t ht => P.hphiA_ball t (hsub ht)⟩

/-- Shrinking a `CanonProjAt` bundle to any smaller radius `0 < δ' ≤ δ`. -/
lemma CanonProjAt.mono {ν N₀ C_red C_rhs C_proj : ℝ} {k_red k_rhs k_proj : ℕ}
    {β₀ δ δ' : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1} {ha₀ : 0 < Canon.a K K' ν β₀}
    (P : CanonProjAt K K' (N₀ := N₀) C_red C_rhs C_proj k_red k_rhs k_proj β₀ hν1 hν2 ha₀ δ)
    (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    CanonProjAt K K' (N₀ := N₀) C_red C_rhs C_proj k_red k_rhs k_proj β₀ hν1 hν2 ha₀ δ' :=
  ⟨P.hdom.mono hδ' hle, P.hSU, P.hSV, P.hAU, P.hAV, P.hS_red, P.hrieszC_split,
    P.hRHS_S, P.hRHS_A, P.hProj_bd, P.hpsiS_n, P.hpsiA_n, P.hgraphS, P.hgraphA,
    P.hamp_action, P.hdA, P.hdA_bd, P.hnum_as, P.hμP_bd⟩

set_option maxHeartbeats 2400000 in
theorem canon_weakgauge_bundle (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_red C_rhs C_proj C_wg C_col : ℝ) (k_red k_rhs k_proj k_wg k_col : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧ 0 ≤ C_wg ∧ 0 ≤ C_col ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
            k_red k_rhs k_proj k_wg k_col β₀ hν1 hν2 ha₀ δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  obtain ⟨C_red, C_rhs, C_proj, k_red, k_rhs, k_proj, hCred0, hCrhs0, hCproj0, β_pr, hpr⟩ :=
    canon_proj_bundle hF hν1 hν2 hN₀
  obtain ⟨C_wg_w, _, _, C_col, _, _, _, k_wg_w, _, _, k_col,
    hCwgw0, _, _, hCcol0, _, _, _, β_wg, hwg⟩ := weakgaugev4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨β_eqA, heqA⟩ := actualLamA_and_rieszAN0_eq_family hF hν1 hν2 hN₀
  obtain ⟨C_wg, hCwg_eq⟩ : ∃ x : ℝ, x = C_wg_w + C_proj * C_proj + C_proj * C_wg_w := ⟨_, rfl⟩
  obtain ⟨k_wg, hkwg_eq⟩ : ∃ k : ℕ, k = max k_wg_w (max (k_proj + k_proj) (k_proj + k_wg_w)) := ⟨_, rfl⟩
  have hCwg0 : 0 ≤ C_wg := by rw [hCwg_eq]; positivity
  refine ⟨C_red, C_rhs, C_proj, C_wg, C_col, k_red, k_rhs, k_proj, k_wg, k_col,
    hCred0, hCrhs0, hCproj0, hCwg0, hCcol0, max (max β_pr β_wg) (max β_st (β_eqA + 1)), fun β₀ hβ₀ => ?_⟩
  have hβ_pr : β_pr ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ_wg : β_wg ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ₀
  have hβ_st : β_st ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ₀
  have hβ_eqA1 : β_eqA + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ₀
  obtain ⟨ha₀, δ_p, Prj⟩ := hpr β₀ hβ_pr
  obtain ⟨_, hst₀⟩ := hst β₀ hβ_st
  obtain ⟨ha800, hc₀, _, _, _, _, _, _, _, _,
    hlamS_neg, hlamS_le1, hlamA_pos, hlamA_le1, hlam_ne,
    hSs, hdistS₀, _, _, _, _, _, _, hS0, _,
    hφS_eig, hφS_hilb, hφS_star, _, _, _,
    hφA_eig, hφA_0, _,
    hψS_1, hψS_A, hψA_S, hψA_1,
    hrieszS_fac, hrieszA_fac, hψS_eig, hψA_eig, _, _, _⟩ := hst₀ ha₀
  obtain ⟨ha_w, Pr_w, δ_w, _, _, φ_s_w, φ_a_w, ψ_s_w, lamS_w, _, φS_w, _, _,
    hδ_w, _, hPE_w, hPμ_w, hPF_w, _, _, _, _,
    hlamS_w_neg, hlamS_w_le1, _, _, _, hactS_w, _,
    hφS_w_eig, hφS_w_hilb, hφS_w_star, _, _, _, _, _,
    hψS_w_1, _, _, _, _, _, _,
    _, _, _, _, _, _, hφs_w_cd, _, hφa_w_cd, _,
    hball_w, hφs_w_0, _, _, _, _,
    hwg_bd_w, _, _, hcol_A_w, _, hψS_w_eig, _⟩ := hwg β₀ hβ_wg
  let a₀ : ℝ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let φS_w' : (ouDomain ha₀).prod (ouDomain ha₀) := φS_w
  let ψ_s_w0 : H₀ →L[ℂ] ℂ := ψ_s_w β₀
  let φ_s_w' : ℝ → dom0Submodule ha₀ := φ_s_w
  let φ_a_w' : ℝ → dom0Submodule ha₀ := φ_a_w
  let P := Prj.hdom
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := (res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hS0
  have hr₀ : 0 < r₀ := by positivity
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [ha800]
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS g • (φS : H₀) + ψA g • (φA : H₀) := fun g => by
    change Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ g = _
    rw [Prj.hrieszC_split, add_apply, hrieszS_fac g, hrieszA_fac g]
  -- Match `L_dom_w` with `Canon.Ldom`
  have hbase_w : baseCoupledDom ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) =
      baseCoupledDom ha₀ hν1 hν2.le (Canon.prof K K' ν β₀).Vm (Canon.prof K K' ν β₀).Bm
        ((Canon.prof K K' ν β₀).Cm hν0) ((Canon.prof K K' ν β₀).Rm hν0) :=
    ContinuousLinearMap.ext fun u => by
      rw [baseCoupledDom_apply, baseCoupledDom_apply]
      exact CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE_w.trans hc₀.1.symm)
        (fun x => (hPF_w x).trans (congrFun hc₀.2.2 x).symm) (hPμ_w.trans hc₀.2.1.symm) (dom0ToDom ha₀ u)
  have hL_w_eq : ∀ t : ℝ, ∀ u : dom0Submodule ha₀,
      physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) t u =
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t u := fun t u => by
    unfold Canon.Ldom physOpDom
    rw [hbase_w]
  have hL_w0 : coupledOp ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) = L₀ :=
    funext fun u => CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hPE_w.trans hc₀.1.symm)
      (fun x => (hPF_w x).trans (congrFun hc₀.2.2 x).symm) (hPμ_w.trans hc₀.2.1.symm) u
  -- Align `φS_w' = (s : ℂ) • φS` with `s ∈ {1, -1}` (both have Hilbert unit norm!)
  have hφS_ne : (φS : H₀) ≠ 0 := by
    intro h0; have := hφS_hilb; unfold hilbNormSq at this; rw [h0] at this; simp at this
  have hsign_s : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ φS_w'.1 = (s : ℂ) • (φS : H₀) := by
    have hdist : dist (lamS_w : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS_w_le1, ha800]
    have hφS_w_eig' : L₀ φS_w' = (lamS_w : ℂ) • φS_w'.1 := by rw [← hL_w0]; exact hφS_w_eig
    have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φS_w' hφS_w_eig' hdist).symm.trans (hP0_split φS_w'.1)
    have hA0 : ψA φS_w'.1 = 0 := by
      have h := hψA_eig φS_w'; rw [hφS_w_eig', ψA.map_smul (lamS_w : ℂ), smul_eq_mul] at h
      have hsub : ((Canon.lamA K K' ν β₀ : ℂ) - (lamS_w : ℂ)) * ψA φS_w'.1 = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hsub).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamA_pos, hlamS_w_neg])))
    rw [hA0, zero_smul, add_zero] at hU
    have hstar : conj (ψS φS_w'.1) = ψS φS_w'.1 := by
      have h := congrArg star hU; rw [show star φS_w'.1 = φS_w'.1 from hφS_w_star, Prod_Lp_star_smul, hφS_star] at h
      have hsub : (conj (ψS φS_w'.1) - ψS φS_w'.1) • (φS : H₀) = 0 := by rw [sub_smul, ← h, ← hU, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hφS_ne)
    have him : (ψS φS_w'.1).im = 0 := by
      have := congrArg Complex.im hstar; simp only [Complex.conj_im] at this; linarith
    let s : ℝ := (ψS φS_w'.1).re
    have hsC : ψS φS_w'.1 = (s : ℂ) := Complex.ext rfl (by simp [him])
    rw [hsC] at hU
    have hsq : s ^ 2 = 1 := by
      have h1 : ‖φS_w'.1.1‖ ^ 2 + ‖φS_w'.1.2‖ ^ 2 = s ^ 2 * (‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2) := by
        rw [hU, Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs]; ring
      have hφS_w_hilb' : ‖φS_w'.1.1‖ ^ 2 + ‖φS_w'.1.2‖ ^ 2 = 1 := hφS_w_hilb
      change ‖(φS : H₀).1‖ ^ 2 + ‖(φS : H₀).2‖ ^ 2 = 1 at hφS_hilb
      rw [hφS_w_hilb', hφS_hilb, mul_one] at h1; exact h1.symm
    exact ⟨s, sq_eq_one_iff.mp hsq, hU⟩
  obtain ⟨s, hs_pm, hφS_w_eq⟩ := hsign_s
  have hs_sq : s ^ 2 = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs_pm with rfl | rfl <;> norm_num
  have hs_C2 : (s : ℂ) * (s : ℂ) = 1 := by norm_cast; rw [← sq, hs_sq]
  -- Align `ψS = (s : ℂ) • ψ_s_w0`
  have hψS_w_eq : ψS = (s : ℂ) • ψ_s_w0 := by
    have hdistS0 : dist (Canon.lamS K K' ν β₀ : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamS_le1, ha800]
    have hψe : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψ_s_w0 (L₀ U) = (Canon.lamS K K' ν β₀ : ℂ) * ψ_s_w0 (U : H₀) := by
      intro U; rw [← hL_w0, show Canon.lamS K K' ν β₀ = lamS_w from hactS_w]; exact hψS_w_eig U
    have hA0 : ψ_s_w0 (φA : H₀) = 0 := by
      have h := hψe φA; rw [hφA_eig, ψ_s_w0.map_smul (Canon.lamA K K' ν β₀ : ℂ), smul_eq_mul] at h
      have hsub : ((Canon.lamA K K' ν β₀ : ℂ) - (Canon.lamS K K' ν β₀ : ℂ)) * ψ_s_w0 (φA : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne.symm))
    have hS1 : (s : ℂ) * ψ_s_w0 (φS : H₀) = 1 := by
      have h : ψ_s_w0 φS_w'.1 = 1 := hψS_w_1
      rw [hφS_w_eq, ψ_s_w0.map_smul (s : ℂ), smul_eq_mul] at h; exact h
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdistS0 hψe g
    rw [hP0_split g, map_add, ψ_s_w0.map_smul, ψ_s_w0.map_smul, hA0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hP
    change ψS g = (s : ℂ) * ψ_s_w0 g
    calc ψS g = ψS g * ((s : ℂ) * ψ_s_w0 (φS : H₀)) := by rw [hS1, mul_one]
      _ = (s : ℂ) * (ψS g * ψ_s_w0 (φS : H₀)) := by ring
      _ = (s : ℂ) * ψ_s_w0 g := by rw [hP]
  -- Define continuous Hilbert inner-product functional `F g = ⟨φS.1, g.1⟩ + ⟨φS.2, g.2⟩`
  let F : H₀ →L[ℂ] ℂ :=
    (innerSL ℂ (φS : H₀).1).comp (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀))) +
    (innerSL ℂ (φS : H₀).2).comp (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₀)) (Lp ℂ 2 (ouMeasure a₀)))
  have hF_apply : ∀ g : H₀, F g = inner ℂ (φS : H₀).1 g.1 + inner ℂ (φS : H₀).2 g.2 := fun g => rfl
  let w_s : ℝ → dom0Submodule ha₀ := fun t => (s : ℂ) • φ_s_w' t
  let v_sec : ℝ → dom0Submodule ha₀ :=
    movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (dom0OfDom ha₀ φS)
  have hv_at_β₀ : v_sec β₀ = dom0OfDom ha₀ φS := by
    have hPi0 : Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ β₀ (φS : H₀) = dom0OfDom ha₀ φS :=
      dom0Incl_injective ha₀ (by rw [P.hPiS_fac0, hψS_1, one_smul, dom0Incl_dom0OfDom])
    have hst0 : dom0StarL ha₀ (dom0OfDom ha₀ φS) = dom0OfDom ha₀ φS :=
      dom0Incl_injective ha₀ (by rw [dom0Incl_dom0StarL, dom0Incl_dom0OfDom, hφS_star])
    unfold v_sec movingRealSection
    rw [dom0Incl_dom0OfDom, hPi0, hst0, ← two_smul ℂ (dom0OfDom ha₀ φS), smul_smul]
    norm_num
  have hF_φS : F (φS : H₀) = 1 := by
    rw [hF_apply, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change ((‖(φS : H₀).1‖ : ℂ) ^ 2) + ((‖(φS : H₀).2‖ : ℂ) ^ 2) = 1
    norm_cast
  -- Continuity of `t ↦ (F (dom0Incl (v_sec t))).re` at `β₀` (value `1 > 0`), yielding a shrunk ball `ball β₀ δ`
  have hδ1 : 0 < min δ_p δ_w := lt_min P.hδ hδ_w
  have hv_contAt : ContinuousAt (fun t => (F (dom0Incl ha₀ (v_sec t))).re) β₀ := by
    have hPi_c : ContinuousAt (fun t => Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (dom0OfDom ha₀ φS))) β₀ :=
      ((P.hPiS_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).clm_apply
        continuousAt_const)
    let symL : dom0Submodule ha₀ →L[ℝ] dom0Submodule ha₀ :=
      (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (dom0Submodule ha₀) + dom0StarL ha₀)
    have hv_eq_sym : v_sec = fun t => symL (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (dom0OfDom ha₀ φS))) :=
      funext fun t => by
        unfold v_sec movingRealSection
        simp only [symL, smul_apply, add_apply, ContinuousLinearMap.id_apply]
        exact dom0Incl_injective ha₀ (by rw [map_smul, (dom0Incl ha₀).map_smul_of_tower, Complex.coe_smul]; rfl)
    have hv_c : ContinuousAt v_sec β₀ := by
      rw [hv_eq_sym]; exact symL.continuous.continuousAt.comp hPi_c
    exact Complex.continuous_re.continuousAt.comp
      ((F.continuous.comp (dom0Incl ha₀).continuous).continuousAt.comp hv_c)
  have hpos_ev : ∀ᶠ t in 𝓝 β₀, 0 < (F (dom0Incl ha₀ (v_sec t))).re :=
    hv_contAt.eventually (isOpen_Ioi.mem_nhds
      (show 0 < (F (dom0Incl ha₀ (v_sec β₀))).re by rw [hv_at_β₀, dom0Incl_dom0OfDom, hF_φS]; norm_num))
  obtain ⟨δ_pos, hδ_pos, hball_pos⟩ := Metric.eventually_nhds_iff.mp hpos_ev
  let δ : ℝ := min (min (min δ_p δ_w) δ_pos) 1
  have hδ : 0 < δ := lt_min (lt_min hδ1 hδ_pos) one_pos
  have hδ_le_p : δ ≤ δ_p := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ_le_w : δ ≤ δ_w := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ_le_pos : δ ≤ δ_pos := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_1 : δ ≤ 1 := min_le_right _ _
  -- Identify `Canon.phiSdom ... t = w_s t = (s : ℂ) • φ_s_w' t` on `ball β₀ δ`!
  have hphiS_eq_w : ∀ t ∈ ball β₀ δ, Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t = w_s t := fun t ht => by
    have ht_p : t ∈ ball β₀ δ_p := Metric.ball_subset_ball hδ_le_p ht
    have ht_w : t ∈ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w ht
    have ht_pos : 0 < (F (dom0Incl ha₀ (v_sec t))).re := hball_pos (lt_of_lt_of_le (Metric.mem_ball.mp ht) hδ_le_pos)
    obtain ⟨hw_star, hw_eig, _, hw_norm, hw_sign, _, _, _, _, _, _⟩ := hball_w t ht_w
    have hw_s_star : dom0StarL ha₀ (w_s t) = w_s t :=
      dom0Incl_injective ha₀ (by
        rw [dom0Incl_dom0StarL]; dsimp only [w_s]
        rw [map_smul, Prod_Lp_star_smul, Complex.conj_ofReal, ← dom0Incl_dom0StarL,
          show dom0StarL ha₀ (φ_s_w' t) = φ_s_w' t from hw_star])
    have hw_s_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (w_s t) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (w_s t) := by
      dsimp only [w_s]
      rw [map_smul, ← hL_w_eq t,
        show physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) t (φ_s_w' t) =
          (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_w' t) from hw_eig,
        map_smul, smul_comm]
    have hw_s_norm : Canon.movingNormSq K K' ν β₀ ha₀ t (w_s t) = 1 := by
      dsimp only [w_s]
      rw [movingNormSq_smul ha₀, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_pow, one_mul]
      exact hw_norm
    have hw_s_sign : 0 < (F (dom0Incl ha₀ (w_s t))).re := by
      have h1 : F (dom0Incl ha₀ (w_s t)) =
          inner ℂ φS_w'.1.1 (dom0Incl ha₀ (φ_s_w' t)).1 +
          inner ℂ φS_w'.1.2 (dom0Incl ha₀ (φ_s_w' t)).2 := by
        rw [hF_apply, hφS_w_eq]; dsimp only [w_s]
        simp only [map_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [h1]; exact hw_sign
    -- Both `v_sec t` and `w_s t` lie in the 1D range of `dom0Incl ∘ Canon.PiS t`
    obtain ⟨_, _, _, _, hPiS_rg, _, hPiS_fix, hPiS_rk1, _⟩ := P.hball_spec t ht_p
    have hv_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (v_sec t) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (v_sec t) := by
      unfold v_sec movingRealSection Canon.Ldom
      rw [map_smul, map_add, physOpDom_dom0StarL]
      change (((1 / 2 : ℝ) : ℂ)) •
        (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (dom0OfDom ha₀ φS))) +
          star (Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (dom0OfDom ha₀ φS))))) = _
      rw [hPiS_rg, Prod_Lp_star_smul, Complex.conj_ofReal,
        ← dom0Incl_dom0StarL, ← smul_add, smul_comm]
      simp only [map_smul, map_add]
    have hw_ne : dom0Incl ha₀ (w_s t) ≠ 0 := by
      intro h0
      have hzero : w_s t = 0 := dom0Incl_injective ha₀ (by simpa using h0)
      rw [hzero] at hw_s_norm
      have h0' : Canon.movingNormSq K K' ν β₀ ha₀ t 0 = 0 := by
        unfold Canon.movingNormSq
        exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by simp [CentralSp.ouRep_zero ha₀ (mem_Ioi.mp hx).le]
      linarith
    let P_op := (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
    let V := LinearMap.range (P_op : H₀ →ₗ[ℂ] H₀)
    have hw_V : dom0Incl ha₀ (w_s t) ∈ V := ⟨dom0Incl ha₀ (w_s t), by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (w_s t))) = _
      rw [hPiS_fix _ hw_s_eig]⟩
    have hv_V : dom0Incl ha₀ (v_sec t) ∈ V := ⟨dom0Incl ha₀ (v_sec t), by
      change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (v_sec t))) = _
      rw [hPiS_fix _ hv_eig]⟩
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (show (⟨dom0Incl ha₀ (w_s t), hw_V⟩ : V) ≠ 0 from
      fun h0 => hw_ne (congrArg Subtype.val h0))).mp hPiS_rk1 ⟨dom0Incl ha₀ (v_sec t), hv_V⟩
    have hvw : v_sec t = c • w_s t := dom0Incl_injective ha₀ (by rw [map_smul]; exact (congrArg Subtype.val hc).symm)
    have hc_im : c.im = 0 := by
      have h1 := congrArg (dom0Incl ha₀) (dom0StarL_movingRealSection ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀) (dom0OfDom ha₀ φS) t)
      change dom0Incl ha₀ (dom0StarL ha₀ (v_sec t)) = dom0Incl ha₀ (v_sec t) at h1
      rw [dom0Incl_dom0StarL, hvw, map_smul, Prod_Lp_star_smul, ← dom0Incl_dom0StarL, hw_s_star] at h1
      have hsub : (conj c - c) • dom0Incl ha₀ (w_s t) = 0 := by rw [sub_smul, h1, sub_self]
      have hcr : conj c = c := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw_ne)
      have := congrArg Complex.im hcr; simp only [Complex.conj_im] at this; linarith
    let r : ℝ := c.re
    have hc_eq : c = (r : ℂ) := Complex.ext rfl (by simp [hc_im])
    rw [hc_eq] at hvw
    have hr_pos : 0 < r := by
      have h1 : (F (dom0Incl ha₀ (v_sec t))).re = r * (F (dom0Incl ha₀ (w_s t))).re := by
        rw [hvw, map_smul, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1] at ht_pos; nlinarith only [ht_pos, hw_s_sign]
    have hnorm_v : Canon.movingNormSq K K' ν β₀ ha₀ t (v_sec t) = r ^ 2 := by
      rw [hvw, movingNormSq_smul ha₀, hw_s_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    unfold Canon.phiSdom Canon.movingUnitCol
    change (((Real.sqrt (Canon.movingNormSq K K' ν β₀ ha₀ t (v_sec t)))⁻¹ : ℝ) : ℂ) • v_sec t = w_s t
    rw [hnorm_v, Real.sqrt_sq hr_pos.le, hvw, smul_smul]
    have hinv : ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 := by norm_cast; exact inv_mul_cancel₀ hr_pos.ne'
    rw [hinv, one_smul]
  -- `C¹` of `Canon.phiSdom`, base values, and pointwise properties on `ball β₀ δ`
  have hphiS_cd : ContDiffOn ℝ 1 (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) := by
    have hφs_w_cd' : ContDiffOn ℝ 1 φ_s_w' (ball β₀ δ_w) := hφs_w_cd
    exact ((hφs_w_cd'.mono (Metric.ball_subset_ball hδ_le_w)).const_smul (s : ℂ)).congr hphiS_eq_w
  have hphiS_0 : Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ β₀ = dom0OfDom ha₀ φS :=
    phiSdom_self hν1 hν2.le ha₀ hSs hdistS₀ hφS_eig hφS_star hφS_hilb
  have hpsiS_0 : Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ β₀ = ψS :=
    psiSdom_self hν1 hν2.le ha₀ hSs hdistS₀ hφS_eig hφS_star hφS_hilb
  -- Explicit `C¹` representation of `Canon.psiSdom` on `ball β₀ δ` via `F`
  let ψ_aux : ℝ → H₀ →L[ℂ] ℂ := fun t =>
    (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)))⁻¹ •
      (F.comp ((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)))
  have hF_ne_ball : ∀ t ∈ ball β₀ δ,
      0 < (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t))).re ∧
      F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) ≠ 0 := fun t ht => by
    have ht_w : t ∈ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w ht
    have hsign_w := (hball_w t ht_w).2.2.2.2.1
    have h1 : F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) =
        inner ℂ φS_w'.1.1 (dom0Incl ha₀ (φ_s_w' t)).1 +
        inner ℂ φS_w'.1.2 (dom0Incl ha₀ (φ_s_w' t)).2 := by
      rw [hphiS_eq_w t ht, hF_apply, hφS_w_eq]; dsimp only [w_s]
      simp only [map_smul, Prod.smul_fst, Prod.smul_snd, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hpos : 0 < (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t))).re := by rwa [h1]
    exact ⟨hpos, fun h0 => by rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos⟩
  have hpsiS_eq_aux : ∀ t ∈ ball β₀ δ, Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t = ψ_aux t := fun t ht => by
    have ht_p : t ∈ ball β₀ δ_p := Metric.ball_subset_ball hδ_le_p ht
    have ht_w : t ∈ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w ht
    obtain ⟨_, _, _, _, _, _, hPiS_fix, hPiS_rk1, _⟩ := P.hball_spec t ht_p
    have hφ_eig : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) := by
      rw [hphiS_eq_w t ht]; dsimp only [w_s]
      rw [map_smul, ← hL_w_eq t,
        show physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) t (φ_s_w' t) =
          (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_w' t) from (hball_w t ht_w).2.1,
        map_smul, smul_comm]
    have hFne := (hF_ne_ball t ht).2
    have hφ_ne : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ≠ 0 := fun h0 =>
      hFne (by rw [h0, map_zero])
    let P_op := (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
    let V := LinearMap.range (P_op : H₀ →ₗ[ℂ] H₀)
    have hφ_V : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ∈ V :=
      ⟨dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t), by
        change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t _) = _
        rw [hPiS_fix _ hφ_eig]⟩
    have hfac : ∀ g : H₀, P_op g = ψ_aux t g • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) := fun g => by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (show (⟨_, hφ_V⟩ : V) ≠ 0 from
        fun h0 => hφ_ne (congrArg Subtype.val h0))).mp hPiS_rk1 ⟨P_op g, ⟨g, rfl⟩⟩
      have hPg : P_op g = c • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) :=
        (congrArg Subtype.val hc).symm
      have hc_eq : c = ψ_aux t g := by
        have h1 := congrArg F hPg
        rw [map_smul, smul_eq_mul] at h1
        change c = (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)))⁻¹ * F (P_op g)
        rw [h1, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hFne, mul_one]
      rwa [hc_eq] at hPg
    exact rankOneDual_eq hφ_ne hfac
  have hpsiS_cd : ContDiffOn ℝ 1 (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) (ball β₀ δ) := by
    refine ContDiffOn.congr (f := ψ_aux) ?_ hpsiS_eq_aux
    have h1 : ContDiffOn ℝ 1 (fun t => (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)))⁻¹) (ball β₀ δ) :=
      (((F.comp (dom0Incl ha₀)).restrictScalars ℝ).contDiff.comp_contDiffOn hphiS_cd).inv fun t ht => (hF_ne_ball t ht).2
    let compF : (H₀ →L[ℂ] dom0Submodule ha₀) →L[ℝ] (H₀ →L[ℂ] ℂ) :=
      ((ContinuousLinearMap.compL ℂ H₀ (dom0Submodule ha₀) ℂ) (F.comp (dom0Incl ha₀))).restrictScalars ℝ
    have h2 : ContDiffOn ℝ 1 (fun t => F.comp ((dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t))) (ball β₀ δ) :=
      (compF.contDiff.comp_contDiffOn (P.hPiS_cd.mono (Metric.ball_subset_ball hδ_le_p))).congr
        fun t _ => ContinuousLinearMap.ext fun _ => rfl
    exact h1.smul h2
  have hball : ∀ t ∈ ball β₀ δ,
      dom0StarL ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) = Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t ∧
      Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ∧
      Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) =
        Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t ∧
      Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) = 1 ∧
      0 < (inner ℂ (φS : H₀).1 (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)).1 +
          inner ℂ (φS : H₀).2 (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)).2).re ∧
      (∀ g : H₀, Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
          (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) =
        Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g) ∧
      Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) = 1 ∧
      (∀ g : H₀, dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
        Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g •
          dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) := fun t ht => by
    have ht_p : t ∈ ball β₀ δ_p := Metric.ball_subset_ball hδ_le_p ht
    have ht_w : t ∈ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w ht
    obtain ⟨hw_star, hw_eig, _, hw_norm, _, _, _, _, _, _, _⟩ := hball_w t ht_w
    obtain ⟨_, _, _, hPiS_idem, _, _, hPiS_fix, hPiS_rk1, _⟩ := P.hball_spec t ht_p
    have hst' : dom0StarL ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
        Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t :=
      dom0StarL_movingUnitCol ha₀ _ _ t
    have heig' : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) =
        (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) := by
      rw [hphiS_eq_w t ht]; dsimp only [w_s]
      rw [map_smul, ← hL_w_eq t,
        show physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) t (φ_s_w' t) =
          (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s_w' t) from hw_eig,
        map_smul, smul_comm]
    have hfix' : Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) =
        Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t := hPiS_fix _ heig'
    have hnorm' : Canon.movingNormSq K K' ν β₀ ha₀ t (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) = 1 := by
      rw [hphiS_eq_w t ht]; dsimp only [w_s]
      rw [movingNormSq_smul ha₀, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_pow, one_mul]
      exact hw_norm
    have hsign' := (hF_ne_ball t ht).1
    have hFne := (hF_ne_ball t ht).2
    have hproj' : ∀ g : H₀, Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) =
        Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g := fun g => by
      rw [hpsiS_eq_aux t ht]; dsimp only [ψ_aux]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, hPiS_idem g]
    have h1' : Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)) = 1 := by
      rw [hpsiS_eq_aux t ht]; dsimp only [ψ_aux]
      simp only [smul_apply, ContinuousLinearMap.comp_apply, hfix', smul_eq_mul, inv_mul_cancel₀ hFne]
    have hfac' : ∀ g : H₀, dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) =
        Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g •
          dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) := fun g => by
      have hφ_ne : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ≠ 0 :=
        fun h0 => hFne (by rw [h0, map_zero])
      let P_op := (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
      let V := LinearMap.range (P_op : H₀ →ₗ[ℂ] H₀)
      have hφ_V : dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) ∈ V :=
        ⟨dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t), by
          change dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t _) = _; rw [hfix']⟩
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ (show (⟨_, hφ_V⟩ : V) ≠ 0 from
        fun h0 => hφ_ne (congrArg Subtype.val h0))).mp hPiS_rk1 ⟨P_op g, ⟨g, rfl⟩⟩
      have hPg : P_op g = c • dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t) :=
        (congrArg Subtype.val hc).symm
      have hc_eq : c = Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀ t g := by
        rw [hpsiS_eq_aux t ht]; dsimp only [ψ_aux]
        have h1 := congrArg F hPg
        rw [map_smul, smul_eq_mul] at h1
        change c = (F (dom0Incl ha₀ (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ t)))⁻¹ * F (P_op g)
        rw [h1, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hFne, mul_one]
      rw [← hc_eq]; exact hPg
    exact ⟨hst', heig', hfix', hnorm', hsign', hproj', h1', hfac'⟩
  -- Derivative transfer for `Canon.phiSdom`, `Canon.psiSdom`, and `Canon.phiAdom`
  have hderiv_S : β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀ = (s : ℂ) • (β₀ • deriv φ_s_w' β₀) := by
    have hev : Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀ =ᶠ[𝓝 β₀] w_s :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ)) hphiS_eq_w
    have hd_w : HasDerivAt φ_s_w' (deriv φ_s_w' β₀) β₀ :=
      ((hφs_w_cd.contDiffAt (isOpen_ball.mem_nhds (Metric.mem_ball_self hδ_w))).differentiableAt one_ne_zero).hasDerivAt
    have hd_ws : HasDerivAt w_s ((s : ℂ) • deriv φ_s_w' β₀) β₀ := hd_w.const_smul (s : ℂ)
    rw [hev.deriv_eq, hd_ws.deriv, smul_comm]
  have h12_sum :
      ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)‖ +
      ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ ≤
        C_wg_w * (a₀ + 1) ^ k_wg_w := by
    have ht1 : ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)‖ =
        ‖dom0Incl ha₀ (β₀ • deriv φ_s_w' β₀)‖ := by
      rw [hderiv_S, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, hs_abs, one_mul]
    have ht2 : ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ =
        ‖ψ_s_w0 (dom0Incl ha₀ (β₀ • deriv φ_s_w' β₀))‖ := by
      rw [hderiv_S, hψS_w_eq, smul_apply, map_smul, ψ_s_w0.map_smul, smul_smul, hs_C2, one_smul]
    have hwg_bd_w' : ‖dom0Incl ha₀ (β₀ • deriv φ_s_w' β₀)‖ +
        ‖ψ_s_w0 (dom0Incl ha₀ (β₀ • deriv φ_s_w' β₀))‖ +
        ‖β₀ • deriv ψ_s_w β₀‖ ≤ C_wg_w * (a₀ + 1) ^ k_wg_w := hwg_bd_w
    rw [ht1, ht2]
    linarith only [hwg_bd_w', norm_nonneg (β₀ • deriv ψ_s_w β₀)]
  obtain ⟨hcancel_S, _, hrow_S_bd⟩ := phys_row_deriv_identity_and_bound hδ (dom0Incl ha₀)
    (P.hPiS_cd.mono (Metric.ball_subset_ball hδ_le_p)) hphiS_cd hpsiS_cd
    (fun t ht => (hball t ht).2.2.2.2.2.1) (fun t ht => (hball t ht).2.2.2.2.2.2.1)
    P.hPiS_fac0 (by rw [hphiS_0, dom0Incl_dom0OfDom]) hpsiS_0
  have hwg_bd :
      ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)‖ +
      ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ +
      ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
    have hPiS_n : ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
        C_proj * (a₀ + 1) ^ k_proj := by
      linarith only [Prj.hProj_bd,
        norm_nonneg (β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) β₀)]
    have hterm2_le : ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ ≤
        C_wg_w * (a₀ + 1) ^ k_wg_w := by
      linarith only [h12_sum, norm_nonneg (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))]
    have hr1 : ‖ψS‖ * ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ ≤
        C_proj * C_proj * (a₀ + 1) ^ (k_proj + k_proj) := by
      calc _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_proj * (a₀ + 1) ^ k_proj) :=
            mul_le_mul Prj.hpsiS_n hPiS_n (norm_nonneg _) (by positivity)
        _ = C_proj * C_proj * (a₀ + 1) ^ (k_proj + k_proj) := by rw [pow_add]; ring
    have hr2 : ‖ψS‖ * ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ ≤
        C_proj * C_wg_w * (a₀ + 1) ^ (k_proj + k_wg_w) := by
      calc _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_wg_w * (a₀ + 1) ^ k_wg_w) :=
            mul_le_mul Prj.hpsiS_n hterm2_le (norm_nonneg _) (by positivity)
        _ = C_proj * C_wg_w * (a₀ + 1) ^ (k_proj + k_wg_w) := by rw [pow_add]; ring
    have hp1 : (a₀ + 1) ^ k_wg_w ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 (by rw [hkwg_eq]; exact le_max_left _ _)
    have hp2 : (a₀ + 1) ^ (k_proj + k_proj) ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 (by rw [hkwg_eq]; exact (le_max_left _ _).trans (le_max_right _ _))
    have hp3 : (a₀ + 1) ^ (k_proj + k_wg_w) ≤ (a₀ + 1) ^ k_wg :=
      pow_le_pow_right₀ ha1 (by rw [hkwg_eq]; exact (le_max_right _ _).trans (le_max_right _ _))
    have ha_tot : C_wg_w * (a₀ + 1) ^ k_wg_w + C_proj * C_proj * (a₀ + 1) ^ (k_proj + k_proj) +
        C_proj * C_wg_w * (a₀ + 1) ^ (k_proj + k_wg_w) ≤ C_wg * (a₀ + 1) ^ k_wg := by
      calc _ ≤ C_wg_w * (a₀ + 1) ^ k_wg + C_proj * C_proj * (a₀ + 1) ^ k_wg +
              C_proj * C_wg_w * (a₀ + 1) ^ k_wg :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hp1 hCwgw0)
              (mul_le_mul_of_nonneg_left hp2 (by positivity)))
              (mul_le_mul_of_nonneg_left hp3 (by positivity))
        _ = C_wg * (a₀ + 1) ^ k_wg := by rw [hCwg_eq]; ring
    have hrow_S_bd' : ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤
        ‖ψS‖ * ‖β₀ • deriv (fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)) β₀‖ +
        ‖ψS‖ * ‖ψS (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀))‖ := hrow_S_bd
    linarith only [h12_sum, hrow_S_bd', hr1, hr2, ha_tot]
  -- Companion amplitude derivative bound by identifying `φ_a_w' = Canon.phiAdom` near `β₀`
  have hcol_A_bd :
      ‖dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col := by
    have hnondeg_ev : ∀ᶠ t in 𝓝 β₀,
        dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (φA : H₀)) ≠ 0 := by
      have hc : ContinuousAt (fun t => dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t (φA : H₀))) β₀ :=
        (dom0EvalU0 ha₀).continuous.continuousAt.comp
          ((P.hPiA_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ))).clm_apply continuousAt_const)
      refine hc.eventually (isOpen_ne.mem_nhds
        (show dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ (φA : H₀)) ≠ 0 by
          rw [dom0EvalU0_apply, P.hPiA_fac0, hψA_1, one_smul, hφA_0]; exact one_ne_zero))
    have hevA : Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ =ᶠ[𝓝 β₀] φ_a_w' := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hδ), hnondeg_ev] with t ht hnd
      have ht_p : t ∈ ball β₀ δ_p := Metric.ball_subset_ball hδ_le_p ht
      have ht_w : t ∈ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w ht
      have ht_eqA : β_eqA ≤ t := by
        have h1 : dist t β₀ < 1 := lt_of_lt_of_le (Metric.mem_ball.mp ht) hδ_le_1
        rw [Real.dist_eq] at h1; linarith only [(abs_lt.mp h1).1, hβ_eqA1]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPiA_fix, hPiA_rk1, _⟩ := P.hball_spec t ht_p
      obtain ⟨_, _, _, _, _, _, _, hwa_eig, hwa_0, _, _⟩ := hball_w t ht_w
      have hwa_eig' : Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_a_w' t) =
          (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (φ_a_w' t) := by
        rw [← hL_w_eq t, ← (heqA t ht_eqA).1]
        exact show physOpDom K K' β₀ ha₀ hν1 hν2.le Pr_w.Vm Pr_w.Bm (Pr_w.Cm hν0) (Pr_w.Rm hν0) t (φ_a_w' t) =
          (actualLamA K K' ν N₀ t : ℂ) • dom0Incl ha₀ (φ_a_w' t) from hwa_eig
      exact phiAdom_unique_at hν1 hν2.le ha₀ hPiA_rk1 hPiA_fix hnd hwa_eig' hwa_0
    rw [hevA.deriv_eq]; exact hcol_A_w
  exact ⟨ha₀, δ, ⟨Prj.mono hδ hδ_le_p, hphiS_cd, hpsiS_cd, hphiS_0, hpsiS_0, hball,
    hcancel_S, hwg_bd, hcol_A_bd⟩⟩

/-- **Item 3 — Theorem `weakgaugev4:theorem` (Canonical Rule-5 statement)**:
for the named weak gauge column `Canon.phiSdom` and dual row `Canon.psiSdom` on `ball β₀ δ`:
`C¹` regularity, realness, unit moving Gaussian norm, continuous sign, rank-1 factorization,
base identifications, exact cancellation `(β₀ • deriv psiSdom β₀) φS + ψS (β₀ • deriv phiSdom β₀) = 0`,
and all three terms of `weakgaugev4:bounds`, with existential binders restricted strictly to
constants, proofs, and `δ`. -/
theorem weakgaugev4_theorem_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_wg : ℝ) (k_wg : ℕ), 0 ≤ C_wg ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let H₀ := H2 a₀
        let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
        let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
        let φ_s := Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀
        let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
        0 < δ ∧
        ContDiffOn ℝ 1 φ_s (ball β₀ δ) ∧
        ContDiffOn ℝ 1 ψ_s (ball β₀ δ) ∧
        φ_s β₀ = dom0OfDom ha₀ φS ∧
        ψ_s β₀ = ψS ∧
        (∀ t ∈ ball β₀ δ,
          dom0StarL ha₀ (φ_s t) = φ_s t ∧
          Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_s t) = (Canon.lamS K K' ν t : ℂ) • dom0Incl ha₀ (φ_s t) ∧
          Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t (dom0Incl ha₀ (φ_s t)) = φ_s t ∧
          Canon.movingNormSq K K' ν β₀ ha₀ t (φ_s t) = 1 ∧
          0 < (inner ℂ (φS : H₀).1 (dom0Incl ha₀ (φ_s t)).1 +
              inner ℂ (φS : H₀).2 (dom0Incl ha₀ (φ_s t)).2).re ∧
          (∀ g : H₀, ψ_s t (dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g)) = ψ_s t g) ∧
          ψ_s t (dom0Incl ha₀ (φ_s t)) = 1 ∧
          (∀ g : H₀, dom0Incl ha₀ (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t g) = ψ_s t g • dom0Incl ha₀ (φ_s t))) ∧
        (β₀ • deriv ψ_s β₀) (φS : H₀) + ψS (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) = 0 ∧
        ‖dom0Incl ha₀ (β₀ • deriv φ_s β₀)‖ +
          ‖ψS (dom0Incl ha₀ (β₀ • deriv φ_s β₀))‖ +
          ‖β₀ • deriv ψ_s β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
  obtain ⟨_, _, _, C_wg, _, _, _, _, k_wg, _, _, _, _, hCwg0, _, β_min, hwg⟩ :=
    canon_weakgauge_bundle hF hν1 hν2 hN₀
  refine ⟨C_wg, k_wg, hCwg0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, W⟩ := hwg β₀ hβ₀
  exact ⟨ha₀, δ, W.hproj.hdom.hδ, W.hphiS_cd, W.hpsiS_cd, W.hphiS_0, W.hpsiS_0,
    W.hball, W.hcancel_S, W.hwg_bd⟩

end WeakGaugeCanon

/-! ### Section 2: Item 4 — `ampdiagv4:cold` and `ampdiagv4:theorem` (`Canon.phiAdom`, `Canon.ellAdom`) -/

section AmpDiagCanon

variable {K K' : ℝ → ℝ → ℝ}

/-- Monotonicity of the logarithmic cold cut `P ↦ stripX P (-100 log P)` for large `P`:
when `exp (1 + |innerC0| / 100) ≤ P₁ ≤ P₂`, `stripX P₁ (-100 log P₁) ≤ stripX P₂ (-100 log P₂)`. -/
private lemma stripX_cold_mono {P₁ P₂ : ℝ} (hP₁ : Real.exp (1 + |innerC0| / 100) ≤ P₁) (hle : P₁ ≤ P₂) :
    stripX P₁ (-(100 * Real.log P₁)) ≤ stripX P₂ (-(100 * Real.log P₂)) := by
  let g : ℝ → ℝ := fun t => (100 * Real.log t + innerC0) / t
  have hg_anti : AntitoneOn g (Ici (Real.exp (1 + |innerC0| / 100))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) ?_ ?_ ?_
    · refine ContinuousOn.div (continuousOn_const.add ?_ |>.congr fun _ _ => add_comm _ _) continuousOn_id
        fun t ht => (lt_of_lt_of_le (Real.exp_pos _) ht).ne'
      exact continuousOn_const.mul (Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le (Real.exp_pos _) ht).ne')
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) (interior_subset ht)
      exact ((Real.hasDerivAt_log ht0.ne').const_mul 100 |>.add_const innerC0 |>.div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_ge : Real.exp (1 + |innerC0| / 100) ≤ t := interior_subset ht
      have ht0 : 0 < t := lt_of_lt_of_le (Real.exp_pos _) ht_ge
      have hd : HasDerivAt g ((100 - (100 * Real.log t + innerC0)) / t ^ 2) t := by
        have h1 := ((Real.hasDerivAt_log ht0.ne').const_mul 100 |>.add_const innerC0).div (hasDerivAt_id t) ht0.ne'
        exact h1.congr_deriv (by simp only [id_eq]; field_simp [ht0.ne'])
      rw [hd.deriv]
      have hlog : 1 + |innerC0| / 100 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht_ge
      have hneg : 100 - (100 * Real.log t + innerC0) ≤ 0 := by
        have := neg_abs_le innerC0; linarith only [hlog, this]
      exact div_nonpos_of_nonpos_of_nonneg hneg (sq_nonneg t)
  have h1 : g P₂ ≤ g P₁ := hg_anti hP₁ (hP₁.trans hle) hle
  unfold stripX; dsimp only [g] at h1
  have e1 : 1 + (-(100 * Real.log P₁) - innerC0) / P₁ = 1 - (100 * Real.log P₁ + innerC0) / P₁ := by ring
  have e2 : 1 + (-(100 * Real.log P₂) - innerC0) / P₂ = 1 - (100 * Real.log P₂ + innerC0) / P₂ := by ring
  linarith only [h1, e1, e2]

/-- Opaque `Prop`-valued bundle for `ampdiagv4:cold` and `ampdiagv4:theorem` on `Canon.phiAdom`,
`Canon.ellAdom`, `Canon.Ps`. -/
structure CanonAmpDiagAt (K K' : ℝ → ℝ → ℝ) {ν N₀ : ℝ}
    (C_red C_rhs C_proj C_wg C_col C_cold C_diag : ℝ)
    (k_red k_rhs k_proj k_wg k_col k_cold k_diag : ℕ)
    (β₀ : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ) : Prop where
  hwg : CanonWeakGaugeAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col
    k_red k_rhs k_proj k_wg k_col β₀ hν1 hν2 ha₀ δ
  hcold_bd : ∀ x ∈ Icc 0 (stripX (Canon.Ps K K' ν β₀) (-(100 * Real.log (Canon.Ps K K' ν β₀)))),
    gw (Canon.a K K' ν β₀ / ν) x *
      ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)).1 x‖ ≤
      C_cold * (Canon.a K K' ν β₀ + 1) ^ k_cold * Canon.mu K K' ν β₀
  hdiag_bd :
    ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
      (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ ≤
      C_diag * (Canon.a K K' ν β₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar (Canon.a K K' ν β₀)
  hcancel_A :
    (β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀)) +
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
        (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)) = 0
  hdual_bd :
    ‖(β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)
        (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H2 (Canon.a K K' ν β₀))‖ ≤
      C_diag * (Canon.a K K' ν β₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar (Canon.a K K' ν β₀)

set_option maxHeartbeats 2800000 in
theorem canon_ampdiag_bundle (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_red C_rhs C_proj C_wg C_col C_cold C_diag : ℝ)
      (k_red k_rhs k_proj k_wg k_col k_cold k_diag : ℕ),
      0 ≤ C_red ∧ 0 ≤ C_rhs ∧ 0 ≤ C_proj ∧ 0 ≤ C_wg ∧ 0 ≤ C_col ∧ 0 ≤ C_cold ∧ 0 ≤ C_diag ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          CanonAmpDiagAt K K' (N₀ := N₀) C_red C_rhs C_proj C_wg C_col C_cold C_diag
            k_red k_rhs k_proj k_wg k_col k_cold k_diag β₀ hν1 hν2 ha₀ δ := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C_red, C_rhs, C_proj, C_wg, C_col, k_red, k_rhs, k_proj, k_wg, k_col,
    hCred0, hCrhs0, hCproj0, hCwg0, hCcol0, β_wg, hwg⟩ := canon_weakgauge_bundle hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨C_lam, k_lam, β_lam, hClam0, hlam⟩ := ampparamv4_lambda_canon hF hν1 hν2
  obtain ⟨C_R, hCR0, β_re, hreac⟩ :=
    ampparamv4_reaction_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨_, _, C_tv2, _, _, C_nat, _, _, _, _, _, hCtv0, _, _, hCnat0, _, _, _, β_var, hvar⟩ :=
    CentralSp.centralspacev4_variation_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
      (R_end := 2) two_pos (J := 0) le_rfl (Hexp := 1) one_pos (q := 0) le_rfl
  obtain ⟨Cq, hCq0, β_dh, hdh⟩ := directHyp_family_max hF
  obtain ⟨_, _, Kp, _, kJ, _, hKp0, _, hamp_all⟩ := ampadjv4_theorem_family hF hν1 hν2 hN₀
  obtain ⟨β_amp, hamp⟩ := hamp_all (1 / 2) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, hE_cd, hR_cd, _, hW_pt_cd, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_f0, hf0_all⟩ := mZero_f0 hF
  obtain ⟨A_small, hA_small⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (max (3 * 10 ^ 5) Cq + 1) (1 / 3) 8 (by norm_num))
  obtain ⟨A_xc, hA_xc⟩ := Filter.eventually_atTop.1
    (eventually_poly_le_exp (204 : ℝ) (1 / 3) 2 (by norm_num))
  obtain ⟨C_cold, hCcold_eq⟩ : ∃ x : ℝ, x =
      4 * ((21 / 10) * C_nat + (C_lam + 9) * (1 + C_tv2)) + 16 * 10 ^ 5 * (C_R + C_col) := ⟨_, rfl⟩
  obtain ⟨k_cold, hkcold_eq⟩ : ∃ k : ℕ, k = max (max 35 (k_lam + 28)) (max 26 k_col) := ⟨_, rfl⟩
  obtain ⟨C_diag, hCdiag_eq⟩ : ∃ x : ℝ, x =
      Kp * C_cold + 120 * 10 ^ 13 * Kp * C_col + 120 * Kp * C_col := ⟨_, rfl⟩
  obtain ⟨k_diag, hkdiag_eq⟩ : ∃ k : ℕ, k = max (k_cold + 65) (max (k_col + 71) (kJ + k_col + 3)) := ⟨_, rfl⟩
  have hCcold0 : 0 ≤ C_cold := by rw [hCcold_eq]; positivity
  have hCdiag0 : 0 ≤ C_diag := by rw [hCdiag_eq]; positivity
  let A_thr : ℝ := max (max 800 A_small) (max A_xc (3 * (1 + |innerC0| / 100)))
  let β_min : ℝ := max (max (max β_wg β_st) (max (max β_lam β_re) β_var))
    (max (max β_dh β_amp) (max (max (β_asm + 1) β_core) (max β_f0 (Real.exp A_thr))))
  refine ⟨C_red, C_rhs, C_proj, C_wg, C_col, C_cold, C_diag,
    k_red, k_rhs, k_proj, k_wg, k_col, k_cold, k_diag,
    hCred0, hCrhs0, hCproj0, hCwg0, hCcol0, hCcold0, hCdiag0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_wg β_st) (max (max β_lam β_re) β_var) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_dh β_amp) (max (max (β_asm + 1) β_core) (max β_f0 (Real.exp A_thr))) ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_wg : β_wg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_st : β_st ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_lam : β_lam ≤ β₀ := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h1m
  have hβ_re : β_re ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h1m
  have hβ_var : β_var ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_dh : β_dh ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_amp : β_amp ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_asm_lt : β_asm < β₀ := by
    have := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2m; linarith only [this]
  have hβ_core : β_core ≤ β₀ := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans h2m
  have hβ_f0 : β_f0 ≤ β₀ := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h2m
  have hβ_exp : Real.exp A_thr ≤ β₀ := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans h2m
  have hβ_pos : 0 < β₀ := lt_of_lt_of_le (Real.exp_pos _) hβ_exp
  obtain ⟨ha₀, δ, W⟩ := hwg β₀ hβ_wg
  let Prj := W.hproj
  let P := Prj.hdom
  obtain ⟨_, hst₀⟩ := hst β₀ hβ_st
  obtain ⟨ha800, hc₀, hEc₀, hFc₀, hμ0, _, hPs0, _, _, _,
    hlamS_neg, _, hlamA_pos, hlamA_le1, hlam_ne,
    _, _, _, _, _, _, _, _, hS0, _,
    hφS_eig, _, _, _, _, _,
    hφA_eig, hφA_0, _,
    _, _, _, hψA_1,
    hrieszS_fac, hrieszA_fac, hψS_eig, hψA_eig, _, _, _⟩ := hst₀ ha₀
  obtain ⟨_, _, hlamA_dot_bd, _⟩ := hlam β₀ hβ_lam
  obtain ⟨ha_re, Pr_re, _, _, _, lamA_re, _, φA_re, _, _, hmemA_re, hPE_re, hPμ_re, hPF_re,
    _, _, _, hlamA_re_lt, _, _, _, hφA_re_eig, hφA_re_0, _, _, _, _, hBA_re_n⟩ := hreac β₀ hβ_re
  obtain ⟨ha_var, Pr_var, _, Ps_var, _, lamA_var, _, φA_var, _,
    hPE_var, hPμ_var, hPF_var, _, _, _, _, hDir_var, _,
    _, _, _, _, _, _, _, hlamA_var_lt, hφA_var_eig, hφA_var_0, _, _, _, _, _,
    _, _, htv2_A, _, _, _, _, hnat_A, _, _⟩ := hvar β₀ hβ_var
  obtain ⟨ξm, hξm0, hξm_max, hDir_raw⟩ := hdh β₀ hβ_dh ν hν1 hν2
  obtain ⟨ha_a, P_a, lamA_a, φA_a, ψA_a, wu_a, _, h₀_a, J_a, Pd_a,
    hDA, honlyA_a, _, _, _, hDir_a, hh₀_ae, hψA_a_dec, _, _, _, hJ_bd, _,
    _, hc0_hi, _, _, _, _, _, _, _, hc0_pos, _⟩ := hamp β₀ hβ_amp
  obtain ⟨_, _, _, _, hf_pos, _, _, _, hvel, _, _, _, _, _⟩ := hasm β₀ hβ_asm_lt.le
  obtain ⟨-, hla, -, -, -, -, -, -, -⟩ := hcore β₀ hβ_core ν hνI
  have hf0_eq : asmF K K' β₀ ν (mZero K K' β₀ ν) 0 = β₀ * ν := hf0_all β₀ hβ_f0 ν hνI
  let a₀ : ℝ := Canon.a K K' ν β₀
  let Ps : ℝ := Canon.Ps K K' ν β₀
  let H₀ := H2 a₀
  let Pr₀ := Canon.prof K K' ν β₀
  let L₀ := Canon.L K K' ν β₀ hν1 hν2.le ha₀
  let R₀ := Canon.res K K' ν β₀ hν1 hν2.le ha₀
  let r₀ : ℝ := (1 / 32 : ℝ) * a₀
  let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
  let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
  let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
  let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
  let φdot : dom0Submodule ha₀ := β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀
  have HR₀ := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha₀
  have hRc0 : ContinuousOn R₀ (sphere (0 : ℂ) r₀) := (res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hS0
  have hr₀ : 0 < r₀ := by positivity
  have ha_thr : A_thr ≤ a₀ := ((Real.le_log_iff_exp_le hβ_pos).mpr hβ_exp).trans hla
  have ha_small : A_small ≤ a₀ := ((le_max_right 800 A_small).trans (le_max_left _ _)).trans ha_thr
  have ha_xc : A_xc ≤ a₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans ha_thr
  have ha_c0 : 3 * (1 + |innerC0| / 100) ≤ a₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans ha_thr
  have ha1_le : 1 ≤ a₀ := by linarith only [ha800]
  -- `DirectHyp` for `Canon.Ps` and `Canon.prof`
  have hPs_eq : Ps = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm := Ps_eq_of_maximizer hξm0 hξm_max
  have hDir : DirectHyp a₀ ν Pr₀.μ Ps innerC0 Cq Pr₀.E Pr₀.F
      (asmF K K' β₀ ν (mZero K K' β₀ ν)) (asmF' K K' β₀ ν (mZero K K' β₀ ν)) := by
    have hEeq : Pr₀.E = profE K K' β₀ ν (mZero K K' β₀ ν) := hc₀.1
    have hμeq : Pr₀.μ = famMu K K' ν β₀ := hc₀.2.1
    have hFeq : Pr₀.F = fun x => profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0) :=
      hc₀.2.2
    rw [hEeq, hμeq, hFeq, hPs_eq]; exact hDir_raw
  have hPs1 : 1 ≤ Ps := by linarith only [P_large hDir.ha hDir.hPa.1]
  have hPs_le_var : Ps ≤ Ps_var := by
    have hE_max : Pr_var.E ξm = ν * Ps ^ 2 / 2 := by
      rw [hPE_var]; unfold profE; rw [max_eq_left hξm0, hPs_eq]
      unfold asmP
      rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.exp (asmW K K' β₀ ν (mZero K K' β₀ ν) ξm) / ν)]
      field_simp [hν0.ne']
    have hle := hDir_var.hE ξm hξm0
    rw [hE_max] at hle
    have hsq : Ps ^ 2 ≤ Ps_var ^ 2 := by nlinarith only [hle.2, hν0]
    nlinarith only [hsq, hPs0, P_large hDir_var.ha hDir_var.hPa.1]
  have hxc_le : stripX Ps (-(100 * Real.log Ps)) ≤ stripX Ps_var (-(100 * Real.log Ps_var)) :=
    stripX_cold_mono ((Real.exp_le_exp.mpr (by linarith only [ha_c0])).trans hDir.hPa.1) hPs_le_var
  -- Scale bounds for `Canon.Ps`
  have hPs_ge : (max (3 * 10 ^ 5) Cq + 1) * a₀ ^ 8 ≤ Ps := by
    have ha_pow : a₀ ^ 8 ≤ (a₀ + 1) ^ 8 := pow_le_pow_left₀ ha₀.le (le_add_of_nonneg_right zero_le_one) 8
    have h1 := (mul_le_mul_of_nonneg_left ha_pow (by positivity)).trans (hA_small _ ha_small)
    rw [show 1 / 3 * a₀ = a₀ / 3 by ring] at h1
    exact h1.trans hDir.hPa.1
  have hCq_Ps : Cq ≤ Ps := by
    have hpow1 : (1 : ℝ) ≤ a₀ ^ 8 := one_le_pow₀ ha1_le
    have := le_max_right (3 * 10 ^ 5 : ℝ) Cq
    exact (by nlinarith only [this, hpow1, hCq0] : Cq ≤ (max (3 * 10 ^ 5) Cq + 1) * a₀ ^ 8).trans hPs_ge
  have hPrμ_third : Pr₀.μ ≤ 1 / 3 := by
    have hinv : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
      have h1 : -(1 / ν) ≤ -(1 : ℝ) := by
        have h1' : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
        linarith only [h1']
      exact (Real.rpow_le_rpow_of_exponent_le hPs1 h1).trans_eq (Real.rpow_neg_one _)
    have h1 : Pr₀.μ ≤ 10 ^ 5 * a₀ ^ 6 * Ps⁻¹ := hDir.hμ.2.trans (mul_le_mul_of_nonneg_left hinv (by positivity))
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ hPs0 (by norm_num : (0 : ℝ) < 3), one_mul]
    have ha68 : a₀ ^ 6 ≤ a₀ ^ 8 := pow_le_pow_right₀ ha1_le (by norm_num)
    have h305 : (3 * 10 ^ 5 : ℝ) ≤ max (3 * 10 ^ 5) Cq + 1 := by linarith only [le_max_left (3 * 10 ^ 5 : ℝ) Cq]
    calc 10 ^ 5 * a₀ ^ 6 * 3 = 3 * 10 ^ 5 * a₀ ^ 6 := by ring
      _ ≤ (max (3 * 10 ^ 5) Cq + 1) * a₀ ^ 8 := mul_le_mul h305 ha68 (by positivity) (by positivity)
      _ ≤ Ps := hPs_ge
  have hPrμ1 : Pr₀.μ ≤ 1 := by linarith only [hPrμ_third]
  have hPs_mu : Ps ^ (-(3 : ℝ)) ≤ 10 ^ 5 * Pr₀.μ := by
    have hinv : -(3 : ℝ) ≤ -(1 / ν) := by
      have h1' : 1 / ν ≤ 2 := by rw [div_le_iff₀ hν0]; linarith only [hν1]
      linarith only [h1']
    have hpow := Real.rpow_le_rpow_of_exponent_le hPs1 hinv
    linarith only [hpow, hDir.hμ.1]
  -- Differentiated eigen-equation and `dom0EvalU0 φdot = 0` for `Canon.phiAdom`
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ)
  have hd_φA : HasDerivAt (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀)
      (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀) β₀ :=
    ((P.hphiA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hd_lamA : HasDerivAt (Canon.lamA K K' ν) (deriv (Canon.lamA K K' ν) β₀) β₀ :=
    ((P.hlamA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
  have hdiff_u0 : dom0EvalU0 ha₀ φdot = 0 := by
    have hd := ((dom0EvalU0 ha₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_φA
    have hev : (fun t => dom0EvalU0 ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) =ᶠ[𝓝 β₀] fun _ => (1 : ℂ) :=
      Filter.eventually_of_mem hnhds fun t ht => (P.hphiA_ball t ht).2.1
    have h0 : dom0EvalU0 ha₀ (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀) = 0 :=
      (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const β₀ (1 : ℂ))
    dsimp only [φdot]; rw [(dom0EvalU0 ha₀).map_smul_of_tower, h0, smul_zero]
  have hdiff_eig : β₀ • physOpDomDeriv K K' ν ha₀ β₀ (dom0OfDom ha₀ φA) +
      coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) (dom0ToDom ha₀ φdot) =
      ((β₀ * deriv (Canon.lamA K K' ν) β₀ : ℝ) : ℂ) • (φA : H₀) +
      (Canon.lamA K K' ν β₀ : ℂ) • dom0Incl ha₀ φdot := by
    have hd_φH : HasDerivAt (fun t => dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t))
        (dom0Incl ha₀ (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)) β₀ :=
      ((dom0Incl ha₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_φA
    have hLHS := hasDerivAt_clm_apply_clm (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1 hd_φA
    have hRHS := (hd_lamA.ofReal_comp.smul hd_φH).congr_deriv (add_comm _ _)
    have hev : (fun t => Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) =ᶠ[𝓝 β₀]
        fun t => (Canon.lamA K K' ν t : ℂ) • dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t) :=
      Filter.eventually_of_mem hnhds fun t ht => (P.hphiA_ball t ht).1
    have hraw := (hLHS.congr_of_eventuallyEq hev.symm).unique hRHS
    rw [P.hphiA_0, dom0Incl_dom0OfDom, Ldom_self] at hraw
    have h1 := congrArg (β₀ • ·) hraw
    rw [smul_add, smul_add] at h1
    have hL_sm : β₀ • L₀ (dom0ToDom ha₀ (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)) =
        L₀ (dom0ToDom ha₀ φdot) := by
      have hsc : dom0ToDom ha₀ φdot = (β₀ : ℂ) • dom0ToDom ha₀ (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀) :=
        Subtype.ext ((dom0Incl ha₀).map_smul_of_tower β₀ _ |>.trans (Complex.coe_smul β₀ _).symm)
      rw [hsc, map_smul, Complex.coe_smul]; rfl
    have hlam_sm : β₀ • ((deriv (Canon.lamA K K' ν) β₀ : ℝ) : ℂ) • (φA : H₀) =
        ((β₀ * deriv (Canon.lamA K K' ν) β₀ : ℝ) : ℂ) • (φA : H₀) := by
      rw [← IsScalarTower.algebraMap_smul ℂ β₀ _, smul_smul]; congr 1
      exact (Complex.ofReal_mul β₀ (deriv (Canon.lamA K K' ν) β₀)).symm
    have hv_sm : β₀ • ((Canon.lamA K K' ν β₀ : ℂ) • dom0Incl ha₀ (deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀)) =
        (Canon.lamA K K' ν β₀ : ℂ) • dom0Incl ha₀ φdot := by
      rw [smul_comm, ← (dom0Incl ha₀).map_smul_of_tower]
    rwa [hL_sm, hlam_sm, hv_sm] at h1
  -- Align `φA_var = φA` and `ψA_a = ψA`
  have hP0_split : ∀ g : H₀, rieszP R₀ 0 r₀ g = ψS g • (φS : H₀) + ψA g • (φA : H₀) := fun g => by
    change Canon.rieszC K K' ν β₀ hν1 hν2.le ha₀ g = _
    rw [Prj.hrieszC_split, add_apply, hrieszS_fac g, hrieszA_fac g]
  have hL_eq_of : ∀ (Q : CoupledProfile), Q.E = profE K K' β₀ ν (mZero K K' β₀ ν) →
      Q.μ = Canon.mu K K' ν β₀ →
      (∀ x, Q.F x = profE K K' β₀ ν (mZero K K' β₀ ν) x * asmF K K' β₀ ν (mZero K K' β₀ ν) (max x 0)) →
      coupledLin ha₀ hν1 hν2.le Q.Vm Q.Bm (Q.Cm hν0) (Q.Rm hν0) = L₀ := fun Q hQE hQμ hQF =>
    LinearMap.ext fun U =>
      CentralSp.coupledOp_eq_of_eq_EFmu ha₀ hν1 hν2.le (hQE.trans hc₀.1.symm)
        (fun x => (hQF x).trans (congrFun hc₀.2.2 x).symm) (hQμ.trans hc₀.2.1.symm) U
  have hL_var := hL_eq_of Pr_var hPE_var hPμ_var hPF_var
  have hL_a := hL_eq_of P_a hDA.hPE hDA.hPμ hDA.hPF
  have hφA_var_eq : (φA_var.1 : H₀) = (φA : H₀) := by
    have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := fun w hw => by
      have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
      intro u hu
      have hinv := hmem.2.1 (dom0OfDom ha₀ u)
      rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
      have h0 := congrArg (dom0Incl ha₀) hinv
      rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
    have hra0 : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
    let φA_var' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_var
    have h1 : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_var'.1) =
        Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2.le ha₀ φA_var'.1 :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T φA_var'.1) (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa_L)
    have hP_var : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_var'.1) = φA_var'.1 := by
      rw [h1]
      exact rieszP_eigen_in HR₀ hra0.le hSa_L ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hSa_L) φA_var'
        (by change L₀ φA_var' = _; rw [← hL_var]; exact hφA_var_eig) (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
    rw [P.hPiA_fac0] at hP_var
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hc1 : ψA φA_var'.1 = 1 := by
      have h2 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hP_var
      have h3 : ouRep ha₀ (ψA φA_var'.1 • (φA : H₀)).1 0 = ψA φA_var'.1 * ouRep ha₀ (φA : H₀).1 0 :=
        ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl
      rw [h3, hφA_0, mul_one] at h2
      exact h2.trans hφA_var_0
    rw [hc1, one_smul] at hP_var; exact hP_var.symm
  have hψA_a_eq : ψA = (ψA_a : H₀ →L[ℂ] ℂ) := by
    let ψA_a' : H₀ →L[ℂ] ℂ := ψA_a
    let φA_a' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_a
    have hφA_ne : (φA : H₀) ≠ 0 := by
      intro h0; have := hφA_0; rw [h0, Prod.fst_zero, CentralSp.ouRep_zero ha₀ le_rfl] at this; exact zero_ne_one this
    have hlamA_a_eq : lamA_a = Canon.lamA K K' ν β₀ := by
      have hlt : ‖(Canon.lamA K K' ν β₀ : ℂ)‖ < 2 * a₀ * N₀ / kumG (a₀ / 2) := by
        have h1 : ‖(Canon.lamA K K' ν β₀ : ℂ)‖ < 2 * a₀ * pocketN0 / kumG (a₀ / 2) := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact (hst₀ ha₀).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h2 : 2 * a₀ * pocketN0 / kumG (a₀ / 2) ≤ 2 * a₀ * N₀ / kumG (a₀ / 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity)) (kumG_pos (half_pos ha₀)).le
        exact lt_of_lt_of_le h1 h2
      exact (Complex.ofReal_injective (honlyA_a φA (Canon.lamA K K' ν β₀ : ℂ) hφA_ne
        (by change coupledLin ha₀ hν1 hν2.le P_a.Vm P_a.Bm (P_a.Cm hν0) (P_a.Rm hν0) φA = _; rw [hL_a]; exact hφA_eig)
        hlt)).symm
    have hψe : ∀ U : (ouDomain ha₀).prod (ouDomain ha₀), ψA_a' (L₀ U) = (Canon.lamA K K' ν β₀ : ℂ) * ψA_a' U.1 := fun U => by
      rw [← hL_a, ← hlamA_a_eq]; exact hDA.hψe U
    have hdistA0 : dist (Canon.lamA K K' ν β₀ : ℂ) 0 < r₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; dsimp only [r₀]; linarith only [hlamA_le1, ha800]
    have hS0' : ψA_a' (φS : H₀) = 0 := by
      have h := hψe φS; rw [hφS_eig, ψA_a'.map_smul (Canon.lamS K K' ν β₀ : ℂ), smul_eq_mul] at h
      have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψA_a' (φS : H₀) = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
    have hφA_a_eq : φA_a'.1 = (φA : H₀) := by
      have hdist : dist (lamA_a : ℂ) 0 < r₀ := by rw [hlamA_a_eq]; exact hdistA0
      have hU := (rieszP_eigen_in HR₀ hr₀.le hS0 hRc0 φA_a' (by change L₀ φA_a' = _; rw [← hL_a]; exact hDA.hφe) hdist).symm.trans (hP0_split φA_a'.1)
      have hS1 : ψS φA_a'.1 = 0 := by
        have h := hψS_eig φA_a'; rw [show L₀ φA_a' = (lamA_a : ℂ) • φA_a'.1 by rw [← hL_a]; exact hDA.hφe,
          ψS.map_smul (lamA_a : ℂ), smul_eq_mul, hlamA_a_eq] at h
        have hsub : ((Canon.lamS K K' ν β₀ : ℂ) - (Canon.lamA K K' ν β₀ : ℂ)) * ψS φA_a'.1 = 0 := by linear_combination -h
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Complex.ofReal_injective.ne hlam_ne))
      rw [hS1, zero_smul, zero_add] at hU
      have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
      have hc1 : ψA φA_a'.1 = 1 := by
        have h2 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hU
        have h3 : ouRep ha₀ (ψA φA_a'.1 • (φA : H₀)).1 0 = ψA φA_a'.1 * ouRep ha₀ (φA : H₀).1 0 :=
          ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl
        rw [h3, hφA_0, mul_one] at h2
        exact (h2.symm.trans hDA.hφ0)
      rwa [hc1, one_smul] at hU
    refine ContinuousLinearMap.ext fun g => ?_
    have hP := left_eig_rieszP_eq HR₀ hr₀ hS0 hRc0 hdistA0 hψe g
    rw [hP0_split g, map_add, ψA_a'.map_smul, ψA_a'.map_smul, hS0', smul_eq_mul, mul_zero, zero_add,
      ← hφA_a_eq, show ψA_a' φA_a'.1 = 1 from hDA.hψ1, smul_eq_mul, mul_one] at hP
    exact hP
  -- Cold cut bounds & `ampdiagv4_cold_at`
  let x_c : ℝ := stripX Ps (-(100 * Real.log Ps))
  have hxc0 : 0 ≤ x_c := (xi_minus_facts hDir).1
  have hxc1 : x_c ≤ 1 := (xi_minus_le_one hDir).1
  have hE_xc : ∀ s ∈ Icc 0 x_c, Pr₀.E s ≤ Cq * Ps ^ 2 * (Ps ^ 100)⁻¹ := fun s hs => by
    have h := hDir.hH4 s hs
    rwa [Real.exp_neg, show 100 * Real.log Ps = ((100 : ℕ) : ℝ) * Real.log Ps by norm_num,
      Real.exp_nat_mul, Real.exp_log hPs0] at h
  have hF_xc : ∀ s ∈ Icc 0 x_c, Pr₀.F s ≤ Cq * Ps ^ 3 * (Ps ^ 100)⁻¹ := fun s hs => by
    have hE1 := hE_xc s hs
    have hf1 : asmF K K' β₀ ν (mZero K K' β₀ ν) s ≤ Ps := (hDir.hfcold s hs).trans hDir.hf0
    rw [hDir.hF s hs.1]
    calc Pr₀.E s * asmF K K' β₀ ν (mZero K K' β₀ ν) s
        ≤ (Cq * Ps ^ 2 * (Ps ^ 100)⁻¹) * Ps := mul_le_mul hE1 hf1 (hDir.henv s hs.1).1.le (by positivity)
      _ = Cq * Ps ^ 3 * (Ps ^ 100)⁻¹ := by ring
  have hu_xc : ∀ s ∈ Icc 0 x_c, ‖ouRep ha₀ (φA : H₀).1 s‖ ≤ 1 + C_tv2 * (a₀ + 1) ^ 28 := fun s hs => by
    let φA1 : ouDomain ha₀ := ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hftc : ∫ t in (0 : ℝ)..s, ouRepD ha₀ φA1.1 t = ouRep ha₀ φA1.1 s - ouRep ha₀ φA1.1 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
        ((ouRep_spec ha₀ (mem_formDomain_of_ouDomain ha₀ φA1)).1.mono Icc_subset_Ici_self)
        (fun t ht => (ouRep_domain ha₀ φA1).2.2.1 t ht.1)
        (((ouRep_domain ha₀ φA1).1.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    have hdiff_le : ‖ouRep ha₀ φA1.1 s - ouRep ha₀ φA1.1 0‖ ≤ ∫ t in (0 : ℝ)..2, ‖ouRepD ha₀ φA1.1 t‖ := by
      rw [← hftc, intervalIntegral.integral_of_le hs.1, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      calc ‖∫ t in Ioc 0 s, ouRepD ha₀ φA1.1 t‖
          ≤ ∫ t in Ioc 0 s, ‖ouRepD ha₀ φA1.1 t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioc 0 2, ‖ouRepD ha₀ φA1.1 t‖ :=
            setIntegral_mono_set
              ((((ouRep_domain ha₀ φA1).1.norm).mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun _ _ => norm_nonneg _))
              (Eventually.of_forall (Ioc_subset_Ioc_right (hs.2.trans (hxc1.trans (by norm_num)))))
    have htv2' : ∫ t in (0 : ℝ)..2, ‖ouRepD ha₀ φA1.1 t‖ ≤ C_tv2 * (a₀ + 1) ^ 28 := by
      have h1 : (φA_var.1 : H₀).1 = φA1.1 := congrArg Prod.fst hφA_var_eq
      change ∫ x in (0 : ℝ)..2, ‖ouRepD ha₀ (φA_var.1 : H₀).1 x‖ ≤ C_tv2 * (a₀ + 1) ^ 28 at htv2_A
      rwa [h1] at htv2_A
    have htri := norm_add_le (ouRep ha₀ φA1.1 0) (ouRep ha₀ φA1.1 s - ouRep ha₀ φA1.1 0)
    rw [add_sub_cancel, show ouRep ha₀ φA1.1 0 = 1 from hφA_0, norm_one] at htri
    rw [show ouRep ha₀ φA1.1 0 = 1 from hφA_0] at hdiff_le
    linarith only [htri, hdiff_le, htv2']
  have hu'_xc : ∀ s ∈ Icc 0 x_c, gw (a₀ / ν) s * ‖ouRepD ha₀ (φA : H₀).1 s‖ ≤ C_nat * (a₀ + 1) ^ 35 * Pr₀.μ := fun s hs => by
    have h := hnat_A s ⟨hs.1, hs.2.trans hxc_le⟩
    have h1 : (φA_var.1 : H₀).1 = (φA : H₀).1 := congrArg Prod.fst hφA_var_eq
    change gw (a₀ / ν) s * ‖ouRepD ha₀ (φA_var.1 : H₀).1 s‖ ≤ C_nat * (a₀ + 1) ^ 35 * Pr_var.μ at h
    rw [h1, hPμ_var] at h; exact h.trans_eq (by rw [hc₀.2.1]; rfl)
  have hL_re := hL_eq_of Pr_re hPE_re hPμ_re hPF_re
  have hφA_re_eq : (φA_re.1 : H₀) = (φA : H₀) := by
    have hSa_L : sphere (0 : ℂ) (2 * a₀ * N₀ / kumG (a₀ / 2)) ⊆ nonEig L₀ := fun w hw => by
      have hmem := (P.hRdom w (Or.inr hw)).2 β₀ (Metric.mem_ball_self P.hδ)
      intro u hu
      have hinv := hmem.2.1 (dom0OfDom ha₀ u)
      rw [Ldom_self, dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom, hu, sub_self, map_zero] at hinv
      have h0 := congrArg (dom0Incl ha₀) hinv
      rw [dom0Incl_dom0OfDom, map_zero] at h0; exact h0.symm
    have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
    have hra0 : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
    let φA_re' : (ouDomain ha₀).prod (ouDomain ha₀) := φA_re
    have h1 : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_re'.1) =
        Canon.rieszAN0 K K' ν N₀ β₀ hν1 hν2.le ha₀ φA_re'.1 :=
      congrArg (fun T : H₀ →L[ℂ] H₀ => T φA_re'.1) (PiA_self hν1 hν2.le ha₀ hN₀_pos.le hSa_L)
    have hP_re : dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ β₀ φA_re'.1) = φA_re'.1 := by
      rw [h1]
      exact rieszP_eigen_in HR₀ hra0.le hSa_L ((res_differentiableOn hν1 hν2.le ha₀).continuousOn.mono hSa_L) φA_re'
        (by change L₀ φA_re' = _; rw [← hL_re]; exact hφA_re_eig) (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
    rw [P.hPiA_fac0] at hP_re
    have hfm := mem_formDomain_of_ouDomain ha₀ ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hc1 : ψA φA_re'.1 = 1 := by
      have h2 := congrArg (fun p : H₀ => ouRep ha₀ p.1 0) hP_re
      have h3 : ouRep ha₀ (ψA φA_re'.1 • (φA : H₀)).1 0 = ψA φA_re'.1 * ouRep ha₀ (φA : H₀).1 0 :=
        ouRep_smul_of_mem ha₀ _ hfm (smul_mem_formDomain ha₀ _ hfm) le_rfl
      rw [h3, hφA_0, mul_one] at h2
      exact h2.trans hφA_re_0
    rw [hc1, one_smul] at hP_re; exact hP_re.symm
  have hBφA_ae : (Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
      reactionDerivFactor K K' ν β₀ (ouRep ha₀ (φA : H₀).1) (ouRep ha₀ (φA : H₀).2) := by
    have h1 := (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).2.1 (dom0OfDom ha₀ φA)
    rwa [dom0Incl_dom0OfDom] at h1
  have hBφA_n : ‖Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA)‖ ≤ C_R * (a₀ + 1) ^ 26 := by
    let B_re : Lp ℂ 2 (ouMeasure a₀) := hmemA_re.toLp _
    have hBre_ae : (B_re : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        reactionDerivFactor K K' ν β₀ (ouRep ha₀ (φA_re.1 : H₀).1) (ouRep ha₀ (φA_re.1 : H₀).2) :=
      hmemA_re.coeFn_toLp
    have heq : Canon.reactionDerivOp K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ φA) = B_re := by
      apply Lp.ext
      have h1_re : (φA_re.1 : H₀).1 = (φA : H₀).1 := congrArg Prod.fst hφA_re_eq
      have h2_re : (φA_re.1 : H₀).2 = (φA : H₀).2 := congrArg Prod.snd hφA_re_eq
      filter_upwards [hBφA_ae, hBre_ae] with x h1 h2
      rw [h1, h2, h1_re, h2_re]
    rw [heq]; exact hBA_re_n
  have hcold_bd : ∀ x ∈ Icc 0 x_c, gw (a₀ / ν) x * ‖ouRep ha₀ (dom0Incl ha₀ φdot).1 x‖ ≤
      C_cold * (a₀ + 1) ^ k_cold * Canon.mu K K' ν β₀ := by
    rw [hCcold_eq, hkcold_eq, ← hc₀.2.1]
    exact ampdiagv4_cold_at ha800 hν1 hν2 hβ_asm_lt hPs1 hxc0 hxc1 hCq0 hCq_Ps
      hClam0 hCtv0 hCnat0 hCR0 hCcol0 hE_cd hR_cd
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
      (fun t ht ξ => ((hasm t ht).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
      hf_pos (fun ξ hξ => ((hW_pt_cd ξ hξ).2.contDiffAt
        (Filter.mem_of_superset (Ioi_mem_nhds hβ_asm_lt) Ioi_subset_Ici_self)).differentiableAt one_ne_zero)
      (abs_le.mpr ⟨by linarith only [hvel.1], hvel.2.1⟩) hvel.2.2.1 hEc₀ hFc₀
      (fun x hx => by rw [hc₀.1]; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le])
      hc₀.2.1 (by rw [hc₀.2.1]; exact hμ0) hPrμ1 hE_xc hF_xc hPs_mu hlamA_le1
      (by rw [hc₀.2.1]; exact hlamA_dot_bd) hdiff_eig hdiff_u0 hu_xc hu'_xc hBφA_ae hBφA_n W.hcol_A_bd
  -- Sharp diagonal amplitude pairing bound via `ampdiagv4_pairing_at`
  have hP_le_Pstar : ∀ P', P' * Real.exp (-(a₀ / 2)) ≤ 120 * a₀ ^ 2 → P' ≤ 120 * a₀ ^ 2 * Pstar a₀ := fun P' hm2 => by
    have h1 : P' ≤ 120 * a₀ ^ 2 * Real.exp (a₀ / 2) := by
      have h := mul_le_mul_of_nonneg_right hm2 (Real.exp_pos (a₀ / 2)).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h; exact h
    have hsq1 : (1 : ℝ) ≤ Real.sqrt a₀ := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1_le
    calc P' ≤ 120 * a₀ ^ 2 * (1 * Real.exp (a₀ / 2)) := by simpa only [one_mul] using h1
      _ ≤ 120 * a₀ ^ 2 * (Real.sqrt a₀ * Real.exp (a₀ / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le) (by positivity)
      _ ≤ 120 * a₀ ^ 2 * Pstar a₀ := mul_le_mul_of_nonneg_left (Pstar_bounds ha1_le).1 (by positivity)
  have hPs_Pstar := hP_le_Pstar Ps hDir.hm1.2
  have hPd_Pstar := hP_le_Pstar Pd_a hDir_a.hm1.2
  have hPs_xc_a : a₀ * (200 * Real.log Ps + 4) ≤ Ps := by
    have hlog_le : Real.log Ps ≤ a₀ := (Real.log_le_iff_le_exp hPs0).mpr hDir.hPa.2
    have h2 : a₀ * (200 * Real.log Ps + 4) ≤ 204 * (a₀ + 1) ^ 2 := by nlinarith only [hlog_le, ha1_le]
    have h3 : 204 * (a₀ + 1) ^ 2 ≤ Real.exp (a₀ / 3) := by
      have h := hA_xc _ ha_xc; rwa [show 1 / 3 * a₀ = a₀ / 3 by ring] at h
    exact h2.trans (h3.trans hDir.hPa.1)
  have hdiag_bd : ‖ψA (dom0Incl ha₀ φdot)‖ ≤ C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ := by
    rw [hψA_a_eq, hCdiag_eq, hkdiag_eq, ← hc₀.2.1]
    have hh₀_ae' : ((h₀_a : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => ((gw (a₀ / ν) x / gw a₀ x *
          (asmF K K' β₀ ν (mZero K K' β₀ ν) x / asmF K K' β₀ ν (mZero K K' β₀ ν) 0) : ℝ) : ℂ) := by
      rw [hf0_eq]; exact hh₀_ae
    have hc0_bd : |(ouRep ha₀ (wu_a.1 : Lp ℂ 2 (ouMeasure a₀)) 0).re| ≤ Kp * (a₀ + 1) ^ 65 := by
      have hc0_pos' : 0 < (ouRep ha₀ (wu_a.1 : Lp ℂ 2 (ouMeasure a₀)) 0).re := hc0_pos
      rw [abs_of_pos hc0_pos']; exact hc0_hi
    have hJ_bd' : ‖(J_a : H₀ →L[ℂ] ℂ)‖ ≤ Kp * (a₀ + 1) ^ (kJ + 1) * Pr₀.μ * Pd_a := by rw [hc₀.2.1]; exact hJ_bd
    have hdec' : ∀ g : H₀, (ψA_a : H₀ →L[ℂ] ℂ) g =
        (((ouRep ha₀ (wu_a.1 : Lp ℂ 2 (ouMeasure a₀)) 0).re : ℝ) : ℂ) *
          inner ℂ (h₀_a : Lp ℂ 2 (ouMeasure a₀)) g.1 + (J_a : H₀ →L[ℂ] ℂ) g := hψA_a_dec
    exact ampdiagv4_pairing_at (a := a₀) ha800 hν1 hν2 (by rw [hc₀.2.1]; exact hμ0) hCcold0 hCcol0 hKp0 hDir
      hPs_xc_a hPd_Pstar hPs_Pstar hh₀_ae' hdec' hc0_bd hJ_bd' W.hcol_A_bd
      (by rw [hc₀.2.1]; exact hcold_bd)
  -- Exact cancellation and dual bound via `phys_row_deriv_identity_and_bound`
  obtain ⟨hcancel_A, _, _⟩ := phys_row_deriv_identity_and_bound P.hδ (dom0Incl ha₀)
    P.hPiA_cd P.hphiA_cd P.hellA_cd
    (fun t ht g => by
      change dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
        (dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g))) = _
      rw [(P.hball_spec t ht).2.2.2.2.2.2.2.2.1 g]; rfl)
    (fun t ht => (P.hphiA_ball t ht).2.2.2.1)
    P.hPiA_fac0 (by rw [P.hphiA_0, dom0Incl_dom0OfDom]) P.hellA_0
  have hdual_bd : ‖(β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀) (φA : H₀)‖ ≤
      C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ := by
    have hneg : (β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀) (φA : H₀) =
        -(ψA (dom0Incl ha₀ φdot)) := eq_neg_of_add_eq_zero_left hcancel_A
    rw [hneg, norm_neg]; exact hdiag_bd
  exact ⟨ha₀, δ, ⟨W, hcold_bd, hdiag_bd, hcancel_A, hdual_bd⟩⟩

/-- **Item 4a — Lemma `ampdiagv4:cold` (Canonical Rule-5 statement)**:
for `Canon.phiAdom` and `Canon.Ps`, polynomial column derivative norm and natural-weight cold fuel
derivative bound on `[0, stripX (Canon.Ps) (-100 log (Canon.Ps))]`, with existential binders
restricted strictly to constants, proofs, and `δ`. -/
theorem ampdiagv4_cold_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_cold C_col : ℝ) (k_cold k_col : ℕ), 0 ≤ C_cold ∧ 0 ≤ C_col ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          let a₀ := Canon.a K K' ν β₀
          let Ps := Canon.Ps K K' ν β₀
          let φ_a := Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
          0 < δ ∧
          ContDiffOn ℝ 1 φ_a (ball β₀ δ) ∧
          φ_a β₀ = dom0OfDom ha₀ (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀) ∧
          ‖dom0Incl ha₀ (β₀ • deriv φ_a β₀)‖ ≤ C_col * (a₀ + 1) ^ k_col ∧
          ∀ x ∈ Icc 0 (stripX Ps (-(100 * Real.log Ps))),
            gw (a₀ / ν) x * ‖ouRep ha₀ (dom0Incl ha₀ (β₀ • deriv φ_a β₀)).1 x‖ ≤
              C_cold * (a₀ + 1) ^ k_cold * Canon.mu K K' ν β₀ := by
  obtain ⟨_, _, _, _, C_col, C_cold, _, _, _, _, _, k_col, k_cold, _,
    _, _, _, _, hCcol0, hCcold0, _, β_min, had⟩ := canon_ampdiag_bundle hF hν1 hν2 hN₀
  refine ⟨C_cold, C_col, k_cold, k_col, hCcold0, hCcol0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, A⟩ := had β₀ hβ₀
  exact ⟨ha₀, δ, A.hwg.hproj.hdom.hδ, A.hwg.hproj.hdom.hphiA_cd, A.hwg.hproj.hdom.hphiA_0,
    A.hwg.hcol_A_bd, A.hcold_bd⟩

/-- **Item 4b — Theorem `ampdiagv4:theorem` (Canonical Rule-5 statement)**:
for `Canon.phiAdom`, `Canon.ellAdom`, `Canon.psiA`, `Canon.phiA`:
1. `‖ψ_amp (β₀ • deriv phiAdom β₀)‖ ≤ C_diag (a₀ + 1)^k_diag μ P_b`,
2. `ContDiffOn ℝ 1 ellAdom (ball β₀ δ)` with `ellAdom β₀ = psiA`,
3. exact cancellation `(β₀ • deriv ellAdom β₀) φ_amp + ψ_amp (β₀ • deriv phiAdom β₀) = 0`,
4. `‖(β₀ • deriv ellAdom β₀) φ_amp‖ ≤ C_diag (a₀ + 1)^k_diag μ P_b`,
with existential binders restricted strictly to constants, proofs, and `δ`. -/
theorem ampdiagv4_theorem_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_diag : ℝ) (k_diag : ℕ), 0 ≤ C_diag ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let H₀ := H2 a₀
        let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
        let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
        let φ_a := Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        0 < δ ∧
        ContDiffOn ℝ 1 φ_a (ball β₀ δ) ∧
        ContDiffOn ℝ 1 ℓ_a (ball β₀ δ) ∧
        φ_a β₀ = dom0OfDom ha₀ φA ∧
        ℓ_a β₀ = ψA ∧
        ‖ψA (dom0Incl ha₀ (β₀ • deriv φ_a β₀))‖ ≤ C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ ∧
        (β₀ • deriv ℓ_a β₀) (φA : H₀) + ψA (dom0Incl ha₀ (β₀ • deriv φ_a β₀)) = 0 ∧
        ‖(β₀ • deriv ℓ_a β₀) (φA : H₀)‖ ≤ C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ := by
  obtain ⟨_, _, _, _, _, _, C_diag, _, _, _, _, _, _, k_diag,
    _, _, _, _, _, _, hCdiag0, β_min, had⟩ := canon_ampdiag_bundle hF hν1 hν2 hN₀
  refine ⟨C_diag, k_diag, hCdiag0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, A⟩ := had β₀ hβ₀
  exact ⟨ha₀, δ, A.hwg.hproj.hdom.hδ, A.hwg.hproj.hdom.hphiA_cd, A.hwg.hproj.hdom.hellA_cd,
    A.hwg.hproj.hdom.hphiA_0, A.hwg.hproj.hdom.hellA_0, A.hdiag_bd, A.hcancel_A, A.hdual_bd⟩

end AmpDiagCanon

/-! ### Section 3: Item 5b — `centralgraphv4:rows` (`Canon.psiSdom`, `Canon.ellAdom`) -/

section RowsCanon

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1200000 in
/-- **Item 5b — Lemma `centralgraphv4:rows` (Canonical Rule-5 statement)**:
1. `centralgraphv4:offrow` & `centralgraphv4:rowformula` for `Canon.psiSdom`, `Canon.ellAdom`, AND
   every differentiable rescaling `ψ_t` with `ψ_t t (dom0Incl (Canon.Pi_i t U)) = ψ_t t U` and
   `ψ_t β₀ = Canon.psi_i β₀`.
2. Unconditional derivative bounds `‖β₀ • deriv Canon.psiSdom β₀‖ ≤ C_row (a₀ + 1)^k_row` and
   `‖β₀ • deriv Canon.ellAdom β₀‖ ≤ C_row (a₀ + 1)^k_row`.
3. Physical Gaussian density derivative convention (`gaussian_density_deriv`) and `ax2Op` graph
   moment correction bounds on `Canon.psiSU/V`, `Canon.psiAU/V`.

Existential binders are strictly constants, proofs, and `δ`. -/
theorem centralgraphv4_rows_canon (hF : ColdFamily K K') {ν N₀ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) :
    ∃ (C_row C_diag : ℝ) (k_row k_diag : ℕ),
      0 ≤ C_row ∧ 0 ≤ C_diag ∧
      ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
        ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
          let a₀ := Canon.a K K' ν β₀
          let H₀ := H2 a₀
          let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
          let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)
          let φS := Canon.phiS K K' ν β₀ hν1 hν2.le ha₀
          let φA := Canon.phiA K K' ν β₀ hν1 hν2.le ha₀
          let ψS := Canon.psiS K K' ν β₀ hν1 hν2.le ha₀
          let ψA := Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
          let ψ_s := Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀
          let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
          0 < δ ∧
          ContDiffOn ℝ 1 ψ_s (ball β₀ δ) ∧ ψ_s β₀ = ψS ∧
          ContDiffOn ℝ 1 ℓ_a (ball β₀ δ) ∧ ℓ_a β₀ = ψA ∧
          -- (1) `centralgraphv4:offrow` & `centralgraphv4:rowformula` for weak mode `s` (all rescalings)
          (∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ},
            DifferentiableAt ℝ ψ_t β₀ →
            (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_s t U) = ψ_t t U) →
            ψ_t β₀ = ψS →
            ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_s β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
            ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
              (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φS : H₀) →
              ∀ U, (β₀ • deriv ψ_t β₀) U = ψS ((β₀ • deriv Pi_s β₀) U) - ψS (β₀ • deriv φ_t β₀) * ψS U) ∧
          -- (2) `centralgraphv4:offrow` & `centralgraphv4:rowformula` for amplitude mode `amp` (all rescalings)
          (∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ},
            DifferentiableAt ℝ ψ_t β₀ →
            (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_a t U) = ψ_t t U) →
            ψ_t β₀ = ψA →
            ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_a β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
            ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ →
              (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) → φ_t β₀ = (φA : H₀) →
              ∀ U, (β₀ • deriv ψ_t β₀) U = ψA ((β₀ • deriv Pi_a β₀) U) - ψA (β₀ • deriv φ_t β₀) * ψA U) ∧
          -- (3) Unconditional row derivative bounds for `Canon.psiSdom` and `Canon.ellAdom`
          ‖ψA (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ ≤
            C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ ∧
          ‖β₀ • deriv ψ_s β₀‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
          ‖β₀ • deriv ℓ_a β₀‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
          -- (4) Physical Gaussian density derivative & `ax2Op` graph moment correction
          (∀ (p : ℝ → ℝ) (pd x : ℝ), HasDerivAt p pd β₀ →
            HasDerivAt (fun t => p t * Real.exp (-(Canon.a K K' ν t * x ^ 2) / 2))
              ((pd - 1 / 2 * deriv (Canon.a K K' ν) β₀ * x ^ 2 * p β₀) *
                Real.exp (-(a₀ * x ^ 2) / 2)) β₀) ∧
          ∃ (hSU : Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
            (hSV : Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
            (hAU : Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀)
            (hAV : Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀ ∈ ouDomain ha₀),
            ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
                ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, hSU⟩‖ +
            ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
                ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, hSV⟩‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
            ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
                ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, hAU⟩‖ +
            ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
                ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, hAV⟩‖ ≤ C_row * (a₀ + 1) ^ k_row := by
  obtain ⟨_, _, C_proj, C_wg, _, _, C_diag, _, _, k_proj, k_wg, _, _, k_diag,
    _, _, hCproj0, hCwg0, _, _, hCdiag0, β_min, had⟩ := canon_ampdiag_bundle hF hν1 hν2 hN₀
  let C_row : ℝ := max (max (C_proj * C_proj + C_proj * C_diag * (14400 * 10 ^ 5 * 480)) C_wg) C_proj
  let k_row : ℕ := max (max (k_proj + k_proj) (k_proj + k_diag + 9)) (max k_wg k_proj)
  have hCrow0 : 0 ≤ C_row := le_trans hCproj0 (le_max_right _ _)
  refine ⟨C_row, C_diag, k_row, k_diag, hCrow0, hCdiag0, β_min, fun β₀ hβ₀ => ?_⟩
  obtain ⟨ha₀, δ, A⟩ := had β₀ hβ₀
  let W := A.hwg
  let Prj := W.hproj
  let P := Prj.hdom
  let a₀ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let Pi_s : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiS K K' ν β₀ hν1 hν2.le ha₀ t)
  let Pi_a : ℝ → H₀ →L[ℂ] H₀ := fun t => (dom0Incl ha₀).comp (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t)
  have ha1 : 1 ≤ a₀ + 1 := by linarith only [P.ha800]
  have hnhds : ball β₀ δ ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ)
  have hPis_d : HasDerivAt Pi_s (deriv Pi_s β₀) β₀ := by
    have h1 := ((P.hPiS_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    exact (hasDerivAt_comp_left_clm (dom0Incl ha₀) h1).differentiableAt.hasDerivAt
  have hPia_d : HasDerivAt Pi_a (deriv Pi_a β₀) β₀ := by
    have h1 := ((P.hPiA_cd.contDiffAt hnhds).differentiableAt one_ne_zero).hasDerivAt
    exact (hasDerivAt_comp_left_clm (dom0Incl ha₀) h1).differentiableAt.hasDerivAt
  have hPis_n : ‖β₀ • deriv Pi_s β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    linarith only [Prj.hProj_bd, norm_nonneg (β₀ • deriv Pi_a β₀)]
  have hPia_n : ‖β₀ • deriv Pi_a β₀‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
    linarith only [Prj.hProj_bd, norm_nonneg (β₀ • deriv Pi_s β₀)]
  have hPP_le : C_proj * (a₀ + 1) ^ k_proj * (C_proj * (a₀ + 1) ^ k_proj) ≤ C_row * (a₀ + 1) ^ k_row := by
    have hC : C_proj * C_proj ≤ C_row := by
      have h1 : C_proj * C_proj ≤ C_proj * C_proj + C_proj * C_diag * (14400 * 10 ^ 5 * 480) := by
        have : 0 ≤ C_proj * C_diag * (14400 * 10 ^ 5 * 480) := by positivity
        linarith only [this]
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hk : k_proj + k_proj ≤ k_row := (le_max_left _ _).trans (le_max_left _ _)
    calc C_proj * (a₀ + 1) ^ k_proj * (C_proj * (a₀ + 1) ^ k_proj)
        = (C_proj * C_proj) * (a₀ + 1) ^ (k_proj + k_proj) := by rw [pow_add]; ring
      _ ≤ C_row * (a₀ + 1) ^ k_row := mul_le_mul hC (pow_le_pow_right₀ ha1 hk) (by positivity) hCrow0
  -- Off-row and row formula for `s` and `amp`
  have hweak_all : ∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ}, DifferentiableAt ℝ ψ_t β₀ →
      (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_s t U) = ψ_t t U) → ψ_t β₀ = Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ →
      ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_s β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
      ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ → (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) →
        φ_t β₀ = (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀ : H₀) →
        ∀ U, (β₀ • deriv ψ_t β₀) U =
          Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ ((β₀ • deriv Pi_s β₀) U) -
          Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv φ_t β₀) * Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ U := by
    intro ψ_t hψd hinv hψ0
    obtain ⟨_, hnorm, hform⟩ := CentralSp.row_offdiag_and_formula_at hPis_d hψd.hasDerivAt hinv
      (fun g => by rw [hψ0]; exact P.hPiS_fac0 g)
    rw [hψ0] at hnorm hform
    refine ⟨hnorm.trans ((mul_le_mul Prj.hpsiS_n hPis_n (norm_nonneg _) (by positivity)).trans hPP_le),
      fun hφd hpair hφ0 U => hform hφd.hasDerivAt hpair hφ0 U⟩
  have hamp_all : ∀ {ψ_t : ℝ → H₀ →L[ℂ] ℂ}, DifferentiableAt ℝ ψ_t β₀ →
      (∀ᶠ t in 𝓝 β₀, ∀ U, ψ_t t (Pi_a t U) = ψ_t t U) → ψ_t β₀ = Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ →
      ‖(β₀ • deriv ψ_t β₀).comp (1 - Pi_a β₀)‖ ≤ C_row * (a₀ + 1) ^ k_row ∧
      ∀ {φ_t : ℝ → H₀}, DifferentiableAt ℝ φ_t β₀ → (∀ᶠ t in 𝓝 β₀, ψ_t t (φ_t t) = 1) →
        φ_t β₀ = (Canon.phiA K K' ν β₀ hν1 hν2.le ha₀ : H₀) →
        ∀ U, (β₀ • deriv ψ_t β₀) U =
          Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ ((β₀ • deriv Pi_a β₀) U) -
          Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (β₀ • deriv φ_t β₀) * Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ U := by
    intro ψ_t hψd hinv hψ0
    obtain ⟨_, hnorm, hform⟩ := CentralSp.row_offdiag_and_formula_at hPia_d hψd.hasDerivAt hinv
      (fun g => by rw [hψ0]; exact P.hPiA_fac0 g)
    rw [hψ0] at hnorm hform
    refine ⟨hnorm.trans ((mul_le_mul Prj.hpsiA_n hPia_n (norm_nonneg _) (by positivity)).trans hPP_le),
      fun hφd hpair hφ0 U => hform hφd.hasDerivAt hpair hφ0 U⟩
  -- Unconditional norm bounds on `Canon.psiSdom` and `Canon.ellAdom`
  have hψs_dot_bd : ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    have h1 : ‖β₀ • deriv (Canon.psiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_wg * (a₀ + 1) ^ k_wg := by
      linarith only [W.hwg_bd,
        norm_nonneg (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)),
        norm_nonneg (Canon.psiS K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀) β₀)))]
    have hC : C_wg ≤ C_row := (le_max_right _ _).trans (le_max_left _ _)
    have hk : k_wg ≤ k_row := (le_max_left _ _).trans (le_max_right _ _)
    exact h1.trans (mul_le_mul hC (pow_le_pow_right₀ ha1 hk) (by positivity) hCrow0)
  have hℓa_dot_bd : ‖β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    obtain ⟨_, _, hraw⟩ := phys_row_deriv_identity_and_bound P.hδ (dom0Incl ha₀)
      P.hPiA_cd P.hphiA_cd P.hellA_cd
      (fun t ht g => by
        change dom0EvalU0 ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t
          (dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g))) = _
        rw [(P.hball_spec t ht).2.2.2.2.2.2.2.2.1 g]; rfl)
      (fun t ht => (P.hphiA_ball t ht).2.2.2.1)
      P.hPiA_fac0 (by rw [P.hphiA_0, dom0Incl_dom0OfDom]) P.hellA_0
    have hdiag_poly : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
        (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ ≤
        C_diag * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_diag + 9) := by
      have h1 : C_diag * (a₀ + 1) ^ k_diag * (Canon.mu K K' ν β₀ * Pstar a₀) ≤
          C_diag * (a₀ + 1) ^ k_diag * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) :=
        mul_le_mul_of_nonneg_left Prj.hμP_bd (by positivity)
      calc _ ≤ C_diag * (a₀ + 1) ^ k_diag * Canon.mu K K' ν β₀ * Pstar a₀ := A.hdiag_bd
        _ = C_diag * (a₀ + 1) ^ k_diag * (Canon.mu K K' ν β₀ * Pstar a₀) := by ring
        _ ≤ C_diag * (a₀ + 1) ^ k_diag * (14400 * 10 ^ 5 * 480 * (a₀ + 1) ^ 9) := h1
        _ = C_diag * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_diag + 9) := by rw [pow_add]; ring
    have ht1 : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ * ‖β₀ • deriv Pi_a β₀‖ ≤
        (C_proj * C_proj) * (a₀ + 1) ^ k_row := by
      have hk : k_proj + k_proj ≤ k_row := (le_max_left _ _).trans (le_max_left _ _)
      calc _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_proj * (a₀ + 1) ^ k_proj) :=
            mul_le_mul Prj.hpsiA_n hPia_n (norm_nonneg _) (by positivity)
        _ = (C_proj * C_proj) * (a₀ + 1) ^ (k_proj + k_proj) := by rw [pow_add]; ring
        _ ≤ (C_proj * C_proj) * (a₀ + 1) ^ k_row := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
    have ht2 : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ *
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ ≤
        (C_proj * C_diag * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ k_row := by
      have hk : k_proj + k_diag + 9 ≤ k_row := (le_max_right _ _).trans (le_max_left _ _)
      calc _ ≤ (C_proj * (a₀ + 1) ^ k_proj) * (C_diag * (14400 * 10 ^ 5 * 480) * (a₀ + 1) ^ (k_diag + 9)) :=
            mul_le_mul Prj.hpsiA_n hdiag_poly (norm_nonneg _) (by positivity)
        _ = (C_proj * C_diag * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ (k_proj + k_diag + 9) := by
            rw [pow_add, pow_add]; ring
        _ ≤ (C_proj * C_diag * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ k_row :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha1 hk) (by positivity)
    have hC : C_proj * C_proj + C_proj * C_diag * (14400 * 10 ^ 5 * 480) ≤ C_row :=
      (le_max_left _ _).trans (le_max_left _ _)
    have hsum : (C_proj * C_proj + C_proj * C_diag * (14400 * 10 ^ 5 * 480)) * (a₀ + 1) ^ k_row ≤
        C_row * (a₀ + 1) ^ k_row := mul_le_mul_of_nonneg_right hC (by positivity)
    have hraw' : ‖β₀ • deriv (Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀‖ ≤
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ * ‖β₀ • deriv Pi_a β₀‖ +
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀‖ *
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀) β₀))‖ := hraw
    linarith only [hraw', ht1, ht2, hsum]
  -- Moment correction bounds
  have hfac_le1 : |1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀| ≤ 1 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos ha₀, div_le_one ha₀]
    linarith only [Prj.hdA_bd, P.ha800]
  have hCproj_le : C_proj * (a₀ + 1) ^ k_proj ≤ C_row * (a₀ + 1) ^ k_row :=
    mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha1 ((le_max_right _ _).trans (le_max_right _ _))) (by positivity) hCrow0
  have hmomS : ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
      ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, Prj.hSU⟩‖ +
      ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
      ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, Prj.hSV⟩‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, Prj.hSU⟩‖ +
        ‖ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, Prj.hSV⟩‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
      linarith only [Prj.hgraphS,
        norm_nonneg (DstarOp ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, Prj.hSU⟩),
        norm_nonneg (DstarOp ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, Prj.hSV⟩)]
    calc _ = |1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀| *
            (‖ax2Op ha₀ ⟨Canon.psiSU K K' ν β₀ hν1 hν2.le ha₀, Prj.hSU⟩‖ +
             ‖ax2Op ha₀ ⟨Canon.psiSV K K' ν β₀ hν1 hν2.le ha₀, Prj.hSV⟩‖) := by ring
      _ ≤ 1 * (C_proj * (a₀ + 1) ^ k_proj) := mul_le_mul hfac_le1 h1 (by positivity) zero_le_one
      _ ≤ C_row * (a₀ + 1) ^ k_row := by linarith only [hCproj_le]
  have hmomA : ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
      ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, Prj.hAU⟩‖ +
      ‖((1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀ : ℝ) : ℂ) •
      ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, Prj.hAV⟩‖ ≤ C_row * (a₀ + 1) ^ k_row := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : ‖ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, Prj.hAU⟩‖ +
        ‖ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, Prj.hAV⟩‖ ≤ C_proj * (a₀ + 1) ^ k_proj := by
      linarith only [Prj.hgraphA,
        norm_nonneg (DstarOp ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, Prj.hAU⟩),
        norm_nonneg (DstarOp ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, Prj.hAV⟩)]
    calc _ = |1 / 2 * (β₀ * deriv (Canon.a K K' ν) β₀) / a₀| *
            (‖ax2Op ha₀ ⟨Canon.psiAU K K' ν β₀ hν1 hν2.le ha₀, Prj.hAU⟩‖ +
             ‖ax2Op ha₀ ⟨Canon.psiAV K K' ν β₀ hν1 hν2.le ha₀, Prj.hAV⟩‖) := by ring
      _ ≤ 1 * (C_proj * (a₀ + 1) ^ k_proj) := mul_le_mul hfac_le1 h1 (by positivity) zero_le_one
      _ ≤ C_row * (a₀ + 1) ^ k_row := by linarith only [hCproj_le]
  exact ⟨ha₀, δ, P.hδ, W.hpsiS_cd, W.hpsiS_0, P.hellA_cd, P.hellA_0,
    hweak_all, hamp_all, A.hdiag_bd, hψs_dot_bd, hℓa_dot_bd,
    fun p pd x hp => by
      have hexp : HasDerivAt (fun t => Real.exp (-(Canon.a K K' ν t * x ^ 2) / 2))
          (Real.exp (-(a₀ * x ^ 2) / 2) * (-(deriv (Canon.a K K' ν) β₀ * x ^ 2) / 2)) β₀ :=
        (Real.hasDerivAt_exp _).comp β₀ (((Prj.hdA.mul_const (x ^ 2)).neg).div_const 2)
      exact (hp.mul hexp).congr_deriv (by ring),
    Prj.hSU, Prj.hSV, Prj.hAU, Prj.hAV, hmomS, hmomA⟩

end RowsCanon

/-! ### Section 4: Item 2 — `ampparamv4:functional` (`Canon.ellAdom`, `Canon.ellChiAmp`, `Canon.phiSdom`) -/

section FunctionalCanon

variable {K K' : ℝ → ℝ → ℝ}

/-- `Canon.Ldom ... β₀ ... t w = fixedCoupledOp ha₀ ... (Canon.a t) (Canon.prof t) (dom0ToDom w)`
whenever `Canon.prof` matches `(refE, refMu, refF)` at `β₀` and `t`. -/
lemma Ldom_eq_fixedCoupledOp {ν β₀ t : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (ha₀ : 0 < Canon.a K K' ν β₀)
    (hE0 : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν β₀ ξ = ProfileC1.refE K K' ν β₀ ξ)
    (hR0 : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν β₀ ξ = ProfileC1.refR K K' ν β₀ ξ)
    (hEt : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν t ξ = ProfileC1.refE K K' ν t ξ)
    (hRt : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν t ξ = ProfileC1.refR K K' ν t ξ)
    (hc0 : IsCanonProf K K' ν β₀ (Canon.prof K K' ν β₀))
    (hct : IsCanonProf K K' ν t (Canon.prof K K' ν t))
    (w : dom0Submodule ha₀) :
    Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t w =
      fixedCoupledOp ha₀ hν1 hν2.le (Canon.a K K' ν t) (Canon.prof K K' ν t) (dom0ToDom ha₀ w) := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  let a₀ := Canon.a K K' ν β₀
  let Pr₀ := Canon.prof K K' ν β₀
  let Pr_t := Canon.prof K K' ν t
  let u : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).1, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).1⟩
  let v : ouDomain ha₀ := ⟨(dom0Incl ha₀ w).2, (Submodule.mem_prod.mp (dom0ToDom ha₀ w).2).2⟩
  have hBcf_ae : ∀ (f : Ici (0 : ℝ) →ᵇ ℝ) (g : Lp ℂ 2 (ouMeasure a₀)),
      ((multOfBcfL ha₀ f g : Lp ℂ 2 (ouMeasure a₀)) : ℝ → ℂ) =ᵐ[ouMeasure a₀]
        fun x => (f ⟨max x 0, le_max_right x 0⟩ : ℂ) * (g : ℝ → ℂ) x := fun f g =>
    multOfBcf_ae ha₀ f g
  have hE_eq : ∀ s (hs : ∀ ξ : Ici (0 : ℝ), ProfileC1.refEBcf K K' ν s ξ = ProfileC1.refE K K' ν s ξ)
      (hcs : IsCanonProf K K' ν s (Canon.prof K K' ν s)) (x : ℝ), 0 < x →
      ProfileC1.refEBcf K K' ν s ⟨max x 0, le_max_right x 0⟩ = (Canon.prof K K' ν s).E x := fun s hs hcs x hx => by
    rw [hs, hcs.1]; dsimp only; unfold profE ProfileC1.refE ProfileC1.refW; rw [max_eq_left hx.le]
  have hR_eq : ∀ s (hs : ∀ ξ : Ici (0 : ℝ), ProfileC1.refRBcf K K' ν s ξ = ProfileC1.refR K K' ν s ξ)
      (hcs : IsCanonProf K K' ν s (Canon.prof K K' ν s)) (x : ℝ), 0 < x →
      ProfileC1.refRBcf K K' ν s ⟨max x 0, le_max_right x 0⟩ = ν⁻¹ * (Canon.prof K K' ν s).F x := fun s hs hcs x hx => by
    rw [hs, congrFun hcs.2.2 x]; dsimp only
    unfold ProfileC1.refR ProfileC1.refF ProfileC1.refW profE
    rw [max_eq_left hx.le]; ring
  unfold Canon.Ldom physOpDom
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    baseCoupledDom_apply, dom0Dil_apply, physMultPert, block2x2L_apply]
  have hbase_self : coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) (dom0ToDom ha₀ w) =
      fixedCoupledOp ha₀ hν1 hν2.le a₀ Pr₀ (dom0ToDom ha₀ w) :=
    (fixedCoupledOp_self ha₀ hν1 hν2.le Pr₀ (dom0ToDom ha₀ w)).symm
  change coupledOp ha₀ hν1 hν2.le Pr₀.Vm Pr₀.Bm (Pr₀.Cm hν0) (Pr₀.Rm hν0) (dom0ToDom ha₀ w) - _ + _ = _
  rw [hbase_self]
  ext1
  · -- Component 1
    simp only [Prod.fst_add, Prod.fst_sub, one_apply_eq_self]
    change ((ν : ℂ) • ouGen ha₀ u - (((a₀ - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ u) + Pr₀.Vm.op u.1 + Pr₀.Bm.op v.1) -
        (Canon.a K K' ν t - a₀) • dilOp ha₀ u +
        (((Canon.mu K K' ν t - Canon.mu K K' ν β₀) • u.1 -
            multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1) +
          (-ν) • multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1) =
      (ν : ℂ) • ouGen ha₀ u - (((Canon.a K K' ν t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ u) +
        Pr_t.Vm.op u.1 + Pr_t.Bm.op v.1
    have hdil : (((a₀ - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ u) + (Canon.a K K' ν t - a₀) • dilOp ha₀ u =
        (((Canon.a K K' ν t - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ u) := by
      rw [← algebraMap_smul ℂ (Canon.a K K' ν t - a₀) (dilOp ha₀ u), Complex.coe_algebraMap, ← add_smul]
      congr 1; push_cast; ring
    have hV : Pr₀.Vm.op u.1 + ((Canon.mu K K' ν t - Canon.mu K K' ν β₀) • u.1 -
        multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1) = Pr_t.Vm.op u.1 := by
      let δu : Lp ℂ 2 (ouMeasure a₀) := (Canon.mu K K' ν t - Canon.mu K K' ν β₀) • u.1
      let mE : Lp ℂ 2 (ouMeasure a₀) :=
        multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1
      change Pr₀.Vm.op u.1 + (δu - mE) = Pr_t.Vm.op u.1
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (Pr₀.Vm.op u.1) (δu - mE), Lp.coeFn_sub δu mE,
        Lp.coeFn_smul (Canon.mu K K' ν t - Canon.mu K K' ν β₀) u.1,
        Pr₀.Vm.op_ae u.1, Pr_t.Vm.op_ae u.1, hBcf_ae (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 h4 h5 h6 hx
      rw [h1, Pi.add_apply, h2, Pi.sub_apply]
      dsimp only [δu, mE] at h3 h6 ⊢
      rw [h3, Pi.smul_apply, h4, h5, h6]
      simp only [CoupledProfile.Vm, FunLike.coe_sub, Pi.sub_apply,
        hE_eq t hEt hct x hx, hE_eq β₀ hE0 hc0 x hx]
      dsimp only [Pr₀, Pr_t]
      rw [hc0.2.1, hct.2.1]
      change (((Canon.mu K K' ν β₀ - (Canon.prof K K' ν β₀).E x : ℝ) : ℂ) * (u.1 : ℝ → ℂ) x) +
          ((Canon.mu K K' ν t - Canon.mu K K' ν β₀) • (u.1 : ℝ → ℂ) x -
           (((Canon.prof K K' ν t).E x - (Canon.prof K K' ν β₀).E x : ℝ) : ℂ) * (u.1 : ℝ → ℂ) x) =
        ((Canon.mu K K' ν t - (Canon.prof K K' ν t).E x : ℝ) : ℂ) * (u.1 : ℝ → ℂ) x
      rw [Complex.real_smul]; push_cast; ring
    have hB : Pr₀.Bm.op v.1 + (-ν) • multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1 =
        Pr_t.Bm.op v.1 := by
      let mR : Lp ℂ 2 (ouMeasure a₀) :=
        multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1
      change Pr₀.Bm.op v.1 + (-ν) • mR = Pr_t.Bm.op v.1
      apply Lp.ext
      filter_upwards [Lp.coeFn_add (Pr₀.Bm.op v.1) ((-ν) • mR),
        Lp.coeFn_smul (-ν) mR,
        Pr₀.Bm.op_ae v.1, Pr_t.Bm.op_ae v.1,
        hBcf_ae (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 h4 h5 hx
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
      dsimp only [mR] at h5 ⊢
      rw [h5]
      simp only [CoupledProfile.Bm, FunLike.coe_sub, Pi.sub_apply,
        hR_eq t hRt hct x hx, hR_eq β₀ hR0 hc0 x hx, Complex.real_smul]
      push_cast; field_simp [hν0.ne']; ring
    calc _ = (ν : ℂ) • ouGen ha₀ u -
            ((((a₀ - ν * a₀ : ℝ) : ℂ) • dilOp ha₀ u) + (Canon.a K K' ν t - a₀) • dilOp ha₀ u) +
            (Pr₀.Vm.op u.1 + ((Canon.mu K K' ν t - Canon.mu K K' ν β₀) • u.1 -
              multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1)) +
            (Pr₀.Bm.op v.1 + (-ν) • multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1) := by abel
      _ = _ := by rw [hdil, hV, hB]
  · -- Component 2
    simp only [Prod.snd_add, Prod.snd_sub]
    change (ouGen ha₀ v - (((a₀ - a₀ : ℝ) : ℂ) • dilOp ha₀ v) + (Pr₀.Cm hν0).op u.1 + (Pr₀.Rm hν0).op v.1) -
        (Canon.a K K' ν t - a₀) • dilOp ha₀ v +
        (ν⁻¹ • multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1 +
          multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1) =
      ouGen ha₀ v - (((Canon.a K K' ν t - a₀ : ℝ) : ℂ) • dilOp ha₀ v) +
        (Pr_t.Cm hν0).op u.1 + (Pr_t.Rm hν0).op v.1
    simp only [sub_self, Complex.ofReal_zero, zero_smul, sub_zero]
    have hC : (Pr₀.Cm hν0).op u.1 + ν⁻¹ • multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1 =
        (Pr_t.Cm hν0).op u.1 := by
      let mE : Lp ℂ 2 (ouMeasure a₀) :=
        multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1
      change (Pr₀.Cm hν0).op u.1 + ν⁻¹ • mE = (Pr_t.Cm hν0).op u.1
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((Pr₀.Cm hν0).op u.1) (ν⁻¹ • mE),
        Lp.coeFn_smul ν⁻¹ mE,
        (Pr₀.Cm hν0).op_ae u.1, (Pr_t.Cm hν0).op_ae u.1,
        hBcf_ae (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 h4 h5 hx
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4]
      dsimp only [mE] at h5 ⊢
      rw [h5]
      simp only [CoupledProfile.Cm, FunLike.coe_sub, Pi.sub_apply,
        hE_eq t hEt hct x hx, hE_eq β₀ hE0 hc0 x hx, Complex.real_smul]
      push_cast; ring
    have hR : (Pr₀.Rm hν0).op v.1 + multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1 =
        (Pr_t.Rm hν0).op v.1 := by
      let mR : Lp ℂ 2 (ouMeasure a₀) :=
        multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1
      change (Pr₀.Rm hν0).op v.1 + mR = (Pr_t.Rm hν0).op v.1
      apply Lp.ext
      filter_upwards [Lp.coeFn_add ((Pr₀.Rm hν0).op v.1) mR,
        (Pr₀.Rm hν0).op_ae v.1, (Pr_t.Rm hν0).op_ae v.1,
        hBcf_ae (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1,
        ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 h3 h4 hx
      rw [h1, Pi.add_apply, h2, h3]
      dsimp only [mR] at h4 ⊢
      rw [h4]
      simp only [CoupledProfile.Rm, FunLike.coe_sub, Pi.sub_apply,
        hR_eq t hRt hct x hx, hR_eq β₀ hR0 hc0 x hx]
      push_cast; ring
    have hdil2 : (((Canon.a K K' ν t - a₀ : ℝ) : ℂ) • dilOp ha₀ v) = (Canon.a K K' ν t - a₀) • dilOp ha₀ v :=
      Complex.coe_smul _ _
    rw [hdil2]
    calc _ = ouGen ha₀ v - (Canon.a K K' ν t - a₀) • dilOp ha₀ v +
            ((Pr₀.Cm hν0).op u.1 + ν⁻¹ • multOfBcfL ha₀ (ProfileC1.refEBcf K K' ν t - ProfileC1.refEBcf K K' ν β₀) u.1) +
            ((Pr₀.Rm hν0).op v.1 + multOfBcfL ha₀ (ProfileC1.refRBcf K K' ν t - ProfileC1.refRBcf K K' ν β₀) v.1) := by abel
      _ = _ := by rw [hC, hR]

/-- Weighted inner-product transfer from base rate `a₀` to natural rate `a_t`. -/
private lemma inner_chi_eq_natural {a₀ a_t : ℝ} (ha₀ : 0 < a₀) (ha_t : 0 < a_t)
    (w_t : Lp ℂ 2 (ouMeasure a_t)) (χ : ℝ → ℂ) (hχ : MemLp χ 2 (ouMeasure a₀))
    (u₀ : Lp ℂ 2 (ouMeasure a₀)) (u_t : Lp ℂ 2 (ouMeasure a_t))
    (hχ_def : ∀ x, χ x = ((gw a_t x / gw a₀ x : ℝ) : ℂ) * ouRep ha_t w_t x)
    (hu₀_fd : u₀ ∈ formDomain ha₀) (hu_t_fd : u_t ∈ formDomain ha_t)
    (hrep : ∀ x ≥ 0, ouRep ha₀ u₀ x = ouRep ha_t u_t x)
    (hw_fd : w_t ∈ formDomain ha_t) :
    inner ℂ (R10.toLpOU a₀ χ) u₀ = inner ℂ w_t u_t := by
  rw [L2.inner_def, L2.inner_def]
  have hae1 : (fun x => inner ℂ ((R10.toLpOU a₀ χ : ℝ → ℂ) x) ((u₀ : ℝ → ℂ) x)) =ᵐ[ouMeasure a₀]
      fun x => ((gw a_t x / gw a₀ x : ℝ) : ℂ) * (conj (ouRep ha_t w_t x) * ouRep ha_t u_t x) := by
    filter_upwards [R10.toLpOU_coeFn_of_memLp hχ, (ouRep_spec ha₀ hu₀_fd).2.1,
      ae_ouMeasure_of_pos (b := a₀) fun x hx => hx] with x h1 h2 hx
    rw [h1, h2, hχ_def x, hrep x hx.le, RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  have hae2 : (fun x => inner ℂ ((w_t : ℝ → ℂ) x) ((u_t : ℝ → ℂ) x)) =ᵐ[ouMeasure a_t]
      fun x => conj (ouRep ha_t w_t x) * ouRep ha_t u_t x := by
    filter_upwards [(ouRep_spec ha_t hw_fd).2.1, (ouRep_spec ha_t hu_t_fd).2.1] with x h1 h2
    rw [h1, h2, RCLike.inner_apply]; ring
  rw [integral_congr_ae hae1, integral_congr_ae hae2, integral_ouMeasure, integral_ouMeasure]
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  have hgw0 : (gw a₀ x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (gw_pos a₀ x).ne'
  rw [Complex.real_smul, Complex.real_smul,
    show ouW a₀ x = gw a₀ x by unfold ouW gw; congr 1; ring,
    show ouW a_t x = gw a_t x by unfold ouW gw; congr 1; ring]
  push_cast; field_simp [hgw0]

set_option maxHeartbeats 2400000 in
/-- **Item 2 — Lemma `ampparamv4:functional` (Canonical Rule-5 statement)**:
for every `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, and `ε > 0`, there exist constants `C_conn ≥ 0`,
`k_conn : ℕ`, and `β_min : ℝ` such that for every `β₀ ≥ β_min`, on `ball β₀ δ`:
1. `ContDiffOn ℝ 1 (Canon.ellAdom ...) (ball β₀ δ)` with `Canon.ellAdom ... β₀ = Canon.psiA ...`.
2. **Global fixed-space weighted amplitude eigenrow (`Canon.ellChiAmp`)**: for EVERY base rate
   `a₁ > 0` with `a₁ / 2 < Canon.a β₀`, `Canon.chiAmpRowU` and `Canon.chiAmpRowV` belong to
   `L²(m_{a₁})`, and `Canon.ellChiAmp` obeys the exact adjoint eigenidentity on `(ouDomain ha₁)²`.
   Moreover, for EVERY `t ∈ ball β₀ δ` and `ha_t : 0 < Canon.a t`, `a₀ / 2 < Canon.a t` and
   **`Canon.ellAdom ... β₀ ... t = Canon.ellChiAmp ... t a₀`** (cross-parameter row identification!).
3. **Moving-weight density representation `(ampparamv4:rowconvention)`**: exact truncated-density
   derivative identity for `β₀ • deriv (Canon.ellAdom ...) β₀` on all compactly supported inputs.
4. **Eigenvalue gap** `|(lamS - lamA) * ((1 - ν) * Canon.Ps / a₀^4) + 1| ≤ ε` and
   `a₀^4 / (2 * (1 - ν) * Canon.Ps) ≤ |lamS - lamA|`.
5. **Unconditional `(ampparamv4:oneconnection)`** (zero numerator hypotheses): for `Canon.phiSdom`
   AND every rescaling `t ↦ κ t • Canon.phiSdom ... t` differentiable at `β₀` with `κ β₀ = 1`,
   `‖Canon.psiA (dom0Incl (β₀ • deriv φ_κ β₀))‖ ≤ C_conn * (a₀ + 1)^k_conn * Canon.mu * Canon.Ps / a₀^4`.

Every existential binder is strictly a constant (`ℝ`/`ℕ`), a proof, or `δ`. -/
theorem ampparamv4_functional_canon (hF : ColdFamily K K') {ν N₀ ε : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀) (hε : 0 < ε) :
    ∃ (C_conn : ℝ) (k_conn : ℕ), 0 ≤ C_conn ∧ ∃ β_min : ℝ, ∀ β₀ ≥ β_min,
      ∃ (ha₀ : 0 < Canon.a K K' ν β₀) (δ : ℝ),
        let a₀ := Canon.a K K' ν β₀
        let H₀ := H2 a₀
        let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
        let ℓ_ad := β₀ • deriv ℓ_a β₀
        let ad := β₀ * deriv (Canon.a K K' ν) β₀
        let φ_s := Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀
        0 < δ ∧
        -- (1) `C¹` of `Canon.ellAdom` and base value
        ContDiffOn ℝ 1 ℓ_a (ball β₀ δ) ∧
        ℓ_a β₀ = Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ ∧
        -- (2a) Global fixed-space weighted eigenrow `Canon.ellChiAmp` whenever `a₁ / 2 < a₀`
        (∀ (a₁ : ℝ) (ha₁ : 0 < a₁), a₁ / 2 < a₀ →
          MemLp (Canon.chiAmpRowU K K' ν β₀ a₁ hν1 hν2.le ha₀) 2 (ouMeasure a₁) ∧
          MemLp (Canon.chiAmpRowV K K' ν β₀ a₁ hν1 hν2.le ha₀) 2 (ouMeasure a₁) ∧
          ∀ U : (ouDomain ha₁).prod (ouDomain ha₁),
            Canon.ellChiAmp K K' ν β₀ a₁ hν1 hν2.le ha₀
              (fixedCoupledOp ha₁ hν1 hν2.le a₀ (Canon.prof K K' ν β₀) U) =
            (Canon.lamA K K' ν β₀ : ℂ) * Canon.ellChiAmp K K' ν β₀ a₁ hν1 hν2.le ha₀ U.1) ∧
        -- (2b) Cross-parameter row identification on `ball β₀ δ`
        (∀ t ∈ ball β₀ δ, ∀ ha_t : 0 < Canon.a K K' ν t,
          a₀ / 2 < Canon.a K K' ν t ∧
          ℓ_a t = Canon.ellChiAmp K K' ν t a₀ hν1 hν2.le ha_t) ∧
        -- (3) Moving-weight density representation `(ampparamv4:rowconvention)` on compactly supported inputs
        (let H1 := Lp ℂ 2 (ouMeasure a₀)
         let χ : ℝ → H1 × H1 := fun β => (rieszRowU (ℓ_a β), rieszRowV (ℓ_a β))
         let χd : H1 × H1 := (rieszRowU ℓ_ad, rieszRowV ℓ_ad)
         HasDerivAt χ (β₀⁻¹ • χd) β₀ ∧
         (∀ U : H₀, ℓ_ad U = inner ℂ χd.1 U.1 + inner ℂ χd.2 U.2) ∧
         ∀ R : ℝ, 0 ≤ R →
           let wMult : ℝ → Mult := fun β =>
             ⟨Set.indicator (Icc 0 R) (fun x => Real.exp ((Canon.a K K' ν β - a₀) * x ^ 2 / 2)),
              (Real.continuous_exp.comp (by fun_prop)).measurable.indicator measurableSet_Icc,
              Real.exp (|Canon.a K K' ν β - a₀| * R ^ 2 / 2), (Real.exp_pos _).le, fun x => by
                by_cases hx : x ∈ Icc 0 R
                · rw [Set.indicator_of_mem hx, abs_of_pos (Real.exp_pos _)]
                  apply Real.exp_le_exp.mpr
                  have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
                  have h1 : (Canon.a K K' ν β - a₀) * x ^ 2 ≤ |Canon.a K K' ν β - a₀| * R ^ 2 :=
                    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
                      (mul_le_mul_of_nonneg_left hx2 (abs_nonneg _))
                  linarith
                · rw [Set.indicator_of_notMem hx, abs_zero]; exact (Real.exp_pos _).le⟩
           let x2Mult : Mult :=
             ⟨Set.indicator (Icc 0 R) (fun x => ad / 2 * x ^ 2),
              (by fun_prop : Continuous fun x : ℝ => ad / 2 * x ^ 2).measurable.indicator measurableSet_Icc,
              |ad| / 2 * R ^ 2, by positivity, fun x => by
                by_cases hx : x ∈ Icc 0 R
                · rw [Set.indicator_of_mem hx, abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg x)]
                  exact mul_le_mul_of_nonneg_left (by nlinarith [hx.1, hx.2]) (by positivity)
                · rw [Set.indicator_of_notMem hx, abs_zero]; positivity⟩
           let ψR : ℝ → H1 × H1 := fun β => ((wMult β).op (χ β).1, (wMult β).op (χ β).2)
           let ψdR : H1 × H1 := ((wMult β₀).op χd.1 + x2Mult.op (χ β₀).1, (wMult β₀).op χd.2 + x2Mult.op (χ β₀).2)
           HasDerivAt ψR (β₀⁻¹ • ψdR) β₀ ∧
           ∀ U : H₀, (∀ᵐ x ∂(ouMeasure a₀), R < x → (U.1 : ℝ → ℂ) x = 0 ∧ (U.2 : ℝ → ℂ) x = 0) →
             ℓ_ad U = ∫ x in Ioi (0 : ℝ),
               (conj ((ψdR.1 : ℝ → ℂ) x - ((ad / 2 * x ^ 2 : ℝ) : ℂ) * ((ψR β₀).1 : ℝ → ℂ) x) * (U.1 : ℝ → ℂ) x +
                conj ((ψdR.2 : ℝ → ℂ) x - ((ad / 2 * x ^ 2 : ℝ) : ℂ) * ((ψR β₀).2 : ℝ → ℂ) x) * (U.2 : ℝ → ℂ) x) *
               (gw a₀ x : ℂ)) ∧
        -- (4) Eigenvalue gap with `Canon.Ps`
        |(Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) *
            ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) + 1| ≤ ε ∧
        a₀ ^ 4 / (2 * (1 - ν) * Canon.Ps K K' ν β₀) ≤ |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| ∧
        -- (5) Unconditional `(ampparamv4:oneconnection)` for `Canon.phiSdom` and every rescaling `κ • φ_s` (`κ β₀ = 1`)
        ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀))‖ ≤
          C_conn * (a₀ + 1) ^ k_conn * Canon.mu K K' ν β₀ * Canon.Ps K K' ν β₀ / a₀ ^ 4 ∧
        ∀ (κ : ℝ → ℂ), DifferentiableAt ℝ κ β₀ → κ β₀ = 1 →
          DifferentiableAt ℝ (fun t => κ t • φ_s t) β₀ ∧
          Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (fun t => κ t • φ_s t) β₀)) =
            Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) ∧
          ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (fun t => κ t • φ_s t) β₀))‖ ≤
            C_conn * (a₀ + 1) ^ k_conn * Canon.mu K K' ν β₀ * Canon.Ps K K' ν β₀ / a₀ ^ 4 := by
  have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hN₀_pos : 0 < N₀ := lt_of_lt_of_le (by unfold pocketN0; norm_num) hN₀
  obtain ⟨_, _, C_proj, _, _, _, _, k_proj, _, _, _, _, hCproj0, _, _, β_wg, hwg⟩ :=
    canon_weakgauge_bundle hF hν1 hν2 hN₀
  obtain ⟨_, _, _, _, _, _, β_st, hst⟩ := canon_central_static_family hF hν1 hν2
  obtain ⟨_, _, _, _, _, hcore⟩ := ampadj_overlap_core hF hν1 hν2 hN₀
  obtain ⟨β_core, hcore1⟩ := hcore (1 / 2) (by norm_num)
  obtain ⟨β_tail, htail⟩ := ampRow_tail hF (N₀ := N₀) hν1 hν2
  let δ_g : ℝ := min ε (1 / 2) / 4
  have hδg0 : 0 < δ_g := by positivity
  obtain ⟨β_pk, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl hδg0
  obtain ⟨β_A, hAβ⟩ := Filter.eventually_atTop.1
    ((famA_tendsto_atTop hF hνI).eventually_ge_atTop
      (max (max 1 (Real.sqrt (12 * N₀ * (1 - ν) / δ_g))) (10 ^ 32 * 384 / min (δ_g / 8) (1 / 16))))
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨β_sc, hsc⟩ := scale_error_eventually (δ := min (δ_g / 8) (1 / 16)) (lt_min (by positivity) (by norm_num))
  obtain ⟨β_eqA, heqA⟩ := actualLamA_and_rieszAN0_eq_family hF hν1 hν2 hN₀
  let C_conn : ℝ := 2 * (1 - ν) * C_proj
  let k_conn : ℕ := k_proj
  have hCconn0 : 0 ≤ C_conn := by positivity
  -- Helper: global `chiAmpRowU/V` and `ellChiAmp` eigenrow identity + `formDomain` membership for EVERY `t ≥ β_glob`
  let β_glob : ℝ := max (max β_core β_tail) (max β_st β_eqA)
  have hglob : ∀ t ≥ β_glob, ∀ ha_t : 0 < Canon.a K K' ν t,
      (Canon.psiAU K K' ν t hν1 hν2.le ha_t ∈ formDomain ha_t ∧
       Canon.psiAV K K' ν t hν1 hν2.le ha_t ∈ formDomain ha_t) ∧
      (∀ (a₁ : ℝ) (ha₁ : 0 < a₁), a₁ / 2 < Canon.a K K' ν t →
        MemLp (Canon.chiAmpRowU K K' ν t a₁ hν1 hν2.le ha_t) 2 (ouMeasure a₁) ∧
        MemLp (Canon.chiAmpRowV K K' ν t a₁ hν1 hν2.le ha_t) 2 (ouMeasure a₁) ∧
        ∀ U : (ouDomain ha₁).prod (ouDomain ha₁),
          Canon.ellChiAmp K K' ν t a₁ hν1 hν2.le ha_t
            (fixedCoupledOp ha₁ hν1 hν2.le (Canon.a K K' ν t) (Canon.prof K K' ν t) U) =
          (Canon.lamA K K' ν t : ℂ) * Canon.ellChiAmp K K' ν t a₁ hν1 hν2.le ha_t U.1) := by
    intro t ht ha_t
    have ht_core : β_core ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have ht_tail : β_tail ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have ht_st : β_st ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have ht_eqA : β_eqA ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    obtain ⟨ha_f, Pr_f, lamA_f, φA_f, ψA_f, wu_f, wv_f, _, _, D_f, honly_f, _⟩ := hcore1 t ht_core
    obtain ⟨_, hst_t⟩ := hst t ht_st
    obtain ⟨ha800_t, hc_t, _, _, _, _, _, _, _, _,
      hlamS_t_neg, _, hlamA_t_pos, hlamA_t_le1, hlam_t_ne,
      _, _, _, _, hSa_t, habsA_t, _, _, hS0_t, _,
      hφS_t_eig, _, _, _, _, _, hφA_t_eig, hφA_t_0, _,
      _, _, _, hψA_t_1, _, hrieszA_t_fac, _, hψA_t_eig, _, _, _⟩ := hst_t ha_t
    obtain ⟨hactA_eq, hrest_eqA⟩ := heqA t ht_eqA
    obtain ⟨hSa_tN, hrieszAN0_eq⟩ := hrest_eqA ha_t
    let a_t : ℝ := Canon.a K K' ν t
    let Ht := H2 a_t
    let Lt := Canon.L K K' ν t hν1 hν2.le ha_t
    let φA_t := Canon.phiA K K' ν t hν1 hν2.le ha_t
    let ψA_t := Canon.psiA K K' ν t hν1 hν2.le ha_t
    let φA_f' : (ouDomain ha_t).prod (ouDomain ha_t) := φA_f
    let ψA_f' : Ht →L[ℂ] ℂ := ψA_f
    let wu_f' : ouDomain ha_t := wu_f
    let wv_f' : ouDomain ha_t := wv_f
    have HRt := res_isResolventOn (K := K) (K' := K') hν1 hν2.le ha_t
    have hL_f : coupledLin ha_t hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) = Lt :=
      LinearMap.ext fun U =>
        CentralSp.coupledOp_eq_of_eq_EFmu ha_t hν1 hν2.le (D_f.hPE.trans hc_t.1.symm)
          (fun x => (D_f.hPF x).trans (congrFun hc_t.2.2 x).symm) (D_f.hPμ.trans hc_t.2.1.symm) U
    have hra0 : 0 < 2 * a_t * N₀ / kumG (a_t / 2) :=
      div_pos (by positivity) (kumG_pos (half_pos ha_t))
    have hlamA_in_N0 : |Canon.lamA K K' ν t| < 2 * a_t * N₀ / kumG (a_t / 2) :=
      lt_of_lt_of_le habsA_t (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN₀ (by positivity)) (kumG_pos (half_pos ha_t)).le)
    have hφA_t_ne : (φA_t : Ht) ≠ 0 := by
      intro h0
      have h1 : ouRep ha_t (0 : Lp ℂ 2 (ouMeasure a_t)) 0 = 1 :=
        (congrArg (fun u => ouRep ha_t u 0) (congrArg Prod.fst h0)).symm.trans hφA_t_0
      rw [CentralSp.ouRep_zero ha_t le_rfl] at h1; exact zero_ne_one h1
    have hlamA_f_eq : lamA_f = Canon.lamA K K' ν t := by
      have hlt : ‖(Canon.lamA K K' ν t : ℂ)‖ < 2 * a_t * N₀ / kumG (a_t / 2) := by
        simpa only [Complex.norm_real, Real.norm_eq_abs] using hlamA_in_N0
      exact (Complex.ofReal_injective (honly_f φA_t (Canon.lamA K K' ν t : ℂ) hφA_t_ne
        (by change coupledLin ha_t hν1 hν2.le Pr_f.Vm Pr_f.Bm (Pr_f.Cm hν0) (Pr_f.Rm hν0) φA_t = _; rw [hL_f]; exact hφA_t_eig)
        hlt)).symm
    have hdistA : dist (Canon.lamA K K' ν t : ℂ) 0 < 2 * a_t * N₀ / kumG (a_t / 2) := by
      rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have hP_f : ψA_t φA_f'.1 • (φA_t : Ht) = φA_f'.1 := by
      have hdist : dist (lamA_f : ℂ) 0 < 2 * a_t * N₀ / kumG (a_t / 2) := by rw [hlamA_f_eq]; exact hdistA
      have h1 : Canon.rieszAN0 K K' ν N₀ t hν1 hν2.le ha_t φA_f'.1 = φA_f'.1 :=
        rieszP_eigen_in HRt hra0.le hSa_tN ((res_differentiableOn hν1 hν2.le ha_t).continuousOn.mono hSa_tN)
          φA_f' (by change Lt φA_f' = _; rw [← hL_f]; exact D_f.hφe) hdist
      have h2 : Canon.rieszAN0 K K' ν N₀ t hν1 hν2.le ha_t φA_f'.1 =
          Canon.rieszA K K' ν t hν1 hν2.le ha_t φA_f'.1 :=
        congrArg (fun T : Ht →L[ℂ] Ht => T φA_f'.1) hrieszAN0_eq
      exact (hrieszA_t_fac φA_f'.1).symm.trans (h2.symm.trans h1)
    have hφA_f_eq : φA_f'.1 = (φA_t : Ht) := by
      have hfm := mem_formDomain_of_ouDomain ha_t ⟨(φA_t : Ht).1, (Submodule.mem_prod.mp φA_t.2).1⟩
      have hc1 : ψA_t φA_f'.1 = 1 := by
        have h2 := congrArg (fun p : Ht => ouRep ha_t p.1 0) hP_f
        have h3 : ouRep ha_t (ψA_t φA_f'.1 • (φA_t : Ht)).1 0 = ψA_t φA_f'.1 * ouRep ha_t (φA_t : Ht).1 0 :=
          ouRep_smul_of_mem ha_t _ hfm (smul_mem_formDomain ha_t _ hfm) le_rfl
        have h4 : ψA_t φA_f'.1 * ouRep ha_t (φA_t : Ht).1 0 = 1 :=
          h3.symm.trans (h2.trans (show ouRep ha_t φA_f'.1.1 0 = 1 from D_f.hφ0))
        rwa [hφA_t_0, mul_one] at h4
      exact hP_f.symm.trans (by rw [hc1, one_smul])
    have hψA_f_eq : ψA_t = ψA_f' := by
      have hψe : ∀ U : (ouDomain ha_t).prod (ouDomain ha_t),
          ψA_f' (Lt U) = (Canon.lamA K K' ν t : ℂ) * ψA_f' U.1 := fun U => by
        rw [← hL_f, ← hlamA_f_eq]; exact D_f.hψe U
      refine ContinuousLinearMap.ext fun g => ?_
      have hP : ψA_f' (Canon.rieszAN0 K K' ν N₀ t hν1 hν2.le ha_t g) = ψA_f' g :=
        left_eig_rieszP_eq HRt hra0 hSa_tN ((res_differentiableOn hν1 hν2.le ha_t).continuousOn.mono hSa_tN)
          hdistA hψe g
      have h2 : Canon.rieszAN0 K K' ν N₀ t hν1 hν2.le ha_t g = ψA_t g • φA_f'.1 := by
        have h3 := congrArg (fun T : Ht →L[ℂ] Ht => T g) hrieszAN0_eq
        exact h3.trans ((hrieszA_t_fac g).trans (by rw [hφA_f_eq]))
      rw [h2, ψA_f'.map_smul, smul_eq_mul, show ψA_f' φA_f'.1 = 1 from D_f.hψ1, mul_one] at hP
      exact hP
    have hwu_eq : wu_f'.1 = Canon.psiAU K K' ν t hν1 hν2.le ha_t ∧
        wv_f'.1 = Canon.psiAV K K' ν t hν1 hν2.le ha_t := by
      have h := rieszRow_unique (a := a_t) (ψ := ψA_f') (wu := wu_f'.1) (wv := wv_f'.1) D_f.hrep
      exact ⟨h.1.trans (congrArg (rieszRowU (a := a_t)) hψA_f_eq.symm),
        h.2.trans (congrArg (rieszRowV (a := a_t)) hψA_f_eq.symm)⟩
    -- Tail bounds and `chi_eigenrow_on_fixedDomain`
    obtain ⟨R₀, hR₀, C₀, htb, _, _⟩ := htail t ht_tail ha_f Pr_f lamA_f φA_f ψA_f wu_f wv_f D_f
    have hwu_real : ∀ x ≥ 0, conj (ouRep ha_f wu_f.1 x) = ouRep ha_f wu_f.1 x := fun x hx => by
      have h := ouRep_star ha_f (mem_formDomain_of_ouDomain ha_f wu_f) hx; rw [D_f.hwu] at h; exact h.symm
    have hwv_real : ∀ x ≥ 0, conj (ouRep ha_f wv_f.1 x) = ouRep ha_f wv_f.1 x := fun x hx => by
      have h := ouRep_star ha_f (mem_formDomain_of_ouDomain ha_f wv_f) hx; rw [D_f.hwv] at h; exact h.symm
    have hdu_im : ∀ x > 0, (ouRepD ha_f wu_f x).im = 0 := fun x hx => by
      have hd : HasDerivAt (fun s => (ouRep ha_f wu_f.1 s).im) (ouRepD ha_f wu_f x).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D_f.hode x hx).1
      have h0 : (fun s => (ouRep ha_f wu_f.1 s).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with s hs
        have h := congrArg Complex.im (hwu_real s hs.le); simp only [Complex.conj_im] at h; linarith
      exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0)
    have hdv_im : ∀ x > 0, (ouRepD ha_f wv_f x).im = 0 := fun x hx => by
      have hd : HasDerivAt (fun s => (ouRep ha_f wv_f.1 s).im) (ouRepD ha_f wv_f x).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (D_f.hode x hx).2.1
      have h0 : (fun s => (ouRep ha_f wv_f.1 s).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hx] with s hs
        have h := congrArg Complex.im (hwv_real s hs.le); simp only [Complex.conj_im] at h; linarith
      exact hd.unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h0)
    have hC₀0 : 0 ≤ C₀ := by
      have h1 := (htb R₀ le_rfl).1
      have h2 : 0 < R₀ ^ (-(3 / 2) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
      nlinarith [abs_nonneg (ouRep ha_f wu_f.1 R₀).re]
    have htail_poly : ∀ x ≥ R₀,
        ‖ouRep ha_f wu_f.1 x‖ ≤ C₀ * (1 + x) ∧ ‖ouRep ha_f wv_f.1 x‖ ≤ C₀ * (1 + x) ∧
        ‖ouRepD ha_f wu_f x‖ ≤ C₀ * (1 + x) ∧ ‖ouRepD ha_f wv_f x‖ ≤ C₀ * (1 + x) := by
      intro x hx
      have hx1 : 1 ≤ x := hR₀.trans hx
      have hx0 : 0 < x := by linarith
      obtain ⟨b1, b2, b3⟩ := htb x hx
      have hnorm_of_im : ∀ z : ℂ, z.im = 0 → ‖z‖ = |z.re| := fun z hz => by
        rw [Complex.norm_def, Complex.normSq_apply, hz, mul_zero, add_zero, Real.sqrt_mul_self_eq_abs]
      have hwu_im : (ouRep ha_f wu_f.1 x).im = 0 := by
        have h := congrArg Complex.im (hwu_real x hx0.le); simp only [Complex.conj_im] at h; linarith
      have hwv_im : (ouRep ha_f wv_f.1 x).im = 0 := by
        have h := congrArg Complex.im (hwv_real x hx0.le); simp only [Complex.conj_im] at h; linarith
      have hp1 : x ^ (-(3 / 2) : ℝ) ≤ 1 + x :=
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)).trans (by linarith)
      have hp2 : x ^ (1 / 2 : ℝ) ≤ 1 + x :=
        (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans
          (by rw [Real.rpow_one]; linarith)
      have hp3 : x ^ (-(1 / 2) : ℝ) ≤ 1 + x :=
        (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by norm_num)).trans (by linarith)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnorm_of_im _ hwu_im]; exact b1.trans (mul_le_mul_of_nonneg_left hp1 hC₀0)
      · rw [hnorm_of_im _ hwv_im]; exact b2.trans (mul_le_mul_of_nonneg_left hp2 hC₀0)
      · rw [hnorm_of_im _ (hdu_im x hx0)]
        exact (le_trans (by linarith [abs_nonneg (ouRepD ha_f wv_f x).re]) b3).trans
          (mul_le_mul_of_nonneg_left hp3 hC₀0)
      · rw [hnorm_of_im _ (hdv_im x hx0)]
        exact (le_trans (by linarith [abs_nonneg (ouRepD ha_f wu_f x).re]) b3).trans
          (mul_le_mul_of_nonneg_left hp3 hC₀0)
    refine ⟨⟨by rw [← hwu_eq.1]; exact mem_formDomain_of_ouDomain ha_t wu_f',
      by rw [← hwu_eq.2]; exact mem_formDomain_of_ouDomain ha_t wv_f'⟩, fun a₁ ha₁ h2a => ?_⟩
    obtain ⟨hχu, hχv, heig_f⟩ := chi_eigenrow_on_fixedDomain ha_f ha₁ h2a hν1 hν2.le Pr_f
      D_f.hEc D_f.hFc hwu_real hwv_real D_f.hDu0 D_f.hDv0 D_f.hWuc D_f.hWvc D_f.hDuc D_f.hDvc
      hR₀ htail_poly D_f.hode
    have hχu_eq : (fun x => ((gw a_t x / gw a₁ x : ℝ) : ℂ) * ouRep ha_t wu_f'.1 x) =
        Canon.chiAmpRowU K K' ν t a₁ hν1 hν2.le ha_t := funext fun x => by rw [hwu_eq.1]; rfl
    have hχv_eq : (fun x => ((gw a_t x / gw a₁ x : ℝ) : ℂ) * ouRep ha_t wv_f'.1 x) =
        Canon.chiAmpRowV K K' ν t a₁ hν1 hν2.le ha_t := funext fun x => by rw [hwu_eq.2]; rfl
    have hχu' : MemLp (Canon.chiAmpRowU K K' ν t a₁ hν1 hν2.le ha_t) 2 (ouMeasure a₁) := hχu_eq ▸ hχu
    have hχv' : MemLp (Canon.chiAmpRowV K K' ν t a₁ hν1 hν2.le ha_t) 2 (ouMeasure a₁) := hχv_eq ▸ hχv
    refine ⟨hχu', hχv', fun U => ?_⟩
    have hu_lp : R10.toLpOU a₁ (Canon.chiAmpRowU K K' ν t a₁ hν1 hν2.le ha_t) = hχu.toLp _ := by
      rw [R10.toLpOU_eq_of_memLp hχu']
      exact Lp.ext (by
        filter_upwards [hχu'.coeFn_toLp, hχu.coeFn_toLp] with x h1 h2
        rw [h1, h2]; exact congrFun hχu_eq.symm x)
    have hv_lp : R10.toLpOU a₁ (Canon.chiAmpRowV K K' ν t a₁ hν1 hν2.le ha_t) = hχv.toLp _ := by
      rw [R10.toLpOU_eq_of_memLp hχv']
      exact Lp.ext (by
        filter_upwards [hχv'.coeFn_toLp, hχv.coeFn_toLp] with x h1 h2
        rw [h1, h2]; exact congrFun hχv_eq.symm x)
    have hℓ_eq : Canon.ellChiAmp K K' ν t a₁ hν1 hν2.le ha_t =
        (innerSL ℂ (hχu.toLp _)).comp (ContinuousLinearMap.fst ℂ (Lp ℂ 2 (ouMeasure a₁)) (Lp ℂ 2 (ouMeasure a₁))) +
        (innerSL ℂ (hχv.toLp _)).comp (ContinuousLinearMap.snd ℂ (Lp ℂ 2 (ouMeasure a₁)) (Lp ℂ 2 (ouMeasure a₁))) := by
      unfold Canon.ellChiAmp; rw [hu_lp, hv_lp]
    have hfix_eq : fixedCoupledOp ha₁ hν1 hν2.le (Canon.a K K' ν t) (Canon.prof K K' ν t) U =
        fixedCoupledOp ha₁ hν1 hν2.le (Canon.a K K' ν t) Pr_f U := by
      have hV : (Canon.prof K K' ν t).Vm.op U.1.1 = Pr_f.Vm.op U.1.1 := Lp.ext (by
        filter_upwards [(Canon.prof K K' ν t).Vm.op_ae U.1.1, Pr_f.Vm.op_ae U.1.1] with x h1 h2
        rw [h1, h2]; simp only [CoupledProfile.Vm, hc_t.1, hc_t.2.1, D_f.hPE, D_f.hPμ]; rfl)
      have hB : (Canon.prof K K' ν t).Bm.op U.1.2 = Pr_f.Bm.op U.1.2 := Lp.ext (by
        filter_upwards [(Canon.prof K K' ν t).Bm.op_ae U.1.2, Pr_f.Bm.op_ae U.1.2] with x h1 h2
        rw [h1, h2]; simp only [CoupledProfile.Bm, congrFun hc_t.2.2 x, D_f.hPF x])
      have hC : ((Canon.prof K K' ν t).Cm hν0).op U.1.1 = (Pr_f.Cm hν0).op U.1.1 := Lp.ext (by
        filter_upwards [((Canon.prof K K' ν t).Cm hν0).op_ae U.1.1, (Pr_f.Cm hν0).op_ae U.1.1] with x h1 h2
        rw [h1, h2]; simp only [CoupledProfile.Cm, hc_t.1, D_f.hPE])
      have hR : ((Canon.prof K K' ν t).Rm hν0).op U.1.2 = (Pr_f.Rm hν0).op U.1.2 := Lp.ext (by
        filter_upwards [((Canon.prof K K' ν t).Rm hν0).op_ae U.1.2, (Pr_f.Rm hν0).op_ae U.1.2] with x h1 h2
        rw [h1, h2]; simp only [CoupledProfile.Rm, congrFun hc_t.2.2 x, D_f.hPF x])
      unfold fixedCoupledOp; simp only [LinearMap.coe_mk, AddHom.coe_mk]
      exact Prod.ext (by rw [hV, hB]) (by rw [hC, hR])
    rw [hℓ_eq, hfix_eq, ← hlamA_f_eq]; exact heig_f U
  let β_min : ℝ := max (max (max β_wg (β_glob + 1)) (max (β_asm + 2) β_sc)) (max (max β_pk β_A) 1)
  refine ⟨C_conn, k_conn, hCconn0, β_min, fun β₀ hβ₀ => ?_⟩
  have h1m : max (max β_wg (β_glob + 1)) (max (β_asm + 2) β_sc) ≤ β₀ := (le_max_left _ _).trans hβ₀
  have h2m : max (max β_pk β_A) 1 ≤ β₀ := (le_max_right _ _).trans hβ₀
  have hβ_wg : β_wg ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h1m
  have hβ_glob : β_glob + 1 ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h1m
  have hβ_asm2 : β_asm + 2 ≤ β₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans h1m
  have hβ_sc : β_sc ≤ β₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans h1m
  have hβ_pk : β_pk ≤ β₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans h2m
  have hβ_A : β_A ≤ β₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans h2m
  have hβ_pos : 0 < β₀ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans h2m)
  obtain ⟨ha₀, δ_w, W⟩ := hwg β₀ hβ_wg
  let Prj := W.hproj
  let P := Prj.hdom
  let a₀ : ℝ := Canon.a K K' ν β₀
  let H₀ := H2 a₀
  let ℓ_a := Canon.ellAdom K K' ν N₀ β₀ hν1 hν2.le ha₀
  let φ_s := Canon.phiSdom K K' ν β₀ hν1 hν2.le ha₀
  obtain ⟨_, hst₀⟩ := hst β₀ (((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith only [hβ_glob]))
  obtain ⟨ha800, hc₀, _, _, hμ0, _, hPs0, hPb0, _, _,
    hlamS_neg, _, hlamA_pos, _, hlam_ne,
    _, _, _, _, _, habsA₀, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, hψA_S, hψA_1, _, _, _, hψA_eig, _, _, _⟩ := hst₀ ha₀
  -- Shrink `δ` so `ball β₀ δ ⊆ ball β₀ (min δ_w 1)`, `a₀ / 2 < Canon.a t`, and `|Canon.lamA t| < r_a`
  have hnhds_w : ball β₀ δ_w ∈ 𝓝 β₀ := isOpen_ball.mem_nhds (Metric.mem_ball_self P.hδ)
  have ha_half_ev : ∀ᶠ t in 𝓝 β₀, a₀ / 2 < Canon.a K K' ν t :=
    (P.hA_cd.continuousOn.continuousAt hnhds_w).eventually (isOpen_Ioi.mem_nhds (half_lt_self ha₀))
  have hra_pos : 0 < 2 * a₀ * N₀ / kumG (a₀ / 2) := div_pos (by positivity) (kumG_pos (half_pos ha₀))
  have hlamA_in0 : |Canon.lamA K K' ν β₀| < 2 * a₀ * N₀ / kumG (a₀ / 2) :=
    lt_of_lt_of_le habsA₀ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN₀ (by positivity)) (kumG_pos (half_pos ha₀)).le)
  have hlamA_ev : ∀ᶠ t in 𝓝 β₀, |Canon.lamA K K' ν t| < 2 * a₀ * N₀ / kumG (a₀ / 2) :=
    (continuous_abs.continuousAt.comp (P.hlamA_cd.continuousOn.continuousAt hnhds_w)).eventually (isOpen_Iio.mem_nhds hlamA_in0)
  obtain ⟨δ_1, hδ_1, hball_1⟩ := Metric.eventually_nhds_iff.mp (ha_half_ev.and hlamA_ev)
  let δ : ℝ := min (min δ_w 1) δ_1
  have hδ : 0 < δ := lt_min (lt_min P.hδ one_pos) hδ_1
  have hδ_le_w : δ ≤ δ_w := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_1' : δ ≤ δ_1 := min_le_right _ _
  have hsub_w : ball β₀ δ ⊆ ball β₀ δ_w := Metric.ball_subset_ball hδ_le_w
  -- (2b) Cross-parameter row identification on `ball β₀ δ`
  have hcross : ∀ t ∈ ball β₀ δ, ∀ ha_t : 0 < Canon.a K K' ν t,
      a₀ / 2 < Canon.a K K' ν t ∧ ℓ_a t = Canon.ellChiAmp K K' ν t a₀ hν1 hν2.le ha_t := fun t ht ha_t => by
    have ht_w : t ∈ ball β₀ δ_w := hsub_w ht
    have hdist_t : dist t β₀ < 1 := lt_of_lt_of_le (Metric.mem_ball.mp ht) hδ_le_1
    have ht_glob : β_glob ≤ t := by rw [Real.dist_eq] at hdist_t; linarith only [(abs_lt.mp hdist_t).1, hβ_glob]
    have ht_asm : β_asm ≤ t := by rw [Real.dist_eq] at hdist_t; linarith only [(abs_lt.mp hdist_t).1, hβ_asm2]
    have hβ₀_asm : β_asm ≤ β₀ := by linarith only [hβ_asm2]
    obtain ⟨h2a_t, hlamA_t_in⟩ := hball_1 (lt_of_lt_of_le (Metric.mem_ball.mp ht) hδ_le_1')
    obtain ⟨⟨hψAU_fd, hψAV_fd⟩, hglob_t⟩ := hglob t ht_glob ha_t
    obtain ⟨hχu_t, hχv_t, heig_t⟩ := hglob_t a₀ ha₀ h2a_t
    obtain ⟨_, hst_t⟩ := hst t (((le_max_left _ _).trans (le_max_right _ _)).trans ht_glob)
    obtain ⟨_, hc_t, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, hψAt_1, _, _, _, _, _, _, _⟩ := hst_t ha_t
    refine ⟨h2a_t, ?_⟩
    -- Evaluate `Canon.ellChiAmp ... t a₀` on `dom0Incl ha₀ (Canon.phiAdom ... t)` = `Canon.psiA t (Canon.phiA t) = 1`
    have hrep_t := (P.hphiA_ball t ht_w).2.2.2.2 ha_t
    have hpair1 : Canon.ellChiAmp K K' ν t a₀ hν1 hν2.le ha_t
        (dom0Incl ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)) = 1 := by
      let φA_t_dom : (ouDomain ha₀).prod (ouDomain ha₀) :=
        dom0ToDom ha₀ (Canon.phiAdom K K' ν N₀ β₀ hν1 hν2.le ha₀ t)
      let φA_nat : (ouDomain ha_t).prod (ouDomain ha_t) := Canon.phiA K K' ν t hν1 hν2.le ha_t
      let u₀ : ouDomain ha₀ := ⟨φA_t_dom.1.1, (Submodule.mem_prod.mp φA_t_dom.2).1⟩
      let v₀ : ouDomain ha₀ := ⟨φA_t_dom.1.2, (Submodule.mem_prod.mp φA_t_dom.2).2⟩
      let u_t : ouDomain ha_t := ⟨φA_nat.1.1, (Submodule.mem_prod.mp φA_nat.2).1⟩
      let v_t : ouDomain ha_t := ⟨φA_nat.1.2, (Submodule.mem_prod.mp φA_nat.2).2⟩
      have h1 := inner_chi_eq_natural ha₀ ha_t (Canon.psiAU K K' ν t hν1 hν2.le ha_t)
        (Canon.chiAmpRowU K K' ν t a₀ hν1 hν2.le ha_t) hχu_t
        u₀.1 u_t.1 (fun _ => rfl)
        (mem_formDomain_of_ouDomain ha₀ u₀) (mem_formDomain_of_ouDomain ha_t u_t)
        hrep_t.1 hψAU_fd
      have h2 := inner_chi_eq_natural ha₀ ha_t (Canon.psiAV K K' ν t hν1 hν2.le ha_t)
        (Canon.chiAmpRowV K K' ν t a₀ hν1 hν2.le ha_t) hχv_t
        v₀.1 v_t.1 (fun _ => rfl)
        (mem_formDomain_of_ouDomain ha₀ v₀) (mem_formDomain_of_ouDomain ha_t v_t)
        hrep_t.2 hψAV_fd
      change inner ℂ (R10.toLpOU a₀ (Canon.chiAmpRowU K K' ν t a₀ hν1 hν2.le ha_t)) u₀.1 +
          inner ℂ (R10.toLpOU a₀ (Canon.chiAmpRowV K K' ν t a₀ hν1 hν2.le ha_t)) v₀.1 = 1
      rw [h1, h2, ← psiA_riesz_rep, hψAt_1]
    -- Apply `Canon1.dual_row_eq_of_eigenrow`!
    exact dual_row_eq_of_eigenrow hν1 hν2.le ha₀ hra_pos
      (fun z hz => ⟨((P.hRdom z (Or.inr hz)).2 t ht_w).1, ((P.hRdom z (Or.inr hz)).2 t ht_w).2.1⟩)
      rfl (P.hball_spec t ht_w).2.2.1
      (by rwa [dist_zero_right, Complex.norm_real, Real.norm_eq_abs])
      (fun g => by change dom0Incl ha₀ (Canon.PiA K K' ν N₀ β₀ hν1 hν2.le ha₀ t g) = _; rw [(P.hphiA_ball t ht_w).2.2.1 g, map_smul])
      (fun w => by
        rw [Ldom_eq_fixedCoupledOp hν1 hν2 ha₀
          (fun ξ => ((hasm β₀ hβ₀_asm).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
          (fun ξ => ((hasm β₀ hβ₀_asm).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2)
          (fun ξ => ((hasm t ht_asm).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).1)
          (fun ξ => ((hasm t ht_asm).2.2.2.2.2.2.2.2.2.2.2.2.2 ξ).2) hc₀ hc_t w]
        exact heig_t (dom0ToDom ha₀ w))
      hpair1
  -- (3) Moving-weight density representation `(ampparamv4:rowconvention)`
  have hℓ_d : HasDerivAt ℓ_a (β₀⁻¹ • (β₀ • deriv ℓ_a β₀)) β₀ := by
    have hd := ((P.hellA_cd.contDiffAt hnhds_w).differentiableAt one_ne_zero).hasDerivAt
    rwa [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
  have ha_d : HasDerivAt (Canon.a K K' ν) (β₀⁻¹ * (β₀ * deriv (Canon.a K K' ν) β₀)) β₀ := by
    have hd := Prj.hdA
    rwa [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne', one_mul]
  have hrowconv := ampRow_moving_weight_deriv ha₀ hβ_pos.ne' rfl ha_d hℓ_d
  -- (4) Eigenvalue gap with `Canon.Ps`
  obtain ⟨ha_pk, Pr_pk, _, Ps_pk, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, hPs_pk0, hratio_pk, _,
    hwS_pk, _, hlamS_pk, _, _, hdistS_pk, honlyS_pk, hwA_pk, hlamA_pk1, hlamA_pk2, _, _, honlyA_pk, _, _, _, _⟩ :=
    hpk β₀ hβ_pk
  have hlamS_pk_eq : lamS_pk = Canon.lamS K K' ν β₀ :=
    (actualLamS_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hwS_pk hdistS_pk honlyS_pk).symm
  have hlamA_pk_eq : lamA_pk = Canon.lamA K K' ν β₀ := by
    have hact := (heqA β₀ (((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith only [hβ_glob]))).1
    rw [← hact]
    exact (actualLamA_eq hν1 hν2.le hPE_pk hPμ_pk hPF_pk hwA_pk hlamA_pk1 honlyA_pk).symm
  have hAa : max (max 1 (Real.sqrt (12 * N₀ * (1 - ν) / δ_g))) (10 ^ 32 * 384 / min (δ_g / 8) (1 / 16)) ≤ a₀ :=
    hAβ β₀ hβ_A
  have ha_sq : 12 * N₀ * (1 - ν) / δ_g ≤ a₀ ^ 2 := by
    have h1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hAa
    have h2 : (Real.sqrt (12 * N₀ * (1 - ν) / δ_g)) ^ 2 ≤ a₀ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by positivity)] at h2
  have hlamA_scaled : |lamA_pk| * ((1 - ν) * Ps_pk / a₀ ^ 4) ≤ δ_g := by
    have h1 : |lamA_pk| ≤ 12 * N₀ * a₀ ^ 2 / Ps_pk := le_of_lt (lt_of_lt_of_le hlamA_pk1 hlamA_pk2)
    have h2 : |lamA_pk| * ((1 - ν) * Ps_pk / a₀ ^ 4) ≤ (12 * N₀ * a₀ ^ 2 / Ps_pk) * ((1 - ν) * Ps_pk / a₀ ^ 4) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h3 : (12 * N₀ * a₀ ^ 2 / Ps_pk) * ((1 - ν) * Ps_pk / a₀ ^ 4) = 12 * N₀ * (1 - ν) / a₀ ^ 2 := by
      field_simp [hPs_pk0.ne', ha₀.ne']
    rw [h3] at h2
    have h4 : 12 * N₀ * (1 - ν) / a₀ ^ 2 ≤ δ_g := by
      rw [div_le_iff₀ (by positivity)]; rw [div_le_iff₀ hδg0] at ha_sq; linarith
    exact h2.trans h4
  have hrel_pk : |(Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Ps_pk / a₀ ^ 4) + 1| ≤ 2 * δ_g := by
    rw [← hlamS_pk_eq, ← hlamA_pk_eq]
    have hlamS_pk' : |lamS_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) + 1| ≤ δ_g := hlamS_pk
    have e : (lamS_pk - lamA_pk) * ((1 - ν) * Ps_pk / a₀ ^ 4) + 1 =
        (lamS_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) + 1) - lamA_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) := by ring
    rw [e]
    have htr := abs_sub (lamS_pk * ((1 - ν) * Ps_pk / a₀ ^ 4) + 1) (lamA_pk * ((1 - ν) * Ps_pk / a₀ ^ 4))
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 - ν) * Ps_pk / a₀ ^ 4)] at htr
    linarith only [htr, hlamS_pk', hlamA_scaled]
  -- Compare `Canon.Ps` and `Ps_pk` via `Pstar a₀`
  have hPs_ratio : |Canon.Ps K K' ν β₀ / Ps_pk - 1| ≤ δ_g / 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hPmax_0, _⟩ := hasm β₀ (by linarith only [hβ_asm2])
    obtain ⟨ξm, hξm0, hξm_max, _, _, hrat_P, _, _, _, _, _, _⟩ := hPmax_0
    have hPs_eq : Canon.Ps K K' ν β₀ = asmP K K' β₀ ν (mZero K K' β₀ ν) ξm := Ps_eq_of_maximizer hξm0 hξm_max
    have hsc0 := hsc β₀ hβ_sc
    have hPb0' : 0 < Pstar a₀ := hPb0
    have hrat_pk : |Ps_pk / Pstar a₀ - 1| ≤ min (δ_g / 8) (1 / 16) := hratio_pk.trans hsc0
    have hrat_can : |Canon.Ps K K' ν β₀ / Pstar a₀ - 1| ≤ min (δ_g / 8) (1 / 16) := by
      have h1 : |Canon.Ps K K' ν β₀ / Pstar a₀ - 1| ≤ 10 ^ 32 * a₀ ^ 3 / Pstar a₀ := by
        rw [hPs_eq]; exact hrat_P
      have hexp4 : (a₀ / 2) ^ 4 / 24 ≤ Real.exp (a₀ / 2) := by
        have h := Real.sum_le_exp_of_nonneg (show 0 ≤ a₀ / 2 by positivity) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h
        have h1' : 0 ≤ a₀ / 2 := by positivity
        nlinarith only [h, h1', pow_nonneg h1' 2, pow_nonneg h1' 3]
      have hP_lo : a₀ ^ 4 / 384 ≤ Pstar a₀ := by
        have hsq : (1 : ℝ) ≤ Real.sqrt a₀ := Real.one_le_sqrt.mpr (by linarith only [ha800])
        have hPb_lo := (Pstar_bounds (by linarith only [ha800])).1
        have he : a₀ ^ 4 / 384 = (a₀ / 2) ^ 4 / 24 := by ring
        rw [he]
        calc (a₀ / 2) ^ 4 / 24 ≤ 1 * Real.exp (a₀ / 2) := by linarith only [hexp4]
          _ ≤ Real.sqrt a₀ * Real.exp (a₀ / 2) := mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ ≤ Pstar a₀ := hPb_lo
      have h2 : 10 ^ 32 * a₀ ^ 3 / Pstar a₀ ≤ 10 ^ 32 * 384 / a₀ := by
        rw [div_le_div_iff₀ hPb0' ha₀]
        calc 10 ^ 32 * a₀ ^ 3 * a₀ = 10 ^ 32 * 384 * (a₀ ^ 4 / 384) := by ring
          _ ≤ 10 ^ 32 * 384 * Pstar a₀ := mul_le_mul_of_nonneg_left hP_lo (by positivity)
      have h3 : 10 ^ 32 * 384 / a₀ ≤ min (δ_g / 8) (1 / 16) := by
        have hmin0 : 0 < min (δ_g / 8) (1 / 16) := lt_min (by positivity) (by norm_num)
        have ha_ge : 10 ^ 32 * 384 / min (δ_g / 8) (1 / 16) ≤ a₀ := (le_max_right _ _).trans hAa
        rw [div_le_iff₀ ha₀]; rw [div_le_iff₀ hmin0] at ha_ge; linarith only [ha_ge]
      exact h1.trans (h2.trans h3)
    have hpk_lo : 1 / 2 ≤ Ps_pk / Pstar a₀ := by
      have := (abs_le.mp (hrat_pk.trans (min_le_right _ _))).1; linarith only [this]
    have hdiv_eq : Canon.Ps K K' ν β₀ / Ps_pk - 1 =
        (Canon.Ps K K' ν β₀ / Pstar a₀ - Ps_pk / Pstar a₀) / (Ps_pk / Pstar a₀) := by
      field_simp [hPs_pk0.ne', hPb0'.ne']
    rw [hdiv_eq, abs_div, abs_of_pos (show 0 < Ps_pk / Pstar a₀ by linarith only [hpk_lo])]
    have hnum_le : |Canon.Ps K K' ν β₀ / Pstar a₀ - Ps_pk / Pstar a₀| ≤ δ_g / 4 := by
      have htri := abs_sub (Canon.Ps K K' ν β₀ / Pstar a₀ - 1) (Ps_pk / Pstar a₀ - 1)
      have heq : (Canon.Ps K K' ν β₀ / Pstar a₀ - 1) - (Ps_pk / Pstar a₀ - 1) =
          Canon.Ps K K' ν β₀ / Pstar a₀ - Ps_pk / Pstar a₀ := by ring
      rw [heq] at htri
      have h1 := hrat_can.trans (min_le_left _ _)
      have h2 := hrat_pk.trans (min_le_left _ _)
      linarith only [htri, h1, h2]
    rw [div_le_iff₀ (show 0 < Ps_pk / Pstar a₀ by linarith only [hpk_lo])]
    nlinarith only [hnum_le, hpk_lo, hδg0]
  have hrel_can : |(Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) + 1| ≤ ε := by
    let X := (Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Ps_pk / a₀ ^ 4)
    have hX_abs : |X| ≤ 2 := by
      have h1 : |X + 1| ≤ 1 / 4 := hrel_pk.trans (by dsimp only [δ_g]; linarith only [min_le_right ε (1 / 2)])
      have h2 := abs_sub (X + 1) 1
      rw [add_sub_cancel_right, abs_one] at h2; linarith only [h2, h1]
    have hrew : (Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) + 1 =
        (X + 1) + X * (Canon.Ps K K' ν β₀ / Ps_pk - 1) := by
      dsimp only [X]; field_simp [hPs_pk0.ne', ha₀.ne']; ring
    rw [hrew]
    have htri := abs_add_le (X + 1) (X * (Canon.Ps K K' ν β₀ / Ps_pk - 1))
    rw [abs_mul] at htri
    have hmul : |X| * |Canon.Ps K K' ν β₀ / Ps_pk - 1| ≤ 2 * (δ_g / 2) :=
      mul_le_mul hX_abs hPs_ratio (abs_nonneg _) zero_le_two
    have h3δ : 3 * δ_g ≤ ε := by dsimp only [δ_g]; linarith only [min_le_left ε (1 / 2), hε]
    linarith only [htri, hrel_pk, hmul, h3δ]
  have hgap_can : a₀ ^ 4 / (2 * (1 - ν) * Canon.Ps K K' ν β₀) ≤ |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| := by
    have hrel_half : |(Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) + 1| ≤ 1 / 2 := by
      let X := (Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Ps_pk / a₀ ^ 4)
      have hX_abs : |X| ≤ 2 := by
        have h1 : |X + 1| ≤ 1 / 4 := hrel_pk.trans (by dsimp only [δ_g]; linarith only [min_le_right ε (1 / 2)])
        have h2 := abs_sub (X + 1) 1; rw [add_sub_cancel_right, abs_one] at h2; linarith only [h2, h1]
      have hrew : (Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) + 1 =
          (X + 1) + X * (Canon.Ps K K' ν β₀ / Ps_pk - 1) := by
        dsimp only [X]; field_simp [hPs_pk0.ne', ha₀.ne']; ring
      rw [hrew]
      have htri := abs_add_le (X + 1) (X * (Canon.Ps K K' ν β₀ / Ps_pk - 1))
      rw [abs_mul] at htri
      have hmul : |X| * |Canon.Ps K K' ν β₀ / Ps_pk - 1| ≤ 2 * (δ_g / 2) :=
        mul_le_mul hX_abs hPs_ratio (abs_nonneg _) zero_le_two
      have h3δ : 3 * δ_g ≤ 1 / 2 := by dsimp only [δ_g]; linarith only [min_le_right ε (1 / 2)]
      linarith only [htri, hrel_pk, hmul, h3δ]
    have h1 := (abs_le.mp hrel_half).2
    have h2 : 1 / 2 ≤ -((Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀) * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4)) := by linarith
    have h3 : 1 / 2 ≤ |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) := by
      have := mul_le_mul_of_nonneg_right (neg_le_abs (Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀))
        (by positivity : 0 ≤ (1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4)
      linarith
    rw [div_le_iff₀ (by positivity)]
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * a₀ ^ 4)
    have e : |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) * (2 * a₀ ^ 4) =
        |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * (2 * (1 - ν) * Canon.Ps K K' ν β₀) := by
      have ha4 : a₀ ^ 4 ≠ 0 := pow_ne_zero 4 ha₀.ne'
      calc |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * ((1 - ν) * Canon.Ps K K' ν β₀ / a₀ ^ 4) * (2 * a₀ ^ 4)
          = |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * (2 * (1 - ν) * Canon.Ps K K' ν β₀) * (a₀ ^ 4 / a₀ ^ 4) := by ring
        _ = |Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀| * (2 * (1 - ν) * Canon.Ps K K' ν β₀) := by rw [div_self ha4, mul_one]
    linarith
  -- (5) Unconditional `(ampparamv4:oneconnection)` for `Canon.phiSdom` and every rescaling `κ • φ_s`
  have hd_φs : HasDerivAt φ_s (deriv φ_s β₀) β₀ :=
    ((W.hphiS_cd.contDiffAt hnhds_w).differentiableAt one_ne_zero).hasDerivAt
  have hd_φsH : HasDerivAt (fun t => dom0Incl ha₀ (φ_s t)) (dom0Incl ha₀ (deriv φ_s β₀)) β₀ :=
    ((dom0Incl ha₀).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt β₀ hd_φs
  have hd_lamS : HasDerivAt (fun t => (Canon.lamS K K' ν t : ℂ)) ((deriv (Canon.lamS K K' ν) β₀ : ℝ) : ℂ) β₀ :=
    (((P.hlamS_cd.contDiffAt hnhds_w).differentiableAt one_ne_zero).hasDerivAt).ofReal_comp
  have hd_Lφs : HasDerivAt (fun t => Canon.Ldom K K' ν β₀ hν1 hν2.le ha₀ t (φ_s t))
      (Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀)) +
       Canon.L K K' ν β₀ hν1 hν2.le ha₀ (dom0ToDom ha₀ (deriv φ_s β₀))) β₀ := by
    have h1 := hasDerivAt_clm_apply_clm (P.hLdot β₀ (Metric.mem_ball_self P.hδ)).1 hd_φs
    dsimp only [φ_s] at h1 ⊢
    rwa [W.hphiS_0, Ldom_self] at h1
  have hconn_id : ((Canon.lamS K K' ν β₀ - Canon.lamA K K' ν β₀ : ℝ) : ℂ) *
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) =
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀
        (β₀ • Canon.LdomDeriv K K' ν β₀ ha₀ β₀ (dom0OfDom ha₀ (Canon.phiS K K' ν β₀ hν1 hν2.le ha₀))) := by
    have hraw := weak_connection_identity
      (Filter.eventually_of_mem hnhds_w fun t ht => (W.hball t ht).2.1)
      hd_Lφs hd_lamS hd_φsH (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀)
      (by rw [W.hphiS_0, dom0Incl_dom0OfDom]; exact hψA_S)
      (hψA_eig (dom0ToDom ha₀ (deriv φ_s β₀)))
    have h1 := congrArg (β₀ • ·) hraw
    rw [← (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀).map_smul_of_tower,
      ← mul_smul_comm, ← (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀).map_smul_of_tower,
      ← (dom0Incl ha₀).map_smul_of_tower, ← Complex.ofReal_sub] at h1
    exact h1
  have hconn_bd : ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀))‖ ≤
      C_conn * (a₀ + 1) ^ k_conn * Canon.mu K K' ν β₀ * Canon.Ps K K' ν β₀ / a₀ ^ 4 := by
    have h1 := one_connection_bound_complex ha₀ hν2 hPs0 hconn_id hgap_can Prj.hnum_as
    convert h1 using 1; dsimp only [C_conn, k_conn]; ring
  have hrescale : ∀ (κ : ℝ → ℂ), DifferentiableAt ℝ κ β₀ → κ β₀ = 1 →
      DifferentiableAt ℝ (fun t => κ t • φ_s t) β₀ ∧
      Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (fun t => κ t • φ_s t) β₀)) =
        Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) ∧
      ‖Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (fun t => κ t • φ_s t) β₀))‖ ≤
        C_conn * (a₀ + 1) ^ k_conn * Canon.mu K K' ν β₀ * Canon.Ps K K' ν β₀ / a₀ ^ 4 := by
    intro κ hκ hκ1
    have hd_κ : HasDerivAt (fun t => κ t • φ_s t) (deriv κ β₀ • φ_s β₀ + κ β₀ • deriv φ_s β₀) β₀ :=
      (hκ.hasDerivAt.smul hd_φs).congr_deriv (add_comm _ _)
    have hpair_eq : Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv (fun t => κ t • φ_s t) β₀)) =
        Canon.psiA K K' ν β₀ hν1 hν2.le ha₀ (dom0Incl ha₀ (β₀ • deriv φ_s β₀)) := by
      rw [hd_κ.deriv, hκ1, one_smul]
      dsimp only [φ_s]
      rw [W.hphiS_0, smul_add, map_add, map_add,
        (dom0Incl ha₀).map_smul_of_tower, (dom0Incl ha₀).map_smul, dom0Incl_dom0OfDom,
        (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀).map_smul_of_tower,
        (Canon.psiA K K' ν β₀ hν1 hν2.le ha₀).map_smul, hψA_S, smul_zero, smul_zero, zero_add]
    exact ⟨hd_κ.differentiableAt, hpair_eq, by rw [hpair_eq]; exact hconn_bd⟩
  exact ⟨ha₀, δ, hδ, P.hellA_cd.mono hsub_w, P.hellA_0,
    (hglob β₀ (by linarith only [hβ_glob]) ha₀).2, hcross, hrowconv,
    hrel_can, hgap_can, hconn_bd, hrescale⟩

end FunctionalCanon

end ThermoBlowup.Canon
