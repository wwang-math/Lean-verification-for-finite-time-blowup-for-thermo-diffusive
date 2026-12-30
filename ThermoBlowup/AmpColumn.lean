/-
Copyright (c) 2026. All rights reserved.

Lemma `ampoverlapv4:lemma`, equations `ampoverlapv4:column` and `ampoverlapv4:overlap`, for the
constructed family, and the eigenvalue identity `λ_amp n = γψ_amp(F₀)` of Corollary
`ampoverlapv4:positive`.

* `ampRowCol_exists`: the actual amplitude row (`AmpRowData`) together with the family column
  `G = βṠ + (βȧ/(2a))F_a`, `𝓛G = γF₀`, `Π_ampG = nφ_amp` with `n = ψ_amp(G)`,
  `|n - βν| ≤ K₁β·μP(a + 1)²¹`, `‖G - nφ_amp‖ ≤ K₂β·μP(a + 1)²⁰`, `‖G‖ ≤ K_G(a + 1)²β`.
* `amp_column_family`: `‖φ_amp,u - U₀‖_X ≤ K₃(a + 1)²³μP + K₄(a + 1)¹²P^{-1/2}`
  (equation `ampoverlapv4:column`), from `φ_u - U₀ = n⁻¹(nφ_u - G_u) + (n⁻¹ - f₀⁻¹)G_u +
  (G_u/f₀ - U₀)` and equation `ampoverlapv4:Gfuel` (`gfuel_family`); the vector
  `H₀ = (m_ν/m)U₀` has `‖H₀‖_X² ≤ ∫(1 + x)⁴e^{-x²/2}`, `⟨H₀, U₀⟩ = I₀` and
  `|⟨H₀, φ_amp,u⟩ - I₀| ≤ ‖H₀‖‖φ_amp,u - U₀‖` (equation `ampoverlapv4:overlap`); and
  `λ_amp n = γψ_amp(F₀)` (projection of the family equation).
-/
import ThermoBlowup.AmpRowData
import ThermoBlowup.AmpGfuel
import ThermoBlowup.AmpOverlapI0
import ThermoBlowup.AmpGamma

open MeasureTheory Set Filter Topology Metric ComplexConjugate Real

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

section RowCol

set_option maxHeartbeats 4000000 in
/-- **The actual amplitude row together with the family column** (Theorem `ampv4:theorem` and
Lemma `ampv4:family`): the data of `AmpRowData`, the uniqueness of `λ_amp` in its disc,
`‖φ_amp‖ ≤ K_N(a + 1)²`, `a ≥ 400`, and the family column `G` with `𝓛G = γF₀`,
`|ψ(G) - βν| ≤ K₁β·μP(a + 1)²¹`, `‖G - ψ(G)φ_amp‖ ≤ K₂β·μP(a + 1)²⁰` and
`‖G‖ ≤ K_G(a + 1)²β`. -/
theorem ampRowCol_exists (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN K₁ K₂ KG : ℝ, 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧ 0 ≤ KG ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        400 ≤ (mZero K K' β ν).2.2.2.1 ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β ∧
        ∃ (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)))
          (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β : ℝ) :
            ℂ)) 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β : ℝ) :
            ℂ)) 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (G : (ouDomain ha).prod (ouDomain ha)),
          (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
            (β : ℂ) • (hfd.toLp _, hwd.toLp _) +
              ((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ) •
                (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
              (P.Rm (ν := ν) (by linarith)) G =
            ((β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
              deriv (famMu K K' ν) β) : ℝ) : ℂ) • (hS.cnF.toH ha, 0) ∧
          ‖ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - ((β * ν : ℝ) : ℂ)‖ ≤
            β * (K₁ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 21)) ∧
          ‖(G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) • (φ : Lp ℂ 2 (ouMeasure
                (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            K₂ * β * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 20) ∧
          ‖(G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            KG * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * β := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨KA, KN, K₁, K₂, KG, hKA, hKN, hK₁, hK₂, hKG, β₀, h⟩ :=
    ampv4_normal_family_ext hF hν1 hν2 hN₀
  refine ⟨KA, KN, K₁, K₂, KG, hKA, hKN, hK₁, hK₂, hKG, β₀, fun β hβ => ?_⟩
  obtain ⟨ha, P, R, lamA, φ, ψ, hPE, hPμ, hPF, HR, honly, hφe, hφ0, hφl, hφu, hψ1, hψP, hψn, hlamK, hφr,
    hlA, hSa, hl1, ha400, hPEc, hPFc, hcol⟩ := h β hβ
  -- the canonical resolvent
  obtain ⟨R₀, H₀, hR₀d, -, -⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))
  have hra : 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlA
  have hPi0 : ∀ g, rieszP R₀ 0 (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2)) g = ψ g • (φ : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := fun g => by
    rw [← rieszP_congr_res HR H₀ hra.le hSa]; exact hψP g
  have hRc : ContinuousOn R₀ (sphere (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2))) := hR₀d.continuousOn.mono hSa
  have hφne : (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hφl
    have : 0 < 1 / (12 * ((mZero K K' β ν).2.2.2.1 + 1)) := by
      have : (0 : ℝ) < (mZero K K' β ν).2.2.2.1 + 1 := by linarith
      positivity
    linarith
  have hlam : dist (lamA : ℂ) 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2) := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlA
  -- the left eigenrow and its realness
  have hψe := row_eigen_of_rank_one (T := coupledLin ha hν1 hν2.le P.Vm P.Bm
    (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) H₀ hra.le hSa hRc φ ψ hφe hφne
    hPi0
  have hreal := coupled_row_real ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
    (P.Rm (ν := ν) (by linarith)) H₀ hra.le hSa hRc φ ψ hφe hφne hφr hlam hPi0 hψ1
  -- the classical densities
  have hVc : Continuous P.Vm.f := continuous_const.sub hPEc
  have hBc : Continuous P.Bm.f := hPFc.neg
  have hCc : Continuous (P.Cm (ν := ν) (by linarith)).f := continuous_const.mul hPEc
  have hRrc : Continuous (P.Rm (ν := ν) (by linarith)).f := continuous_const.mul hPFc
  obtain ⟨wu, wv, hrep, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, hode⟩ :=
    adjoint_row_classical ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) hVc hBc hCc hRrc ψ (lamA : ℂ) hψe
  obtain ⟨hwu, hwv⟩ := row_density_real ψ hrep hreal
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, ⟨hPE, hPμ, hPF, hφe, hφ0, hφr, hψ1, hψe, hreal, hPEc, hPFc,
    ?_, hrep, hwu, hwv, hDu0, hDv0, hWuc, hWvc, hDuc, hDvc, fun x hx => ?_⟩, honly, hφu, ha400,
    hψn, by rw [hPμ] at hlamK; exact hlamK, hcol⟩
  · have : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1 / 16 := by
      rw [le_div_iff₀ (by norm_num)]; linarith
    linarith
  · obtain ⟨h1, h2, h3, h4⟩ := hode x hx
    refine ⟨h1, h2, ?_, ?_⟩
    · rw [Complex.conj_ofReal] at h3; exact h3
    · rw [Complex.conj_ofReal] at h4; exact h4

end RowCol

section Bridge

/-- The difference `G_u/f₀ - U₀` of equation `ampoverlapv4:Gfuel` as an element of `𝓗`, and its
norm as the Gaussian integral. -/
lemma colErr_norm {a : ℝ} {fd f f' : ℝ → ℝ} {β ν c : ℝ}
    (hfd : MemLp (fun x => ((fd x : ℝ) : ℂ)) 2 (ouMeasure a))
    (hF : MemLp (fun x => ((f x : ℝ) : ℂ)) 2 (ouMeasure a))
    (hFa : MemLp (fun x => ((-(x * f' x) : ℝ) : ℂ)) 2 (ouMeasure a)) :
    ‖((β * ν : ℝ) : ℂ)⁻¹ • ((β : ℂ) • hfd.toLp _ + ((c : ℝ) : ℂ) • hFa.toLp _) -
        ((β * ν : ℝ) : ℂ)⁻¹ • hF.toLp _‖ =
      √(∫ x in Ioi 0, ((β * fd x - f x) / (β * ν) - c * (x * f' x) / (β * ν)) ^ 2 * gw a x) := by
  have hae : ((((β * ν : ℝ) : ℂ)⁻¹ • ((β : ℂ) • hfd.toLp _ + ((c : ℝ) : ℂ) • hFa.toLp _) -
      ((β * ν : ℝ) : ℂ)⁻¹ • hF.toLp _ : Lp ℂ 2 (ouMeasure a)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((((β * fd x - f x) / (β * ν) - c * (x * f' x) / (β * ν)) : ℝ) : ℂ) := by
    filter_upwards [Lp.coeFn_sub (((β * ν : ℝ) : ℂ)⁻¹ • ((β : ℂ) • hfd.toLp _ +
        ((c : ℝ) : ℂ) • hFa.toLp _)) (((β * ν : ℝ) : ℂ)⁻¹ • hF.toLp _),
      Lp.coeFn_smul (((β * ν : ℝ) : ℂ)⁻¹) ((β : ℂ) • hfd.toLp _ + ((c : ℝ) : ℂ) • hFa.toLp _),
      Lp.coeFn_add ((β : ℂ) • hfd.toLp _) (((c : ℝ) : ℂ) • hFa.toLp _),
      Lp.coeFn_smul (β : ℂ) (hfd.toLp _), Lp.coeFn_smul ((c : ℝ) : ℂ) (hFa.toLp _),
      Lp.coeFn_smul (((β * ν : ℝ) : ℂ)⁻¹) (hF.toLp _),
      hfd.coeFn_toLp, hFa.coeFn_toLp, hF.coeFn_toLp] with x e1 e2 e3 e4 e5 e6 e7 e8 e9
    rw [e1, Pi.sub_apply, e2, e6, Pi.smul_apply, Pi.smul_apply, e3, Pi.add_apply, e4, e5,
      Pi.smul_apply, Pi.smul_apply, e7, e8, e9]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hg := (Lp.memLp _).ae_eq hae
  have hEq : (((β * ν : ℝ) : ℂ)⁻¹ • ((β : ℂ) • hfd.toLp _ + ((c : ℝ) : ℂ) • hFa.toLp _) -
      ((β * ν : ℝ) : ℂ)⁻¹ • hF.toLp _ : Lp ℂ 2 (ouMeasure a)) = hg.toLp _ :=
    Lp.ext (hae.trans hg.coeFn_toLp.symm)
  rw [hEq, norm_toLp_real_gw]

/-- The column decomposition `φ_u - U₀ = n⁻¹(nφ_u - G_u) + (n⁻¹ - f₀⁻¹)G_u + (G_u/f₀ - U₀)`. -/
lemma column_arith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {nG : ℂ}
    {f₀ eA eG eC : ℝ} (hf₀ : 0 < f₀) {φ1 G1 F1 : E}
    (hn : ‖nG - (f₀ : ℂ)‖ ≤ f₀ / 2) (hGn : ‖nG • φ1 - G1‖ ≤ eA) (hG1 : ‖G1‖ ≤ eG)
    (hC : ‖(f₀ : ℂ)⁻¹ • G1 - (f₀ : ℂ)⁻¹ • F1‖ ≤ eC) :
    ‖φ1 - (f₀ : ℂ)⁻¹ • F1‖ ≤ 2 * eA / f₀ + 2 * ‖nG - (f₀ : ℂ)‖ * eG / f₀ ^ 2 + eC := by
  have hf₀n : ‖(f₀ : ℂ)‖ = f₀ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hf₀]
  have hnr : f₀ / 2 ≤ ‖nG‖ := by
    have := norm_sub_norm_le (f₀ : ℂ) nG
    rw [hf₀n, norm_sub_rev] at this
    linarith
  have hnpos : 0 < ‖nG‖ := by linarith
  have hn0 : nG ≠ 0 := norm_pos_iff.mp hnpos
  have hf0 : (f₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf₀.ne'
  have e : φ1 - (f₀ : ℂ)⁻¹ • F1 = nG⁻¹ • (nG • φ1 - G1) + (nG⁻¹ - (f₀ : ℂ)⁻¹) • G1 +
      ((f₀ : ℂ)⁻¹ • G1 - (f₀ : ℂ)⁻¹ • F1) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hn0, one_smul, sub_smul]
    abel
  rw [e]
  have heA : 0 ≤ eA := le_trans (norm_nonneg _) hGn
  have heG : 0 ≤ eG := le_trans (norm_nonneg _) hG1
  have hA : ‖nG⁻¹ • (nG • φ1 - G1)‖ ≤ 2 * eA / f₀ := by
    rw [norm_smul, norm_inv]
    have hinv : ‖nG‖⁻¹ ≤ 2 / f₀ := by
      rw [inv_le_comm₀ hnpos (by positivity), inv_div]
      exact hnr
    calc ‖nG‖⁻¹ * ‖nG • φ1 - G1‖ ≤ 2 / f₀ * eA :=
          mul_le_mul hinv hGn (norm_nonneg _) (by positivity)
      _ = 2 * eA / f₀ := by ring
  have hB : ‖(nG⁻¹ - (f₀ : ℂ)⁻¹) • G1‖ ≤ 2 * ‖nG - (f₀ : ℂ)‖ * eG / f₀ ^ 2 := by
    rw [norm_smul, inv_sub_inv hn0 hf0, norm_div, norm_mul, hf₀n, norm_sub_rev]
    have hd0 := norm_nonneg (nG - (f₀ : ℂ))
    have h1 : ‖nG - (f₀ : ℂ)‖ / (‖nG‖ * f₀) ≤ 2 * ‖nG - (f₀ : ℂ)‖ / f₀ ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have key : ‖nG - (f₀ : ℂ)‖ * f₀ * f₀ ≤ ‖nG - (f₀ : ℂ)‖ * f₀ * (2 * ‖nG‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    calc ‖nG - (f₀ : ℂ)‖ / (‖nG‖ * f₀) * ‖G1‖ ≤ 2 * ‖nG - (f₀ : ℂ)‖ / f₀ ^ 2 * eG :=
          mul_le_mul h1 hG1 (norm_nonneg _) (by positivity)
      _ = 2 * ‖nG - (f₀ : ℂ)‖ * eG / f₀ ^ 2 := by ring
  calc _ ≤ ‖nG⁻¹ • (nG • φ1 - G1)‖ + ‖(nG⁻¹ - (f₀ : ℂ)⁻¹) • G1‖ +
        ‖(f₀ : ℂ)⁻¹ • G1 - (f₀ : ℂ)⁻¹ • F1‖ := norm_add₃_le
    _ ≤ _ := by linarith

/-- The final arithmetic of the column bound. -/
lemma col_final_arith {β ν X a K₁ K₂ KG d eC : ℝ} (hβ : 0 < β) (hν : 1 / 2 ≤ ν) (hX : 0 ≤ X)
    (ha : 0 ≤ a) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hKG : 0 ≤ KG)
    (hd : d ≤ β * (K₁ * (X * (a + 1) ^ 21))) :
    2 * (K₂ * β * (X * (a + 1) ^ 20)) / (β * ν) + 2 * d * (KG * (a + 1) ^ 2 * β) / (β * ν) ^ 2 +
      eC ≤ (4 * K₂ + 8 * K₁ * KG) * (a + 1) ^ 23 * X + eC := by
  have hν0 : 0 < ν := by linarith
  have hβν : 0 < β * ν := mul_pos hβ hν0
  have ha1 : (1 : ℝ) ≤ a + 1 := by linarith
  have t1 : 2 * (K₂ * β * (X * (a + 1) ^ 20)) / (β * ν) ≤ 4 * K₂ * (a + 1) ^ 23 * X := by
    rw [div_le_iff₀ hβν]
    have h20 : (a + 1) ^ 20 ≤ (a + 1) ^ 23 := pow_le_pow_right₀ ha1 (by norm_num)
    have hA : 0 ≤ K₂ * β * X := by positivity
    have h1 : K₂ * β * X * (a + 1) ^ 20 ≤ K₂ * β * X * (a + 1) ^ 23 :=
      mul_le_mul_of_nonneg_left h20 hA
    have h2 : 0 ≤ K₂ * β * X * (a + 1) ^ 23 := by positivity
    have h3 : K₂ * β * X * (a + 1) ^ 23 * 1 ≤ K₂ * β * X * (a + 1) ^ 23 * (2 * ν) :=
      mul_le_mul_of_nonneg_left (by linarith) h2
    nlinarith
  have t2 : 2 * d * (KG * (a + 1) ^ 2 * β) / (β * ν) ^ 2 ≤ 8 * K₁ * KG * (a + 1) ^ 23 * X := by
    rw [div_le_iff₀ (by positivity)]
    have hB : 0 ≤ KG * (a + 1) ^ 2 * β := by positivity
    have h1 : 2 * d * (KG * (a + 1) ^ 2 * β) ≤
        2 * (β * (K₁ * (X * (a + 1) ^ 21))) * (KG * (a + 1) ^ 2 * β) :=
      mul_le_mul_of_nonneg_right (by linarith) hB
    have e : 2 * (β * (K₁ * (X * (a + 1) ^ 21))) * (KG * (a + 1) ^ 2 * β) =
        2 * (K₁ * KG * X * (a + 1) ^ 23 * β ^ 2) := by ring
    have hν2 : (1 : ℝ) / 4 ≤ ν ^ 2 := by nlinarith
    have hY : 0 ≤ K₁ * KG * X * (a + 1) ^ 23 * β ^ 2 := by positivity
    have h4 : K₁ * KG * X * (a + 1) ^ 23 * β ^ 2 * (1 / 4) ≤
        K₁ * KG * X * (a + 1) ^ 23 * β ^ 2 * ν ^ 2 := mul_le_mul_of_nonneg_left hν2 hY
    have e2 : 8 * K₁ * KG * (a + 1) ^ 23 * X * (β * ν) ^ 2 =
        8 * (K₁ * KG * X * (a + 1) ^ 23 * β ^ 2 * ν ^ 2) := by ring
    linarith
  have e : (4 * K₂ + 8 * K₁ * KG) * (a + 1) ^ 23 * X =
      4 * K₂ * (a + 1) ^ 23 * X + 8 * K₁ * KG * (a + 1) ^ 23 * X := by ring
  linarith

/-- `√(K a²³/P) ≤ √K(a + 1)¹²/√P`. -/
lemma sqrt_poly_bound {Kt a P : ℝ} (hKt : 0 ≤ Kt) (ha : 0 ≤ a) (hP : 0 < P) :
    √(Kt * a ^ 23 / P) ≤ √Kt * (a + 1) ^ 12 / √P := by
  have h1 : a ^ 23 ≤ ((a + 1) ^ 12) ^ 2 := by
    calc a ^ 23 ≤ (a + 1) ^ 23 := pow_le_pow_left₀ ha (by linarith) 23
      _ ≤ (a + 1) ^ 24 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ = ((a + 1) ^ 12) ^ 2 := by ring
  calc √(Kt * a ^ 23 / P) ≤ √(Kt * ((a + 1) ^ 12) ^ 2 / P) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hKt) hP.le)
    _ = √Kt * (a + 1) ^ 12 / √P := by
        rw [Real.sqrt_div' _ hP.le, Real.sqrt_mul hKt, Real.sqrt_sq (by positivity)]

/-- `m_ν/m ≤ 1`. -/
lemma gw_div_le {a ν x : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) :
    gw (a / ν) x / gw a x ≤ 1 := by
  rw [div_le_one (gw_pos a x)]
  unfold gw
  apply exp_le_exp.mpr
  have h1 : a ≤ a / ν := by rw [le_div_iff₀ hν]; nlinarith
  have h2 : a * x ^ 2 ≤ a / ν * x ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
  linarith

lemma h0_bound {a ν x U : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) (hν1 : ν ≤ 1) (hU : |U| ≤ 1 + x) :
    |gw (a / ν) x / gw a x * U| ≤ 1 + x := by
  rw [abs_mul, abs_of_pos (div_pos (gw_pos _ _) (gw_pos _ _))]
  have h1 := gw_div_le (x := x) ha hν hν1
  have h0 : 0 ≤ |U| := abs_nonneg U
  calc gw (a / ν) x / gw a x * |U| ≤ 1 * |U| := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ 1 + x := by linarith

/-- `H₀ = (m_ν/m)U ∈ X` for a continuous `U` with `|U| ≤ 1 + x`. -/
lemma memLp_h0 {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν) (hν1 : ν ≤ 1) {U : ℝ → ℝ}
    (hUc : ContinuousOn U (Ici 0)) (hU : ∀ x, 0 < x → |U x| ≤ 1 + x) :
    MemLp (fun x => gw (a / ν) x / gw a x * U x) 2 (ouMeasure a) := by
  refine memLp_of_poly_growth ha (aestronglyMeasurable_ouMeasure_of_continuousOn ?_) (C := 1)
    (k := 1) fun x hx => ?_
  · exact ((continuous_gw (a / ν)).continuousOn.div (continuous_gw a).continuousOn
      fun x _ => (gw_pos a x).ne').mul hUc
  · rw [pow_one, one_mul]
    exact h0_bound ha.le hν hν1 (hU x hx)

lemma sq_gw_le_M4 {a x g : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hg : |g| ≤ 1 + x) :
    g ^ 2 * gw a x ≤ (1 + x) ^ 4 * gw 1 x := by
  have h1 : g ^ 2 ≤ (1 + x) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3 : gw a x ≤ gw 1 x := by
    unfold gw
    apply exp_le_exp.mpr
    have : x ^ 2 ≤ a * x ^ 2 := le_mul_of_one_le_left (sq_nonneg x) ha
    linarith
  exact mul_le_mul (h1.trans h2) h3 (gw_pos a x).le (by positivity)

/-- `‖g‖_X ≤ (∫(1 + x)⁴e^{-x²/2})^{1/2}` for `|g| ≤ 1 + x`. -/
lemma norm_toLp_le_M4 {a : ℝ} (ha : 1 ≤ a) {g : ℝ → ℝ}
    (hg : MemLp (fun x => ((g x : ℝ) : ℂ)) 2 (ouMeasure a)) (hb : ∀ x, 0 < x → |g x| ≤ 1 + x) :
    ‖hg.toLp _‖ ≤ √(∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * gw 1 x) := by
  rw [norm_toLp_real_gw]
  apply Real.sqrt_le_sqrt
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _) (gw_pos a x).le)
    integrableOn_poly4_gw ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact sq_gw_le_M4 ha (le_of_lt hx) (hb x hx)

end Bridge

section Column

set_option maxHeartbeats 8000000 in
/-- **Equation `ampoverlapv4:column` for the constructed family**, with the eigenvalue identity
`λ_amp n = γψ_amp(F₀)` (`n = ψ_amp(G)`) and `|n - βν| ≤ K₁β·μP(a + 1)²¹`:
`‖φ_amp,u - U₀‖_X ≤ K₃(a + 1)²³μP + K₄(a + 1)¹²P^{-1/2}` with `U₀ = f/(βν)`. -/
theorem amp_column_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA KN K₁ K₃ K₄ : ℝ, 0 ≤ KA ∧ 0 ≤ KN ∧ 0 ≤ K₁ ∧ 0 ≤ K₃ ∧ 0 ≤ K₄ ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ) (wu wv : ouDomain ha),
        AmpRowData K K' ν N₀ β hν1 hν2 ha P lamA φ ψ wu wv ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 ∧
        400 ≤ (mZero K K' β ν).2.2.2.1 ∧
        ‖ψ‖ ≤ KN * ((mZero K K' β ν).2.2.2.1 + 1) ^ 19 ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * famMu K K' ν β ∧
        ∃ (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
            (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν))) (nG : ℂ),
          (lamA : ℂ) * nG = ((β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β -
              deriv (famMu K K' ν) β) : ℝ) : ℂ) * ψ (hS.cnF.toH ha, 0) ∧
          ‖nG - ((β * ν : ℝ) : ℂ)‖ ≤
            β * (K₁ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
              ((mZero K K' β ν).2.2.2.1 + 1) ^ 21)) ∧
          ‖(φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
            ((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha‖ ≤
            K₃ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 23 *
                (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) +
              K₄ * ((mZero K K' β ν).2.2.2.1 + 1) ^ 12 / √(Pstar (mZero K K' β ν).2.2.2.1) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨KA, KN, K₁, K₂, KG, hKA, hKN, hK₁, hK₂, hKG, β₁, hrc⟩ := ampRowCol_exists hF hν1 hν2 hN₀
  obtain ⟨Kt, hKt, βg, -, hgf⟩ := gfuel_family hF
  obtain ⟨A, -, hsm⟩ := amp_small hν1 hν2 (K := 4 * K₁ + 1) (by positivity)
  obtain ⟨βc, hcore⟩ := core_facts hF
  obtain ⟨βv, hβv⟩ := eventually_atTop.mp ((famA_velocity_tendsto hF hνI).eventually
    (Icc_mem_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)))
  refine ⟨KA, KN, K₁, 4 * K₂ + 8 * K₁ * KG, √Kt, hKA, hKN, hK₁, by positivity, Real.sqrt_nonneg _,
    max (max β₁ βg) (max (max βc βv) (Real.exp A)), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβg⟩, ⟨hβc, hβv'⟩, hβA⟩ := hβ
  obtain ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS, hfd, hwd, G, hGeq, hLG, hnb, hGn,
    hGb⟩ := hrc β hβ₁
  obtain ⟨-, hlogA, -, h1b, hPl, hPu, hμ0, hμu, -, -, -, -⟩ := hcore β hβc ν hνI
  have hβ0 : 0 < β := by linarith
  have hβν : 0 < β * ν := mul_pos hβ0 hν0
  -- the scales in the `(mZero K K' β ν).2.2.2.1` form
  have ha0 : 0 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := by
    have h : Real.sqrt (famA K K' ν β) * Real.exp (famA K K' ν β / 2) ≤
        Pstar (famA K K' ν β) := hPl
    have h2 : 0 < Real.sqrt (famA K K' ν β) * Real.exp (famA K K' ν β / 2) := by
      have : 0 < famA K K' ν β := by
        show 0 < (mZero K K' β ν).2.2.2.1; linarith
      positivity
    exact lt_of_lt_of_le h2 h
  have hμ0' : 0 < famMu K K' ν β := hμ0
  have haA : A ≤ famA K K' ν β := by
    have : A ≤ Real.log β := by
      rw [← Real.log_exp A]; exact Real.log_le_log (Real.exp_pos _) hβA
    linarith
  have hsmall := hsm (famA K K' ν β) haA (Pstar (famA K K' ν β)) (famMu K K' ν β) hP0.le hPu
    hμ0'.le hμu
  have hsmall' : famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * (4 * K₁ + 1) ≤ 1 := hsmall
  have hY0 : 0 ≤ famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 := by positivity
  have hK1s : K₁ * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
      ((mZero K K' β ν).2.2.2.1 + 1) ^ 21) ≤ 1 / 4 := by nlinarith
  have hn : ‖ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) - ((β * ν : ℝ) : ℂ)‖ ≤ β * ν / 2 := by
    refine hnb.trans ?_
    have h1 := mul_le_mul_of_nonneg_left hK1s hβ0.le
    have h2 : β * (1 / 4) ≤ β * ν / 2 := by nlinarith
    linarith
  -- the coefficient `c = βȧ/(2a) ∈ [0, 1]`
  have hc : β * deriv (famA K K' ν) β / (2 * famA K K' ν β) ∈ Icc (0 : ℝ) 1 := by
    obtain ⟨h1, h3⟩ := hβv β hβv'
    have hA : (400 : ℝ) ≤ famA K K' ν β := ha400
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]; linarith
  -- equation `ampoverlapv4:Gfuel` in `𝓗`
  have hC : ‖((β * ν : ℝ) : ℂ)⁻¹ • (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
      ((β * ν : ℝ) : ℂ)⁻¹ • hS.cnF.toH ha‖ ≤
      √Kt * ((mZero K K' β ν).2.2.2.1 + 1) ^ 12 / √(Pstar (mZero K K' β ν).2.2.2.1) := by
    have hG1 : (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 = (β : ℂ) • hfd.toLp _ +
        ((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ) • hS.cnFaU.toH ha := by
      rw [hGeq]; rfl
    rw [hG1]
    have e := colErr_norm (β := β) (ν := ν)
      (c := β * deriv (famA K K' ν) β / (2 * famA K K' ν β)) hfd
      (memLp_complex (hS.cnF.memLp0 ha)) (memLp_complex (hS.cnFaU.memLp0 ha))
    refine (le_of_eq e).trans ?_
    obtain ⟨-, hJ⟩ := hgf β hβg ν hνI _ hc
    exact (Real.sqrt_le_sqrt hJ).trans (sqrt_poly_bound hKt ha0 hP0)
  -- the column decomposition
  have hGn' : ‖ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) • (φ : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 -
      (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1‖ ≤
      K₂ * β * (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 *
        ((mZero K K' β ν).2.2.2.1 + 1) ^ 20) := by
    refine le_trans ?_ ((le_of_eq (norm_sub_rev _ _)).trans hGn)
    exact norm_fst_le (ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) • (φ : Lp ℂ 2 (ouMeasure
        (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
  have hG1' : ‖(G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1‖ ≤
      KG * ((mZero K K' β ν).2.2.2.1 + 1) ^ 2 * β := (norm_fst_le _).trans hGb
  have hcol := column_arith (f₀ := β * ν) hβν hn hGn' hG1' hC
  refine ⟨ha, P, lamA, φ, ψ, wu, wv, hD, honly, hφu, ha400, hψn, hlamK, hS,
    ψ (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)), ?_, hnb, ?_⟩
  · -- `λ_amp n = γψ(F₀)`
    have h1 := hD.hψe G
    rw [hLG, map_smul, smul_eq_mul] at h1
    exact h1.symm
  · refine hcol.trans ?_
    exact col_final_arith hβ0 hν1 (by positivity) ha0 hK₁ hK₂ hKG hnb

end Column

end ThermoBlowup
