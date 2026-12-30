/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:spectral` for the constructed family

The spectral data of the frozen augmented operator
`B_s(W, k) = (𝒜_s(W + kF_s) − (P_sℓ_sW)F_s, P_sℓ_sW)`, `𝒜 = 𝓛(I − Π) − aΠ` (paper lines 26011–26110),
for the constructed reference family, on the range of Theorem `frozenallv4:five`.

* `maxScale_ratio`, `pow_div_scale`, `refA_lt_refP`: `P_max/P_b → 1`, `aⁿ/P_b → 0`, `a < P_b`;
* `refColAt_facts`: the scaling column `F_a = (−xf', −xw' − 2)` lies in the operator domain, its
  representative is the classical function, and `ℓF_a = 1`;
* `modes_of_rank_one`: normalized eigenpairs from rank-one Riesz projections;
* `five_modes_family`: Theorem `frozenallv4:five` for every realization of `𝓛_β`, with the
  asymptotics `λ_1 ~ a`, `λ_2 ~ 2a`, `λ_f ~ Ω₁P_b²`;
* `frozenSpectral_of_modes`, **`fimiv7_spectral_family`**: Lemma `fimiv7:spectral`;
* `five_spectral`, `fimiv7_spectral_statement_holds`: the same assertions for the modes of a
  `FiveModeData` package and of a `ProfileFamily` (`DynStmt2.lean`, `DynStmt3.lean`).
-/
import ThermoBlowup.FimiSpectral
import ThermoBlowup.SpecChain10
import ThermoBlowup.BurnRows3c
import ThermoBlowup.BurnRows3
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.AmpFamilyG
import ThermoBlowup.ColdDepthFacts
import ThermoBlowup.DynStmt3

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real

namespace ThermoBlowup.FimiSpec

open ThermoBlowup.Sectorial ThermoBlowup.SemigroupReal ThermoBlowup.Dyn

/-! ### Scales of the constructed family -/

/-- `P_max/P_b → 1` along the constructed family. -/
theorem maxScale_ratio {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) :
    Tendsto (fun β => ThermoBlowup.refP canonK canonK' ν β / Dyn.refP ν β) atTop (𝓝 1) := by
  obtain ⟨βS, hS⟩ := asm_scale canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨βE, hE⟩ := scale_error_eventually (half_pos hε)
  refine ⟨max βS (max βZ βE), fun β hβ => ?_⟩
  have h1 : βS ≤ β := le_trans (le_max_left _ _) hβ
  have h2 : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have h3 : βE ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β h2 ν hν
  obtain ⟨Fa, ξm, hξm, hmax, -, hrat⟩ := hS β h1 ν hν _ hy hy0
  have hPm : ThermoBlowup.refP canonK canonK' ν β =
      asmP canonK canonK' β ν (mZero canonK canonK' β ν) ξm := by
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  have h4 : 10 ^ 28 * asmEps canonK canonK' β ν ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left Fa.hεβ (by positivity)).trans (hE β h3)
  rw [Real.dist_eq, hPm]
  exact lt_of_le_of_lt (hrat.trans h4) (half_lt_self hε)

/-- `a^n/P_b → 0` along the constructed family. -/
theorem pow_div_scale {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    Tendsto (fun β => refA ν β ^ n / Dyn.refP ν β) atTop (𝓝 0) := by
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).const_mul ((3 : ℝ) ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop βC] with β hβ
    have Fc := hCF β hβ ν hν
    have h1 : 0 ≤ refA ν β := by have : (50000 : ℝ) ≤ refA ν β := Fc.ha; linarith
    have h2 : 0 ≤ Dyn.refP ν β := by
      have h3 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν β := Fc.hPb
      exact le_trans (by positivity) h3
    positivity
  · filter_upwards [eventually_ge_atTop βC] with β hβ
    have Fc := hCF β hβ ν hν
    have hβ0 : 0 < β := by linarith [Fc.hβ]
    have h1 : 0 ≤ refA ν β := by have : (50000 : ℝ) ≤ refA ν β := Fc.ha; linarith
    have h2 : β ≤ Dyn.refP ν β := Fc.hPβ
    have h3 : refA ν β ≤ 3 * Real.log β := Fc.halog
    have h4 : refA ν β ^ n ≤ 3 ^ n * Real.log β ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ h1 h3 n
    have h5 : 0 ≤ 3 ^ n * Real.log β ^ n := le_trans (pow_nonneg h1 n) h4
    rw [one_mul, add_zero, ← mul_div_assoc]
    calc refA ν β ^ n / Dyn.refP ν β ≤ 3 ^ n * Real.log β ^ n / Dyn.refP ν β :=
          div_le_div_of_nonneg_right h4 (by linarith)
      _ ≤ 3 ^ n * Real.log β ^ n / β := div_le_div_of_nonneg_left h5 hβ0 h2

/-- `50000 ≤ a < P_b` for all large `β`. -/
lemma refA_lt_refP : ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    50000 ≤ refA ν β ∧ refA ν β < Dyn.refP ν β := by
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨βC, fun β hβ ν hν => ?_⟩
  have Fc := hCF β hβ ν hν
  have h1 : (50000 : ℝ) ≤ refA ν β := Fc.ha
  have h2 : Real.exp (refA ν β / 2) ≤ Dyn.refP ν β := Fc.hexpP
  have h3 := Real.quadratic_le_exp_of_nonneg (by linarith : 0 ≤ refA ν β / 2)
  refine ⟨h1, lt_of_lt_of_le ?_ h2⟩
  nlinarith

/-! ### The scaling column in the operator domain -/

/-- `toLpOU` of a function equal to a classical Neumann function on `(0, ∞)`. -/
lemma toLpOU_eq_toH {a : ℝ} (ha : 0 < a) {φ φ₁ φ₂ g : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂)
    (hg : ∀ x, 0 < x → g x = φ x) :
    R10.toLpOU a (fun x => ((g x : ℝ) : ℂ)) = h.toH ha := by
  have hφ : MemLp (fun x => ((φ x : ℝ) : ℂ)) 2 (ouMeasure a) := memLp_complex (h.memLp0 ha)
  have hae : (fun x => ((g x : ℝ) : ℂ)) =ᵐ[ouMeasure a] fun x => ((φ x : ℝ) : ℂ) :=
    ae_ouMeasure_of_pos (b := a) fun x hx => by
      show ((g x : ℝ) : ℂ) = ((φ x : ℝ) : ℂ)
      rw [hg x hx]
  have hgm : MemLp (fun x => ((g x : ℝ) : ℂ)) 2 (ouMeasure a) := (memLp_congr_ae hae).mpr hφ
  rw [R10.toLpOU_eq_of_memLp hgm]
  exact MemLp.toLp_congr hgm hφ hae

/-- The continuous representative of a classical Neumann function. -/
lemma ouRep_toH {a : ℝ} (ha : 0 < a) {φ φ₁ φ₂ : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂) {x : ℝ}
    (hx : 0 ≤ x) : ouRep ha (h.toH ha) x = (φ x : ℂ) := by
  have hform : h.toH ha ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨_, h.mem_ouDomain ha⟩
  obtain ⟨hc, hae, -, -⟩ := ouRep_spec ha hform
  have h1 : ouRep ha (h.toH ha) =ᵐ[ouMeasure a] fun x => ((φ x : ℝ) : ℂ) :=
    hae.symm.trans (memLp_complex (h.memLp0 ha)).coeFn_toLp
  exact eqOn_Ici_of_ae hc (Complex.continuous_ofReal.comp_continuousOn h.cont0)
    ((ouMeasure_ac a).ae_le h1) x hx

/-- **The scaling column of the constructed family**: `F_a = (−xf', −xw' − 2)` lies in the operator
domain, its continuous representative is the classical function, and `ℓF_a = 1` for the normalized
pin of every admissible pin weight. -/
theorem refColAt_facts {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ ha : 0 < refA ν β,
      refColAt ν β (refA ν β) ∈ (ouDomain ha).prod (ouDomain ha) ∧
      (∀ x, 0 ≤ x → ouRep ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
        ouRep ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ)) ∧
      ∀ hP : 0 < Dyn.refP ν β,
        R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω hωs
          (refColAt ν β (refA ν β)) = 1 := by
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨Ch, -, hHC⟩ := highv4_coefficients_family canonColdFamily hω hωs hd₀ (M := 1) one_pos
  obtain ⟨βh, hh⟩ := hHC (1 / 2) (by norm_num)
  refine ⟨max βS βh, fun β hβ ν hν ha => ?_⟩
  have hSt := hS β (le_trans (le_max_left _ _) hβ) ν hν
  obtain ⟨-, -, -, hjne, -⟩ := hh β (le_trans (le_max_right _ _) hβ) ν hν
  have hf' : ∀ x, 0 ≤ x → profF' ν β x = asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profF'; simp only [hx, ↓reduceIte]
  have hw' : ∀ x, 0 ≤ x → profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    intro x hx; unfold profW'; simp only [hx, ↓reduceIte]
  have e1 : (refColAt ν β (refA ν β)).1 = hSt.cnFaU.toH ha :=
    toLpOU_eq_toH ha hSt.cnFaU fun x hx => by rw [hf' x hx.le]
  have e2 : (refColAt ν β (refA ν β)).2 = hSt.cnFaV.toH ha :=
    toLpOU_eq_toH ha hSt.cnFaV fun x hx => by rw [hw' x hx.le]
  have hmem : refColAt ν β (refA ν β) ∈ (ouDomain ha).prod (ouDomain ha) := by
    refine Submodule.mem_prod.mpr ⟨?_, ?_⟩
    · rw [e1]; exact hSt.cnFaU.mem_ouDomain ha
    · rw [e2]; exact hSt.cnFaV.mem_ouDomain ha
  have hrep : ∀ x, 0 ≤ x → ouRep ha (refColAt ν β (refA ν β)).1 x = (refFaU ν β x : ℂ) ∧
      ouRep ha (refColAt ν β (refA ν β)).2 x = (refFaV ν β x : ℂ) := by
    intro x hx
    constructor
    · rw [e1, ouRep_toH ha hSt.cnFaU hx]
      unfold refFaU
      rw [hf' x hx]
    · rw [e2, ouRep_toH ha hSt.cnFaV hx]
      unfold refFaV
      rw [hw' x hx]
  refine ⟨hmem, hrep, fun hP => ?_⟩
  have hden : R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) ≠ 0 := by
    have e : R10.pinNormDenom ω (Dyn.refP ν β) (profW' ν β) =
        pinRaw ω (Pstar (mZero canonK canonK' β ν).2.2.2.1)
          (fun x => -(x * asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x) - 2) := by
      unfold R10.pinNormDenom pinRaw
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx0 : (0 : ℝ) ≤ x := le_of_lt hx
      show ω (innerC0 + Dyn.refP ν β * (x - 1)) * (-(x * profW' ν β x) - 2) = _
      rw [hw' x hx0]
      rfl
    rw [e]; exact hjne
  have hform : (refColAt ν β (refA ν β)).2 ∈ formDomain ha :=
    mem_formDomain_of_ouDomain ha ⟨_, (Submodule.mem_prod.mp hmem).2⟩
  rw [← R10.pinX_eq_pinCLM (ha := ha) hP hω hωs hform]
  exact BurnRows.pinX_refCol_eq_one ha (fun x hx => (hrep x hx).2) hden

/-! ### The five eigenvalues and their normalized eigenpairs -/

section Modes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {R : ℂ → E →L[ℂ] E}

/-- If the five eigenvalues are isolated by circles with rank-one Riesz projections, there are
normalized eigenpairs, and the eigenvectors are the multiples of any normalized one. -/
theorem modes_of_rank_one (H : IsResolventOn T (nonEig T) R) (hU : IsOpen (nonEig T))
    (hRd : DifferentiableOn ℂ R (nonEig T)) (hcpt : ∀ z, IsCompactOperator (R z))
    {lam : ModeIdx → ℝ} (hne : ∀ i, (lam i : ℂ) ∉ nonEig T)
    (hcirc : ∀ i, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig T ∧ dist (lam i : ℂ) c < r ∧
      Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1) :
    (∃ φ ψ, IsModeSystem T lam φ ψ) ∧
      ∀ φ ψ, IsModeSystem T lam φ ψ → ∀ i (u : D), T u = (lam i : ℂ) • (u : E) →
        ∃ t : ℂ, (u : E) = t • (φ i : E) := by
  constructor
  · have key : ∀ i, ∃ (φ : D) (ψ : E →L[ℂ] ℂ), T φ = (lam i : ℂ) • (φ : E) ∧
        (∀ u : D, ψ (T u) = (lam i : ℂ) * ψ u) ∧ ψ φ = 1 := by
      intro i
      have h1 := hne i
      simp only [nonEig, mem_ofPred_eq, not_forall] at h1
      obtain ⟨u, hu, hu0⟩ := h1
      obtain ⟨c, r, hr, hS, hd, hrank⟩ := hcirc i
      obtain ⟨ψ, h2, h3, -⟩ := exists_row_of_rank_one H hU hRd hcpt hr hS hd hrank hu0 hu
      exact ⟨u, ψ, hu, h3, h2⟩
    choose φ ψ h1 h2 h3 using key
    exact ⟨φ, ψ, ⟨h1, h2, h3⟩⟩
  · intro φ ψ hM i u hu
    obtain ⟨c, r, hr, hS, hd, hrank⟩ := hcirc i
    have hφ0 : (φ i : E) ≠ 0 := by
      intro h
      have h1 := hM.norm i
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    obtain ⟨ψ', -, -, -, h4, -⟩ := exists_row_of_rank_one H hU hRd hcpt hr hS hd hrank hφ0 (hM.eig i)
    exact ⟨ψ' u, h4 u hu⟩

end Modes

/-- The operator of the constructed family does not depend on the bounds stored in the profile. -/
lemma linOp_eq {ν β a : ℝ} (D D' : ProfileCoupledData ν β a) : D.linOp = D'.linOp :=
  BurnRows.coupledLin_eq_of_eq_profile D.ha D.hν1 D.hν2 (by linarith [D.hν1])
    (D.hE_eq.trans D'.hE_eq.symm) (D.hμ_eq.trans D'.hμ_eq.symm)
    (fun x => (congrFun D.hF_eq x).trans (congrFun D'.hF_eq x).symm)

set_option maxHeartbeats 1600000 in
/-- **The five eigenvalues of `𝓛_β`** (Theorem `frozenallv4:five`) in the form used here: functions
`λ_i(β)` with the asymptotics, and for every large `β` and every realization `D` of `𝓛_β`: the order,
the exhaustion of the spectrum in `Re z ≥ −a/32`, `|λ_s|, λ_amp < a/32`, and isolating circles with
rank-one Riesz projections. -/
theorem five_modes_family :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧
      ∃ (Ω₁ β₀ : ℝ) (lam : ModeIdx → ℝ → ℝ), 0 < Ω₁ ∧
        (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
        Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) ∧
        Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) ∧
        Tendsto (fun β => lam .fast β / Dyn.refP ν β ^ 2) atTop (𝓝 Ω₁) ∧
        ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
          ∀ D : ProfileCoupledData ν β (refA ν β),
            lam .weak β < 0 ∧ 0 < lam .amp β ∧ refA ν β / 32 < lam .frame1 β ∧
            lam .frame1 β < lam .frame2 β ∧ lam .frame2 β < lam .fast β ∧
            |lam .weak β| < refA ν β / 32 ∧ lam .amp β < refA ν β / 32 ∧
            (∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
              (z ∉ nonEig D.linOp ↔ ∃ i : ModeIdx, z = (lam i β : ℂ))) ∧
            ∀ i, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
              dist (lam i β : ℂ) c < r ∧
              Module.finrank ℂ (LinearMap.range (rieszP D.res c r :
                H2Space (refA ν β) →ₗ[ℂ] H2Space (refA ν β))) = 1 := by
  obtain ⟨ε_star, hε, h5⟩ := SpecChain.frozenallv4_five_family canonColdFamily
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, Ω₁, ρ_f, C_f, CN_f, KN, DN, β₀, hΩ₁, hρ_f, -, -, hCN, -, huniq, Ps, lamS, lamA,
    lam1, lam2, lamF, -, -, ht1, ht2, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  -- `Ps` is the maximum-defined scale
  have hPsmax : ∀ β ≥ β₀, Ps β = ThermoBlowup.refP canonK canonK' ν β := by
    intro β hβ
    obtain ⟨-, -, -, -, -, -, -, -, ⟨ξm, hξm, hmax, hPs⟩, -⟩ := hall β hβ
    rw [hPs]
    unfold ThermoBlowup.refP asmP
    rw [refWmax_eq hξm hmax]
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  have hrat := maxScale_ratio hνI
  -- `λ_f/Ps² → Ω₁`
  have hPspos : ∀ β ≥ β₀, 0 < Ps β := by
    intro β hβ
    obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hall β hβ
    exact h
  have herr : Tendsto (fun β => CN_f * (refA ν β ^ 44 / Dyn.refP ν β) *
      (ThermoBlowup.refP canonK canonK' ν β / Dyn.refP ν β)⁻¹) atTop (𝓝 0) := by
    have h1 := ((pow_div_scale hνI 44).const_mul CN_f).mul (hrat.inv₀ one_ne_zero)
    rw [mul_zero, zero_mul] at h1
    exact h1
  have hFbd : ∀ᶠ β in atTop, |lamF β / Ps β ^ 2 - Ω₁| ≤ CN_f * (refA ν β ^ 44 / Dyn.refP ν β) *
      (ThermoBlowup.refP canonK canonK' ν β / Dyn.refP ν β)⁻¹ := by
    filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop βa] with β hβ hβ'
    obtain ⟨h1, h2⟩ := hβa β hβ' ν hνI
    have hP0 : 0 < Dyn.refP ν β := by linarith
    have hPs0 := hPspos β hβ
    have h3 : |lamF β / Ps β ^ 2 - Ω₁| ≤ CN_f * refA ν β ^ 44 / Ps β := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, 
        -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hall β hβ
      exact h
    refine h3.trans (le_of_eq ?_)
    rw [← hPsmax β hβ]
    field_simp
  have hF1 : Tendsto (fun β => lamF β / Ps β ^ 2) atTop (𝓝 Ω₁) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun β => norm_nonneg _) ?_ herr
    filter_upwards [hFbd] with β h
    rw [Real.norm_eq_abs]
    exact h
  have hF2 : Tendsto (fun β => lamF β / Dyn.refP ν β ^ 2) atTop (𝓝 Ω₁) := by
    have h1 := hF1.mul (hrat.pow 2)
    rw [one_pow, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop β₀, eventually_ge_atTop βa] with β hβ hβ'
    obtain ⟨h1, h2⟩ := hβa β hβ' ν hνI
    have hP0 : 0 < Dyn.refP ν β := by linarith
    have hPs0 := hPspos β hβ
    rw [← hPsmax β hβ]
    field_simp
  -- thresholds
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 herr).2 ρ_f hρ_f |>.and hFbd)
  obtain ⟨A, -, hA⟩ := pocket_cluster_geometry hν1 hν2
    (N₀ := pocketN0) (le_trans (by norm_num) four_le_pocketN0) (ρ := 1 / 32) (by norm_num)
  obtain ⟨β₂, hβ₂⟩ := family_a_mu_large canonColdFamily A (μ₀ := 1) one_pos
  refine ⟨⟨hν1, hν2⟩, Ω₁, max (max β₀ βa) (max β₁ β₂), fun i => match i with
      | .weak => lamS | .amp => lamA | .frame1 => lam1 | .frame2 => lam2 | .fast => lamF,
    hΩ₁, huniq, ht1, ht2, hF2, fun β hβ => ?_⟩
  have hb0 : β₀ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hba : βa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hb1 : β₁ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hb2 : β₂ ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨ha, P, R, hPE, hPμ, hPF, HR, hPs0, -, o1, o2, o3, o4, o5, hex, s1, d1, -, r1, s2, d2, -,
    r2, s3, d3, -, r3, s4, d4, -, r4, s5, -, -, r5, -, -⟩ := hall β hb0
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  obtain ⟨hAa, -, -⟩ := hβ₂ β hb2 ν hνI
  obtain ⟨g1, g2, -⟩ := hA _ hAa
  -- a realization
  have hν0 : 0 < ν := by linarith
  obtain ⟨R', HR', hRd', hU', hcpt'⟩ := coupled_resolvent ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
  obtain ⟨D₀, hD₀⟩ : ∃ D₀ : ProfileCoupledData ν β (refA ν β),
      D₀.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    ⟨⟨⟨rfl, ha, hν1, hν2.le, P, hPE, funext hPF, hPμ⟩, ⟨R', HR', hRd', hU', hcpt'⟩⟩, rfl⟩
  refine ⟨⟨D₀⟩, fun D => ?_⟩
  have hL : D.linOp = coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) :=
    (linOp_eq D D₀).trans hD₀
  have HR2 : IsResolventOn D.linOp (nonEig D.linOp) R := by rw [hL]; exact HR
  have hcong : ∀ (c : ℂ) (r : ℝ), 0 ≤ r → sphere c r ⊆ nonEig D.linOp →
      rieszP R c r = rieszP D.res c r := fun c r hr hS =>
    rieszP_congr hr fun z hz => resolvent_eq_of_isResolventOn HR2 D.hres (hS hz) (hS hz)
  have a1 : 0 < 1 / 4 * ‖pocketZ0 (refA ν β) ν‖ := lt_of_le_of_lt dist_nonneg d1
  have a2 : 0 < 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) := lt_of_le_of_lt (abs_nonneg _) d2
  have a3 : 0 < refA ν β / 8 := lt_of_le_of_lt dist_nonneg d3
  have a5 : 0 < ρ_f * Ps β ^ 2 := mul_pos hρ_f (pow_pos hPs0 2)
  have s1' : sphere (pocketZ0 (refA ν β) ν) (1 / 4 * ‖pocketZ0 (refA ν β) ν‖) ⊆ nonEig D.linOp := by
    rw [hL]; exact s1
  have s2' : sphere (0 : ℂ) (2 * refA ν β * pocketN0 / kumG (refA ν β / 2)) ⊆ nonEig D.linOp := by
    rw [hL]; exact s2
  have s3' : sphere (refA ν β : ℂ) (refA ν β / 8) ⊆ nonEig D.linOp := by rw [hL]; exact s3
  have s4' : sphere (2 * (refA ν β : ℂ)) (refA ν β / 8) ⊆ nonEig D.linOp := by rw [hL]; exact s4
  have s5' : sphere (((Ps β ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ_f * Ps β ^ 2) ⊆ nonEig D.linOp := by
    rw [hL]; exact s5
  have hdr : ∀ x y : ℝ, dist (x : ℂ) (y : ℂ) = |x - y| := fun x y => by
    rw [Complex.dist_eq, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hS32 : |lamS β| < refA ν β / 32 := by
    have h1 : ‖(lamS β : ℂ)‖ ≤ dist (lamS β : ℂ) (pocketZ0 (refA ν β) ν) +
        ‖pocketZ0 (refA ν β) ν‖ := by
      rw [dist_eq_norm]
      calc ‖(lamS β : ℂ)‖ = ‖((lamS β : ℂ) - pocketZ0 (refA ν β) ν) + pocketZ0 (refA ν β) ν‖ := by
            rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : dist (lamS β : ℂ) (pocketZ0 (refA ν β) ν) < 1 / 4 * ‖pocketZ0 (refA ν β) ν‖ := d1
    have h3 : 5 / 4 * ‖pocketZ0 (refA ν β) ν‖ < 1 / 32 * refA ν β := g1
    linarith
  have hA32 : lamA β < refA ν β / 32 := by
    have h1 : |lamA β| < 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) := d2
    have h2 : 2 * refA ν β * pocketN0 / kumG (refA ν β / 2) < 1 / 32 * refA ν β := g2
    linarith [le_abs_self (lamA β)]
  have h1a : |lam1 β - refA ν β| < refA ν β / 8 := by rw [← hdr]; exact d3
  refine ⟨o1, o2, ?_, o4, o5, hS32, hA32, fun z hz => ?_, fun i => ?_⟩
  · show refA ν β / 32 < lam1 β
    linarith [(abs_lt.mp h1a).1]
  · rw [hL]
    refine (hex z hz).trans ⟨?_, ?_⟩
    · rintro (h | h | h | h | h)
      · exact ⟨.weak, h⟩
      · exact ⟨.amp, h⟩
      · exact ⟨.frame1, h⟩
      · exact ⟨.frame2, h⟩
      · exact ⟨.fast, h⟩
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
  · cases i
    · refine ⟨_, _, a1, s1', d1, ?_⟩
      rw [← hcong _ _ a1.le s1']; exact r1
    · refine ⟨_, _, a2, s2', ?_, ?_⟩
      · rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact d2
      · rw [← hcong _ _ a2.le s2']; exact r2
    · refine ⟨_, _, a3, s3', d3, ?_⟩
      rw [← hcong _ _ a3.le s3']; exact r3
    · refine ⟨_, _, a3, s4', d4, ?_⟩
      rw [← hcong _ _ a3.le s4']; exact r4
    · refine ⟨_, _, a5, s5', ?_, ?_⟩
      · obtain ⟨h1, h2⟩ := hβ₁ β hb1
        have h3 := h2.trans_lt h1
        rw [hdr]
        have hP2 : 0 < Ps β ^ 2 := pow_pos hPs0 2
        have e : lamF β - Ps β ^ 2 * Ω₁ = (lamF β / Ps β ^ 2 - Ω₁) * Ps β ^ 2 := by
          field_simp
        show |lamF β - Ps β ^ 2 * Ω₁| < ρ_f * Ps β ^ 2
        rw [e, abs_mul, abs_of_pos hP2]
        exact mul_lt_mul_of_pos_right h3 hP2
      · rw [← hcong _ _ a5.le s5']; exact r5

/-! ### Lemma `fimiv7:spectral` -/

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:spectral` for a realization of `𝓛_β` with the five-eigenvalue spectrum**: for
every central circle `C(0, r₀)`, `max(|λ_s|, λ_amp) < r₀ ≤ a/32`, the frozen augmented operator
`B(W, k) = (𝒜(W + kF) − (PℓW)F, PℓW)` has a compact resolvent on the complement of its eigenvalues,
is sectorial, and has the spectral data `FrozenSpectralData` for all normalized eigenpairs. -/
theorem frozenSpectral_of_modes {ν β a : ℝ} (D : ProfileCoupledData ν β a) {P : ℝ} (haP : a < P)
    {lam : ModeIdx → ℝ} (h1 : lam .weak < 0) (h2 : 0 < lam .amp) (h3 : a / 32 < lam .frame1)
    (h4 : lam .frame1 < lam .frame2) (h5 : lam .frame2 < lam .fast)
    (hspec : ∀ z : ℂ, -(a / 32) ≤ z.re →
      (z ∉ nonEig D.linOp ↔ ∃ i : ModeIdx, z = (lam i : ℂ)))
    (hcirc : ∀ i, ∃ (c : ℂ) (r : ℝ), 0 < r ∧ sphere c r ⊆ nonEig D.linOp ∧
      dist (lam i : ℂ) c < r ∧
      Module.finrank ℂ (LinearMap.range (rieszP D.res c r : H2Space a →ₗ[ℂ] H2Space a)) = 1)
    {ℓ : H2Space a →L[ℂ] ℂ} {F : (ouDomain D.ha).prod (ouDomain D.ha)} (hF : ℓ F = 1)
    {r₀ : ℝ} (h6 : |lam .weak| < r₀) (h7 : lam .amp < r₀) (h8 : r₀ ≤ a / 32) :
    sphere (0 : ℂ) r₀ ⊆ nonEig D.linOp ∧
      (∃ (RB : ℂ → AugSpace a →L[ℂ] AugSpace a) (ωB θB MB : ℝ),
        IsSectorial (frozenBComplex (artificialLin D.linOp D.res 0 r₀ (a : ℂ)) ℓ F (P : ℂ))
          (nonEig (frozenBComplex (artificialLin D.linOp D.res 0 r₀ (a : ℂ)) ℓ F (P : ℂ)))
          RB ωB θB MB ∧ ∀ z, IsCompactOperator (RB z)) ∧
      ∀ RB : ℂ → AugSpace a →L[ℂ] AugSpace a,
        IsResolventOn (frozenBComplex (artificialLin D.linOp D.res 0 r₀ (a : ℂ)) ℓ F (P : ℂ))
          (nonEig (frozenBComplex (artificialLin D.linOp D.res 0 r₀ (a : ℂ)) ℓ F (P : ℂ))) RB →
        ∀ φ ψ, IsModeSystem D.linOp lam φ ψ →
          FrozenSpectralData D.linOp D.res r₀ a P ℓ F RB lam φ ψ := by
  have ha := D.ha
  have hr₀ : 0 < r₀ := lt_of_le_of_lt (abs_nonneg _) h6
  have hdist0 : ∀ x : ℝ, dist (x : ℂ) 0 = |x| := fun x => by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  have hcen : ∀ i ∈ centralModes, |lam i| < r₀ := by
    intro i hi
    cases i <;> simp [centralModes] at hi
    · exact h6
    · rw [abs_of_pos h2]; exact h7
  have huns : ∀ i ∈ unstableModes, r₀ < |lam i| := by
    intro i hi
    have h9 : lam .frame1 ≤ lam i := by
      cases i <;> simp [unstableModes] at hi ⊢ <;> linarith
    rw [abs_of_pos (by linarith)]
    linarith
  have hre : ∀ z : ℂ, dist z 0 ≤ r₀ → -(a / 32) ≤ z.re := by
    intro z hz
    rw [dist_zero_right] at hz
    have := (abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1
    linarith
  have hS₀ : sphere (0 : ℂ) r₀ ⊆ nonEig D.linOp := by
    intro z hz
    rw [mem_sphere] at hz
    by_contra hzn
    obtain ⟨i, hi⟩ := (hspec z (hre z hz.le)).mp hzn
    rw [hi, hdist0] at hz
    rcases mode_cases i with h | h
    · exact absurd hz (hcen i h).ne
    · exact absurd hz (huns i h).ne'
  have honly₀ : ∀ (u : (ouDomain D.ha).prod (ouDomain D.ha)) (μ : ℂ), (u : H2Space a) ≠ 0 →
      D.linOp u = μ • (u : H2Space a) → dist μ 0 < r₀ → ∃ i ∈ centralModes, μ = (lam i : ℂ) := by
    intro u μ hu0 hu hμ
    obtain ⟨i, hi⟩ := (hspec μ (hre μ hμ.le)).mp fun h => hu0 (h u hu)
    rcases mode_cases i with h | h
    · exact ⟨i, h, hi⟩
    · rw [hi, hdist0] at hμ
      exact absurd hμ (not_lt.mpr (huns i h).le)
  have hre' : ∀ i, -(a / 32) ≤ ((lam i : ℂ)).re := by
    intro i
    rw [ofReal_re]
    rcases mode_cases i with h | h
    · have := (abs_lt.mp (hcen i h)).1; linarith
    · have h9 : lam .frame1 ≤ lam i := by
        cases i <;> simp [unstableModes] at h ⊢ <;> linarith
      linarith
  have hne : ∀ i, (lam i : ℂ) ∉ nonEig D.linOp := fun i => (hspec _ (hre' i)).mpr ⟨i, rfl⟩
  obtain ⟨-, hgeo⟩ := modes_of_rank_one D.hres D.hres_open D.hres_diff D.hres_cpt hne hcirc
  obtain ⟨RB₀, ωB, θB, MB, hsec, hcptB, hRdB, hUB⟩ := augmented_isSectorial_nonEig D.ha D.hν1 D.hν2
    D.prof.Vm D.prof.Bm (D.prof.Cm (ν := ν) (by linarith [D.hν1]))
    (D.prof.Rm (ν := ν) (by linarith [D.hν1])) D.hres_open D.hres D.hres_cpt 0 r₀ (a : ℂ) ℓ F (P : ℂ)
  refine ⟨hS₀, ⟨RB₀, ωB, θB, MB, hsec, hcptB⟩, fun RB hRB φ ψ hM => ?_⟩
  have hdata : FrozenSpectralData D.linOp D.res r₀ a P ℓ F RB₀ lam φ ψ :=
    frozenSpectralData_of D.hres D.hres_open D.hres_diff D.hres_cpt ha haP hr₀ hS₀ h1 h2 h4 h5 h6 h7
      (by linarith) hspec honly₀ hM (hgeo φ ψ hM) hF hsec.resolvent hUB hRdB hcptB
  exact hdata.congr (by linarith) hsec.resolvent hRB

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:spectral` for the constructed family.**  For a fixed diffusivity
`1 < ν⁻¹ < 1 + ε_*` (the range of Theorem `frozenallv4:five`) there are functions `λ_i(β)`,
`i ∈ {s, amp, 1, 2, f}`, with `λ_1 ~ a`, `λ_2 ~ 2a`, `λ_f ~ Ω₁P²` such that for all large `β`, for
every realization `D` of the coupled operator `𝓛_β` (there is one), every admissible pin weight `ω`
defining the pin `ℓ`, and every circle `C(0, r₀)` separating `λ_s, λ_amp` from the rest of the
spectrum in `Re z ≥ −a/32`:

* `F_a = (−xf', −xw' − 2)` lies in the operator domain and `ℓF_a = 1`;
* the frozen augmented operator `B(W, k) = (𝒜(W + kF_a) − (PℓW)F_a, PℓW)`,
  `𝒜 = 𝓛(I − Π) − aΠ` (this is `SemigroupReal.augOp`), is sectorial with compact resolvent on the
  complement of its eigenvalues, so that its spectrum is the set of its eigenvalues;
* all the assertions of the lemma hold (`FrozenSpectralData`) for all normalized eigenpairs
  `(φ_i, ψ_i)`, and there are such pairs: `σ(B) = σ(𝒜) ∪ {−P}`,
  `σ(𝒜) = (σ(𝓛) ∖ {λ_s, λ_amp}) ∪ {−a}`, the spectrum of `B` in `Re z ≥ −a/32` is
  `{λ_1, λ_2, λ_f}`, these are algebraically simple with Riesz projections `Φ_jΨ_j`, the unstable
  projection is `Σ_jΦ_jΨ_j`, the eigenvectors for `−P` and `−a`, and the augmented coordinates. -/
theorem fimiv7_spectral_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) :
    ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
      ν ∈ Ico (1 / 2 : ℝ) 1 ∧
      ∃ (Ω₁ β₀ : ℝ) (lam : ModeIdx → ℝ → ℝ), 0 < Ω₁ ∧
        (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
        Tendsto (fun β => lam .frame1 β / refA ν β) atTop (𝓝 1) ∧
        Tendsto (fun β => lam .frame2 β / refA ν β) atTop (𝓝 2) ∧
        Tendsto (fun β => lam .fast β / Dyn.refP ν β ^ 2) atTop (𝓝 Ω₁) ∧
        ∀ β ≥ β₀, Nonempty (ProfileCoupledData ν β (refA ν β)) ∧
          ∀ D : ProfileCoupledData ν β (refA ν β),
            -- the spectrum of `𝓛_β` in `Re z ≥ −a/32` (Theorem `frozenallv4:five`)
            lam .weak β < 0 ∧ 0 < lam .amp β ∧ lam .amp β < lam .frame1 β ∧
            lam .frame1 β < lam .frame2 β ∧ lam .frame2 β < lam .fast β ∧
            |lam .weak β| < refA ν β / 32 ∧ lam .amp β < refA ν β / 32 ∧
            (∀ z : ℂ, -(refA ν β / 32) ≤ z.re →
              (z ∉ nonEig D.linOp ↔ ∃ i : ModeIdx, z = (lam i β : ℂ))) ∧
            (∃ φ ψ, IsModeSystem D.linOp (fun i => lam i β) φ ψ) ∧
            -- the scaling column and the pin
            ∃ (hP : 0 < Dyn.refP ν β)
              (hF : refColAt ν β (refA ν β) ∈ (ouDomain D.ha).prod (ouDomain D.ha)),
              let ℓ := R10.pinCLM (refA ν β) ω (Dyn.refP ν β) (profW' ν β) hP hω.1.continuous
                hω.2.1
              ℓ (refColAt ν β (refA ν β)) = 1 ∧
              -- the frozen augmented operator
              ∀ r₀ : ℝ, |lam .weak β| < r₀ → lam .amp β < r₀ → r₀ ≤ refA ν β / 32 →
                let B := augOp D.ha D.hν1 D.hν2 D.prof.Vm D.prof.Bm
                  (D.prof.Cm (ν := ν) (by linarith [D.hν1])) (D.prof.Rm (ν := ν) (by linarith [D.hν1]))
                  D.res 0 r₀ (refA ν β : ℂ) ℓ ⟨refColAt ν β (refA ν β), hF⟩ (Dyn.refP ν β : ℂ)
                sphere (0 : ℂ) r₀ ⊆ nonEig D.linOp ∧
                (∃ (RB : ℂ → AugSpace (refA ν β) →L[ℂ] AugSpace (refA ν β)) (ωB θB MB : ℝ),
                  IsSectorial B (nonEig B) RB ωB θB MB ∧ ∀ z, IsCompactOperator (RB z)) ∧
                ∀ RB : ℂ → AugSpace (refA ν β) →L[ℂ] AugSpace (refA ν β),
                  IsResolventOn B (nonEig B) RB →
                  ∀ φ ψ, IsModeSystem D.linOp (fun i => lam i β) φ ψ →
                    FrozenSpectralData D.linOp D.res r₀ (refA ν β) (Dyn.refP ν β) ℓ
                      ⟨refColAt ν β (refA ν β), hF⟩ RB (fun i => lam i β) φ ψ := by
  obtain ⟨ε_star, hε, h5⟩ := five_modes_family
  obtain ⟨βF, hβF⟩ := refColAt_facts hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨ε_star, hε, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν, Ω₁, β₀, lam, hΩ₁, huniq, ht1, ht2, htF, hall⟩ := h5 hL1 hL2
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν.1, hν.2.le⟩
  refine ⟨hν, Ω₁, max β₀ (max βF βa), lam, hΩ₁, huniq, ht1, ht2, htF, fun β hβ => ?_⟩
  have hb0 : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hbF : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hba : βa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hne, hD⟩ := hall β hb0
  obtain ⟨ha5, haP⟩ := hβa β hba ν hνI
  refine ⟨hne, fun D => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, hspec, hcirc⟩ := hD D
  have hP : 0 < Dyn.refP ν β := by linarith
  obtain ⟨hF, -, hℓ⟩ := hβF β hbF ν hνI D.ha
  -- the eigenvalues are not in the resolvent set
  have hre' : ∀ i, -(refA ν β / 32) ≤ ((lam i β : ℂ)).re := by
    intro i
    rw [ofReal_re]
    cases i
    · have := (abs_lt.mp h6).1; linarith
    all_goals linarith
  have hneg : ∀ i, (lam i β : ℂ) ∉ nonEig D.linOp := fun i => (hspec _ (hre' i)).mpr ⟨i, rfl⟩
  obtain ⟨hex, -⟩ := modes_of_rank_one D.hres D.hres_open D.hres_diff D.hres_cpt
    (lam := fun i => lam i β) hneg hcirc
  refine ⟨h1, h2, by linarith, h4, h5, h6, h7, hspec, hex, hP, hF, hℓ hP, fun r₀ hr1 hr2 hr3 => ?_⟩
  exact frozenSpectral_of_modes D haP (lam := fun i => lam i β) h1 h2 h3 h4 h5 hspec hcirc (hℓ hP)
    hr1 hr2 hr3

/-! ### The same data for the modes of a `ProfileFamily` -/

/-- The pin of a pair whose temperature is real-valued is real. -/
lemma pinX_real {a : ℝ} (ha : 0 < a) (ω : ℝ → ℝ) (P : ℝ) (w' : ℝ → ℝ) (U : H2Space a)
    (hU : ∀ x, 0 ≤ x → (ouRep ha U.2 x).im = 0) :
    R10.pinX ha ω P w' U = ((R10.pinX ha ω P w' U).re : ℂ) := by
  have h1 : R10.pinRawC ω P (ouRep ha U.2) =
      (pinRaw ω P (fun x => (ouRep ha U.2 x).re) : ℂ) := by
    rw [← R10.pinRawC_ofReal]
    unfold R10.pinRawC
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have h2 : ouRep ha U.2 x = (((ouRep ha U.2 x).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [ofReal_re]
      · rw [ofReal_im]; exact hU x (le_of_lt hx)
    show (ω (innerC0 + P * (x - 1)) : ℂ) * ouRep ha U.2 x =
      (ω (innerC0 + P * (x - 1)) : ℂ) * (((ouRep ha U.2 x).re : ℝ) : ℂ)
    rw [← h2]
  have h3 : R10.pinX ha ω P w' U =
      ((pinRaw ω P (fun x => (ouRep ha U.2 x).re) / R10.pinNormDenom ω P w' : ℝ) : ℂ) := by
    unfold R10.pinX R10.pinRawX
    rw [h1, Complex.ofReal_div]
  rw [h3, ofReal_re]

section FiveModes

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- `ℓφ_i` is the real number `pinCoeff i`. -/
lemma ellCLM_phi (S : FiveModeData ν β a wPin D) (i : ModeIdx) :
    S.ellCLM (S.phi i : H2Space a) = (S.pinCoeff i : ℂ) := by
  have hform : (S.phi i : H2Space a).2 ∈ formDomain D.ha :=
    mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi i).2).2⟩
  have h1 := R10.pinX_eq_pinCLM (ha := D.ha) (w' := profW' ν β) S.hP_pos S.hwPin.1.continuous
    S.hwPin.2.1 hform
  have h2 := pinX_real D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi i : H2Space a)
    (fun x hx => (S.hphi_real i x hx).2)
  show R10.pinCLM a wPin (Dyn.refP ν β) (profW' ν β) S.hP_pos S.hwPin.1.continuous S.hwPin.2.1
    (S.phi i : H2Space a) = _
  rw [← h1, h2]
  rfl

/-- `Φ_j` as a column of the abstract calculus. -/
lemma phiAug_eq (S : FiveModeData ν β a wPin D) (j : ModeIdx) :
    S.PhiAug j = ((augCol (S.phi j) ⟨refColAt ν β a, S.hFa_dom⟩
      ((Dyn.refP ν β : ℂ) * S.ellCLM (S.phi j : H2Space a) /
        ((S.eig j : ℂ) + (Dyn.refP ν β : ℂ))) :
      ((ouDomain D.ha).prod (ouDomain D.ha)).prod (⊤ : Submodule ℂ ℂ)) : AugSpace a) := by
  have hk : (S.kMode j : ℂ) = (Dyn.refP ν β : ℂ) * S.ellCLM (S.phi j : H2Space a) /
      ((S.eig j : ℂ) + (Dyn.refP ν β : ℂ)) := by
    rw [ellCLM_phi]
    unfold FiveModeData.kMode
    push_cast
    rfl
  rw [← hk]
  rfl

/-- `Ψ_j` as a row of the abstract calculus. -/
lemma psiAug_eq (S : FiveModeData ν β a wPin D) (j : ModeIdx) (x : AugSpace a) :
    S.PsiAug j x = augRow (S.psi j) (refColAt ν β a) x := by
  rw [augRow_eq]
  rfl

set_option maxHeartbeats 1600000 in
/-- **Lemma `fimiv7:spectral` for a five-mode package**: the assertions for the modes, the central
circle and the augmented operator of any `S : FiveModeData`, as soon as `a < P` and `ℓF_a = 1`. -/
theorem five_spectral (S : FiveModeData ν β a wPin D) (haP : a < Dyn.refP ν β)
    (hℓ : S.ellCLM (refColAt ν β a) = 1) :
    (∀ (u : augDom D.ha) (z : ℂ), (u : AugSpace a) ≠ 0 → S.augLinOp u = z • (u : AugSpace a) →
      -(a / 32) ≤ z.re → ∃ j ∈ unstableModes, z = (S.eig j : ℂ)) ∧
    (∃ hdomF : (-(refColAt ν β a), (1 : ℂ)) ∈ augDom D.ha,
      S.augLinOp ⟨(-(refColAt ν β a), (1 : ℂ)), hdomF⟩ =
        (-(Dyn.refP ν β : ℂ)) • (-(refColAt ν β a), (1 : ℂ))) ∧
    (∀ i ∈ centralModes,
      let ki : ℂ := ((Dyn.refP ν β * S.pinCoeff i / (Dyn.refP ν β - a) : ℝ) : ℂ)
      let vec : AugSpace a := ((S.phi i : H2Space a) - ki • refColAt ν β a, ki)
      ∃ hdom : vec ∈ augDom D.ha, S.augLinOp ⟨vec, hdom⟩ = (-(a : ℂ)) • vec) ∧
    (∀ j ∈ unstableModes,
      (∃ hdom : S.PhiAug j ∈ augDom D.ha,
        S.augLinOp ⟨S.PhiAug j, hdom⟩ = (S.eig j : ℂ) • S.PhiAug j) ∧
      (∀ u : augDom D.ha, S.PsiAug j (S.augLinOp u) = (S.eig j : ℂ) * S.PsiAug j u) ∧
      S.PsiAug j (S.PhiAug j) = 1 ∧
      (∀ W k, S.PsiAug j (W, k) = S.psi j W + k * S.psi j (refColAt ν β a)) ∧
      (S.PhiAug j).1 = S.chiX2 j +
        ((S.eig j / (S.eig j + Dyn.refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a) := by
  have ha := D.ha
  have hP : 0 < Dyn.refP ν β := S.hP_pos
  have hr₀ := S.hcentralRad_pos
  have hS₀ := S.hcentralCirc
  have hRc₀ := D.hres_diff.continuousOn.mono hS₀
  have hdist0 : ∀ x : ℝ, dist (x : ℂ) 0 = |x| := fun x => by
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨F, hFdef⟩ : ∃ F : (ouDomain D.ha).prod (ouDomain D.ha),
      F = ⟨refColAt ν β a, S.hFa_dom⟩ := ⟨_, rfl⟩
  have hFc : (F : H2Space a) = refColAt ν β a := by rw [hFdef]
  have hℓF : S.ellCLM (F : H2Space a) = 1 := by rw [hFc]; exact hℓ
  have hBeq : S.augLinOp = frozenBComplex (artificialLin D.linOp D.res 0 S.centralRad (a : ℂ))
      S.ellCLM F (Dyn.refP ν β : ℂ) := by rw [hFdef]; rfl
  have hψT : ∀ j (u : (ouDomain D.ha).prod (ouDomain D.ha)),
      S.psi j (D.linOp u) = (S.eig j : ℂ) * S.psi j u := by
    intro j u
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
  have hposj : ∀ j ∈ unstableModes, (S.eig j : ℂ) + (Dyn.refP ν β : ℂ) ≠ 0 := by
    intro j hj h
    have h1 : S.eig j + Dyn.refP ν β = 0 := by exact_mod_cast h
    linarith [S.heig_pos j hj]
  have hAφ : ∀ j ∈ unstableModes, artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) (S.phi j) =
      (S.eig j : ℂ) • (S.phi j : H2Space a) := fun j hj =>
    art_eigen_out D.hres hr₀.le hS₀ hRc₀ a (S.hphi_eig j)
      (by rw [hdist0]; exact S.hcentral_out j hj)
  have hAψ : ∀ j ∈ unstableModes, ∀ u : (ouDomain D.ha).prod (ouDomain D.ha),
      S.psi j (artificialLin D.linOp D.res 0 S.centralRad (a : ℂ) u) =
        (S.eig j : ℂ) * S.psi j u := fun j hj =>
    art_row D.hres hr₀.le hS₀ hRc₀ a (hψT j) (by rw [hdist0]; exact S.hcentral_out j hj)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- location of the spectrum
    intro u z hu0 hu hz
    rw [hBeq] at hu
    have hzB : z ∉ nonEig (frozenBComplex (artificialLin D.linOp D.res 0 S.centralRad (a : ℂ))
        S.ellCLM F (Dyn.refP ν β : ℂ)) := fun h => hu0 (h u hu)
    rcases (not_mem_nonEig_aug hℓF z).mp hzB with h | h
    · simp only [nonEig, mem_ofPred_eq, not_forall] at h
      obtain ⟨v, hv, hv0⟩ := h
      have hza : z ≠ -(a : ℂ) := by
        rintro rfl
        rw [neg_re, ofReal_re] at hz; linarith
      obtain ⟨-, h2, h3⟩ := art_eigen_cases D.hres D.hres_open D.hres_diff hr₀ hS₀ hv hza
      obtain ⟨i, hi⟩ := S.hspec_only v z hv0 h2 hz
      rcases mode_cases i with h4 | h4
      · have h5 := h3 hv0
        rw [hi, hdist0] at h5
        exact absurd h5 (not_lt.mpr (S.hcentral_in i h4).le)
      · exact ⟨i, h4, hi⟩
    · exfalso
      rw [h, neg_re, ofReal_re] at hz
      linarith
  · -- the filter eigenvalue
    have h1 := aug_neg_P (A := artificialLin D.linOp D.res 0 S.centralRad (a : ℂ))
      (P := (Dyn.refP ν β : ℂ)) hℓF
    have e : ((augCol 0 F 1 : ((ouDomain D.ha).prod (ouDomain D.ha)).prod (⊤ : Submodule ℂ ℂ)) :
        AugSpace a) = (-(refColAt ν β a), (1 : ℂ)) := by
      rw [augCol_coe, ← hFc]
      refine Prod.ext ?_ rfl
      show ((0 : (ouDomain D.ha).prod (ouDomain D.ha)) : H2Space a) - (1 : ℂ) • (F : H2Space a) =
        -(F : H2Space a)
      rw [one_smul, Submodule.coe_zero, zero_sub]
    have hm : (-(refColAt ν β a), (1 : ℂ)) ∈ augDom D.ha := by
      rw [← e]; exact (augCol 0 F 1).2
    refine ⟨hm, ?_⟩
    have e2 : (⟨(-(refColAt ν β a), (1 : ℂ)), hm⟩ : augDom D.ha) = augCol 0 F 1 :=
      Subtype.ext e.symm
    rw [e2, hBeq, h1, e]
  · -- the artificial eigenvalue
    intro i hi ki vec
    have hφi : rieszP D.res 0 S.centralRad (S.phi i) = S.phi i :=
      rieszP_eigen_in D.hres hr₀.le hS₀ hRc₀ (S.phi i) (S.hphi_eig i)
        (by rw [hdist0]; exact S.hcentral_in i hi)
    have hA := art_range D.hres hr₀.le hS₀ hRc₀ (a : ℂ) hφi
    have hne : -(a : ℂ) + (Dyn.refP ν β : ℂ) ≠ 0 := by
      intro h
      have h1 : -a + Dyn.refP ν β = 0 := by exact_mod_cast h
      linarith
    have hki : ki = (Dyn.refP ν β : ℂ) * S.ellCLM (S.phi i : H2Space a) /
        (-(a : ℂ) + (Dyn.refP ν β : ℂ)) := by
      rw [ellCLM_phi]
      show ((Dyn.refP ν β * S.pinCoeff i / (Dyn.refP ν β - a) : ℝ) : ℂ) = _
      push_cast
      rw [neg_add_eq_sub]
    have h1 := (aug_eigen hℓF hA hne).1
    rw [← hki] at h1
    have e : ((augCol (S.phi i) F ki :
        ((ouDomain D.ha).prod (ouDomain D.ha)).prod (⊤ : Submodule ℂ ℂ)) : AugSpace a) = vec := by
      rw [augCol_coe, hFc]
    have hm : vec ∈ augDom D.ha := by rw [← e]; exact (augCol (S.phi i) F ki).2
    refine ⟨hm, ?_⟩
    have e2 : (⟨vec, hm⟩ : augDom D.ha) = augCol (S.phi i) F ki := Subtype.ext e.symm
    rw [e2, hBeq, h1, e]
  · -- the unstable modes
    intro j hj
    have h1 := (aug_eigen hℓF (hAφ j hj) (hposj j hj)).1
    have e := phiAug_eq S j
    rw [← hFdef] at e
    have hm : S.PhiAug j ∈ augDom D.ha := by rw [e]; exact (augCol (S.phi j) F _).2
    refine ⟨⟨hm, ?_⟩, ?_, ?_, ?_, ?_⟩
    · have e2 : (⟨S.PhiAug j, hm⟩ : augDom D.ha) = augCol (S.phi j) F
          ((Dyn.refP ν β : ℂ) * S.ellCLM (S.phi j : H2Space a) /
            ((S.eig j : ℂ) + (Dyn.refP ν β : ℂ))) := Subtype.ext e
      rw [e2, hBeq, h1, ← e]
    · intro u
      rw [psiAug_eq, psiAug_eq, hBeq, ← hFc]
      exact aug_row S.ellCLM F _ (hAψ j hj) u
    · rw [psiAug_eq, e, ← hFc, augRow_augCol, S.hbiorth]
      simp only [↓reduceIte]
    · intro W k
      rw [psiAug_eq, augRow_apply]
    · have hne := hposj j hj
      have hform : (S.phi j : H2Space a).2 ∈ formDomain D.ha :=
        mem_formDomain_of_ouDomain D.ha ⟨_, (Submodule.mem_prod.mp (S.phi j).2).2⟩
      have hpin : R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a) =
          (S.pinCoeff j : ℂ) :=
        pinX_real D.ha wPin (Dyn.refP ν β) (profW' ν β) (S.phi j : H2Space a)
          (fun x hx => (S.hphi_real j x hx).2)
      show (S.phi j : H2Space a) - (S.kMode j : ℂ) • refColAt ν β a =
        ((S.phi j : H2Space a) - R10.pinX D.ha wPin (Dyn.refP ν β) (profW' ν β)
          (S.phi j : H2Space a) • refColAt ν β a) +
          ((S.eig j / (S.eig j + Dyn.refP ν β) * S.pinCoeff j : ℝ) : ℂ) • refColAt ν β a
      rw [hpin]
      have e3 : (S.kMode j : ℂ) = (S.pinCoeff j : ℂ) -
          ((S.eig j / (S.eig j + Dyn.refP ν β) * S.pinCoeff j : ℝ) : ℂ) := by
        unfold FiveModeData.kMode
        push_cast
        field_simp
        ring
      rw [e3, sub_smul]
      abel

end FiveModes

/-- **The statement `fimiv7_spectral_statement` of the dynamic chapter holds** for every
`ProfileFamily`. -/
theorem fimiv7_spectral_statement_holds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) : fimiv7_spectral_statement PF := by
  obtain ⟨βF, hβF⟩ := refColAt_facts PF.hwPin.1.continuous PF.hwPin.2.1 PF.hwPin.2.2
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨max βmin (max βF βa), le_max_left _ _, fun β hβ hβs => ?_⟩
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  have hbF : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβs
  have hba : βa ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβs
  obtain ⟨-, haP⟩ := hβa β hba ν hνI
  obtain ⟨-, -, hℓ⟩ := hβF β hbF ν hνI (PF.coupled β hβ).ha
  exact five_spectral (PF.five β hβ) haP (hℓ (PF.five β hβ).hP_pos)

end ThermoBlowup.FimiSpec
