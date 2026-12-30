/-
Copyright (c) 2026. All rights reserved.

# Theorem `fuelv4:theorem`, as stated, for the constructed family

The assertions of Theorem `fuelv4:theorem` are proved in `FuelNatural.lean` (the natural
realization, its gap and the natural resolvent bound `a⁻¹`), `FuelSpectral.lean` (compact
resolvents and the Sturm comparison), `FuelSimple.lean` (real simple eigenvalues), `FuelEquality.lean`
(equality of spectra and multiplicities), `FuelCommon*.lean` and `FuelHolo.lean` (the pole
decomposition on the common space with a holomorphic regular part) and `FuelResidue.lean` (the
residue norm and its uniform bound). `FuelV4Conclusions` collects them for one profile, and
`fuelv4_theorem_family` proves them for the constructed family.
-/
import ThermoBlowup.FuelHolo

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-- **The conclusions of Theorem `fuelv4:theorem`** for the profile `(a, ν, μ, E, f)`: with
`V = μ - E`, the natural realization `T_ν` on `X_ν = L²(e^{-ax²/(2ν)})` and the common-weight
realization `T_m` on `X = L²(e^{-ax²/2})` of `ν∂² - ax∂ + V`, `F = f`, `h = fm_ν/m`:
both are closed; `T_νF = 0`, every eigenvalue of `T_ν` is real and simple (geometrically, and
without Jordan chain), the kernel is `ℂF`, and every other eigenvalue is `≤ -(2a - μ)`; for
eigenvalues `λ₀ > ⋯ > λ_n`, `λ_n ≤ -2an + μ`; `T_ν` and `T_m` have the same eigenvalues and the
same spectrum, every common eigenvalue is algebraically simple, and `z - T_m` is invertible for
`0 < |z| < 2a - μ`; the natural resolvent is compact, and for `0 < |z| ≤ a/2` it is
`z⁻¹P_F + R_ν(z)` with `‖R_ν(z)‖ ≤ a⁻¹`; on `X` the conclusions of Theorem
`fuelcommonv4:resolvent` hold, the regular part is holomorphic on `|z| < 2a - μ`, the resolvent is
compact; the residue is `P_fg = (⟨h, g⟩/⟨h, F⟩)F` with `⟨h, F⟩ = ∫f²m_ν`,
`‖P_f‖ = ‖h‖‖F‖/|⟨h, F⟩|` and `‖P_f‖ ≤ C₁`. -/
def FuelV4Conclusions (a ν μ KE : ℝ) (E f f₁ f₂ : ℝ → ℝ) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν ≤ 1) (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x) (hEK : ∀ x, E x ≤ KE)
    (h : ClassicalNeumann f f₁ f₂) (C₁ : ℝ) : Prop :=
  let hb : 0 < a / ν := div_pos ha (by linarith)
  let V : ℝ → ℝ := fun x => μ - E x
  let hV : Measurable V := measurable_const.sub hEc.measurable
  let T := fuelOp hb ν V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
  let Tm := commonOp ha hν1 hν2 V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)
  let F : ouDomain hb := ⟨h.toH hb, h.mem_ouDomain hb⟩
  let Fm : ouDomain ha := ⟨h.toH ha, h.mem_ouDomain ha⟩
  let hvec := nullH ha hν1 hν2 h
  -- closedness
  (∀ (u : ℕ → ouDomain hb) (x y : Lp ℂ 2 (ouMeasure (a / ν))),
      Tendsto (fun k => (u k : Lp ℂ 2 (ouMeasure (a / ν)))) atTop (𝓝 x) →
      Tendsto (fun k => T (u k)) atTop (𝓝 y) → ∃ hx : x ∈ ouDomain hb, T ⟨x, hx⟩ = y) ∧
  (∀ (u : ℕ → ouDomain ha) (x y : Lp ℂ 2 (ouMeasure a)),
      Tendsto (fun k => (u k : Lp ℂ 2 (ouMeasure a))) atTop (𝓝 x) →
      Tendsto (fun k => Tm (u k)) atTop (𝓝 y) → ∃ hx : x ∈ ouDomain ha, Tm ⟨x, hx⟩ = y) ∧
  -- the natural eigenvalues
  T F = 0 ∧
  (∀ (u : ouDomain hb), (u : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0 → ∀ l : ℂ,
      T u = l • (u : Lp ℂ 2 (ouMeasure (a / ν))) →
      l.im = 0 ∧ (l = 0 → ∃ c : ℂ, (u : Lp ℂ 2 (ouMeasure (a / ν))) =
          c • (F : Lp ℂ 2 (ouMeasure (a / ν)))) ∧ (l ≠ 0 → l.re ≤ -(2 * a - μ)) ∧
        (∀ v : ouDomain hb, T v = l • (v : Lp ℂ 2 (ouMeasure (a / ν))) →
          ∃ c : ℂ, (v : Lp ℂ 2 (ouMeasure (a / ν))) = c • (u : Lp ℂ 2 (ouMeasure (a / ν)))) ∧
        ∀ w : ouDomain hb, T w - l • (w : Lp ℂ 2 (ouMeasure (a / ν))) ≠
          (u : Lp ℂ 2 (ouMeasure (a / ν)))) ∧
  -- the Sturm comparison
  (∀ (n : ℕ) (u : Fin (n + 1) → ouDomain hb),
      (∀ j, (u j : Lp ℂ 2 (ouMeasure (a / ν))) ≠ 0) → ∀ l : Fin (n + 1) → ℝ, StrictAnti l →
      (∀ j, T (u j) = (l j : ℂ) • (u j : Lp ℂ 2 (ouMeasure (a / ν)))) →
      l (Fin.last n) ≤ -(2 * a * n - μ)) ∧
  -- the same spectrum and multiplicities, no pole in `0 < |z| < 2a - μ`
  SpectraConclusions ha hν1 hν2 hb V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) μ ∧
  -- the natural resolvent
  (∃ Hn : FuelHyp hb ν V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) μ F,
    (∀ (z : ℂ) (hz : z ≠ 0) (hκ : 0 < z.re + 2 * ν * (a / ν) - μ),
      IsCompactOperator (Hn.resolvent z hz hκ)) ∧
    ∀ (z : ℂ) (hz : z ≠ 0), ‖z‖ ≤ a / 2 → ∃ hκ : 0 < z.re + 2 * ν * (a / ν) - μ,
      Hn.resolvent z hz hκ = z⁻¹ • fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν))) +
          (Hn.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ _ -
            fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν)))) ∧
        ‖(Hn.resolvent z hz hκ).comp (ContinuousLinearMap.id ℂ _ -
            fuelProj (F : Lp ℂ 2 (ouMeasure (a / ν))))‖ ≤ a⁻¹) ∧
  -- the common space
  (∃ Hc : CommonHyp ha hν1 hν2 V hV (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK) μ Fm hvec,
    Hc.Conclusions ∧ Hc.HoloRegular (2 * a - μ) ∧
    ∀ (z : ℂ) (hz : -(a / 16) ≤ z.re),
      IsCompactOperator (z⁻¹ • commonProj hvec (Fm : Lp ℂ 2 (ouMeasure a)) + Hc.regRes z hz)) ∧
  -- the residue
  (∀ g, commonProj hvec (Fm : Lp ℂ 2 (ouMeasure a)) g =
    (inner ℂ hvec g / inner ℂ hvec (Fm : Lp ℂ 2 (ouMeasure a))) • (Fm : Lp ℂ 2 (ouMeasure a))) ∧
  inner ℂ hvec (Fm : Lp ℂ 2 (ouMeasure a)) =
    ((∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) : ℝ) : ℂ) ∧
  ‖commonProj hvec (Fm : Lp ℂ 2 (ouMeasure a))‖ =
    ‖hvec‖ * ‖(Fm : Lp ℂ 2 (ouMeasure a))‖ / ‖inner ℂ hvec (Fm : Lp ℂ 2 (ouMeasure a))‖ ∧
  ‖commonProj hvec (Fm : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁

/-- **Theorem `fuelv4:theorem` for a profile**: a positive classical Neumann solution of
`νf'' - axf' + (μ - E)f = 0` (`ν ∈ [1/2, 1]`, `0 ≤ μ ≤ a/20`, `E` continuous with `0 ≤ E ≤ K_E`,
`C_h ≤ 2`) whose residue has norm at most `C₁` satisfies all conclusions of the theorem. -/
theorem fuelv4_profile_stated {a ν μ KE C₁ : ℝ} {E f f₁ f₂ : ℝ → ℝ} (ha : 0 < a)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hEc : Continuous E) (hE0 : ∀ x, 0 ≤ E x)
    (hEK : ∀ x, E x ≤ KE) (h : ClassicalNeumann f f₁ f₂)
    (hode : ∀ x, 0 < x → ν * f₂ x - a * x * f₁ x + (μ - E x) * f x = 0)
    (hpos : ∀ x, 0 < x → 0 < f x) (hC : constraintConst a (nullFun a ν f) ≤ 2) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ a / 20)
    (hP : ‖commonProj (nullH ha hν1 hν2 h) (h.toH ha)‖ ≤ C₁) :
    FuelV4Conclusions a ν μ KE E f f₁ f₂ ha hν1 hν2 hEc hE0 hEK h C₁ := by
  have hν0 : 0 < ν := by linarith
  have hb : 0 < a / ν := div_pos ha hν0
  have hνb : ν * (a / ν) = a := by field_simp
  have hνb2 : 2 * ν * (a / ν) = 2 * a := by field_simp
  have Hn := fuelHyp_of_profile ha hν0 hμ0 (by linarith) hEc.measurable hE0 hEK h hode hpos
  have Hc := commonHyp_of_profile ha hν1 hν2 hEc.measurable hE0 hEK h hode hμ
    (fun x hx => hpos x hx) hC
  refine ⟨fun u x y hu hT => Hn.closed hu hT, fun u x y hu hT => commonOp_closed hu hT,
    Hn.hF, ?_, ?_, ?_, ?_, ⟨Hc, Hc.conclusions, common_holomorphic_regular Hn
      (continuous_const.sub hEc) Hc, fun z hz => Hc.isCompactOperator_resolvent z hz⟩,
    fun g => commonProj_apply _ _ g, inner_nullH_toH ha hν1 hν2 h, ?_, hP⟩
  · intro u hu l hl
    have h1 := fuelOp_eigen (hb := hb) Hn.hν.le Hn.hVμ Hn.hgap _ Hn.hF Hn.hF0 u hu l hl
    rw [hνb2] at h1
    obtain ⟨-, h2, h3⟩ := Hn.eigen_real_simple l u hu hl
    exact ⟨h1.1, h1.2.1, h1.2.2, h2, h3⟩
  · intro n u hu l hanti hl
    have h1 := fuelOp_sturm_ordered (hb := hb) Hn.hν.le Hn.hVμ n u hu l hanti hl
    have e : 2 * ν * (a / ν) * (n : ℝ) = 2 * a * n := by rw [hνb2]
    rw [e] at h1
    exact h1
  · exact Hn.spectraConclusions (continuous_const.sub hEc)
  · refine ⟨Hn, fun z hz hκ => Hn.isCompactOperator_resolvent z hz hκ, fun z hz hzs => ?_⟩
    obtain ⟨hκ, hd, hn⟩ := Hn.natural_resolvent (by rw [hνb]; linarith) z hz (by rw [hνb]; exact hzs)
    rw [hνb] at hn
    exact ⟨hκ, hd, hn⟩
  · have hin := inner_nullH_toH ha hν1 hν2 h
    have hJ := integral_f_sq_pos ha hν1 h hpos
    have hh0 : nullH ha hν1 hν2 h ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hin
      have : ((∫ x in Ioi 0, ouW (a / ν) x * (f x * f x) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hJ.ne'
      exact this hin.symm
    exact norm_commonProj _ _ hh0

variable {K K' : ℝ → ℝ → ℝ}

/-- **Theorem `fuelv4:theorem`, as stated, for the constructed family**: for every sufficiently
large `β`, uniformly in `ν ∈ [1/2, 1]`, the fuel profile at the matching zero satisfies all
conclusions of the theorem (`FuelV4Conclusions`) with the uniform residue bound `C₁ = √(12N)`. -/
theorem fuelv4_theorem_family (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1)
        (hEc : Continuous (profE K K' β ν (mZero K K' β ν)))
        (KE : ℝ) (hEK : ∀ x, profE K K' β ν (mZero K K' β ν) x ≤ KE)
        (hcn : ClassicalNeumann (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν))),
        constraintConst (mZero K K' β ν).2.2.2.1
          (nullFun (mZero K K' β ν).2.2.2.1 ν (asmF K K' β ν (mZero K K' β ν))) ≤ 2 ∧
        0 ≤ mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ≤ (mZero K K' β ν).2.2.2.1 / 20 ∧
        FuelV4Conclusions (mZero K K' β ν).2.2.2.1 ν
          (mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1) KE
          (profE K K' β ν (mZero K K' β ν)) (asmF K K' β ν (mZero K K' β ν))
          (asmF' K K' β ν (mZero K K' β ν)) (profF2 K K' β ν (mZero K K' β ν)) ha hν.1 hν.2 hEc
          (profE_nonneg K K' β ν _) hEK hcn (√(12 * resN)) := by
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hA⟩ := asm_facts hF
  obtain ⟨Cf, -, βF, hFa⟩ := Fa_family hF
  obtain ⟨βe, -, henv⟩ := core_envelope_family hF
  obtain ⟨βr, hr⟩ := react_sup_family hF
  obtain ⟨βI, hI⟩ := input_facts hF
  obtain ⟨βN, hN⟩ := mZero_neumann hF
  obtain ⟨-, -, βc, hc⟩ := core_family hF
  obtain ⟨βR, hR⟩ := residue_family hF
  refine ⟨max (max (max βZ βA) (max βF βe)) (max (max βr βI) (max (max βN βR) (max βc 16400))),
    ?_⟩
  intro β hβ ν hν
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβZ, hβA⟩, hβF, hβe⟩, ⟨hβr, hβI⟩, ⟨hβN, hβR⟩, hβc, hβ16⟩ := hβ
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hν
  obtain ⟨ha, hEc, KE, hEK, hcn, hode, hpos, hμ0, hμ20⟩ :=
    profile_data_at hν (hA β hβA ν hν _ hy hy0) (hI β hβI ν hν) hy hβ16
      (fun x hx => ((henv β hβe ν hν).2 x hx).2) (fun x hx => ((hFa β hβF ν hν).1 x hx).1)
      (hr β hβr ν hν) (hN β hβN ν hν).1
  have hC := hc β hβc ν hν
  exact ⟨ha, hEc, KE, hEK, hcn, hC, hμ0.le, hμ20,
    fuelv4_profile_stated ha hν.1 hν.2 hEc (profE_nonneg K K' β ν _) hEK hcn hode
      (fun x hx => hpos x hx.le) hC hμ0.le hμ20 (hR β hβR ν hν ha hcn)⟩

end ThermoBlowup
