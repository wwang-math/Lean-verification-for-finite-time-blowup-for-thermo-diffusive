/-
Copyright (c) 2026. All rights reserved.

# The scalar burning energy on the fixed low circle (Lemma `burnlowv4:scalar`, `burnlowv4:Eenergy`)

The common fuel operator `T = ν𝒜₁ + (1 - ν)aD + M_V`, `V = μ - E`, has the real form
`Re⟨u, -Tu⟩ = νD(u) + (1 - ν)(a²/2)‖xu‖² + ∫E|û|²m - ((1 - ν)a/2 + μ)‖u‖²` on its domain
(`commonOp_realform_integral`), and so has its adjoint (`adjoint_mem_ouDomain`, `adjoint_form`).
Hence for `(z - T)u = g`: `νD(u) + ‖√Eu‖² ≤ Re⟨u, g⟩ + (|Re z| + (1 - ν)a/2 + μ)‖u‖²`
(`fuel_energy_le`). On the circle `|z| = ρa`, with `‖Φ_z‖ ≤ C/a`, this gives for the constructed
family (`burnlowv4_energy_family`): `‖√EΦ_z‖ ≤ Ca^{-1/2}`, `‖Φ_z√E‖ = ‖√EΦ_z*‖ ≤ Ca^{-1/2}`,
`‖√EΦ_z√E‖ ≤ C` and `‖∂_xΦ_z√E‖ ≤ C` (equation `burnlowv4:Eenergy`).
-/
import ThermoBlowup.PocketKernels

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup

/-- The multiplier `√E` of a coupled profile. -/
noncomputable def CoupledProfile.SE (P : CoupledProfile) : Mult :=
  ⟨fun x => Real.sqrt (P.E x), Real.continuous_sqrt.measurable.comp P.hE, Real.sqrt P.KE,
    Real.sqrt_nonneg _, fun x => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (P.hEb x)⟩

section FuelEnergy

variable {a : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- `‖M_fv‖² = ∫f²|v̂|²m` on the form domain. -/
lemma norm_sq_mulOp_ouRep (ha : 0 < a) {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, |f x| ≤ K) {v : 𝓗} (hv : v ∈ formDomain ha) :
    ‖(mulOp f hf hK0 hK v : 𝓗)‖ ^ 2 = ∫ x, f x ^ 2 * ‖ouRep ha v x‖ ^ 2 ∂(ouMeasure a) := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae f hf hK0 hK v, (ouRep_spec ha hv).2.1] with x h1 h2
  rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- **The weighted fuel energy**: if `Re⟨u, -Tu⟩ ≤ B` for the common fuel operator
`T = ν𝒜₁ + (1 - ν)aD + M_V`, then `νD(u) + ∫(μ - V)|û|²m ≤ B + ((1 - ν)a/2 + μ)‖u‖²`. -/
theorem fuel_energy_le (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {V : ℝ → ℝ}
    (hV : Measurable V) {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, |V x| ≤ K) (μ : ℝ) (u : ouDomain ha)
    {B : ℝ} (hB : (inner ℂ (u : 𝓗) (-(commonOp ha hν1 hν2 V hV hK0 hK u))).re ≤ B) :
    ν * formNormSq ha (u : 𝓗) +
        ∫ x, (μ - V x) * ‖ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) ≤
      B + ((1 - ν) * a / 2 + μ) * ‖(u : 𝓗)‖ ^ 2 := by
  have hf := commonOp_realform_integral ha hν1 hν2 hV hK0 hK μ u
  have h1 := (ouRepD_L2 ha u).2
  have h3 := norm_sq_eq_integral_ouRep ha (mem_formDomain_of_ouDomain ha u)
  have hx0 : 0 ≤ ∫ x : ℝ, ‖(x : ℂ) * ouRep ha (u : 𝓗) x‖ ^ 2 ∂(ouMeasure a) :=
    integral_nonneg fun x => sq_nonneg _
  have hc : 0 ≤ (1 - ν) * a ^ 2 / 2 := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  rw [h1] at hf
  rw [← h3] at hf
  nlinarith [mul_nonneg hc hx0]

/-- The resolvent bound for the energy: for `z • u - Tu = g`,
`Re⟨u, -Tu⟩ ≤ Re⟨u, g⟩ + |Re z|‖u‖²`. -/
lemma re_inner_neg_le_of_resolvent' {T : 𝓗} {u g : 𝓗} {z : ℂ} (h : z • u - T = g) :
    (inner ℂ u (-T)).re ≤ (inner ℂ u g).re + |z.re| * ‖u‖ ^ 2 := by
  have huu : inner ℂ u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have e : inner ℂ u (-T) = inner ℂ u g - z * ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [← h, inner_neg_right, inner_sub_right, inner_smul_right, huu]; ring
  rw [e, Complex.sub_re, Complex.re_mul_ofReal]
  have h2 : -(z.re * ‖u‖ ^ 2) ≤ |z.re| * ‖u‖ ^ 2 := by
    have := neg_abs_le z.re
    nlinarith [sq_nonneg ‖u‖]
  linarith

/-- The resolvent bound for the energy: for `z • u - Tu = g`, `Re⟨u, -Tu⟩ ≤ ‖u‖‖g‖ + |Re z|‖u‖²`. -/
lemma re_inner_neg_le_of_resolvent {T : 𝓗} {u g : 𝓗} {z : ℂ} (h : z • u - T = g) :
    (inner ℂ u (-T)).re ≤ ‖u‖ * ‖g‖ + |z.re| * ‖u‖ ^ 2 := by
  have h1 : (inner ℂ u g).re ≤ ‖u‖ * ‖g‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  linarith [re_inner_neg_le_of_resolvent' h]

/-- The adjoint bound for the energy: if `⟨w, -Tw⟩ = -⟨z̄w - g, w⟩`, then
`Re⟨w, -Tw⟩ ≤ ‖w‖‖g‖ + |Re z|‖w‖²`. -/
lemma re_inner_neg_le_of_adjoint {T : 𝓗} {w g : 𝓗} {z : ℂ}
    (h : inner ℂ w (-T) = -inner ℂ (conj z • w - g) w) :
    (inner ℂ w (-T)).re ≤ ‖w‖ * ‖g‖ + |z.re| * ‖w‖ ^ 2 := by
  have hww : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have e : inner ℂ w (-T) = inner ℂ g w - z * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [h, inner_sub_left, inner_smul_left, Complex.conj_conj, hww]; ring
  rw [e, Complex.sub_re, Complex.re_mul_ofReal]
  have h1 : (inner ℂ g w).re ≤ ‖w‖ * ‖g‖ := by
    rw [mul_comm]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 : -(z.re * ‖w‖ ^ 2) ≤ |z.re| * ‖w‖ ^ 2 := by
    have := neg_abs_le z.re
    nlinarith [sq_nonneg ‖w‖]
  linarith

end FuelEnergy

section BurnLowEnergy

variable {K K' : ℝ → ℝ → ℝ}

/-- `X² ≤ Xh + Kh²` gives `X ≤ (1 + K)h` for `X, h, K ≥ 0`. -/
lemma le_of_sq_le_mul_add {X h K : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h) (hK : 0 ≤ K)
    (H : X ^ 2 ≤ X * h + K * h ^ 2) : X ≤ (1 + K) * h := by
  by_cases hXh : X ≤ h
  · nlinarith
  · push_neg at hXh
    have h1 : K * h ^ 2 ≤ K * (X * h) := by
      apply mul_le_mul_of_nonneg_left _ hK
      nlinarith
    have hX0 : 0 < X := lt_of_le_of_lt hh hXh
    nlinarith

/-- The energy arithmetic: `X² ≤ ng + (ρ + 5/4)an²` with `n ≤ c₁g/(ρa)` gives
`X ≤ √K₁ g/√a`, `K₁ = c₁/ρ + (ρ + 5/4)(c₁/ρ)²`. -/
lemma energy_arith {a ρ c₁ X n g : ℝ} (ha : 1 ≤ a) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hX0 : 0 ≤ X)
    (hn0 : 0 ≤ n) (hg : 0 ≤ g) (hn : n ≤ c₁ / (ρ * a) * g)
    (hX : X ^ 2 ≤ n * g + (ρ + 5 / 4) * a * n ^ 2) :
    X ≤ Real.sqrt (c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2) / Real.sqrt a * g := by
  have ha0 : 0 < a := by linarith
  have h1 : n * g ≤ c₁ / (ρ * a) * g * g := mul_le_mul_of_nonneg_right hn hg
  have h2 : n ^ 2 ≤ (c₁ / (ρ * a) * g) ^ 2 := pow_le_pow_left₀ hn0 hn 2
  have h3 : X ^ 2 ≤ (c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2) / a * g ^ 2 := by
    have e1 : c₁ / (ρ * a) * g * g + (ρ + 5 / 4) * a * (c₁ / (ρ * a) * g) ^ 2 =
        (c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2) / a * g ^ 2 := by
      field_simp
    have h4 : (ρ + 5 / 4) * a * n ^ 2 ≤ (ρ + 5 / 4) * a * (c₁ / (ρ * a) * g) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hK0 : 0 ≤ c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2 := by positivity
  have h5 : X ≤ Real.sqrt ((c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2) / a * g ^ 2) := by
    rw [show X = Real.sqrt (X ^ 2) by rw [Real.sqrt_sq hX0]]
    exact Real.sqrt_le_sqrt h3
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hg, Real.sqrt_div' _ ha0.le] at h5
  exact h5

set_option maxHeartbeats 8000000 in
/-- **Lemma `burnlowv4:scalar`, equation `burnlowv4:Eenergy`, for the constructed family**: for
fixed `ν ∈ [1/2, 1)` and `0 < ρ ≤ 1/32` there is `C` such that for all large `β`, with the coupled
profile and the fuel resolvent `Φ`, uniformly on the circle `Γ_ρ = {|z| = ρa}`:
`‖√EΦ_z‖ ≤ Ca^{-1/2}`, `‖Φ_z√E‖ ≤ Ca^{-1/2}`, `‖√EΦ_z√E‖ ≤ C` and the physical derivative
`‖∂_xΦ_z√Eh‖_X ≤ C‖h‖_X` (the form norm `∫m|(Φ_z√Eh)'|² = D(Φ_z√Eh)`). The adjoint estimate uses
the real form of `T*`, which is that of `T` (`adjoint_mem_ouDomain`, `adjoint_form`). -/
theorem burnlowv4_energy_family (hF : ColdFamily K K') {ν ρ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          ‖((P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))).comp (Φ z)‖ ≤
            C / Real.sqrt (mZero K K' β ν).2.2.2.1 ∧
          ‖(Φ z).comp (P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
            C / Real.sqrt (mZero K K' β ν).2.2.2.1 ∧
          ‖((P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))).comp ((Φ z).comp
                (P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))‖ ≤ C ∧
          ∀ h, Φ z (P.SE.op h) ∈ formDomain ha ∧
            formNormSq ha (Φ z (P.SE.op h)) ≤ C ^ 2 * ‖h‖ ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ :=
    lowAnnulus_facts (ρ := 1) (B := 3 / 2) (by norm_num) le_rfl le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₅, hamu⟩ := family_a_mu_large hF 1 hμ₀
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = C₁ + 12 * (1 + C₁) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = c₁ / ρ + (ρ + 5 / 4) * (c₁ / ρ) ^ 2 := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = (ρ + 5 / 4) * K₁ := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨C, hCd⟩ : ∃ C : ℝ, C = Real.sqrt K₁ + (1 + K₂) + Real.sqrt (2 * (1 + 2 * K₂)) :=
    ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  have hCa : Real.sqrt K₁ ≤ C := by
    rw [hCd]; have := Real.sqrt_nonneg (2 * (1 + 2 * K₂)); linarith
  have hCb : 1 + K₂ ≤ C := by
    rw [hCd]; have := Real.sqrt_nonneg K₁; have := Real.sqrt_nonneg (2 * (1 + 2 * K₂)); linarith
  have hCc : Real.sqrt (2 * (1 + 2 * K₂)) ≤ C := by
    rw [hCd]; have := Real.sqrt_nonneg K₁; linarith
  refine ⟨C, hC0, max (max β₁ β₃) β₅, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨hβ₁, hβ₃⟩, hβ₅⟩ := hβ
  obtain ⟨ha, Pr, Γ, Φ, -, hPE, hPμ, hPμ0, hPF, -, -, -, HΓ, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨ha1, -, -⟩ := hamu β hβ₅ ν hνI
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show Pr.μ - Pr.E x = _
    rw [hPE, hPμ]
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hμ1 : Pr.μ ≤ 1 := hPμ0.2.trans hμ₀1
  have hμ0 : 0 ≤ Pr.μ := hPμ0.1
  -- the weighted energy, `∫(μ - V)|û|² = ‖√Eu‖²`
  have hSE : ∀ v : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), v ∈ formDomain ha →
      ∫ x, (Pr.μ - Pr.Vm.f x) * ‖ouRep ha v x‖ ^ 2 ∂(ouMeasure (mZero K K' β ν).2.2.2.1) =
        ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) v‖ ^ 2 := by
    intro v hv
    rw [show ((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) v =
        mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound v from rfl,
      norm_sq_mulOp_ouRep ha Pr.SE.meas Pr.SE.K0 Pr.SE.bound hv]
    congr 1; funext x
    show (Pr.μ - (Pr.μ - Pr.E x)) * _ = Real.sqrt (Pr.E x) ^ 2 * _
    rw [Real.sq_sqrt (Pr.hE0 x)]; ring
  have hSEadj : ContinuousLinearMap.adjoint ((Pr.SE.op : Lp ℂ 2 (ouMeasure
      (mZero K K' β ν).2.2.2.1) →L[ℂ] Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) =
      (Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) :=
    adjoint_mulOp' Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound
  have hD0 : ∀ v : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1), 0 ≤ formNormSq ha v := by
    intro v; unfold formNormSq
    exact tsum_nonneg fun n => by have := ha.le; positivity
  refine ⟨ha, Pr, Φ, hPE, hPμ, hPF, HΦ, fun z hz => ?_⟩
  -- the point `z` of the circle
  have hzpos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzre : |z.re| ≤ ρ * (mZero K K' β ν).2.2.2.1 := (Complex.abs_re_le_norm z).trans hz.le
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by
    have := (abs_le.mp hzre).1
    have : ρ * (mZero K K' β ν).2.2.2.1 ≤ (mZero K K' β ν).2.2.2.1 / 32 := by nlinarith
    linarith
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz16 hz0
  have hΦn : ‖Φ z‖ ≤ c₁ / (ρ * (mZero K K' β ν).2.2.2.1) := by
    refine (fuel_opNorm_le H Pr.Vm hVm HΦ hzΦ hz0 hz16).trans ?_
    rw [hz, hc₁]
    exact div_le_div_of_nonneg_right (add_le_add hPf' (mul_le_mul_of_nonneg_left hr
      (by norm_num))) (by positivity)
  have hcz : |z.re| + ((1 - ν) * (mZero K K' β ν).2.2.2.1 / 2 + Pr.μ) ≤
      (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 := by
    have : (1 - ν) * (mZero K K' β ν).2.2.2.1 / 2 ≤ (mZero K K' β ν).2.2.2.1 / 4 := by
      nlinarith
    nlinarith
  -- the energy of a solution with right side `g`
  have henergy : ∀ (u : ouDomain ha) (B : ℝ),
      (inner ℂ (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (-(commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u))).re ≤ B →
      ν * formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) +
        ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) u‖ ^ 2 ≤
        B + ((1 - ν) * (mZero K K' β ν).2.2.2.1 / 2 + Pr.μ) *
          ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ^ 2 := by
    intro u B hB
    have h := fuel_energy_le ha hν1 hν2.le Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound Pr.μ u hB
    rw [hSE _ (mem_formDomain_of_ouDomain ha u)] at h
    exact h
  -- (E1) `‖√EΦ_z‖ ≤ √K₁/√a`
  have hE1 : ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))).comp (Φ z)‖ ≤
      Real.sqrt K₁ / Real.sqrt (mZero K K' β ν).2.2.2.1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    set u : ouDomain ha := ⟨Φ z g, HΦ.mem z hzΦ g⟩ with hud
    have hres : z • (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
        commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = g :=
      HΦ.right z hzΦ g
    have hB := re_inner_neg_le_of_resolvent hres
    have hE := henergy u _ hB
    have hun : ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
        c₁ / (ρ * (mZero K K' β ν).2.2.2.1) * ‖g‖ :=
      ((Φ z).le_opNorm g).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg _))
    have hX : ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) u‖ ^ 2 ≤
        ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ * ‖g‖ +
          (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 *
            ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ^ 2 := by
      have h1 := hD0 (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
      have h2 := mul_le_mul_of_nonneg_right hcz
        (sq_nonneg ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖)
      nlinarith
    have := energy_arith ha1 hρ0 hc₁0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg g) hun hX
    rw [← hK₁] at this
    simpa using this
  -- (E2) `‖Φ_z√E‖ ≤ √K₁/√a`, through the adjoint
  have hE2 : ‖(Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      Real.sqrt K₁ / Real.sqrt (mZero K K' β ν).2.2.2.1 := by
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint, ContinuousLinearMap.adjoint_comp,
      hSEadj]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
    set w := ContinuousLinearMap.adjoint (Φ z) g with hwd
    have hrel : ∀ u : ouDomain ha, inner ℂ (commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0
        Pr.Vm.bound u) w = inner ℂ (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
          (conj z • w - g) := by
      intro u
      have hl := HΦ.left z hzΦ u
      have h1 : inner ℂ (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) g =
          inner ℂ (z • (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
            commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u) w := by
        rw [hwd, ContinuousLinearMap.adjoint_inner_right]
        exact congrArg (fun v => inner ℂ v g) hl.symm
      rw [inner_sub_left, inner_smul_left] at h1
      rw [inner_sub_right, inner_smul_right]
      linear_combination h1
    have hw := adjoint_mem_ouDomain (ha := ha) (hν1 := hν1) (hν2 := hν2.le) (V := Pr.Vm.f)
      (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel
    have hform := adjoint_form (ha := ha) (hν1 := hν1) (hν2 := hν2.le) (V := Pr.Vm.f)
      (hV := Pr.Vm.meas) (hK0 := Pr.Vm.K0) (hK := Pr.Vm.bound) w (conj z • w - g) hrel hw
    have hB := re_inner_neg_le_of_adjoint hform
    have hE := henergy ⟨w, hw⟩ _ hB
    have hwn : ‖w‖ ≤ c₁ / (ρ * (mZero K K' β ν).2.2.2.1) * ‖g‖ := by
      refine ((ContinuousLinearMap.adjoint (Φ z)).le_opNorm g).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right hΦn (norm_nonneg _)
    have hX : ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) w‖ ^ 2 ≤
        ‖w‖ * ‖g‖ + (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 * ‖w‖ ^ 2 := by
      have h1 := hD0 w
      have h2 := mul_le_mul_of_nonneg_right hcz (sq_nonneg ‖w‖)
      have hE' : ν * formNormSq ha w +
          ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) w‖ ^ 2 ≤
          ‖w‖ * ‖g‖ + |z.re| * ‖w‖ ^ 2 +
            ((1 - ν) * (mZero K K' β ν).2.2.2.1 / 2 + Pr.μ) * ‖w‖ ^ 2 := hE
      nlinarith
    have := energy_arith ha1 hρ0 hc₁0 (norm_nonneg _) (norm_nonneg _) (norm_nonneg g) hwn hX
    rw [← hK₁] at this
    simpa [ContinuousLinearMap.comp_apply] using this
  -- (E3) `‖√EΦ_z√E‖ ≤ 1 + K₂` and the derivative
  have hE3 : ∀ h, Φ z (Pr.SE.op h) ∈ formDomain ha ∧
      ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) (Φ z (Pr.SE.op h))‖ ≤ (1 + K₂) * ‖h‖ ∧
      formNormSq ha (Φ z (Pr.SE.op h)) ≤ 2 * (1 + 2 * K₂) * ‖h‖ ^ 2 := by
    intro h
    set u : ouDomain ha := ⟨Φ z (Pr.SE.op h), HΦ.mem z hzΦ _⟩ with hud
    have hres : z • (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
        commonOp ha hν1 hν2.le Pr.Vm.f Pr.Vm.meas Pr.Vm.K0 Pr.Vm.bound u = Pr.SE.op h :=
      HΦ.right z hzΦ _
    have hB := re_inner_neg_le_of_resolvent' hres
    have hsym : inner ℂ (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        ((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h) =
        inner ℂ ((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) u) h :=
      inner_mulOp Pr.SE.f Pr.SE.meas Pr.SE.K0 Pr.SE.bound _ _
    set X := ‖((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) u‖ with hXd
    have hre : (inner ℂ (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        ((Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) h)).re ≤ X * ‖h‖ := by
      rw [hsym]; exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hE := henergy u _ (hB.trans (add_le_add hre le_rfl))
    have hun : ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
        Real.sqrt K₁ / Real.sqrt (mZero K K' β ν).2.2.2.1 * ‖h‖ := by
      have := ((Φ z).comp (Pr.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))).le_opNorm h
      exact this.trans (mul_le_mul_of_nonneg_right hE2 (norm_nonneg _))
    have hsa : 0 < Real.sqrt (mZero K K' β ν).2.2.2.1 := Real.sqrt_pos.mpr ha
    have hcu : (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 *
        ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ^ 2 ≤ K₂ * ‖h‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hun 2
      have e : (Real.sqrt K₁ / Real.sqrt (mZero K K' β ν).2.2.2.1 * ‖h‖) ^ 2 =
          K₁ / (mZero K K' β ν).2.2.2.1 * ‖h‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_pow, mul_pow, Real.sq_sqrt hK₁0, Real.sq_sqrt ha.le]
        ring
      rw [e] at h1
      calc (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 *
            ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ^ 2
          ≤ (ρ + 5 / 4) * (mZero K K' β ν).2.2.2.1 *
              (K₁ / (mZero K K' β ν).2.2.2.1 * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = K₂ * ‖h‖ ^ 2 := by rw [hK₂]; field_simp
    have hD := hD0 (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
    have h2 := mul_le_mul_of_nonneg_right hcz
      (sq_nonneg ‖(u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖)
    have hsum : ν * formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) + X ^ 2 ≤
        X * ‖h‖ + K₂ * ‖h‖ ^ 2 := by nlinarith
    have hX : X ≤ (1 + K₂) * ‖h‖ :=
      le_of_sq_le_mul_add (norm_nonneg _) (norm_nonneg _) hK₂0 (by nlinarith)
    refine ⟨mem_formDomain_of_ouDomain ha u, hX, ?_⟩
    have h3 : ν * formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≤
        (1 + 2 * K₂) * ‖h‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hX (norm_nonneg h)
      nlinarith [sq_nonneg X]
    have h4 : formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≤
        2 * (ν * formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) := by
      nlinarith
    show formNormSq ha (u : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≤ _
    nlinarith
  refine ⟨hE1.trans ?_, hE2.trans ?_, ?_, fun h => ⟨(hE3 h).1, (hE3 h).2.2.trans ?_⟩⟩
  · exact div_le_div_of_nonneg_right hCa (Real.sqrt_nonneg _)
  · exact div_le_div_of_nonneg_right hCa (Real.sqrt_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun h => ?_
    simp only [ContinuousLinearMap.comp_apply]
    exact (hE3 h).2.1.trans (mul_le_mul_of_nonneg_right hCb (norm_nonneg _))
  · have h1 : 2 * (1 + 2 * K₂) ≤ C ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hCc 2
      rwa [Real.sq_sqrt (by positivity)] at this
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end BurnLowEnergy

end ThermoBlowup
