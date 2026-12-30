/-
Copyright (c) 2026. All rights reserved.

# Lemma `fasttransferv4:ordinary` and Theorem `fasttransferv4:theorem`

Completes Section `fasttransferv4:section` (paper lines 8635–8914) unconditionally using
Track I (`InnerCountA7`) and Track S S3–S5 (`SpecChain4`, `SpecChain6`, `SpecChain8`):

* **`fast_ordinary_resolvent_wide`** and **`fasttransferv4_ordinary_family`**
  (Lemma `fasttransferv4:ordinary`, paper lines 8641–8654): for every `ν ∈ [1/2, 1]` and every
  `c_strip > 0`, on `Re z ≥ -c_strip a`, `R = |z| ≥ M a`, whenever `1 - S_z` is invertible,
  `z` lies in the coupled resolvent set and
  `‖(z - 𝓛)⁻¹‖ ≤ C_ord / R + C_ord * Ps² / R² * ‖(1 - S_z)⁻¹‖`,
  with the immediate `R ≥ Ps² / a¹²` (`Ca²⁴ / Ps²`) and `R ≍ Ps²` (`C / Ps²`) consequences;
* **`fasttransferv4_theorem_family`** (Theorem `fasttransferv4:theorem`, paper lines 8694–8726):
  for every fixed `ν` with `1 < ν⁻¹ < 1 + ε_*` (from `InnerCount.innercountv4_theorem`), every
  `0 < c_strip ≤ 1/4` (covering `0 < c_strip ≤ 1/32`), and every fixed `A₀ ≥ 2`, for all
  sufficiently large `β`, the spectrum of `𝓛` in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}` consists of
  a unique eigenvalue `λ_f`, which is real, positive, algebraically simple (rank-one Riesz
  projection `Π_f` on `𝒞_f = {|z / Ps² - Ω₁| = ρ}`, `ρ < Ω₁ / 4`, plus 1D eigenspace and no
  Jordan chain of length 2), satisfies `|λ_f / Ps² - Ω₁| ≤ CN * a^44 / Ps`,
  `sup_{𝒞_f} ‖(z - 𝓛)⁻¹‖ ≤ C / Ps²`, `‖Π_f‖ ≤ C`, and off the disc `|z / Ps² - Ω₁| < ρ` the
  ordinary resolvent satisfies `‖(z - 𝓛)⁻¹‖ ≤ C * a^24 / Ps²` for `|z| ≥ Ps² / a¹²` (and
  `≤ C / |z|` for `|z| ≥ C_ext Ps²`) and the `interresv4:theorem` polynomial bound for
  `A₀ a² ≤ |z| ≤ Ps² / a¹²`.
-/
import ThermoBlowup.SpecChain8
import ThermoBlowup.InnerCountA7
import ThermoBlowup.PocketEigen

open MeasureTheory Set Filter Topology Complex Metric
open scoped Real ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.SpecChain

open SectorGreen SectorGreen.Robin SectorGreen.Native CutIdent AgmonScalar SectorFrame GreenIdent
  SectorRed TransRed TransRedW

private noncomputable abbrev L2R := Lp ℂ 2 (volume : Measure ℝ)

/-! ### Section 0: Profile congruence for coupled resolvents and `‖√r‖` from `gXi` -/

section ProfileHelpers

/-- Two `CoupledProfile`s with the same `E`, `μ`, `F` define the exact same coupled operator,
hence the same `nonEig` set and identical resolvents at every non-eigenvalue. -/
lemma coupled_resolvent_eq_of_profile {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hμ : P₁.μ = P₂.μ) (hF : ∀ x, P₁.F x = P₂.F x)
    {R₁ R₂ : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (H₁ : IsResolventOn (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm
        (P₁.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P₁.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm
        (P₁.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P₁.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R₁)
    (H₂ : IsResolventOn (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm
        (P₂.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P₂.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm
        (P₂.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P₂.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R₂) :
    have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    (nonEig (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0)) =
      nonEig (coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0))) ∧
    (∀ z, z ∈ nonEig (coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0)) → R₁ z = R₂ z) := by
  intro hν0
  have hF' : P₁.F = P₂.F := funext hF
  have hLin : coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν0) (P₁.Rm hν0) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν0) (P₂.Rm hν0) := by
    ext1 w
    exact coupledOp_profile_congr ha hν1 hν2 hν0 hE hF' hμ w
  refine ⟨by rw [hLin], fun z hz => ?_⟩
  rw [hLin] at H₁ hz
  exact isResolventOn_eq_at H₁ H₂ hz

/-- Bound on `‖((Pr.Sr hν0).op : 𝓗 →L[ℂ] 𝓗)‖` directly from the `gXi`-pulled-back bound
`∀ η, |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ M`. -/
lemma norm_sr_op_le_of_gXi (Pr : CoupledProfile) {a ν Ps M : ℝ} (ha : 0 < a) (hν0 : 0 < ν)
    (hPs0 : 0 < Ps) (hM : 0 ≤ M)
    (hb : ∀ η, |(Pr.Sr hν0).f (gXi Ps innerC0 η) / Ps| ≤ M) :
    ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ M * Ps := by
  set U := gaugeU (a := a) (c₀ := innerC0) hPs0
  have hgXi_m : Measurable (gXi Ps innerC0) :=
    (continuous_iff_continuousAt.mpr fun η => (hasDerivAt_gXi hPs0 η).continuousAt).measurable
  have hb' : ∀ η, |(Pr.Sr hν0).f (gXi Ps innerC0 η)| ≤ M * Ps := fun η => by
    have h1 := hb η
    rwa [abs_div, abs_of_pos hPs0, div_le_iff₀ hPs0] at h1
  have hconj : conjU U.symm ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      InnerCount.multOp (fun η => (Pr.Sr hν0).f (gXi Ps innerC0 η))
        ((Pr.Sr hν0).meas.comp hgXi_m) (M * Ps) (by positivity) hb' := by
    rw [conjU_symm_mult ha hPs0 (Pr.Sr hν0)]
    ext1 g; apply Lp.ext
    filter_upwards [InnerCount.multOp_ae ((Pr.Sr hν0).meas.comp hgXi_m) (Pr.Sr hν0).K0
        (fun η => (Pr.Sr hν0).bound (gXi Ps innerC0 η)) g,
      InnerCount.multOp_ae ((Pr.Sr hν0).meas.comp hgXi_m) (by positivity) hb' g] with η h1 h2
    exact h1.trans h2.symm
  have h1 : ‖conjU U.symm ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ M * Ps := by
    rw [hconj]; exact InnerCount.norm_multOp_le _ (by positivity) _
  have h2 : ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) =
      conjU U (conjU U.symm ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) := by
    simp [conjU_symm_conjU]
  rw [h2]
  exact (norm_conjU_le U _).trans h1

end ProfileHelpers

/-! ### Section 1: Lemma `fasttransferv4:ordinary` on an arbitrary strip -/

section FastOrdinaryWide

/-- **Operator-level Lemma `fasttransferv4:ordinary` on an arbitrary strip** `Re z ≥ -c_strip a`,
`‖z‖ ≥ max (16 * c_strip) 10 * a`, for any `ν ∈ [1/2, 1]` and any `CoupledProfile` with `μ ∈ [0, 1]`
and `‖(Pr.Sr hν0).op‖ ≤ s`. -/
theorem fast_ordinary_resolvent_wide (Pr : CoupledProfile) {a ν c_strip s : ℝ}
    (ha : 0 < a) (ha1 : 1 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (_hc0 : 0 ≤ c_strip)
    {Γ Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    {R : ℂ → (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ]
      (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 Pr.Vm)
      (nonEig (commonLin ha hν1 hν2 Pr.Vm)) Φ)
    (HR : IsResolventOn (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))
      (nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm
        (Pr.Cm (lt_of_lt_of_le (by norm_num) hν1)) (Pr.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R)
    (hs : ‖((Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
      Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤ s)
    {z : ℂ} (hzre : -(c_strip * a) ≤ z.re)
    (hzR : max (16 * c_strip) 10 * a ≤ ‖z‖)
    (huS : IsUnit (1 - schurOp (Pr.Sr (lt_of_lt_of_le (by norm_num) hν1)) Pr.ME (Γ z) (Φ z))) :
    have hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
    z ∈ nonEig (ouGenLin ha) ∧
    z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) ∧
    z ∈ nonEig (coupledLin ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
    ‖R z‖ ≤ 176 / ‖z‖ +
      11520 * s ^ 2 * ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ / ‖z‖ ^ 2 := by
  intro hν0
  have h10a : 10 * a ≤ ‖z‖ := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hzR
  have h16ca : 16 * c_strip * a ≤ ‖z‖ :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ha.le) hzR
  have hzpos : 0 < ‖z‖ := by linarith only [h10a, ha]
  have hsec : -(11 / 20 * ‖z‖) ≤ z.re := by linarith only [hzre, h16ca, hzpos]
  have hGood : (thermalData ha).Good z := ⟨hsec, h10a⟩
  have hVμ : ∀ x, Pr.Vm.f x ≤ Pr.μ := fun x => by show Pr.μ - Pr.E x ≤ Pr.μ; linarith [Pr.hE0 x]
  let DF : ScalarData a := {
    ha := ha, ν := ν, hν1 := hν1, hν2 := hν2,
    V := Pr.Vm.f, hV := Pr.Vm.meas, K := Pr.Vm.K, hK0 := Pr.Vm.K0, hK := Pr.Vm.bound,
    μ := Pr.μ, hVμ := hVμ, hμa := by linarith only [hμ1, ha1] }
  have hzΓ : z ∈ nonEig (ouGenLin ha) := fun u hu => by
    apply ScalarData.inj hGood u
    rw [thermal_op ha u]; change z • (u : _) - ouGenLin ha u = 0; rw [hu, sub_self]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2 Pr.Vm) := fun u hu =>
    ScalarData.inj (D := DF) hGood u
      (by change z • (u : _) - commonLin ha hν1 hν2 Pr.Vm u = 0; rw [hu, sub_self])
  have hzL := sector_coupled_nonEig Pr ha hν1 hν2 HΓ HΦ hzΓ hzΦ huS
  refine ⟨hzΓ, hzΦ, hzL, ?_⟩
  obtain ⟨hΦn, hΓn, -, -, -, -⟩ :=
    kOp_point_bound Pr ha ha1 hν1 hν2 hμ0 hμ1 HΓ HΦ hGood hzΓ hzΦ
  have hμz : 3 * Pr.μ ≤ ‖z‖ := by linarith only [hμ1, ha1, h10a]
  have hAK : ∀ x, ‖Γ z (x - Pr.ME.op (Φ z x))‖ ≤ 56 / ‖z‖ * ‖x‖ := fun x => by
    rw [frameOp_eq_kOp Pr ha hν1 hν2 HΓ HΦ hGood hzΓ hzΦ hμ0 hμz x]
    have hB := norm_frameOp_apply_le ha hGood hν1 hν2 hμ0 hμz (Φ z x)
    have hΦx : ‖Φ z x‖ ≤ 16 / ‖z‖ * ‖x‖ :=
      ((Φ z).le_opNorm x).trans (mul_le_mul_of_nonneg_right hΦn (norm_nonneg x))
    calc ‖frameOp ha z hGood.ne_zero ν Pr.μ (Φ z x)‖
        ≤ 7 / 2 * ‖Φ z x‖ := hB
      _ ≤ 7 / 2 * (16 / ‖z‖ * ‖x‖) := mul_le_mul_of_nonneg_left hΦx (by norm_num)
      _ = 56 / ‖z‖ * ‖x‖ := by ring
  have hReq := coupled_eq_elimSol Pr ha hν1 hν2 hν0 HΓ HΦ HR hzΓ hzΦ hzL huS
  rw [hReq]
  set Mz := ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hMz0 : 0 ≤ Mz := norm_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g => ?_
  have hb := elim_bound (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)
    (Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)))
    hΦn hΓn (by positivity) hAK hs le_rfl hν1 hν2 g
  refine hb.trans (le_of_eq ?_)
  field_simp
  ring

/-- Universal constant `C_ord` for Lemma `fasttransferv4:ordinary`. -/
noncomputable def C_ord : ℝ := max 176 (46080 * InnerCount.CwDecay ^ 2)

lemma C_ord_pos : 0 < C_ord := by unfold C_ord; positivity

/-- **Lemma `fasttransferv4:ordinary` (paper lines 8641–8654)** for the constructed family,
covering every `ν ∈ [1/2, 1]` and every strip width `c_strip > 0`:
on `Re z ≥ -c_strip a`, `‖z‖ ≥ max (16 * c_strip) 10 * a`, whenever `1 - S_z` is invertible,
`z` lies in the coupled resolvent set and
`‖R z‖ ≤ C_ord / ‖z‖ + C_ord * Ps² / ‖z‖² * ‖(1 - S_z)⁻¹‖`
(together with the `‖z‖ ≥ Ps² / a¹²` and `‖z‖ ≥ c₀ Ps²` specializations). -/
theorem fasttransferv4_ordinary_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν c_strip : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hcstrip : 0 < c_strip) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Γ Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
        (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        P.μ ∈ Icc (0 : ℝ) 1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ ∧
        IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ ∧
        IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))
          (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1)))) R ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ‖((P.Sr (lt_of_lt_of_le (by norm_num) hν1)).op :
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤ 2 * InnerCount.CwDecay * Ps ∧
        ∀ z : ℂ, -(c_strip * (mZero K K' β ν).2.2.2.1) ≤ z.re →
          max (16 * c_strip) 10 * (mZero K K' β ν).2.2.2.1 ≤ ‖z‖ →
          IsUnit (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1)) P.ME (Γ z) (Φ z)) →
          z ∈ nonEig (ouGenLin ha) ∧
          z ∈ nonEig (commonLin ha hν1 hν2 P.Vm) ∧
          z ∈ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm
            (P.Cm (lt_of_lt_of_le (by norm_num) hν1)) (P.Rm (lt_of_lt_of_le (by norm_num) hν1))) ∧
          ‖R z‖ ≤ C_ord / ‖z‖ + C_ord * Ps ^ 2 / ‖z‖ ^ 2 *
            ‖Ring.inverse (1 - schurOp (P.Sr (lt_of_lt_of_le (by norm_num) hν1))
              P.ME (Γ z) (Φ z))‖ := by
  have hν0 : 0 < ν := by linarith
  have hCw0 : 0 < InnerCount.CwDecay := InnerCount.CwDecay_pos
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2⟩
  obtain ⟨KN, _, hdata⟩ := family_scale_data hF 50 (by norm_num)
  set KZ : ℝ := max KN 2000
  obtain ⟨C, hC0, β₁, hdat⟩ := hdata KZ (le_max_left _ _)
  obtain ⟨β₂, hcp⟩ := coupledProfile_family hF
  obtain ⟨β₃, hmu⟩ := family_a_mu_large hF 1000 one_pos
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 40 (by norm_num : (0 : ℝ) < 1)
  set Bpoly : ℝ := max (max (100 * KZ + 1) (16 * 3 ^ 8 + 16 * |innerC0| + 16))
    (max (8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2) (InnerCount.CqLeft + 1))
  set L₀ : ℝ := max (max L₁ 100) (2 * Real.log (Bpoly + 1) + 10)
  refine ⟨max (max (max β₁ β₂) (max β₃ β₄)) (Real.exp L₀), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, ⟨hβ₃, hβ₄⟩⟩, hβe⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, ha5, _, ha3, hPstar, hrel, _, _, _, hcold⟩ :=
    hdat β hβ₁ ν hνI
  obtain ⟨Pr, hPE, -, hPμ, hPF, -, -, -⟩ := hcp β hβ₂ ν hνI
  obtain ⟨_, hμpos, hμ1⟩ := hmu β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  have ha : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hPμ0 : Pr.μ ∈ Icc (0 : ℝ) 1 := by rw [hPμ]; exact ⟨hμpos.le, hμ1⟩
  obtain ⟨Γ, HΓ, -, -, -⟩ := thermal_resolvent_family ha
  obtain ⟨Φ, HΦ, -, -, -⟩ := fuel_resolvent_family ha hν1 hν2 Pr.Vm
  obtain ⟨R, HR, -, -, -⟩ := coupled_resolvent ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    simp only [hPsd, asmP]; rw [le_antisymm (hmax ξm' hξm') (hmax' ξm hξm)]
  rw [hPs'] at hratio
  have hlogPs_ge : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le Fa.hβ).mpr hβe).trans (Real.log_le_log Fa.hβ hβP)
  have hlogPs100 : 100 ≤ Real.log Ps := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogPs_ge
  have hB_pow_le_Ps : Bpoly * Real.log Ps ^ 40 ≤ Ps := by
    have hBp0 : 0 ≤ Bpoly := by positivity
    have h1 : Bpoly ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (Bpoly + 1) + 10 ≤ Real.log Ps := le_trans (le_max_right _ _) hlogPs_ge
      calc Bpoly ≤ Bpoly + 1 := by linarith
        _ = Real.exp (Real.log (Bpoly + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 40 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs_ge)
    calc Bpoly * Real.log Ps ^ 40
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hPs1 : 1 ≤ Ps := by
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have hlogPs_mono : ∀ k : ℕ, k ≤ 40 → Real.log Ps ^ k ≤ Real.log Ps ^ 40 := fun k hk =>
    pow_le_pow_right₀ (by linarith only [hlogPs100]) hk
  have hPs_big : max (max (100 * KZ * Real.log Ps) (16 * a ^ 8 + 16 * |innerC0| + 16))
      (max (8 * C * a ^ 6) (10 ^ 32 * a ^ 2)) ≤ Ps := by
    have hlp1 : 1 ≤ Real.log Ps := by linarith only [hlogPs100]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · have h1 : 100 * KZ ≤ Bpoly := le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
      have h2 : Real.log Ps ≤ Real.log Ps ^ 40 := by simpa using hlogPs_mono 1 (by norm_num)
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans hB_pow_le_Ps
    · have ha8 : a ^ 8 ≤ 3 ^ 8 * Real.log Ps ^ 8 := by
        calc a ^ 8 ≤ (3 * Real.log Ps) ^ 8 := pow_le_pow_left₀ ha.le ha3 8
          _ = 3 ^ 8 * Real.log Ps ^ 8 := by ring
      have h1 : 16 * 3 ^ 8 + 16 * |innerC0| + 16 ≤ Bpoly := le_trans (le_max_right _ _) (le_max_left _ _)
      have h2 : 1 ≤ Real.log Ps ^ 8 := one_le_pow₀ hlp1
      calc 16 * a ^ 8 + 16 * |innerC0| + 16
          ≤ (16 * 3 ^ 8 + 16 * |innerC0| + 16) * Real.log Ps ^ 8 := by nlinarith only [ha8, h2, abs_nonneg innerC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 8 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha6 : a ^ 6 ≤ 3 ^ 6 * Real.log Ps ^ 6 := by
        calc a ^ 6 ≤ (3 * Real.log Ps) ^ 6 := pow_le_pow_left₀ ha.le ha3 6
          _ = 3 ^ 6 * Real.log Ps ^ 6 := by ring
      have h1 : 8 * C * 3 ^ 6 ≤ Bpoly :=
        le_trans (by linarith : (8 * C * 3 ^ 6 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 8 * C * a ^ 6 ≤ (8 * C * 3 ^ 6) * Real.log Ps ^ 6 := by nlinarith only [ha6, hC0]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 6 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
    · have ha2 : a ^ 2 ≤ 3 ^ 2 * Real.log Ps ^ 2 := by
        calc a ^ 2 ≤ (3 * Real.log Ps) ^ 2 := pow_le_pow_left₀ ha.le ha3 2
          _ = 3 ^ 2 * Real.log Ps ^ 2 := by ring
      have h1 : 10 ^ 32 * 3 ^ 2 ≤ Bpoly :=
        le_trans (by linarith only [hC0] : (10 ^ 32 * 3 ^ 2 : ℝ) ≤ 8 * C * 3 ^ 6 + 10 ^ 32 * 3 ^ 2)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      calc 10 ^ 32 * a ^ 2 ≤ (10 ^ 32 * 3 ^ 2) * Real.log Ps ^ 2 := by nlinarith only [ha2]
        _ ≤ Bpoly * Real.log Ps ^ 40 := mul_le_mul h1 (hlogPs_mono 2 (by norm_num)) (by positivity) (by positivity)
        _ ≤ Ps := hB_pow_le_Ps
  have hCq_big : InnerCount.CqLeft ≤ Ps ^ (100 : ℝ) := by
    have h1 : InnerCount.CqLeft ≤ Bpoly :=
      le_trans (by linarith : InnerCount.CqLeft ≤ InnerCount.CqLeft + 1)
        (le_trans (le_max_right _ _) (le_max_right _ _))
    have h2 : Bpoly ≤ Ps :=
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith only [hlogPs100]))).trans hB_pow_le_Ps
    have h3 : Ps ≤ Ps ^ (100 : ℕ) := by
      calc Ps = Ps ^ 1 := (pow_one Ps).symm
        _ ≤ Ps ^ 100 := pow_le_pow_right₀ hPs1 (by norm_num)
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith only [h1, h2, h3]
  have hKN_le' : ∀ ξ ∈ Icc 0 (1 + (-(KZ * Real.log Ps) - innerC0) / Ps),
      Real.exp (asmW K K' β ν (mZero K K' β ν) ξ) ≤ Ps ^ (-(50 : ℝ)) := fun ξ hξ => by
    apply hcold ξ
    refine ⟨hξ.1, hξ.2.trans ?_⟩
    exact add_le_add_right (div_le_div_of_nonneg_right (by nlinarith only [le_max_left KN 2000, hlogPs100]) hPs0.le) 1
  obtain ⟨-, hw_glob, -, -, -⟩ :=
    profile_inner_bounds hν1 hν2 Fa Pr hPE hPμ0.1 hPμ0.2 hPF hmax rfl hPs0 hβP (le_max_right _ _)
      hKN_le' hC0 hrel hratio hPstar hPs_big hCq_big
  have hsr_n : ‖((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))‖ ≤
      2 * InnerCount.CwDecay * Ps :=
    norm_sr_op_le_of_gXi Pr ha hν0 hPs0 (by positivity) hw_glob
  refine ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, rfl⟩,
    hsr_n, fun z hzre hzR huS => ?_⟩
  obtain ⟨hzΓ, hzΦ, hzL, hRz⟩ :=
    fast_ordinary_resolvent_wide Pr ha ha1 hν1 hν2 hPμ0.1 hPμ0.2 hcstrip.le HΓ HΦ HR hsr_n hzre hzR huS
  refine ⟨hzΓ, hzΦ, hzL, hRz.trans ?_⟩
  have h176 : (176 : ℝ) ≤ C_ord := le_max_left _ _
  have h46080 : 46080 * InnerCount.CwDecay ^ 2 ≤ C_ord := le_max_right _ _
  have hzpos : 0 < ‖z‖ := by
    have : 10 * a ≤ ‖z‖ := le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le) hzR
    linarith only [this, ha]
  set Mz := ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖
  have hA : 176 / ‖z‖ ≤ C_ord / ‖z‖ := div_le_div_of_nonneg_right h176 hzpos.le
  have hB : 11520 * (2 * InnerCount.CwDecay * Ps) ^ 2 * Mz / ‖z‖ ^ 2 ≤
      C_ord * Ps ^ 2 / ‖z‖ ^ 2 * Mz := by
    have heq : 11520 * (2 * InnerCount.CwDecay * Ps) ^ 2 * Mz / ‖z‖ ^ 2 =
        (46080 * InnerCount.CwDecay ^ 2) * (Ps ^ 2 / ‖z‖ ^ 2 * Mz) := by ring
    have heq2 : C_ord * Ps ^ 2 / ‖z‖ ^ 2 * Mz = C_ord * (Ps ^ 2 / ‖z‖ ^ 2 * Mz) := by ring
    rw [heq, heq2]
    exact mul_le_mul_of_nonneg_right h46080 (by positivity)
  linarith only [hA, hB]

end FastOrdinaryWide

/-! ### Section 2: Unitary invariance of Schur blocks, Schur perturbation, and Rouché transfer -/

section SchurTransfer

/-- Unitary covariance of the rank-one projection `projE`. -/
lemma conjU_projE {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (e : H₂) :
    projE (U.symm e) = conjU U (projE e) :=
  projE_symm U e

/-- Unitary covariance of the Schur block `schurB`. -/
lemma conjU_schurB {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (e : H₂) (T : H₁ →L[ℂ] H₁) :
    schurB (U.symm e) T = conjU U (schurB e (conjU U.symm T)) := by
  unfold schurB
  rw [projE_symm U e, conjU_add, conjU_mul, conjU_mul, conjU_sub, conjU_one, conjU_symm_conjU]

/-- Unitary invariance of `IsUnit (schurB ...)`. -/
lemma isUnit_conjU_schurB {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (e : H₂) (T : H₁ →L[ℂ] H₁) :
    IsUnit (schurB (U.symm e) T) ↔ IsUnit (schurB e (conjU U.symm T)) := by
  rw [conjU_schurB]
  constructor
  · intro h
    have h' := (conjU_isUnit U.symm h).1
    have hinv : conjU U.symm (conjU U (schurB e (conjU U.symm T))) = schurB e (conjU U.symm T) := by
      ext1 x; simp [conjU_apply]
    rwa [hinv] at h'
  · intro h
    exact (conjU_isUnit U h).1

/-- Unitary invariance of the Schur scalar `schurS`. -/
lemma conjU_schurS {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (e : H₂) (T : H₁ →L[ℂ] H₁)
    (hB : IsUnit (schurB e (conjU U.symm T))) :
    schurS (U.symm e) T = schurS e (conjU U.symm T) := by
  unfold schurS
  have hinv : Ring.inverse (schurB (U.symm e) T) =
      conjU U (Ring.inverse (schurB e (conjU U.symm T))) := by
    rw [conjU_schurB]; exact (conjU_isUnit U hB).2
  have h1 : ⟪U.symm e, T (U.symm e)⟫_ℂ = ⟪e, conjU U.symm T e⟫_ℂ := by
    rw [conjU_apply, LinearIsometryEquiv.symm_symm, ← LinearIsometryEquiv.inner_map_map U,
      LinearIsometryEquiv.apply_symm_apply]
  have h2 : ⟪U.symm e, T (Ring.inverse (schurB (U.symm e) T)
      ((1 - projE (U.symm e)) (T (U.symm e))))⟫_ℂ =
      ⟪e, conjU U.symm T (Ring.inverse (schurB e (conjU U.symm T))
        ((1 - projE e) (conjU U.symm T e)))⟫_ℂ := by
    rw [hinv, projE_symm U e]
    have hQ : (1 - conjU U (projE e)) (T (U.symm e)) =
        U.symm ((1 - projE e) (conjU U.symm T e)) := by
      simp only [sub_apply, one_apply_eq_self, conjU_apply,
        LinearIsometryEquiv.symm_symm, map_sub, LinearIsometryEquiv.symm_apply_apply]
    rw [hQ]
    rw [conjU_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [← LinearIsometryEquiv.inner_map_map U, LinearIsometryEquiv.apply_symm_apply]
    simp only [conjU_apply, LinearIsometryEquiv.symm_symm]
  rw [h1, h2]

/-- Norm bound on `projE e` and `1 - projE e` when `⟪e, e⟫_ℂ = 1`. -/
lemma norm_projE_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {e : H} (he : ⟪e, e⟫_ℂ = 1) :
    ‖e‖ = 1 ∧ ‖projE e‖ ≤ 1 ∧ ‖(1 : H →L[ℂ] H) - projE e‖ ≤ 2 := by
  have hen : ‖e‖ = 1 := by
    have h1 : ‖e‖ ^ 2 = 1 := by
      have hsq : ((‖e‖ ^ 2 : ℝ) : ℂ) = ⟪e, e⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K]; simp
      rw [he] at hsq; exact_mod_cast hsq
    nlinarith only [h1, norm_nonneg e]
  have hp : ‖projE e‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [projE_apply, norm_smul, hen, mul_one, one_mul]
    calc ‖⟪e, x⟫_ℂ‖ ≤ ‖e‖ * ‖x‖ := norm_inner_le_norm e x
      _ = ‖x‖ := by rw [hen, one_mul]
  have hq : ‖(1 : H →L[ℂ] H) - projE e‖ ≤ 2 := by
    calc ‖(1 : H →L[ℂ] H) - projE e‖ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖projE e‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add ContinuousLinearMap.norm_id_le hp
      _ = 2 := by norm_num
  exact ⟨hen, hp, hq⟩

/-- **Norm perturbation of `schurB` and Lipschitz estimate for `schurS`**:
if `‖Ring.inverse (schurB e (1 - S₀))‖ ≤ M_B` (`1 ≤ M_B`), `‖1 - S₀‖ ≤ M_T` (`1 ≤ M_T`), and
`‖S - S₀‖ ≤ η ≤ 1 / (16 * M_B)`, then `schurB e (1 - S)` is invertible with inverse norm `≤ 2 M_B`
and `‖schurS e (1 - S) - schurS e (1 - S₀)‖ ≤ 32 * M_B ^ 2 * (M_T + 1) ^ 2 * η`. -/
lemma schurB_perturb_and_schurS_lip {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : H} (he : ⟪e, e⟫_ℂ = 1) {S S₀ : H →L[ℂ] H} {M_B M_T η : ℝ}
    (hMB : 1 ≤ M_B) (hMT : 1 ≤ M_T) (hη0 : 0 ≤ η)
    (hB₀ : IsUnit (schurB e (1 - S₀)))
    (hB₀n : ‖Ring.inverse (schurB e (1 - S₀))‖ ≤ M_B)
    (hT₀n : ‖(1 : H →L[ℂ] H) - S₀‖ ≤ M_T)
    (hdiff : ‖S - S₀‖ ≤ η) (hη_small : η ≤ 1 / (16 * M_B)) :
    IsUnit (schurB e (1 - S)) ∧
    ‖Ring.inverse (schurB e (1 - S))‖ ≤ 2 * M_B ∧
    ‖schurS e (1 - S) - schurS e (1 - S₀)‖ ≤ 32 * M_B ^ 2 * (M_T + 1) ^ 2 * η := by
  obtain ⟨hen, -, hQn⟩ := norm_projE_le_one he
  set T := (1 : H →L[ℂ] H) - S
  set T₀ := (1 : H →L[ℂ] H) - S₀
  set Q := (1 : H →L[ℂ] H) - projE e
  have hTT₀ : ‖T - T₀‖ ≤ η := by
    have : T - T₀ = -(S - S₀) := by simp only [T, T₀]; abel
    rw [this, norm_neg]; exact hdiff
  have hTn : ‖T‖ ≤ M_T + 1 := by
    have hη1 : η ≤ 1 := hη_small.trans (by rw [div_le_one (by positivity)]; linarith only [hMB])
    calc ‖T‖ = ‖T₀ + (T - T₀)‖ := by rw [add_sub_cancel]
      _ ≤ ‖T₀‖ + ‖T - T₀‖ := norm_add_le _ _
      _ ≤ M_T + 1 := add_le_add hT₀n (hTT₀.trans hη1)
  set B := schurB e T
  set B₀ := schurB e T₀
  have hBB₀_eq : B₀ - B = Q * (T₀ - T) * Q := by
    simp only [B, B₀, schurB, Q, mul_sub, sub_mul]; abel
  have hBB₀ : ‖B₀ - B‖ ≤ 4 * η := by
    rw [hBB₀_eq]
    calc ‖Q * (T₀ - T) * Q‖ ≤ ‖Q‖ * ‖T₀ - T‖ * ‖Q‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * η * 2 := by
          have h1 : ‖T₀ - T‖ ≤ η := by rwa [norm_sub_rev]
          exact mul_le_mul (mul_le_mul hQn h1 (norm_nonneg _) (by norm_num)) hQn (norm_nonneg _) (by positivity)
      _ = 4 * η := by ring
  obtain ⟨U0, hU0⟩ := hB₀
  have hU0_inv : ‖(↑U0⁻¹ : H →L[ℂ] H)‖ ≤ M_B := by
    have : Ring.inverse B₀ = (↑U0⁻¹ : H →L[ℂ] H) := by rw [← hU0, Ring.inverse_unit]
    rwa [← this]
  have hsmall : ‖((B₀ - B) - 0) * (↑U0⁻¹ : H →L[ℂ] H)‖ < 1 / 2 := by
    rw [sub_zero]
    calc ‖(B₀ - B) * (↑U0⁻¹ : H →L[ℂ] H)‖ ≤ ‖B₀ - B‖ * ‖(↑U0⁻¹ : H →L[ℂ] H)‖ := norm_mul_le _ _
      _ ≤ (4 * η) * M_B := mul_le_mul hBB₀ hU0_inv (norm_nonneg _) (by positivity)
      _ ≤ (4 * (1 / (16 * M_B))) * M_B :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_small (by norm_num)) (by positivity)
      _ = 1 / 4 := by field_simp; ring
      _ < 1 / 2 := by norm_num
  obtain ⟨huB, hinvB⟩ := perturbed_inverse_bound (L := B₀ - B) (L0 := 0) U0 hsmall
  have hBeq : (U0 : H →L[ℂ] H) - ((B₀ - B) - 0) = B := by rw [hU0, sub_zero, sub_sub_cancel]
  rw [hBeq] at huB hinvB
  have hBn : ‖Ring.inverse B‖ ≤ 2 * M_B := by
    refine hinvB.trans ?_
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith only [h1, hU0_inv, norm_nonneg (↑U0⁻¹ : H →L[ℂ] H)]
  refine ⟨huB, hBn, ?_⟩
  have hBi_diff : ‖Ring.inverse B - Ring.inverse B₀‖ ≤ 8 * M_B ^ 2 * η := by
    have hres : Ring.inverse B - Ring.inverse B₀ = Ring.inverse B * (B₀ - B) * Ring.inverse B₀ := by
      obtain ⟨UB, hUB⟩ := huB
      rw [← hUB, ← hU0, Ring.inverse_unit, Ring.inverse_unit]
      have : (↑UB⁻¹ : H →L[ℂ] H) * ((↑U0 : H →L[ℂ] H) - (↑UB : H →L[ℂ] H)) * (↑U0⁻¹ : H →L[ℂ] H) =
          (↑UB⁻¹ : H →L[ℂ] H) * ((↑U0 : H →L[ℂ] H) * (↑U0⁻¹ : H →L[ℂ] H)) -
            ((↑UB⁻¹ : H →L[ℂ] H) * (↑UB : H →L[ℂ] H)) * (↑U0⁻¹ : H →L[ℂ] H) := by
        rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
      rw [this, Units.mul_inv, Units.inv_mul, mul_one, one_mul]
    rw [hres]
    calc ‖Ring.inverse B * (B₀ - B) * Ring.inverse B₀‖
        ≤ ‖Ring.inverse B‖ * ‖B₀ - B‖ * ‖Ring.inverse B₀‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * M_B) * (4 * η) * M_B :=
          mul_le_mul (mul_le_mul hBn hBB₀ (norm_nonneg _) (by positivity)) hB₀n (norm_nonneg _) (by positivity)
      _ = 8 * M_B ^ 2 * η := by ring
  -- Split `schurS e T - schurS e T₀`
  have h1 : ‖⟪e, T e⟫_ℂ - ⟪e, T₀ e⟫_ℂ‖ ≤ η := by
    rw [← inner_sub_right, ← sub_apply]
    calc ‖⟪e, (T - T₀) e⟫_ℂ‖ ≤ ‖e‖ * ‖(T - T₀) e‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖T - T₀‖ * ‖e‖) := by
          rw [hen]; exact mul_le_mul_of_nonneg_left ((T - T₀).le_opNorm e |>.trans (by rw [hen])) zero_le_one
      _ = ‖T - T₀‖ := by rw [hen, mul_one, one_mul]
      _ ≤ η := hTT₀
  set A := T * Ring.inverse B * Q * T
  set A₀ := T₀ * Ring.inverse B₀ * Q * T₀
  have h2 : ‖⟪e, T (Ring.inverse B (Q (T e)))⟫_ℂ - ⟪e, T₀ (Ring.inverse B₀ (Q (T₀ e)))⟫_ℂ‖ ≤
      ‖A - A₀‖ := by
    have hA : T (Ring.inverse B (Q (T e))) = A e := rfl
    have hA₀ : T₀ (Ring.inverse B₀ (Q (T₀ e))) = A₀ e := rfl
    rw [hA, hA₀, ← inner_sub_right, ← sub_apply]
    calc ‖⟪e, (A - A₀) e⟫_ℂ‖ ≤ ‖e‖ * ‖(A - A₀) e‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖A - A₀‖ * ‖e‖) := by
          rw [hen]; exact mul_le_mul_of_nonneg_left ((A - A₀).le_opNorm e |>.trans (by rw [hen])) zero_le_one
      _ = ‖A - A₀‖ := by rw [hen, mul_one, one_mul]
  have hAA₀ : ‖A - A₀‖ ≤ (4 * M_B * (M_T + 1) + 16 * M_B ^ 2 * (M_T + 1) ^ 2 +
      2 * M_B * M_T) * η := by
    have hsplit : A - A₀ =
        (T - T₀) * Ring.inverse B * Q * T +
        T₀ * (Ring.inverse B - Ring.inverse B₀) * Q * T +
        T₀ * Ring.inverse B₀ * Q * (T - T₀) := by
      simp only [A, A₀, sub_mul, mul_sub]; abel
    rw [hsplit]
    have ht1 : ‖(T - T₀) * Ring.inverse B * Q * T‖ ≤ 4 * M_B * (M_T + 1) * η := by
      have hnm : ‖(T - T₀) * Ring.inverse B * Q * T‖ ≤ ‖T - T₀‖ * ‖Ring.inverse B‖ * ‖Q‖ * ‖T‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc _ ≤ η * (2 * M_B) * 2 * (M_T + 1) := by
            refine hnm.trans (mul_le_mul ?_ hTn (norm_nonneg _) (by positivity))
            refine mul_le_mul ?_ hQn (norm_nonneg _) (by positivity)
            exact mul_le_mul hTT₀ hBn (norm_nonneg _) hη0
        _ = 4 * M_B * (M_T + 1) * η := by ring
    have ht2 : ‖T₀ * (Ring.inverse B - Ring.inverse B₀) * Q * T‖ ≤ 16 * M_B ^ 2 * (M_T + 1) ^ 2 * η := by
      have hnm : ‖T₀ * (Ring.inverse B - Ring.inverse B₀) * Q * T‖ ≤
          ‖T₀‖ * ‖Ring.inverse B - Ring.inverse B₀‖ * ‖Q‖ * ‖T‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      have hMT_le : M_T ≤ M_T + 1 := by linarith
      calc _ ≤ (M_T + 1) * (8 * M_B ^ 2 * η) * 2 * (M_T + 1) := by
            refine hnm.trans (mul_le_mul ?_ hTn (norm_nonneg _) (by positivity))
            refine mul_le_mul ?_ hQn (norm_nonneg _) (by positivity)
            exact mul_le_mul (hT₀n.trans hMT_le) hBi_diff (norm_nonneg _) (by positivity)
        _ = 16 * M_B ^ 2 * (M_T + 1) ^ 2 * η := by ring
    have ht3 : ‖T₀ * Ring.inverse B₀ * Q * (T - T₀)‖ ≤ 2 * M_B * M_T * η := by
      have hnm : ‖T₀ * Ring.inverse B₀ * Q * (T - T₀)‖ ≤ ‖T₀‖ * ‖Ring.inverse B₀‖ * ‖Q‖ * ‖T - T₀‖ := by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      calc _ ≤ M_T * M_B * 2 * η := by
            refine hnm.trans (mul_le_mul ?_ hTT₀ (norm_nonneg _) (by positivity))
            refine mul_le_mul ?_ hQn (norm_nonneg _) (by positivity)
            exact mul_le_mul hT₀n hB₀n (norm_nonneg _) (by positivity)
        _ = 2 * M_B * M_T * η := by ring
    have htri : ‖(T - T₀) * Ring.inverse B * Q * T +
        T₀ * (Ring.inverse B - Ring.inverse B₀) * Q * T +
        T₀ * Ring.inverse B₀ * Q * (T - T₀)‖ ≤
        ‖(T - T₀) * Ring.inverse B * Q * T‖ +
        ‖T₀ * (Ring.inverse B - Ring.inverse B₀) * Q * T‖ +
        ‖T₀ * Ring.inverse B₀ * Q * (T - T₀)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    linarith only [htri, ht1, ht2, ht3]
  have hSdiff : ‖schurS e T - schurS e T₀‖ ≤
      ‖⟪e, T e⟫_ℂ - ⟪e, T₀ e⟫_ℂ‖ +
        ‖⟪e, T (Ring.inverse B (Q (T e)))⟫_ℂ - ⟪e, T₀ (Ring.inverse B₀ (Q (T₀ e)))⟫_ℂ‖ := by
    have : schurS e T - schurS e T₀ =
        (⟪e, T e⟫_ℂ - ⟪e, T₀ e⟫_ℂ) -
          (⟪e, T (Ring.inverse B (Q (T e)))⟫_ℂ - ⟪e, T₀ (Ring.inverse B₀ (Q (T₀ e)))⟫_ℂ) := by
      unfold schurS; ring
    rw [this]; exact norm_sub_le _ _
  have hcoef : 1 + (4 * M_B * (M_T + 1) + 16 * M_B ^ 2 * (M_T + 1) ^ 2 + 2 * M_B * M_T) ≤
      32 * M_B ^ 2 * (M_T + 1) ^ 2 := by
    have hMB2 : M_B ≤ M_B ^ 2 := by nlinarith only [hMB]
    have hMT2 : M_T + 1 ≤ (M_T + 1) ^ 2 := by nlinarith only [hMT]
    have hMT_le : M_T ≤ M_T + 1 := by linarith
    have h1' : (1 : ℝ) ≤ M_B ^ 2 * (M_T + 1) ^ 2 := by
      have a1 : (1 : ℝ) ≤ M_B ^ 2 := by nlinarith only [hMB]
      have a2 : (1 : ℝ) ≤ (M_T + 1) ^ 2 := by nlinarith only [hMT]
      nlinarith only [a1, a2]
    have h2' : M_B * (M_T + 1) ≤ M_B ^ 2 * (M_T + 1) ^ 2 :=
      mul_le_mul hMB2 hMT2 (by positivity) (by positivity)
    have h3' : M_B * M_T ≤ M_B ^ 2 * (M_T + 1) ^ 2 :=
      mul_le_mul hMB2 (hMT_le.trans hMT2) (by positivity) (by positivity)
    linarith only [h1', h2', h3']
  calc ‖schurS e T - schurS e T₀‖
      ≤ η + (4 * M_B * (M_T + 1) + 16 * M_B ^ 2 * (M_T + 1) ^ 2 + 2 * M_B * M_T) * η := by
        linarith only [hSdiff, h1, h2, hAA₀]
    _ = (1 + (4 * M_B * (M_T + 1) + 16 * M_B ^ 2 * (M_T + 1) ^ 2 + 2 * M_B * M_T)) * η := by ring
    _ ≤ (32 * M_B ^ 2 * (M_T + 1) ^ 2) * η := mul_le_mul_of_nonneg_right hcoef hη0
    _ = 32 * M_B ^ 2 * (M_T + 1) ^ 2 * η := by ring

/-- **Rouché transfer of a simple zero** (Step 2 of `fasttransferv4:theorem`):
if `d` has a simple zero at `c` with `‖d'(z) - d'(c)‖ ≤ ‖d'(c)‖ / 4` on `ball c (2 r)`, and
`dβ` is holomorphic on `V ⊇ closedBall c (2 r)` with `‖dβ - d‖ ≤ ε` on `ball c (2 r)` where
`8 * ε < r * ‖d'(c)‖`, then `dβ` has a unique zero `z₀ ∈ closedBall c r`, which lies in
`ball c r`, is simple (`dβ'(z₀) ≠ 0`), and obeys `‖z₀ - c‖ ≤ (4 / (3 * ‖d'(c)‖)) * ε`. -/
lemma rouche_unique_simple_zero {d dβ : ℂ → ℂ} {c : ℂ} {r ε : ℝ} {V : Set ℂ}
    (hr : 0 < r) (_hε0 : 0 ≤ ε) (hV : IsOpen V) (hsub : ball c (2 * r) ⊆ V)
    (hd : DifferentiableOn ℂ d V) (hdβ : DifferentiableOn ℂ dβ V)
    (hdc : d c = 0) (hd'c : deriv d c ≠ 0)
    (hnear : ∀ z ∈ ball c (2 * r), ‖deriv d z - deriv d c‖ ≤ ‖deriv d c‖ / 4)
    (hdiff : ∀ z ∈ ball c (2 * r), ‖dβ z - d z‖ ≤ ε)
    (hsmall : 8 * ε < r * ‖deriv d c‖) :
    ∃ z₀ ∈ ball c r, dβ z₀ = 0 ∧ deriv dβ z₀ ≠ 0 ∧
      (∀ z ∈ closedBall c r, dβ z = 0 → z = z₀) ∧
      ‖z₀ - c‖ ≤ 4 / (3 * ‖deriv d c‖) * ε := by
  set A : ℂ := deriv d c
  have hA0 : 0 < ‖A‖ := norm_pos_iff.mpr hd'c
  have hball_sub : ball c (2 * r) ⊆ V := hsub
  have hcball_r : closedBall c r ⊆ ball c (2 * r) := closedBall_subset_ball (by linarith)
  -- Mean value bound: `‖d z - A * (z - c)‖ ≤ (‖A‖ / 4) * ‖z - c‖` on `ball c (2 * r)`
  have hd_lin : ∀ z ∈ ball c (2 * r), ‖d z - A * (z - c)‖ ≤ (‖A‖ / 4) * ‖z - c‖ := fun z hz => by
    let k : ℂ → ℂ := fun w => d w - A * (w - c)
    have hkd : ∀ w ∈ ball c (2 * r), DifferentiableAt ℂ k w := fun w hw =>
      (hd.differentiableAt (hV.mem_nhds (hball_sub hw))).sub
        ((differentiableAt_id.sub_const c).const_mul A)
    have hk' : ∀ w ∈ ball c (2 * r), ‖deriv k w‖ ≤ ‖A‖ / 4 := fun w hw => by
      have h1 : HasDerivAt k (deriv d w - A) w := by
        have hdw := (hd.differentiableAt (hV.mem_nhds (hball_sub hw))).hasDerivAt
        have hlin : HasDerivAt (fun x : ℂ => A * (x - c)) A w := by
          simpa using ((hasDerivAt_id' w).sub_const c).const_mul A
        exact hdw.sub hlin
      rw [h1.deriv]; exact hnear w hw
    have hb := (convex_ball c (2 * r)).norm_image_sub_le_of_norm_deriv_le hkd hk'
      (mem_ball_self (by positivity)) hz
    have hkc : k c = 0 := by simp [k, hdc]
    simpa [k, hkc] using hb
  -- Lower bound on `‖d z‖` on `ball c (2 * r)`
  have hd_low : ∀ z ∈ ball c (2 * r), (3 / 4) * ‖A‖ * ‖z - c‖ ≤ ‖d z‖ := fun z hz => by
    have h1 := hd_lin z hz
    have htri : ‖A * (z - c)‖ ≤ ‖d z‖ + ‖d z - A * (z - c)‖ :=
      calc ‖A * (z - c)‖ = ‖d z - (d z - A * (z - c))‖ := by congr 1; ring
        _ ≤ ‖d z‖ + ‖d z - A * (z - c)‖ := norm_sub_le _ _
    rw [norm_mul] at htri
    linarith only [htri, h1]
  -- Rouché on `sphere c r` comparing `dβ` to `g(z) = A * (z - c)`
  let g : ℂ → ℂ := fun z => A * (z - c)
  have hrouche : ∀ z ∈ sphere c r, ‖dβ z - g z‖ < ‖g z‖ := fun z hz => by
    have hz_ball : z ∈ ball c (2 * r) := hcball_r (sphere_subset_closedBall hz)
    have hzr : ‖z - c‖ = r := by simpa [dist_eq_norm] using hz
    have h1 : ‖dβ z - g z‖ ≤ ‖dβ z - d z‖ + ‖d z - g z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h2 : ‖dβ z - d z‖ ≤ ε := hdiff z hz_ball
    have h3 : ‖d z - g z‖ ≤ (‖A‖ / 4) * r := by rw [← hzr]; exact hd_lin z hz_ball
    have h3' : ‖d z - g z‖ ≤ (r * ‖A‖) / 4 := by
      linarith only [h3, show ‖A‖ / 4 * r = (r * ‖A‖) / 4 by ring]
    have h4 : ‖g z‖ = r * ‖A‖ := by simp [g, hzr, mul_comm]
    have hrA : 0 < r * ‖A‖ := mul_pos hr hA0
    rw [h4]; linarith only [h1, h2, h3', hsmall, hrA]
  -- Existence of a root `z₀ ∈ ball c r` via `rouche_logDeriv` + `integral_logDeriv_eq_zero`
  have hex : ∃ z₀ ∈ ball c r, dβ z₀ = 0 := by
    by_contra hno
    push Not at hno
    have hne : ∀ z ∈ closedBall c r, dβ z ≠ 0 := fun z hz => by
      rcases (mem_closedBall.mp hz).lt_or_eq with hlt | heq
      · exact hno z (mem_ball.mpr hlt)
      · intro h0
        have := hrouche z (mem_sphere.mpr heq)
        rw [h0, zero_sub, norm_neg] at this
        exact lt_irrefl _ this
    have hg_d : DifferentiableOn ℂ g V := by fun_prop
    have hrou := rouche_logDeriv hr hV (sphere_subset_closedBall.trans (hcball_r.trans hball_sub))
      hdβ hg_d hrouche
    have h0 := integral_logDeriv_eq_zero hr.le hV (hcball_r.trans hball_sub) hdβ hne
    have hg_int : (∮ z in C(c, r), deriv g z / g z) = 2 * π * I := by
      have hdg : ∀ z, deriv g z = A := fun z => by
        have h : HasDerivAt g A z := by simpa [g] using ((hasDerivAt_id' z).sub_const c).const_mul A
        exact h.deriv
      have heq : EqOn (fun z => deriv g z / g z) (fun z => (z - c)⁻¹) (sphere c r) := fun z hz => by
        have hzc : z - c ≠ 0 := by
          intro h; rw [sub_eq_zero] at h; rw [h, mem_sphere, dist_self] at hz; linarith
        simp only [hdg, g]; field_simp [hd'c, hzc]
      rw [circleIntegral.integral_congr hr.le heq,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr)]
    rw [h0, hg_int] at hrou
    have h2pi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    exact h2pi hrou.symm
  -- Derivative nearness on `closedBall c r` via Cauchy bound on `ball z r ⊆ ball c (2 * r)`
  have hderiv_near' : ∀ z ∈ closedBall c r, ‖deriv dβ z - A‖ ≤ 1 / 2 * ‖A‖ := fun z hz => by
    have hsub_ball : ball z r ⊆ ball c (2 * r) := fun w hw => by
      rw [mem_ball] at hw ⊢; rw [mem_closedBall] at hz
      calc dist w c ≤ dist w z + dist z c := dist_triangle w z c
        _ < r + r := add_lt_add_of_lt_of_le hw hz
        _ = 2 * r := by ring
    have hcau := InnerCount.cauchy_deriv_le (f := fun w => dβ w - d w) (z₀ := z) (r := r) (M := ε)
      hr ((hdβ.sub hd).mono (hsub_ball.trans hball_sub))
      (fun w hw => hdiff w (hsub_ball hw)) (mem_ball_self (half_pos hr))
    have hsub_eq : deriv (fun w => dβ w - d w) z = deriv dβ z - deriv d z :=
      deriv_fun_sub (hdβ.differentiableAt (hV.mem_nhds (hball_sub (hcball_r hz))))
        (hd.differentiableAt (hV.mem_nhds (hball_sub (hcball_r hz))))
    rw [hsub_eq] at hcau
    have h1 : ‖deriv d z - A‖ ≤ ‖A‖ / 4 := hnear z (hcball_r hz)
    have h2 : 2 * ε / r ≤ ‖A‖ / 4 := by
      rw [div_le_div_iff₀ hr (by norm_num : (0 : ℝ) < 4)]; linarith only [hsmall]
    have htri : ‖deriv dβ z - A‖ ≤ ‖deriv dβ z - deriv d z‖ + ‖deriv d z - A‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith only [htri, hcau, h1, h2]
  obtain ⟨z₀, hz₀_ball, hz₀_zero⟩ := hex
  have hz₀_cb : z₀ ∈ closedBall c r := ball_subset_closedBall hz₀_ball
  have hz₀_simple : deriv dβ z₀ ≠ 0 := fun h0 => by
    have h1 := hderiv_near' z₀ hz₀_cb
    rw [h0, zero_sub, norm_neg] at h1
    linarith only [h1, hA0]
  have huniq : ∀ z ∈ closedBall c r, dβ z = 0 → z = z₀ := fun z hz hz0 =>
    eq_of_deriv_near (convex_closedBall c r)
      (fun w hw => hdβ.differentiableAt (hV.mem_nhds (hball_sub (hcball_r hw))))
      (A := A) (δ := 1 / 2 * ‖A‖) (by linarith only [hA0]) hderiv_near' hz hz₀_cb
      (by rw [hz0, hz₀_zero])
  have hloc : ‖z₀ - c‖ ≤ 4 / (3 * ‖A‖) * ε := by
    have h1 := hd_low z₀ (hcball_r hz₀_cb)
    have h2 : ‖d z₀‖ ≤ ε := by
      have := hdiff z₀ (hcball_r hz₀_cb)
      rwa [hz₀_zero, zero_sub, norm_neg] at this
    have h3 : (3 / 4) * ‖A‖ * ‖z₀ - c‖ ≤ ε := h1.trans h2
    rw [show 4 / (3 * ‖A‖) * ε = ε / ((3 / 4) * ‖A‖) by field_simp,
      le_div_iff₀ (by positivity)]
    linarith only [h3]
  exact ⟨z₀, hz₀_ball, hz₀_zero, hz₀_simple, huniq, hloc⟩

end SchurTransfer

/-! ### Section 3: Limiting inner geometry and thin negative collar -/

section LimitingInner

/-- Openness of `{Ω ∈ slitPlane | IsUnit (1 - innerSin ν Ω)}` for any `ν > 0`. -/
lemma isOpen_slitPlane_isUnit_innerSin {ν : ℝ} (hν : 0 < ν) :
    IsOpen {Ω : ℂ | Ω ∈ slitPlane ∧ IsUnit (1 - innerSin ν Ω)} := by
  rw [Metric.isOpen_iff]
  intro Ω₀ ⟨hΩ₀, hu₀⟩
  obtain ⟨U0, hU0⟩ := hu₀
  set M : ℝ := max ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ 1
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcont : ContinuousAt (innerSin ν) Ω₀ :=
    (continuousOn_innerSin hν).continuousAt (isOpen_slitPlane.mem_nhds hΩ₀)
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_slitPlane Ω₀ hΩ₀
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.continuousAt_iff.mp hcont (1 / (4 * M)) (by positivity)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Ω hΩ => ?_⟩
  have hΩ1 : Ω ∈ slitPlane := hsub₁ (lt_of_lt_of_le (Metric.mem_ball.mp hΩ) (min_le_left _ _))
  have hΩ2 : ‖innerSin ν Ω - innerSin ν Ω₀‖ < 1 / (4 * M) := by
    simpa [dist_eq_norm] using hsub₂ (lt_of_lt_of_le (Metric.mem_ball.mp hΩ) (min_le_right _ _))
  set E := innerSin ν Ω - innerSin ν Ω₀
  have hsmall : ‖(E - 0) * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ < 1 / 2 := by
    rw [sub_zero]
    calc ‖E * (↑U0⁻¹ : L2R →L[ℂ] L2R)‖ ≤ ‖E‖ * ‖(↑U0⁻¹ : L2R →L[ℂ] L2R)‖ := norm_mul_le _ _
      _ ≤ (1 / (4 * M)) * M :=
          mul_le_mul hΩ2.le (le_max_left _ _) (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
      _ < 1 / 2 := by norm_num
  obtain ⟨hu, -⟩ := perturbed_inverse_bound (L := E) (L0 := 0) U0 hsmall
  have heq : (U0 : L2R →L[ℂ] L2R) - (E - 0) = 1 - innerSin ν Ω := by
    rw [hU0, sub_zero]; simp only [E]; abel
  rw [heq] at hu
  exact ⟨hΩ1, hu⟩

set_option maxHeartbeats 1200000 in
/-- **Limiting inner data** for `fasttransferv4:theorem`: extracts the threshold `ε_* > 0`
(consistent with `InnerCount.innercountv4_theorem`) such that for every `ν` with
`1 < ν⁻¹ < 1 + ε_*`, we have `1/2 ≤ ν < 1`, `√(ν⁻¹) - 1 < InnerCount.deltaS`, the unique inner
eigenvalue `Ω₁ > 0` in `{Re Ω ≥ 0}`, a radius `0 < ρ < Ω₁ / 4` with uniform Schur-block inverse
and derivative nearness on `closedBall Ω₁ (2 * ρ) ⊆ ball Ω₁ (3 * ρ) ⊆ slitPlane`, and for any
`0 < δ < (Ω₁ - ρ) / 2` and `C_ext' ≥ 2 * (Ω₁ + ρ + 1)` a thin negative collar `ε_col > 0` on
which `1 - innerSin ν` is invertible throughout the compact set
`K_col = {-ε_col ≤ Re Ω, δ ≤ |Ω| ≤ C_ext', ρ ≤ |Ω - Ω₁|}`. -/
theorem inner_fast_limiting_data :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ ν : ℝ, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        1 / 2 ≤ ν ∧ ν < 1 ∧ Real.sqrt ν⁻¹ - 1 < InnerCount.deltaS ∧
        ∃ Ω₁ ρ M_B M_T : ℝ, 0 < Ω₁ ∧ 0 < ρ ∧ ρ < Ω₁ / 4 ∧ 1 ≤ M_B ∧ 1 ≤ M_T ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
          ball (Ω₁ : ℂ) (3 * ρ) ⊆ slitPlane ∧
          (∀ Ω ∈ closedBall (Ω₁ : ℂ) (2 * ρ),
            IsUnit (schurB eL (1 - innerSin ν Ω)) ∧
            ‖Ring.inverse (schurB eL (1 - innerSin ν Ω))‖ ≤ M_B ∧
            ‖(1 : L2R →L[ℂ] L2R) - innerSin ν Ω‖ ≤ M_T) ∧
          schurS eL (1 - innerSin ν (Ω₁ : ℂ)) = 0 ∧
          deriv (fun Ω => schurS eL (1 - innerSin ν Ω)) (Ω₁ : ℂ) ≠ 0 ∧
          (∀ Ω ∈ ball (Ω₁ : ℂ) (2 * ρ),
            ‖deriv (fun w => schurS eL (1 - innerSin ν w)) Ω -
              deriv (fun w => schurS eL (1 - innerSin ν w)) (Ω₁ : ℂ)‖ ≤
              ‖deriv (fun w => schurS eL (1 - innerSin ν w)) (Ω₁ : ℂ)‖ / 4) ∧
          (∀ δ C_ext' : ℝ, 0 < δ → C_ext' ≥ 2 * (Ω₁ + ρ + 1) →
            ∃ ε_col : ℝ, 0 < ε_col ∧
              let K_col : Set ℂ := {Ω : ℂ | -ε_col ≤ Ω.re ∧ δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' ∧
                ρ ≤ ‖Ω - (Ω₁ : ℂ)‖}
              IsCompact K_col ∧ K_col ⊆ slitPlane ∧
              ∀ Ω ∈ K_col, IsUnit (1 - innerSin ν Ω)) := by
  obtain ⟨r₁, ε₁, C_asy, hr₁, h2r₁, hε₁, -, hlocal⟩ := InnerCount.exists_local_simple_root
  obtain ⟨ε₂, hε₂, hannulus⟩ := InnerCount.exists_annulus_exclusion hr₁
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ν hL1 hL2 => ?_⟩
  set L : ℝ := ν⁻¹
  have hL_pos : 0 < L := by linarith
  have hL_eps1 : L < 1 + ε₁ := lt_of_lt_of_le hL2 (add_le_add_right (min_le_left _ _) 1)
  have hL_eps2 : L ∈ Icc (1 : ℝ) (1 + ε₂) :=
    ⟨hL1.le, (lt_of_lt_of_le hL2 (add_le_add_right (min_le_right _ _) 1)).le⟩
  obtain ⟨hs_ball, hB, k₁, hk₁_pos, hk₁_lt, hf0, hf', huniq, -⟩ := hlocal L hL1 hL_eps1
  have hs1 : 1 < Real.sqrt L := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hL1
  have hsqrt_delta : Real.sqrt L - 1 < InnerCount.deltaS := by
    rw [Metric.mem_ball, Complex.dist_eq,
      show (Real.sqrt L : ℂ) - (1 : ℂ) = ((Real.sqrt L - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)] at hs_ball
    exact hs_ball
  have hL_lt2 : L < 2 := by
    have h1 : Real.sqrt L < 1 + 1 / 128 := by linarith only [hsqrt_delta, InnerCount.deltaS_le_128]
    have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
    nlinarith only [h1, hsq, Real.sqrt_nonneg L]
  have hν0 : 0 < ν := by
    have : 0 < L⁻¹ := inv_pos.mpr hL_pos
    rwa [inv_inv] at this
  have hν1 : 1 / 2 ≤ ν := by
    have : (2 : ℝ)⁻¹ ≤ L⁻¹ := inv_anti₀ hL_pos hL_lt2.le
    rw [inv_inv] at this; linarith only [this]
  have hν2 : ν < 1 := by
    have : L⁻¹ < 1⁻¹ := inv_strictAnti₀ zero_lt_one hL1
    rwa [inv_inv, inv_one] at this
  refine ⟨hν1, hν2, hsqrt_delta, ?_⟩
  set Ω₁ : ℝ := k₁ ^ 2
  have hΩ₁_pos : 0 < Ω₁ := sq_pos_of_pos hk₁_pos
  have hΩ₁_slit : (Ω₁ : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast hΩ₁_pos))
  have hΩ₁_sq : (Ω₁ : ℂ) = (k₁ : ℂ) ^ 2 := by simp only [Ω₁]; push_cast; rfl
  have hk₁_re : 0 < ((k₁ : ℂ)).re := by simpa using hk₁_pos
  have hk₁_ball : (k₁ : ℂ) ∈ ball (0 : ℂ) r₁ := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk₁_pos]
    exact hk₁_lt
  -- Uniqueness of `Ω₁` in `{Re Ω ≥ 0}` (identical to `InnerCount.innercountv4_theorem`)
  have huniq_RHP : ∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue L Ω ↔ Ω = (Ω₁ : ℂ)) := by
    intro Ω hre
    constructor
    · intro heig
      have hΩ_ne : Ω ≠ 0 := fun h0 => InnerCount.no_eigenvalue_zero hL_pos (h0 ▸ heig)
      have hΩ_lt2 : ‖Ω‖ < 2 := InnerCount.eigenvalue_norm_lt_two hL1.le hre heig
      have hΩ_lt_r1 : ‖Ω‖ < r₁ ^ 2 := by
        by_contra hge; push Not at hge
        exact hannulus L hL_eps2 Ω hre hge hΩ_lt2.le heig
      have hΩ_slit : Ω ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hpos : 0 < Ω.re
        · exact Or.inl hpos
        · right; intro him
          exact hΩ_ne (Complex.ext (le_antisymm (not_lt.mp hpos) hre) him)
      set k := InnerCount.slitSqrt Ω
      have hk_sq : k ^ 2 = Ω := InnerCount.slitSqrt_sq hΩ_slit
      have hk_re : 0 < k.re := InnerCount.slitSqrt_re_pos hΩ_slit
      have hk_ball : k ∈ ball (0 : ℂ) r₁ := by
        rw [mem_ball, dist_zero_right]
        have : ‖k‖ ^ 2 < r₁ ^ 2 := by rw [← norm_pow, hk_sq]; exact hΩ_lt_r1
        nlinarith [norm_nonneg k]
      have hnu_raw : ¬ IsUnit ((1 : L2R →L[ℂ] L2R) - InnerCount.S_raw k L) :=
        (InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw hL_pos hk_re).mp (hk_sq.symm ▸ heig)
      have hS_eq := InnerCount.S_ext_eq_S_raw (Metric.ball_subset_ball (by linarith) hk_ball) hk_re hL_pos hs_ball
      have hnu_ext : ¬ IsUnit ((1 : L2R →L[ℂ] L2R) - InnerCount.S_ext k (Real.sqrt L : ℂ)) := by
        rwa [hS_eq]
      have hBk := hB k (Metric.ball_subset_ball (by linarith) hk_ball)
      have hfk0 : InnerCount.f_schur k (Real.sqrt L : ℂ) = 0 := by
        by_contra hne0
        exact hnu_ext ((schur_isUnit_iff eL_inner_self hBk).mpr hne0)
      have hk_eq : k = (k₁ : ℂ) := huniq k hk_ball hfk0
      rw [← hk_sq, hk_eq, ← hΩ₁_sq]
    · rintro rfl
      rw [hΩ₁_sq, InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw hL_pos hk₁_re,
        ← InnerCount.S_ext_eq_S_raw (Metric.ball_subset_ball (by linarith) hk₁_ball) hk₁_re hL_pos hs_ball]
      rw [schur_isUnit_iff eL_inner_self (hB (k₁ : ℂ) (Metric.ball_subset_ball (by linarith) hk₁_ball))]
      exact not_not.mpr hf0
  -- Choose `δ₀ > 0` so `ball Ω₁ δ₀ ⊆ slitPlane` and `slitSqrt '' ball Ω₁ δ₀ ⊆ ball 0 r₁`
  have hsqrt_cont : ContinuousAt InnerCount.slitSqrt (Ω₁ : ℂ) :=
    InnerCount.continuousOn_slitSqrt.continuousAt (isOpen_slitPlane.mem_nhds hΩ₁_slit)
  have hsqrt_at : InnerCount.slitSqrt (Ω₁ : ℂ) = (k₁ : ℂ) := by
    rw [hΩ₁_sq, InnerCount.slitSqrt_sq_cancel hk₁_re]
  have hinter : slitPlane ∩ InnerCount.slitSqrt ⁻¹' ball (0 : ℂ) r₁ ∈ 𝓝 (Ω₁ : ℂ) :=
    Filter.inter_mem (isOpen_slitPlane.mem_nhds hΩ₁_slit)
      (hsqrt_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rwa [hsqrt_at])))
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.mem_nhds_iff.mp hinter
  set V₀ : Set ℂ := ball (Ω₁ : ℂ) δ₀
  have hV₀_slit : V₀ ⊆ slitPlane := fun z hz => (hδ₀_sub hz).1
  have hV₀_sqrt : ∀ z ∈ V₀, InnerCount.slitSqrt z ∈ ball (0 : ℂ) r₁ := fun z hz => (hδ₀_sub hz).2
  have hS_agree : ∀ z ∈ V₀, innerSin ν z = InnerCount.S_ext (InnerCount.slitSqrt z) (Real.sqrt L : ℂ) :=
    fun z hz => by
      have hz_s := hV₀_slit hz
      have hsq := InnerCount.slitSqrt_sq hz_s
      have hre := InnerCount.slitSqrt_re_pos hz_s
      have hball : InnerCount.slitSqrt z ∈ ball (0 : ℂ) InnerCount.deltaS :=
        Metric.ball_subset_ball (by linarith) (hV₀_sqrt z hz)
      rw [innerSin_eq_S_raw_Omega hν0 hz_s,
        InnerCount.S_ext_eq_S_raw hball hre hL_pos hs_ball, InnerCount.S_raw, hsq]
  have hB_V₀ : ∀ z ∈ V₀, IsUnit (schurB eL (1 - innerSin ν z)) := fun z hz => by
    rw [hS_agree z hz]
    exact hB (InnerCount.slitSqrt z) (Metric.ball_subset_ball (by linarith) (hV₀_sqrt z hz))
  set d : ℂ → ℂ := fun z => schurS eL (1 - innerSin ν z)
  have hd_eq : ∀ z ∈ V₀, d z = InnerCount.f_schur (InnerCount.slitSqrt z) (Real.sqrt L : ℂ) :=
    fun z hz => by simp only [d, hS_agree z hz]; rfl
  have hd0 : d (Ω₁ : ℂ) = 0 := by rw [hd_eq (Ω₁ : ℂ) (mem_ball_self hδ₀_pos), hsqrt_at]; exact hf0
  have hd_diff : DifferentiableOn ℂ d V₀ :=
    (schur_data_differentiableOn ((differentiableOn_innerSin hν0).mono hV₀_slit) hB_V₀).1
  have hd'0 : deriv d (Ω₁ : ℂ) ≠ 0 := by
    have hfk_d : DifferentiableAt ℂ (fun k => InnerCount.f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ) :=
      (InnerCount.f_schur_differentiableOn_k (r₀ := 2 * r₁) h2r₁ hs_ball hB).differentiableAt
        (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hk₁_ball))
    have hcomp : HasDerivAt (fun z => InnerCount.f_schur (InnerCount.slitSqrt z) (Real.sqrt L : ℂ))
        (deriv (fun k => InnerCount.f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ) * (1 / (2 * (k₁ : ℂ))))
        (Ω₁ : ℂ) := by
      have h1 : HasDerivAt (fun k => InnerCount.f_schur k (Real.sqrt L : ℂ))
          (deriv (fun k => InnerCount.f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ))
          (InnerCount.slitSqrt (Ω₁ : ℂ)) := by rw [hsqrt_at]; exact hfk_d.hasDerivAt
      have h2 : HasDerivAt InnerCount.slitSqrt (1 / (2 * (k₁ : ℂ))) (Ω₁ : ℂ) := by
        have := InnerCount.hasDerivAt_slitSqrt hΩ₁_slit; rwa [hsqrt_at] at this
      exact h1.comp (Ω₁ : ℂ) h2
    have hloc : d =ᶠ[𝓝 (Ω₁ : ℂ)] fun z => InnerCount.f_schur (InnerCount.slitSqrt z) (Real.sqrt L : ℂ) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos)) hd_eq
    rw [(hcomp.congr_of_eventuallyEq hloc).deriv]
    exact mul_ne_zero hf' (one_div_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hk₁_pos.ne')))
  -- Continuity of `deriv d` at `Ω₁` gives `δ₁ > 0` with `‖d'(z) - d'(Ω₁)‖ ≤ ‖d'(Ω₁)‖ / 4`
  have hd'_cont : ContinuousAt (deriv d) (Ω₁ : ℂ) :=
    (hd_diff.deriv isOpen_ball).continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ₀_pos))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hd'_cont (‖deriv d (Ω₁ : ℂ)‖ / 4)
    (by have := norm_pos_iff.mpr hd'0; positivity)
  set ρ : ℝ := min (min (δ₀ / 4) (δ₁ / 2)) (Ω₁ / 8)
  have hρ_pos : 0 < ρ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hρ_lt : ρ < Ω₁ / 4 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h3ρ_sub : ball (Ω₁ : ℂ) (3 * ρ) ⊆ V₀ := Metric.ball_subset_ball (by
    have : ρ ≤ δ₀ / 4 := (min_le_left _ _).trans (min_le_left _ _); linarith)
  have h2ρ_sub : closedBall (Ω₁ : ℂ) (2 * ρ) ⊆ V₀ :=
    (closedBall_subset_ball (by linarith : 2 * ρ < 3 * ρ)).trans h3ρ_sub
  -- Compactness bounds `M_B, M_T` on `closedBall Ω₁ (2 * ρ)`
  have hB_diff : DifferentiableOn ℂ (fun Ω => schurB eL (1 - innerSin ν Ω)) V₀ := by
    have hT := (differentiableOn_const (1 : L2R →L[ℂ] L2R)).sub ((differentiableOn_innerSin hν0).mono hV₀_slit)
    exact (((differentiableOn_const _).mul hT).mul (differentiableOn_const _)).add (differentiableOn_const _)
  have hBi_cont : ContinuousOn (fun Ω => ‖Ring.inverse (schurB eL (1 - innerSin ν Ω))‖)
      (closedBall (Ω₁ : ℂ) (2 * ρ)) :=
    ((hB_diff.inverse hB_V₀).continuousOn.mono h2ρ_sub).norm
  have hT_cont : ContinuousOn (fun Ω => ‖(1 : L2R →L[ℂ] L2R) - innerSin ν Ω‖)
      (closedBall (Ω₁ : ℂ) (2 * ρ)) :=
    (((differentiableOn_const _).sub ((differentiableOn_innerSin hν0).mono hV₀_slit)).continuousOn.mono h2ρ_sub).norm
  obtain ⟨Ω_B, -, hmaxB⟩ := (isCompact_closedBall (Ω₁ : ℂ) (2 * ρ)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hBi_cont
  obtain ⟨Ω_T, -, hmaxT⟩ := (isCompact_closedBall (Ω₁ : ℂ) (2 * ρ)).exists_isMaxOn
    (nonempty_closedBall.mpr (by positivity)) hT_cont
  set M_B := max ‖Ring.inverse (schurB eL (1 - innerSin ν Ω_B))‖ 1
  set M_T := max ‖(1 : L2R →L[ℂ] L2R) - innerSin ν Ω_T‖ 1
  refine ⟨Ω₁, ρ, M_B, M_T, hΩ₁_pos, hρ_pos, hρ_lt, le_max_right _ _, le_max_right _ _,
    huniq_RHP, h3ρ_sub.trans hV₀_slit, fun Ω hΩ =>
      ⟨hB_V₀ Ω (h2ρ_sub hΩ), (hmaxB hΩ).trans (le_max_left _ _), (hmaxT hΩ).trans (le_max_left _ _)⟩,
    hd0, hd'0, fun Ω hΩ => ?_, fun δ C_ext' hδ hCext' => ?_⟩
  · have hdist : dist Ω (Ω₁ : ℂ) < δ₁ := by
      have : ρ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have h1 := mem_ball.mp hΩ; linarith
    exact (by simpa [dist_eq_norm] using hδ₁ hdist : ‖deriv d Ω - deriv d (Ω₁ : ℂ)‖ < _).le
  · -- Thin negative collar `K_col` by sequential compactness (paper lines 8766–8779)
    set W : Set ℂ := {Ω : ℂ | Ω ∈ slitPlane ∧ IsUnit (1 - innerSin ν Ω)}
    have hW_open : IsOpen W := isOpen_slitPlane_isUnit_innerSin hν0
    have hK0_sub : ∀ Ω : ℂ, 0 ≤ Ω.re → δ ≤ ‖Ω‖ → ‖Ω‖ ≤ C_ext' → ρ ≤ ‖Ω - (Ω₁ : ℂ)‖ → Ω ∈ W := by
      intro Ω hre hlo _ hfar
      have hΩ_ne : Ω ≠ 0 := fun h0 => by rw [h0, norm_zero] at hlo; linarith
      have hΩ_slit : Ω ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hp : 0 < Ω.re
        · exact Or.inl hp
        · right; intro him
          exact hΩ_ne (Complex.ext (le_antisymm (not_lt.mp hp) hre) him)
      have hne1 : Ω ≠ (Ω₁ : ℂ) := fun h => by rw [h, sub_self, norm_zero] at hfar; linarith
      have hnot_eig : ¬ InnerCount.IsInnerEigenvalue L Ω := fun he => hne1 ((huniq_RHP Ω hre).mp he)
      refine ⟨hΩ_slit, ?_⟩
      set k := InnerCount.slitSqrt Ω
      have hk_re := InnerCount.slitSqrt_re_pos hΩ_slit
      have hk_sq := InnerCount.slitSqrt_sq hΩ_slit
      rw [innerSin_eq_S_raw_Omega hν0 hΩ_slit, ← hk_sq]
      change IsUnit (1 - InnerCount.S_raw k L)
      by_contra hnu
      exact hnot_eig (hk_sq ▸ (InnerCount.isInnerEigenvalue_iff_not_isUnit_S_raw hL_pos hk_re).mpr hnu)
    have hcol : ∃ ε_col > 0, ∀ Ω : ℂ, -ε_col ≤ Ω.re → δ ≤ ‖Ω‖ → ‖Ω‖ ≤ C_ext' →
        ρ ≤ ‖Ω - (Ω₁ : ℂ)‖ → Ω ∈ W := by
      by_contra hno
      push Not at hno
      have hex_seq : ∀ n : ℕ, ∃ Ω : ℂ,
          -(1 / ((n : ℝ) + 1)) ≤ Ω.re ∧ δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' ∧ ρ ≤ ‖Ω - (Ω₁ : ℂ)‖ ∧ Ω ∉ W :=
        fun n => hno (1 / ((n : ℝ) + 1)) (by positivity)
      choose Ωseq hre hlo hhi hfar hnotW using hex_seq
      have hmem_cb : ∀ n, Ωseq n ∈ closedBall (0 : ℂ) C_ext' := fun n => by
        rw [mem_closedBall, dist_zero_right]; exact hhi n
      obtain ⟨Ω_lim, -, φ, hφ_mono, hlim⟩ :=
        (isCompact_closedBall (0 : ℂ) C_ext').tendsto_subseq hmem_cb
      have hre_lim : 0 ≤ Ω_lim.re := by
        have ht1 : Tendsto (fun n : ℕ => -(1 / ((φ n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
          have hinv : Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
            tendsto_inv_atTop_zero.comp
              ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
          simpa [one_div] using hinv.neg
        have ht2 : Tendsto (fun n : ℕ => (Ωseq (φ n)).re) atTop (𝓝 Ω_lim.re) :=
          (Complex.continuous_re.tendsto Ω_lim).comp hlim
        exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n => hre (φ n))
      have hlo_lim : δ ≤ ‖Ω_lim‖ :=
        ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => hlo (φ n))
      have hhi_lim : ‖Ω_lim‖ ≤ C_ext' :=
        le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hlim) (Eventually.of_forall fun n => hhi (φ n))
      have hfar_lim : ρ ≤ ‖Ω_lim - (Ω₁ : ℂ)‖ :=
        ge_of_tendsto (((continuous_id.sub continuous_const).norm).continuousAt.tendsto.comp hlim)
          (Eventually.of_forall fun n => hfar (φ n))
      have hlimW : Ω_lim ∈ W := hK0_sub Ω_lim hre_lim hlo_lim hhi_lim hfar_lim
      have hev : ∀ᶠ n in atTop, Ωseq (φ n) ∈ W := hlim.eventually (hW_open.mem_nhds hlimW)
      obtain ⟨n, hn⟩ := hev.exists
      exact hnotW (φ n) hn
    obtain ⟨ε_col, hε_col_pos, hcol_W⟩ := hcol
    refine ⟨ε_col, hε_col_pos, ?_, fun Ω hΩ => (hcol_W Ω hΩ.1 hΩ.2.1 hΩ.2.2.1 hΩ.2.2.2).1,
      fun Ω hΩ => (hcol_W Ω hΩ.1 hΩ.2.1 hΩ.2.2.1 hΩ.2.2.2).2⟩
    -- Compactness of `K_col`
    have hclosed : IsClosed {Ω : ℂ | -ε_col ≤ Ω.re ∧ δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' ∧ ρ ≤ ‖Ω - (Ω₁ : ℂ)‖} := by
      have heq : {Ω : ℂ | -ε_col ≤ Ω.re ∧ δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' ∧ ρ ≤ ‖Ω - (Ω₁ : ℂ)‖} =
          {Ω : ℂ | -ε_col ≤ Ω.re} ∩ ({Ω : ℂ | δ ≤ ‖Ω‖} ∩
            ({Ω : ℂ | ‖Ω‖ ≤ C_ext'} ∩ {Ω : ℂ | ρ ≤ ‖Ω - (Ω₁ : ℂ)‖})) := rfl
      rw [heq]
      exact (isClosed_le continuous_const Complex.continuous_re).inter
        ((isClosed_le continuous_const continuous_norm).inter
          ((isClosed_le continuous_norm continuous_const).inter
            (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
    exact (isCompact_closedBall (0 : ℂ) C_ext').of_isClosed_subset hclosed
      (fun Ω hΩ => by rw [mem_closedBall, dist_zero_right]; exact hΩ.2.2.1)

end LimitingInner

/-! ### Section 4: Headline Theorem `fasttransferv4:theorem` -/

section FastTransferTheorem

set_option maxHeartbeats 4000000 in
/-- **Theorem `fasttransferv4:theorem` (paper lines 8694–8726)** for the constructed family:
there exists `ε_* > 0` (matching `InnerCount.innercountv4_theorem`) such that for every fixed
`ν` with `1 < ν⁻¹ < 1 + ε_*`, every `0 < c_strip ≤ 1 / 4` (covering `0 < c_strip ≤ 1 / 32`),
and every fixed `A₀ ≥ 2`, there exist fixed `Ω₁ > 0` (the unique inner eigenvalue of `𝓛_{ν⁻¹}`
in `{Re Ω ≥ 0}`), `ρ ∈ (0, Ω₁ / 4)`, `C, CN, C_poly > 0`, and `β₀` such that for all `β ≥ β₀`:
1. The spectrum of `𝓛` in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}` consists of a unique eigenvalue `λ_f`,
   which is real, positive, algebraically simple (rank-1 Riesz projection `Π_f`, 1D eigenspace, no
   Jordan chain of length 2), and obeys `|λ_f / Ps² - Ω₁| ≤ CN * a^44 / Ps`;
2. The circle `𝒞_f = sphere (Ps² Ω₁) (ρ Ps²)` lies in `nonEig 𝓛`, encloses `λ_f` as the sole
   eigenvalue, and satisfies `sup_{𝒞_f} ‖R z‖ ≤ C / Ps²`, `‖Π_f‖ ≤ C`, `Π_f² = Π_f`, `rank Π_f = 1`;
3. Outside the open disc `|z / Ps² - Ω₁| < ρ` in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}`, `z ∈ nonEig 𝓛`,
   with `‖R z‖ ≤ C * a^24 / Ps²` for `|z| ≥ Ps² / a¹²`, `‖R z‖ ≤ C / |z|` for `|z| ≥ C_ext Ps²`,
   and the `interresv4:theorem` bound (`≤ C_poly / |z| + C_poly √a (1 + a²/|z|)² |z|^{-3/4}` and
   `≤ 2 C_poly (a + 1)³`) for `A₀ a² ≤ |z| ≤ Ps² / a¹²`. -/
theorem fasttransferv4_theorem_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') :
    ∃ ε_star : ℝ, 0 < ε_star ∧
      ∀ {ν c_strip A₀ : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
        0 < c_strip → c_strip ≤ 1 / 4 → 2 ≤ A₀ →
        ∃ (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1),
        ∃ Ω₁ ρ C CN C_poly β₀ : ℝ,
          0 < Ω₁ ∧ 0 < ρ ∧ ρ < Ω₁ / 4 ∧ 0 < C ∧ 0 < CN ∧ 0 < C_poly ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (InnerCount.IsInnerEigenvalue ν⁻¹ Ω ↔ Ω = (Ω₁ : ℂ))) ∧
          ∀ β ≥ β₀,
            ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
              (R : ℂ → (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
                (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))
              (Ps lam_f : ℝ) (hPs : 0 < Ps),
              let a := (mZero K K' β ν).2.2.2.1
              let hν0 : 0 < ν := lt_of_lt_of_le (by norm_num) hν1
              let L := coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0)
              let Pf := rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)
              P.E = profE K K' β ν (mZero K K' β ν) ∧
              P.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
              P.μ ∈ Icc (0 : ℝ) 1 ∧
              (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
                asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
              IsResolventOn L (nonEig L) R ∧
              (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
                  asmW K K' β ν (mZero K K' β ν) ξm) ∧
                Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
              -- (1) Unique real positive eigenvalue `λ_f` in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}`
              0 < lam_f ∧
              |lam_f / Ps ^ 2 - Ω₁| ≤ CN * a ^ 44 / Ps ∧
              |lam_f / Ps ^ 2 - Ω₁| < ρ ∧
              (∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
                (z ∉ nonEig L ↔ z = (lam_f : ℂ))) ∧
              -- (2) Algebraic simplicity: rank-1 Riesz projection, 1D eigenspace, no Jordan chain
              sphere (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) ⊆ nonEig L ∧
              (∀ z ∈ sphere (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2), ‖R z‖ ≤ C / Ps ^ 2) ∧
              ‖Pf‖ ≤ C ∧
              Pf * Pf = Pf ∧
              Module.finrank ℂ (LinearMap.range (Pf :
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
                (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 ∧
              (∃ u₀ : (ouDomain ha).prod (ouDomain ha),
                (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
                L u₀ = (lam_f : ℂ) • (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
                (∀ u : (ouDomain ha).prod (ouDomain ha),
                  L u = (lam_f : ℂ) • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
                  ∃ c : ℂ, u = c • u₀) ∧
                (∀ w u : (ouDomain ha).prod (ouDomain ha),
                  L u = (lam_f : ℂ) • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
                  L w - (lam_f : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
                    (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
                  L w = (lam_f : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) ∧
              -- (3) Off-disc ordinary resolvent bounds
              (∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
                ρ ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ →
                z ∈ nonEig L ∧
                (Ps ^ 2 / a ^ 12 ≤ ‖z‖ → ‖R z‖ ≤ C * a ^ 24 / Ps ^ 2) ∧
                (C_ext * Ps ^ 2 ≤ ‖z‖ → ‖R z‖ ≤ C / ‖z‖) ∧
                (‖z‖ ≤ Ps ^ 2 / a ^ 12 →
                  ‖R z‖ ≤ C_poly / ‖z‖ + C_poly * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 *
                    ‖z‖ ^ (-(3 / 4 : ℝ)) ∧
                  ‖R z‖ ≤ 2 * C_poly * (a + 1) ^ 3)) := by
  obtain ⟨ε_star, hε_star, hlim⟩ := inner_fast_limiting_data
  refine ⟨ε_star, hε_star, fun {ν c_strip A₀} hL1 hL2 hcs0 hcs hA₀ => ?_⟩
  obtain ⟨hν1, hν2, hν_delta, Ω₁, ρ, M_B, M_T, hΩ₁, hρ, hρ_lt, hMB, hMT, huniq_RHP, h3ρ_slit,
    hB_cb, hd0, hd'0, hd'_near, hcol_fn⟩ := hlim ν hL1 hL2
  have hν0 : 0 < ν := by linarith
  -- Step 1: Intermediate, compact collar, exterior, inner-finite, ordinary, and interres families
  obtain ⟨δ_ν, C_ν, β_int, hδ_ν, hC_ν, hint⟩ :=
    innerfinitev4_intermediate_family hF hν1 hν2 hν_delta hcs0 hcs hA₀
  set δ : ℝ := min (δ_ν / 2) ((Ω₁ - ρ) / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  set C_ext' : ℝ := max C_ext (2 * (Ω₁ + ρ + 1))
  have hCext'_ge : C_ext' ≥ 2 * (Ω₁ + ρ + 1) := le_max_right _ _
  have hCext'_ext : C_ext ≤ C_ext' := le_max_left _ _
  obtain ⟨ε_col, hε_col, hKcol_comp, hKcol_slit, hKcol_unit⟩ := hcol_fn δ C_ext' hδ_pos hCext'_ge
  set K_col : Set ℂ := {Ω : ℂ | -ε_col ≤ Ω.re ∧ δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' ∧ ρ ≤ ‖Ω - (Ω₁ : ℂ)‖}
  obtain ⟨M_K, β_col, hMK_pos, hcol⟩ :=
    innerfinitev4_contours_compact_family hF hν1 hν2.le hcs0 hKcol_comp hKcol_slit hKcol_unit
  obtain ⟨β_ext, hext⟩ := innerfinitev4_contours_exterior_family hF hν1 hν2.le hcs0
  set Cstar : ℝ := max C_ext' (Ω₁ + 3 * ρ)
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  obtain ⟨β_in, CN_in, hCN_in, hin⟩ := innerfinitev4_theorem_family hF hν1 hν2.le hCstar_pos hcs0
  obtain ⟨β_ord, hord⟩ := fasttransferv4_ordinary_family hF hν1 hν2.le hcs0
  obtain ⟨M_inter, C_inter, β_inter, hM_inter, hC_inter, hinter⟩ :=
    interresv4_theorem_family hF hν1 hν2 hcs0 hcs
  obtain ⟨KN, _, hsc⟩ := family_scale_data hF 2 (by norm_num)
  obtain ⟨_, _, β_d, hdat⟩ := hsc KN le_rfl
  obtain ⟨β_mu, hmu⟩ := family_a_mu_large hF
    (max (max M_inter (max (16 * c_strip) 10)) (max (1 / (Ω₁ - 3 * ρ) + 1) 1000)) one_pos
  obtain ⟨L₁, hL₁⟩ := eventually_pow_le_exp_half 44 (by norm_num : (0 : ℝ) < 1)
  -- Constants for Rouché & uniform resolvent bounds
  set d'n : ℝ := ‖deriv (fun w => schurS eL (1 - innerSin ν w)) (Ω₁ : ℂ)‖
  have hd'n_pos : 0 < d'n := norm_pos_iff.mpr hd'0
  set K_lip : ℝ := 32 * M_B ^ 2 * (M_T + 1) ^ 2
  have hKlip_pos : 0 < K_lip := by positivity
  set CN : ℝ := 4 / (3 * d'n) * (K_lip * CN_in)
  have hCN_pos : 0 < CN := by positivity
  set M_off : ℝ := max (max C_ν M_K) 2
  have hMoff_pos : 0 < M_off := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hc0_pos : 0 < Ω₁ - ρ := by linarith
  set C_circ : ℝ := C_ord * (1 / (Ω₁ - ρ) + M_K / (Ω₁ - ρ) ^ 2)
  have hCcirc_pos : 0 < C_circ := by have := C_ord_pos; positivity
  set C_out : ℝ := max (max C_circ (ρ * C_circ))
    (max (C_ord * (1 + M_off)) (C_ord * (1 + 2 / C_ext)))
  have hCout_pos : 0 < C_out := lt_of_lt_of_le (lt_of_lt_of_le hCcirc_pos (le_max_left _ _)) (le_max_left _ _)
  set B_big : ℝ := max (max (16 * M_B * CN_in * 3 ^ 44 + 1)
      (16 * K_lip * CN_in * 3 ^ 44 / (ρ * d'n) + 1))
    (max (c_strip * 3 / ε_col + 1) (max (A₀ * 3 ^ 14 + 1) (CN * 3 ^ 44 / ρ + 1)))
  have hBbig_pos : 0 < B_big := by
    have : 0 < 16 * M_B * CN_in * 3 ^ 44 + 1 := by positivity
    exact lt_of_lt_of_le this ((le_max_left _ _).trans (le_max_left _ _))
  set L₀ : ℝ := max (max L₁ 100) (2 * Real.log (B_big + 1) + 10)
  set β₀ : ℝ := max (max (max β_int β_col) (max β_ext β_in))
    (max (max β_ord β_inter) (max (max β_d β_mu) (Real.exp L₀)))
  refine ⟨hν1, hν2, Ω₁, ρ, C_out, CN, C_inter, β₀, hΩ₁, hρ, hρ_lt, hCout_pos, hCN_pos, hC_inter,
    huniq_RHP, fun β hβ => ?_⟩
  simp only [β₀, ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ_int, hβ_col⟩, ⟨hβ_ext, hβ_in⟩⟩, ⟨⟨hβ_ord, hβ_inter⟩, ⟨⟨hβ_d, hβ_mu⟩, hβ_e⟩⟩⟩ := hβ
  set a := (mZero K K' β ν).2.2.2.1
  -- Extract all component packages at `β`
  obtain ⟨ha, Pr, Γ, Φ, R, Ps, hPs0, hPE, hPμ, hPμ0, hPF, HΓ, HΦ, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hsr_n, hord_z⟩ := hord β hβ_ord
  obtain ⟨_, Pr_int, Γ_int, Φ_int, R_int, Ps_int, hPs_int0, hPE_int, hPμ_int, _, hPF_int,
    HΓ_int, HΦ_int, HR_int, ⟨ξm_int, hξm_int, hmax_int, hPs_int_eq⟩, hint_z⟩ := hint β hβ_int
  obtain ⟨_, Pr_col, Γ_col, Φ_col, R_col, Ps_col, hPs_col0, hPE_col, hPμ_col, _, hPF_col,
    HΓ_col, HΦ_col, HR_col, ⟨ξm_col, hξm_col, hmax_col, hPs_col_eq⟩, hcol_z⟩ := hcol β hβ_col
  obtain ⟨_, Pr_ext, Γ_ext, Φ_ext, R_ext, Ps_ext, hPs_ext0, hPE_ext, hPμ_ext, _, hPF_ext,
    HΓ_ext, HΦ_ext, HR_ext, ⟨ξm_ext, hξm_ext, hmax_ext, hPs_ext_eq⟩, hext_z⟩ := hext β hβ_ext
  obtain ⟨_, Pr_in, Γ_in, Φ_in, Ps_in, hPs_in0, hPE_in, hPμ_in, _, hPF_in,
    HΓ_in, HΦ_in, ⟨ξm_in, hξm_in, hmax_in, hPs_in_eq⟩, hin_z⟩ := hin β hβ_in
  obtain ⟨_, Pr_ir, _, _, R_ir, Ps_ir, hPs_ir0, hPE_ir, hPμ_ir, _, hPF_ir, _, _, HR_ir,
    ⟨ξm_ir, hξm_ir, hmax_ir, hPs_ir_eq⟩, hir_z⟩ := hinter β hβ_inter
  obtain ⟨ξm_d, hξm_d, hmax_d, -, -, Fa, _, hβP_d, ha5, _, ha3, -, -, -, -, -, -⟩ :=
    hdat β hβ_d ν ⟨hν1, hν2.le⟩
  obtain ⟨ha_mu, -, -⟩ := hmu β hβ_mu ν ⟨hν1, hν2.le⟩
  -- Unify all `Ps_* = Ps`
  have hPs_int_e : Ps_int = Ps := by
    rw [hPs_int_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_int ξm hξm) (hmax ξm_int hξm_int)]
  have hPs_col_e : Ps_col = Ps := by
    rw [hPs_col_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_col ξm hξm) (hmax ξm_col hξm_col)]
  have hPs_ext_e : Ps_ext = Ps := by
    rw [hPs_ext_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_ext ξm hξm) (hmax ξm_ext hξm_ext)]
  have hPs_in_e : Ps_in = Ps := by
    rw [hPs_in_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_in ξm hξm) (hmax ξm_in hξm_in)]
  have hPs_ir_e : Ps_ir = Ps := by
    rw [hPs_ir_eq, hPs_eq]; unfold asmP; rw [le_antisymm (hmax_ir ξm hξm) (hmax ξm_ir hξm_ir)]
  have hPs_d_e : asmP K K' β ν (mZero K K' β ν) ξm_d = Ps := by
    rw [hPs_eq]; unfold asmP; rw [le_antisymm (hmax_d ξm hξm) (hmax ξm_d hξm_d)]
  rw [hPs_d_e] at hβP_d ha3
  -- Obtain holomorphic / compact resolvent families equal to `Γ, Φ, R`
  obtain ⟨Γ₀, HΓ₀, hΓ₀d, -, hΓ₀c⟩ := thermal_resolvent_family ha
  obtain ⟨Φ₀, HΦ₀, hΦ₀d, -, -⟩ := fuel_resolvent_family ha hν1 hν2.le Pr.Vm
  obtain ⟨R₀, HR₀, hR₀d, hR₀o, hR₀c⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hΓ_eq : ∀ z ∈ nonEig (ouGenLin ha), Γ z = Γ₀ z := fun z hz => isResolventOn_eq_at HΓ HΓ₀ hz
  have hΦ_eq : ∀ z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm), Φ z = Φ₀ z :=
    fun z hz => isResolventOn_eq_at HΦ HΦ₀ hz
  have hR_eq : ∀ z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)), R z = R₀ z :=
    fun z hz => isResolventOn_eq_at HR HR₀ hz
  -- Scale estimates at `β`
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hMinter_le : M_inter * a ≤ A₀ * a ^ 2 := by
    have h1 : M_inter ≤ a := (le_max_left _ _).trans (le_max_left _ _) |>.trans ha_mu
    nlinarith only [h1, hA₀, ha]
  have hMord_le : max (16 * c_strip) 10 * a ≤ A₀ * a ^ 2 := by
    have h1 : max (16 * c_strip) 10 ≤ a := (le_max_right _ _).trans (le_max_left _ _) |>.trans ha_mu
    nlinarith only [h1, hA₀, ha]
  have hlogPs : L₀ ≤ Real.log Ps :=
    ((Real.le_log_iff_exp_le Fa.hβ).mpr hβ_e).trans (Real.log_le_log Fa.hβ hβP_d)
  have hBbig_Ps : B_big * Real.log Ps ^ 44 ≤ Ps := by
    have h1 : B_big ≤ Real.exp (Real.log Ps / 2) := by
      have h2 : 2 * Real.log (B_big + 1) + 10 ≤ Real.log Ps := le_trans (le_max_right _ _) hlogPs
      calc B_big ≤ B_big + 1 := by linarith
        _ = Real.exp (Real.log (B_big + 1)) := (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp (Real.log Ps / 2) := Real.exp_le_exp.mpr (by linarith only [h2])
    have h2 : Real.log Ps ^ 44 ≤ Real.exp (Real.log Ps / 2) := by
      simpa [one_mul] using hL₁ (Real.log Ps) (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hlogPs)
    calc B_big * Real.log Ps ^ 44
        ≤ Real.exp (Real.log Ps / 2) * Real.exp (Real.log Ps / 2) :=
          mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (Real.log Ps) := by rw [← Real.exp_add]; congr 1; ring
      _ = Ps := Real.exp_log hPs0
  have hlogPs100 : 100 ≤ Real.log Ps := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogPs
  have hPs1 : 1 ≤ Ps := by
    have := Real.add_one_le_exp (Real.log Ps)
    rw [Real.exp_log hPs0] at this; linarith only [this, hlogPs100]
  have ha44_log : a ^ 44 ≤ 3 ^ 44 * Real.log Ps ^ 44 := by
    calc a ^ 44 ≤ (3 * Real.log Ps) ^ 44 := pow_le_pow_left₀ ha.le ha3 44
      _ = 3 ^ 44 * Real.log Ps ^ 44 := by ring
  have hBbig_le_Ps : B_big ≤ Ps :=
    (le_mul_of_one_le_right hBbig_pos.le (one_le_pow₀ (by linarith only [hlogPs100]))).trans hBbig_Ps
  have hstrip_col : c_strip * a / Ps ^ 2 ≤ ε_col := by
    have h1 : c_strip * 3 / ε_col ≤ B_big :=
      le_trans (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have hlp1 : Real.log Ps ≤ Real.log Ps ^ 44 := by
      calc Real.log Ps = Real.log Ps ^ 1 := (pow_one _).symm
        _ ≤ Real.log Ps ^ 44 := pow_le_pow_right₀ (by linarith only [hlogPs100]) (by norm_num)
    have h2 : c_strip * a / ε_col ≤ Ps := by
      calc c_strip * a / ε_col ≤ (c_strip * 3 / ε_col) * Real.log Ps := by
            rw [show c_strip * a / ε_col = (c_strip / ε_col) * a by ring,
              show (c_strip * 3 / ε_col) * Real.log Ps = (c_strip / ε_col) * (3 * Real.log Ps) by ring]
            exact mul_le_mul_of_nonneg_left ha3 (by positivity)
        _ ≤ B_big * Real.log Ps ^ 44 := mul_le_mul h1 hlp1 (by positivity) (by positivity)
        _ ≤ Ps := hBbig_Ps
    have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
    rw [div_le_iff₀ (sq_pos_of_pos hPs0)]
    rw [div_le_iff₀ hε_col] at h2
    nlinarith only [h2, hPs_sq, hε_col]
  have hΩ_lo_disc : a ^ (-(12 : ℤ)) ≤ Ω₁ - 3 * ρ := by
    have hpos3 : 0 < Ω₁ - 3 * ρ := by linarith
    have h1 : 1 / (Ω₁ - 3 * ρ) ≤ a := by
      have h0 : 1 / (Ω₁ - 3 * ρ) + 1 ≤ a :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans ha_mu
      linarith only [h0]
    have ha12 : a ≤ a ^ 12 := by
      calc a = a ^ 1 := (pow_one a).symm
        _ ≤ a ^ 12 := pow_le_pow_right₀ ha1 (by norm_num)
    rw [show a ^ (-(12 : ℤ)) = 1 / a ^ 12 by rw [zpow_neg, one_div]; norm_cast,
      div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hpos3] at h1
    nlinarith only [h1, ha12, hpos3]
  have hA0_a14_Ps : A₀ * a ^ 14 ≤ Ps := by
    have ha14 : a ^ 14 ≤ 3 ^ 14 * Real.log Ps ^ 14 := by
      calc a ^ 14 ≤ (3 * Real.log Ps) ^ 14 := pow_le_pow_left₀ ha.le ha3 14
        _ = 3 ^ 14 * Real.log Ps ^ 14 := by ring
    have h1 : A₀ * 3 ^ 14 ≤ B_big :=
      le_trans (by linarith) ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hlp14 : Real.log Ps ^ 14 ≤ Real.log Ps ^ 44 :=
      pow_le_pow_right₀ (by linarith only [hlogPs100]) (by norm_num)
    calc A₀ * a ^ 14 ≤ (A₀ * 3 ^ 14) * Real.log Ps ^ 14 := by
          have : 0 ≤ A₀ := by positivity
          have := mul_le_mul_of_nonneg_left ha14 this; linarith only [this, show A₀ * (3 ^ 14 * Real.log Ps ^ 14) = (A₀ * 3 ^ 14) * Real.log Ps ^ 14 by ring]
      _ ≤ B_big * Real.log Ps ^ 44 := mul_le_mul h1 hlp14 (by positivity) hBbig_pos.le
      _ ≤ Ps := hBbig_Ps
  set η_β : ℝ := CN_in * a ^ 44 / Ps
  have hη_β0 : 0 ≤ η_β := by positivity
  have hη_B : η_β ≤ 1 / (16 * M_B) := by
    have h1 : 16 * M_B * CN_in * 3 ^ 44 ≤ B_big :=
      le_trans (by linarith) ((le_max_left _ _).trans (le_max_left _ _))
    rw [show η_β = CN_in * a ^ 44 / Ps from rfl, div_le_div_iff₀ hPs0 (by positivity)]
    calc CN_in * a ^ 44 * (16 * M_B) = (16 * M_B * CN_in) * a ^ 44 := by ring
      _ ≤ (16 * M_B * CN_in) * (3 ^ 44 * Real.log Ps ^ 44) :=
          mul_le_mul_of_nonneg_left ha44_log (by positivity)
      _ = (16 * M_B * CN_in * 3 ^ 44) * Real.log Ps ^ 44 := by ring
      _ ≤ B_big * Real.log Ps ^ 44 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ 1 * Ps := by linarith only [hBbig_Ps]
  have hη_rouche : 8 * (K_lip * η_β) < ρ * d'n := by
    have h1 : 16 * K_lip * CN_in * 3 ^ 44 / (ρ * d'n) < B_big :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans (le_max_left _ _))
    have h2 : 16 * K_lip * CN_in * a ^ 44 / (ρ * d'n) < Ps := by
      have hlp44 : 1 ≤ Real.log Ps ^ 44 := one_le_pow₀ (by linarith only [hlogPs100])
      calc 16 * K_lip * CN_in * a ^ 44 / (ρ * d'n)
          ≤ (16 * K_lip * CN_in * 3 ^ 44 / (ρ * d'n)) * Real.log Ps ^ 44 := by
            rw [show 16 * K_lip * CN_in * a ^ 44 / (ρ * d'n) =
                (16 * K_lip * CN_in / (ρ * d'n)) * a ^ 44 by ring,
              show (16 * K_lip * CN_in * 3 ^ 44 / (ρ * d'n)) * Real.log Ps ^ 44 =
                (16 * K_lip * CN_in / (ρ * d'n)) * (3 ^ 44 * Real.log Ps ^ 44) by ring]
            exact mul_le_mul_of_nonneg_left ha44_log (by positivity)
        _ < B_big * Real.log Ps ^ 44 := mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ Ps := hBbig_Ps
    rw [div_lt_iff₀ (by positivity)] at h2
    have h3 : 8 * (K_lip * η_β) = (8 * K_lip * CN_in * a ^ 44) / Ps := by simp only [η_β]; ring
    rw [h3, div_lt_iff₀ hPs0]
    have hnn : 0 ≤ K_lip * CN_in * a ^ 44 := by positivity
    nlinarith only [h2, hnn]
  have hCN_lt_ρ : CN * a ^ 44 / Ps < ρ := by
    have h1 : CN * 3 ^ 44 / ρ < B_big :=
      lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have h2 : CN * a ^ 44 / ρ < Ps := by
      calc CN * a ^ 44 / ρ ≤ (CN * 3 ^ 44 / ρ) * Real.log Ps ^ 44 := by
            rw [show CN * a ^ 44 / ρ = (CN / ρ) * a ^ 44 by ring,
              show (CN * 3 ^ 44 / ρ) * Real.log Ps ^ 44 = (CN / ρ) * (3 ^ 44 * Real.log Ps ^ 44) by ring]
            exact mul_le_mul_of_nonneg_left ha44_log (by positivity)
        _ < B_big * Real.log Ps ^ 44 := mul_lt_mul_of_pos_right h1 (by positivity)
        _ ≤ Ps := hBbig_Ps
    rw [div_lt_iff₀ hρ] at h2; rw [div_lt_iff₀ hPs0]; linarith only [h2]
  -- Step 2: Uniform invertibility of `1 - S_z` outside the disc `ball (Ps² Ω₁) (ρ Ps²)`
  have hoff_S : ∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
      ρ ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ →
      IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
      ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ M_off ∧
      (C_ext * Ps ^ 2 ≤ ‖z‖ →
        ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ 2) ∧
      (‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ = ρ →
        ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ M_K) := by
    intro z hzre hzlo hfar
    set Ω : ℂ := z / ((Ps ^ 2 : ℝ) : ℂ)
    have hΩ_norm : ‖Ω‖ = ‖z‖ / Ps ^ 2 := by
      simp only [Ω, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
    have hz_eq_Ω : ((Ps ^ 2 : ℝ) : ℂ) * Ω = z := by
      simp only [Ω]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')]
    have hΩ_re : -ε_col ≤ Ω.re := by
      have he : Ω.re = z.re / Ps ^ 2 := by
        simp only [Ω, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      rw [he]
      have h1 : -(c_strip * a) / Ps ^ 2 ≤ z.re / Ps ^ 2 :=
        div_le_div_of_nonneg_right hzre (sq_nonneg Ps)
      rw [neg_div] at h1; linarith only [h1, hstrip_col]
    -- Helper: transfer `IsUnit` and inverse bound from `Pr_X, Γ_X, Φ_X` to `Pr, Γ, Φ`
    have htr_ext : C_ext * Ps ^ 2 ≤ ‖z‖ →
        IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
        ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ 2 := fun hze => by
      have hze' : C_ext * Ps_ext ^ 2 ≤ ‖z‖ := by rwa [hPs_ext_e]
      obtain ⟨hzΓe, hzΦe, -, -, -, -, huSe, -, hinvSe⟩ := hext_z z hzre hze'
      obtain ⟨-, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le (by rw [hPE_ext, hPE])
        (by rw [hPμ_ext, hPμ]) (fun x => by rw [hPF_ext x, hPF x]) HΓ_ext HΓ HΦ_ext HΦ hzΓe hzΦe
      rw [hSeq] at huSe hinvSe; exact ⟨huSe, hinvSe⟩
    have htr_col : δ ≤ ‖Ω‖ → ‖Ω‖ ≤ C_ext' →
        IsUnit (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z)) ∧
        ‖Ring.inverse (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ z) (Φ z))‖ ≤ M_K := fun hδlo hChi => by
      have hΩK : Ω ∈ K_col := ⟨hΩ_re, hδlo, hChi, hfar⟩
      have hre' : -(c_strip * a) ≤ (((Ps_col ^ 2 : ℝ) : ℂ) * Ω).re := by
        rw [hPs_col_e, hz_eq_Ω]; exact hzre
      obtain ⟨hzΓc, hzΦc, -, -, huSc, -, hinvSc⟩ := hcol_z Ω hΩK hre'
      rw [hPs_col_e, hz_eq_Ω] at hzΓc hzΦc huSc hinvSc
      obtain ⟨-, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le (by rw [hPE_col, hPE])
        (by rw [hPμ_col, hPμ]) (fun x => by rw [hPF_col x, hPF x]) HΓ_col HΓ HΦ_col HΦ hzΓc hzΦc
      rw [hSeq] at huSc hinvSc; exact ⟨huSc, hinvSc⟩
    have hcirc_col : ‖Ω - (Ω₁ : ℂ)‖ = ρ → δ ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ C_ext' := fun hsp => by
      have h1 : Ω₁ - ρ ≤ ‖Ω‖ := by
        have htri := norm_sub_norm_le (Ω₁ : ℂ) Ω
        rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ₁, hsp] at htri
        linarith only [htri]
      have h2 : ‖Ω‖ ≤ Ω₁ + ρ := by
        have htri := norm_add_le (Ω - (Ω₁ : ℂ)) (Ω₁ : ℂ)
        rw [sub_add_cancel, hsp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ₁] at htri
        linarith only [htri]
      exact ⟨le_trans (min_le_right _ _) (by linarith), h2.trans (by linarith only [hCext'_ge, hΩ₁, hρ])⟩
    by_cases h1 : C_ext * Ps ^ 2 ≤ ‖z‖
    · obtain ⟨hu, hinv⟩ := htr_ext h1
      refine ⟨hu, hinv.trans (le_max_right _ _), fun _ => hinv, fun hsp => ?_⟩
      obtain ⟨hδl, hCh⟩ := hcirc_col hsp
      exact (htr_col hδl hCh).2
    · push Not at h1
      by_cases h2 : δ ≤ ‖Ω‖
      · have hChi : ‖Ω‖ ≤ C_ext' := by
          have : ‖Ω‖ ≤ C_ext := by rw [hΩ_norm, div_le_iff₀ (sq_pos_of_pos hPs0)]; exact h1.le
          exact this.trans hCext'_ext
        obtain ⟨hu, hinv⟩ := htr_col h2 hChi
        exact ⟨hu, hinv.trans ((le_max_right _ _).trans (le_max_left _ _)),
          fun h => False.elim (not_le.mpr h1 h), fun _ => hinv⟩
      · push Not at h2
        have hz_int : ‖z‖ ≤ δ_ν * Ps_int ^ 2 := by
          rw [hPs_int_e]
          have hδle : δ ≤ δ_ν := (min_le_left _ _).trans (by linarith)
          rw [hΩ_norm, div_lt_iff₀ (sq_pos_of_pos hPs0)] at h2
          nlinarith only [h2, hδle, sq_nonneg Ps]
        obtain ⟨hzΓi, hzΦi, -, -, huSi, -, hinvSi⟩ := hint_z z hzre hzlo hz_int
        obtain ⟨-, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le (by rw [hPE_int, hPE])
          (by rw [hPμ_int, hPμ]) (fun x => by rw [hPF_int x, hPF x]) HΓ_int HΓ HΦ_int HΦ hzΓi hzΦi
        rw [hSeq] at huSi hinvSi
        exact ⟨huSi, hinvSi.trans ((le_max_left _ _).trans (le_max_left _ _)),
          fun h => False.elim (not_le.mpr h1 h),
          fun hsp => False.elim (not_le.mpr h2 (hcirc_col hsp).1)⟩
  -- Step 3: Ordinary resolvent bounds off the disc
  have hoff_R : ∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
      ρ ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ →
      z ∈ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ∧
      (Ps ^ 2 / a ^ 12 ≤ ‖z‖ → ‖R z‖ ≤ C_out * a ^ 24 / Ps ^ 2) ∧
      (C_ext * Ps ^ 2 ≤ ‖z‖ → ‖R z‖ ≤ C_out / ‖z‖) ∧
      (‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ = ρ → ‖R z‖ ≤ C_circ / Ps ^ 2) ∧
      (‖z‖ ≤ Ps ^ 2 / a ^ 12 →
        ‖R z‖ ≤ C_inter / ‖z‖ + C_inter * Real.sqrt a * (1 + a ^ 2 / ‖z‖) ^ 2 * ‖z‖ ^ (-(3 / 4 : ℝ)) ∧
        ‖R z‖ ≤ 2 * C_inter * (a + 1) ^ 3) := by
    intro z hzre hzlo hfar
    obtain ⟨huS, hMoff, hMext, hMcirc⟩ := hoff_S z hzre hzlo hfar
    have hzR : max (16 * c_strip) 10 * a ≤ ‖z‖ := hMord_le.trans hzlo
    obtain ⟨-, -, hzL, hRz⟩ := hord_z z hzre hzR huS
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzlo
    refine ⟨hzL, ?_, ?_, ?_, ?_⟩
    · -- `Ps ^ 2 / a ^ 12 ≤ ‖z‖ → ‖R z‖ ≤ C_out * a ^ 24 / Ps ^ 2`
      intro hbig
      have hscale := fast_ordinary_scale hPs0 ha hbig
      have h1 : 1 / ‖z‖ ≤ a ^ 24 / Ps ^ 2 := by
        have h12 : 1 / ‖z‖ ≤ a ^ 12 / Ps ^ 2 := by
          rw [div_le_div_iff₀ hzpos (sq_pos_of_pos hPs0)]
          rw [div_le_iff₀ (by positivity)] at hbig; linarith only [hbig]
        have ha12_24 : a ^ 12 ≤ a ^ 24 := pow_le_pow_right₀ ha1 (by norm_num)
        exact h12.trans (div_le_div_of_nonneg_right ha12_24 (sq_nonneg Ps))
      have hC_ge : C_ord * (1 + M_off) ≤ C_out :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      calc ‖R z‖ ≤ C_ord / ‖z‖ + C_ord * Ps ^ 2 / ‖z‖ ^ 2 * M_off :=
            hRz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hMoff (by have := C_ord_pos; positivity)))
        _ = C_ord * (1 / ‖z‖) + C_ord * M_off * (Ps ^ 2 / ‖z‖ ^ 2) := by ring
        _ ≤ C_ord * (a ^ 24 / Ps ^ 2) + C_ord * M_off * (a ^ 24 / Ps ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 C_ord_pos.le)
              (mul_le_mul_of_nonneg_left hscale (by have := C_ord_pos; positivity))
        _ = (C_ord * (1 + M_off)) * (a ^ 24 / Ps ^ 2) := by ring
        _ ≤ C_out * (a ^ 24 / Ps ^ 2) := mul_le_mul_of_nonneg_right hC_ge (by positivity)
        _ = C_out * a ^ 24 / Ps ^ 2 := by ring
    · -- `C_ext * Ps ^ 2 ≤ ‖z‖ → ‖R z‖ ≤ C_out / ‖z‖`
      intro hext_z'
      have h2 := hMext hext_z'
      have hrat : Ps ^ 2 / ‖z‖ ≤ 1 / C_ext := by
        rw [div_le_div_iff₀ hzpos C_ext_pos]; linarith only [hext_z']
      have hC_ge : C_ord * (1 + 2 / C_ext) ≤ C_out :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc ‖R z‖ ≤ C_ord / ‖z‖ + C_ord * Ps ^ 2 / ‖z‖ ^ 2 * 2 :=
            hRz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (by have := C_ord_pos; positivity)))
        _ = (C_ord + 2 * C_ord * (Ps ^ 2 / ‖z‖)) / ‖z‖ := by field_simp
        _ ≤ (C_ord + 2 * C_ord * (1 / C_ext)) / ‖z‖ :=
            div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left hrat (by have := C_ord_pos; positivity))) hzpos.le
        _ = (C_ord * (1 + 2 / C_ext)) / ‖z‖ := by ring
        _ ≤ C_out / ‖z‖ := div_le_div_of_nonneg_right hC_ge hzpos.le
    · -- `‖z / Ps² - Ω₁‖ = ρ → ‖R z‖ ≤ C_circ / Ps²`
      intro hsp
      have hM := hMcirc hsp
      have hlo_c : (Ω₁ - ρ) * Ps ^ 2 ≤ ‖z‖ := by
        have htri := norm_sub_norm_le (Ω₁ : ℂ) (z / ((Ps ^ 2 : ℝ) : ℂ))
        rw [norm_sub_rev, hsp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ₁,
          norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)] at htri
        rw [← le_div_iff₀ (sq_pos_of_pos hPs0)]
        linarith only [htri]
      have hinv1 : 1 / ‖z‖ ≤ (1 / (Ω₁ - ρ)) / Ps ^ 2 := by
        rw [div_div]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) hlo_c
      have hinv2 : Ps ^ 2 / ‖z‖ ^ 2 ≤ (1 / (Ω₁ - ρ) ^ 2) / Ps ^ 2 := by
        rw [show (1 / (Ω₁ - ρ) ^ 2) / Ps ^ 2 = Ps ^ 2 / ((Ω₁ - ρ) * Ps ^ 2) ^ 2 by field_simp]
        exact div_le_div_of_nonneg_left (sq_nonneg Ps) (by positivity)
          (pow_le_pow_left₀ (by positivity) hlo_c 2)
      calc ‖R z‖ ≤ C_ord / ‖z‖ + C_ord * Ps ^ 2 / ‖z‖ ^ 2 * M_K :=
            hRz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hM (by have := C_ord_pos; positivity)))
        _ = C_ord * (1 / ‖z‖) + C_ord * M_K * (Ps ^ 2 / ‖z‖ ^ 2) := by ring
        _ ≤ C_ord * ((1 / (Ω₁ - ρ)) / Ps ^ 2) + C_ord * M_K * ((1 / (Ω₁ - ρ) ^ 2) / Ps ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hinv1 C_ord_pos.le)
              (mul_le_mul_of_nonneg_left hinv2 (by have := C_ord_pos; positivity))
        _ = C_circ / Ps ^ 2 := by simp only [C_circ]; ring
    · -- `‖z‖ ≤ Ps² / a¹²`: `interresv4_theorem_family`
      intro hsm
      have hlo_ir : M_inter * a ≤ ‖z‖ := hMinter_le.trans hzlo
      have hsm_ir : ‖z‖ ≤ Ps_ir ^ 2 / a ^ 12 := by rwa [hPs_ir_e]
      obtain ⟨-, -, hzL_ir, hb1, hb2⟩ := hir_z z hzre hlo_ir hsm_ir
      obtain ⟨hnon_eq, hReq⟩ := coupled_resolvent_eq_of_profile ha hν1 hν2.le
        (by rw [hPE_ir, hPE]) (by rw [hPμ_ir, hPμ]) (fun x => by rw [hPF_ir x, hPF x]) HR_ir HR
      rw [hReq z hzL_ir] at hb1 hb2
      exact ⟨hb1, hb2⟩
  -- Step 4: Scalar Schur count inside `ball (Ps² Ω₁) (ρ Ps²)` via Rouché + `coupled_rieszP_rank_one`
  set U := gaugeU (a := a) (c₀ := innerC0) hPs0
  set V_Ω : Set ℂ := ball (Ω₁ : ℂ) (5 / 2 * ρ)
  have hV_Ω_open : IsOpen V_Ω := isOpen_ball
  have hcb2_sub : closedBall (Ω₁ : ℂ) (2 * ρ) ⊆ V_Ω := closedBall_subset_ball (by linarith)
  have hV_Ω_sub3 : V_Ω ⊆ ball (Ω₁ : ℂ) (3 * ρ) := Metric.ball_subset_ball (by linarith)
  set V_z : Set ℂ := ball (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) ((5 / 2 * ρ) * Ps ^ 2)
  have hV_z_open : IsOpen V_z := isOpen_ball
  -- Every `Ω ∈ V_Ω` maps to `z = Ps² Ω` inside the `innerfinitev4:theorem` window!
  have hdisc_in : ∀ Ω ∈ V_Ω,
      let z := ((Ps ^ 2 : ℝ) : ℂ) * Ω
      z ∈ nonEig (ouGenLin ha) ∧
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) ∧
      ‖conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z)) - innerSin ν Ω‖ ≤ η_β := by
    intro Ω hΩ
    set z := ((Ps ^ 2 : ℝ) : ℂ) * Ω
    have hΩ_re : (Ω₁ - 3 * ρ) ≤ Ω.re := by
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (Ω - (Ω₁ : ℂ)))).1
      rw [Complex.sub_re, Complex.ofReal_re] at h1
      have h2 : ‖Ω - (Ω₁ : ℂ)‖ < 3 * ρ := by simpa [dist_eq_norm] using hV_Ω_sub3 hΩ
      linarith only [h1, h2]
    have hΩ_lo_n : Ω₁ - 3 * ρ ≤ ‖Ω‖ := by
      have := Complex.abs_re_le_norm Ω; linarith only [hΩ_re, le_abs_self Ω.re, this]
    have hΩ_hi_n : ‖Ω‖ ≤ Ω₁ + 3 * ρ := by
      have htri := norm_add_le (Ω - (Ω₁ : ℂ)) (Ω₁ : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΩ₁] at htri
      have h2 : ‖Ω - (Ω₁ : ℂ)‖ < 3 * ρ := by simpa [dist_eq_norm] using hV_Ω_sub3 hΩ
      linarith only [htri, h2]
    have hz_re : -(c_strip * a) ≤ z.re := by
      have he : z.re = Ps ^ 2 * Ω.re := by
        simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [he]
      have h1 : 0 ≤ Ps ^ 2 * Ω.re := mul_nonneg (sq_nonneg Ps) (by linarith only [hΩ_re, hρ_lt, hΩ₁])
      have h2 : 0 ≤ c_strip * a := mul_nonneg hcs0.le ha.le
      linarith only [h1, h2]
    have hz_div : z / ((Ps_in ^ 2 : ℝ) : ℂ) = Ω := by
      rw [hPs_in_e]; simp only [z]; exact mul_div_cancel_left₀ Ω (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')
    have hz_n : ‖z‖ / Ps_in ^ 2 = ‖Ω‖ := by
      rw [hPs_in_e]; simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
      exact mul_div_cancel_left₀ ‖Ω‖ (sq_pos_of_pos hPs0).ne'
    have hzlo' : a ^ (-(12 : ℤ)) ≤ ‖z‖ / Ps_in ^ 2 := by
      rw [hz_n]; exact hΩ_lo_disc.trans hΩ_lo_n
    have hzhi' : ‖z‖ / Ps_in ^ 2 ≤ Cstar := by
      rw [hz_n]; exact hΩ_hi_n.trans (le_max_right _ _)
    obtain ⟨hzΓ_in, hzΦ_in, hdiff_in⟩ := hin_z z hz_re hzlo' hzhi'
    obtain ⟨hzΦ₀, hSeq⟩ := schurOp_eq_of_profile ha hν1 hν2.le (by rw [hPE_in, hPE])
      (by rw [hPμ_in, hPμ]) (fun x => by rw [hPF_in x, hPF x]) HΓ_in HΓ₀ HΦ_in HΦ₀ hzΓ_in hzΦ_in
    have hUeq : gaugeU (a := a) (c₀ := innerC0) hPs_in0 = U := by
      simp only [U]; subst hPs_in_e; rfl
    rw [hUeq, hSeq, hz_div, hPs_in_e] at hdiff_in
    exact ⟨hzΓ_in, hzΦ₀, hdiff_in⟩
  -- Perturbed Schur block invertibility and scalar Schur bound on `closedBall Ω₁ (2 * ρ)`
  set d_lim : ℂ → ℂ := fun Ω => schurS eL (1 - innerSin ν Ω)
  set S_hat : ℂ → L2R →L[ℂ] L2R := fun Ω =>
    conjU U.symm (schurOp (Pr.Sr hν0) Pr.ME (Γ₀ (((Ps ^ 2 : ℝ) : ℂ) * Ω)) (Φ₀ (((Ps ^ 2 : ℝ) : ℂ) * Ω)))
  set d_β : ℂ → ℂ := fun Ω => schurS eL (1 - S_hat Ω)
  have hV_Ω_B : ∀ Ω ∈ ball (Ω₁ : ℂ) (2 * ρ),
      IsUnit (schurB eL (1 - S_hat Ω)) ∧ ‖d_β Ω - d_lim Ω‖ ≤ K_lip * η_β := fun Ω hΩ => by
    have hcb := ball_subset_closedBall hΩ
    obtain ⟨hB0, hB0n, hT0n⟩ := hB_cb Ω hcb
    obtain ⟨-, -, hdiff⟩ := hdisc_in Ω (hcb2_sub hcb)
    obtain ⟨huB, -, hlip⟩ :=
      schurB_perturb_and_schurS_lip eL_inner_self hMB hMT hη_β0 hB0 hB0n hT0n hdiff hη_B
    exact ⟨huB, hlip⟩
  have hB_cb2 : ∀ Ω ∈ closedBall (Ω₁ : ℂ) (2 * ρ), IsUnit (schurB eL (1 - S_hat Ω)) :=
    fun Ω hΩ => by
      obtain ⟨hB0, hB0n, hT0n⟩ := hB_cb Ω hΩ
      obtain ⟨-, -, hdiff⟩ := hdisc_in Ω (hcb2_sub hΩ)
      exact (schurB_perturb_and_schurS_lip eL_inner_self hMB hMT hη_β0 hB0 hB0n hT0n hdiff hη_B).1
  have hShat_diff : DifferentiableOn ℂ S_hat V_Ω := by
    have hmul : DifferentiableOn ℂ (fun Ω : ℂ => ((Ps ^ 2 : ℝ) : ℂ) * Ω) V_Ω := by fun_prop
    have hmapsΓ : MapsTo (fun Ω : ℂ => ((Ps ^ 2 : ℝ) : ℂ) * Ω) V_Ω (nonEig (ouGenLin ha)) :=
      fun Ω hΩ => (hdisc_in Ω hΩ).1
    have hmapsΦ : MapsTo (fun Ω : ℂ => ((Ps ^ 2 : ℝ) : ℂ) * Ω) V_Ω (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) :=
      fun Ω hΩ => (hdisc_in Ω hΩ).2.1
    have hS_d := schurOpF_differentiableOn (Pr.Sr hν0) Pr.ME (hΓ₀d.comp hmul hmapsΓ) (hΦ₀d.comp hmul hmapsΦ)
    exact (differentiableOn_const (U.toContinuousLinearEquiv : Lp ℂ 2 (ouMeasure a) →L[ℂ] L2R)).clm_comp
      (hS_d.clm_comp (differentiableOn_const (U.symm.toContinuousLinearEquiv : L2R →L[ℂ] Lp ℂ 2 (ouMeasure a))))
  -- Open neighborhood `V_2 = ball Ω₁ (2 * ρ)` for `rouche_unique_simple_zero`
  -- Note: `rouche_unique_simple_zero` needs `closedBall Ω₁ (2 * ρ') ⊆ V`, so apply it with `r = ρ` on `V = ball Ω₁ (2 * ρ)`?
  -- Wait: `closedBall Ω₁ (2 * ρ)` is NOT inside `ball Ω₁ (2 * ρ)`, it IS inside `V_Ω = ball Ω₁ (5/2 * ρ)`!
  -- Actually `schurB` is invertible on `closedBall Ω₁ (2 * ρ)` AND `schurB` invertibility is open, OR even simpler:
  -- apply `rouche_unique_simple_zero` on `V = ball Ω₁ (2 * ρ)` with `r = ρ`? Wait: `rouche_unique_simple_zero` only needs
  -- `ball Ω₁ (2 * ρ) ⊆ V`, NOT `closedBall Ω₁ (2 * ρ) ⊆ V`! Let's check: yes, `rouche_unique_simple_zero` only uses `ball c (2 * r) ⊆ V`!
  -- Let's make `rouche_unique_simple_zero` take `ball c (2 * r) ⊆ V`!
  have hd_lim_d : DifferentiableOn ℂ d_lim (ball (Ω₁ : ℂ) (2 * ρ)) :=
    (schur_data_differentiableOn ((differentiableOn_innerSin hν0).mono
      ((Metric.ball_subset_ball (by linarith : 2 * ρ ≤ 3 * ρ)).trans h3ρ_slit))
      (fun Ω hΩ => (hB_cb Ω (ball_subset_closedBall hΩ)).1)).1
  have hd_β_d : DifferentiableOn ℂ d_β (ball (Ω₁ : ℂ) (2 * ρ)) :=
    (schur_data_differentiableOn (hShat_diff.mono (Metric.ball_subset_ball (by linarith)))
      (fun Ω hΩ => (hV_Ω_B Ω hΩ).1)).1
  obtain ⟨Ω_β, hΩ_β_ball, hΩ_β_zero, hΩ_β_simple, hΩ_β_uniq, hΩ_β_loc⟩ :=
    rouche_unique_simple_zero hρ (by positivity) isOpen_ball subset_rfl
      hd_lim_d hd_β_d hd0 hd'0 hd'_near (fun Ω hΩ => (hV_Ω_B Ω hΩ).2) hη_rouche
  -- Step 5: Transfer via `CoupledRank.coupled_rieszP_rank_one` and `PocketEigen.coupled_rank_one_real`
  set e_β : Lp ℂ 2 (ouMeasure a) := U.symm eL
  have he_β : ⟪e_β, e_β⟫_ℂ = 1 := by
    simp only [e_β, LinearIsometryEquiv.inner_map_map, eL_inner_self]
  set V_z2 : Set ℂ := ball (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (2 * ρ * Ps ^ 2)
  have hVz2_open : IsOpen V_z2 := isOpen_ball
  have hVz2_map : ∀ z ∈ V_z2, z / ((Ps ^ 2 : ℝ) : ℂ) ∈ ball (Ω₁ : ℂ) (2 * ρ) := fun z hz => by
    rw [mem_ball, dist_eq_norm] at hz ⊢
    have hPs2 : 0 < Ps ^ 2 := sq_pos_of_pos hPs0
    have heq : z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ) =
        (z - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) / ((Ps ^ 2 : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hPs0.ne']
    rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hPs2, div_lt_iff₀ hPs2]
    exact hz
  have hVz2_Γ : V_z2 ⊆ nonEig (ouGenLin ha) := fun z hz => by
    have h1 := (hdisc_in (z / ((Ps ^ 2 : ℝ) : ℂ)) (Metric.ball_subset_ball (by linarith) (hVz2_map z hz))).1
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')] at h1
  have hVz2_Φ : V_z2 ⊆ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz => by
    have h1 := (hdisc_in (z / ((Ps ^ 2 : ℝ) : ℂ)) (Metric.ball_subset_ball (by linarith) (hVz2_map z hz))).2.1
    rwa [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')] at h1
  have hVz2_B : ∀ z ∈ V_z2, IsUnit (schurB e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z))) :=
    fun z hz => by
      rw [isUnit_conjU_schurB U eL]
      have h1 := (hV_Ω_B (z / ((Ps ^ 2 : ℝ) : ℂ)) (hVz2_map z hz)).1
      have hze : ((Ps ^ 2 : ℝ) : ℂ) * (z / ((Ps ^ 2 : ℝ) : ℂ)) = z :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')
      simpa only [S_hat, conjU_sub, conjU_one, hze] using h1
  have hs_z_eq : ∀ z ∈ V_z2,
      schurS e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z)) = d_β (z / ((Ps ^ 2 : ℝ) : ℂ)) :=
    fun z hz => by
      have hze : ((Ps ^ 2 : ℝ) : ℂ) * (z / ((Ps ^ 2 : ℝ) : ℂ)) = z :=
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')
      have hB1 : IsUnit (schurB eL (conjU U.symm (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z)))) := by
        simpa only [S_hat, conjU_sub, conjU_one, hze] using (hV_Ω_B (z / ((Ps ^ 2 : ℝ) : ℂ)) (hVz2_map z hz)).1
      rw [conjU_schurS U eL _ hB1]
      simp only [d_β, S_hat, conjU_sub, conjU_one, hze]
  set z₀ : ℂ := ((Ps ^ 2 : ℝ) : ℂ) * Ω_β
  have hz₀_div : z₀ / ((Ps ^ 2 : ℝ) : ℂ) = Ω_β :=
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')
  have hz₀_ball : z₀ ∈ ball (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) := by
    rw [mem_ball, dist_eq_norm] at hΩ_β_ball ⊢
    have heq : z₀ - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) = ((Ps ^ 2 : ℝ) : ℂ) * (Ω_β - (Ω₁ : ℂ)) := by
      simp only [z₀]; push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
    nlinarith only [hΩ_β_ball, sq_pos_of_pos hPs0]
  have hcb_sub : closedBall (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) ⊆ V_z2 :=
    closedBall_subset_ball (by nlinarith only [hρ, sq_pos_of_pos hPs0])
  have hs0_z : schurS e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z₀) (Φ₀ z₀)) = 0 := by
    rw [hs_z_eq z₀ (hcb_sub (ball_subset_closedBall hz₀_ball)), hz₀_div]; exact hΩ_β_zero
  have hs'_z : deriv (fun z => schurS e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z))) z₀ ≠ 0 := by
    have hcomp : HasDerivAt (fun z : ℂ => d_β (z / ((Ps ^ 2 : ℝ) : ℂ)))
        (deriv d_β Ω_β * (((Ps ^ 2 : ℝ) : ℂ))⁻¹) z₀ := by
      have h1 : DifferentiableAt ℂ d_β (z₀ / ((Ps ^ 2 : ℝ) : ℂ)) := by
        rw [hz₀_div]
        exact hd_β_d.differentiableAt (isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hΩ_β_ball))
      have h2 : HasDerivAt (fun z : ℂ => z / ((Ps ^ 2 : ℝ) : ℂ)) (((Ps ^ 2 : ℝ) : ℂ)⁻¹) z₀ := by
        simpa only [one_div] using (hasDerivAt_id' z₀).div_const (((Ps ^ 2 : ℝ) : ℂ))
      have := h1.hasDerivAt.comp z₀ h2
      rwa [hz₀_div] at this
    have hev : (fun z => schurS e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z))) =ᶠ[𝓝 z₀]
        fun z => d_β (z / ((Ps ^ 2 : ℝ) : ℂ)) :=
      Filter.Eventually.mono (hVz2_open.mem_nhds (hcb_sub (ball_subset_closedBall hz₀_ball))) hs_z_eq
    rw [(hcomp.congr_of_eventuallyEq hev).deriv]
    exact mul_ne_zero hΩ_β_simple (inv_ne_zero (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne'))
  have hsne_z : ∀ z ∈ closedBall (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2), z ≠ z₀ →
      schurS e_β (1 - schurOp (Pr.Sr hν0) Pr.ME (Γ₀ z) (Φ₀ z)) ≠ 0 := fun z hz hne h0 => by
    rw [hs_z_eq z (hcb_sub hz)] at h0
    have hz_cb_Ω : z / ((Ps ^ 2 : ℝ) : ℂ) ∈ closedBall (Ω₁ : ℂ) ρ := by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      have heq : z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ) =
          (z - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) / ((Ps ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hPs0.ne']
      rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0),
        div_le_iff₀ (sq_pos_of_pos hPs0)]
      exact hz
    have hΩe : z / ((Ps ^ 2 : ℝ) : ℂ) = Ω_β := hΩ_β_uniq _ hz_cb_Ω h0
    apply hne
    rw [← mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne'), hΩe]
  obtain ⟨hsp_nonEig, ⟨u₀, hu₀_ne, hu₀_eig⟩, hrank0⟩ :=
    coupled_rieszP_rank_one Pr ha hν1 hν2.le hν0 HΓ₀ hΓ₀d hΓ₀c HΦ₀ hΦ₀d HR₀ hR₀d he_β
      hVz2_open hVz2_Γ hVz2_Φ hcb_sub hVz2_B hz₀_ball hs0_z hs'_z hsne_z
  -- Reality of `z₀` via `coupled_rank_one_real`
  obtain ⟨lam_c, hlam_im, hlam_ball, -, hlam_uniq⟩ :=
    coupled_rank_one_real ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) HR₀ hR₀d hR₀o hR₀c
      (Complex.ofReal_im _) (by positivity) hsp_nonEig hrank0
  have hz₀_eq_lam : z₀ = lam_c := hlam_uniq u₀ z₀ hu₀_ne hu₀_eig (mem_ball.mp hz₀_ball)
  set lam_f : ℝ := lam_c.re
  have hz₀_real : z₀ = (lam_f : ℂ) := by
    rw [hz₀_eq_lam]; exact Complex.ext rfl (by simp [hlam_im])
  have hlam_asy : |lam_f / Ps ^ 2 - Ω₁| ≤ CN * a ^ 44 / Ps := by
    have heq : (lam_f / Ps ^ 2 - Ω₁ : ℝ) = (Ω_β - (Ω₁ : ℂ)).re := by
      have : (Ω_β : ℂ) = ((lam_f / Ps ^ 2 : ℝ) : ℂ) := by
        rw [← hz₀_div, hz₀_real]; simp only [Complex.ofReal_div]
      rw [this, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
    have h1 : |lam_f / Ps ^ 2 - Ω₁| ≤ ‖Ω_β - (Ω₁ : ℂ)‖ := by
      rw [heq]; exact Complex.abs_re_le_norm _
    calc |lam_f / Ps ^ 2 - Ω₁| ≤ 4 / (3 * d'n) * (K_lip * η_β) := h1.trans hΩ_β_loc
      _ = CN * a ^ 44 / Ps := by simp only [CN, η_β]; ring
  have hlam_lt_ρ : |lam_f / Ps ^ 2 - Ω₁| < ρ := lt_of_le_of_lt hlam_asy hCN_lt_ρ
  have hlam_pos : 0 < lam_f :=
    fast_eigenvalue_positive hPs0 hlam_asy (lt_of_lt_of_le hCN_lt_ρ (by linarith only [hρ_lt, hΩ₁]))
  -- Circle `𝒞_f` resolvent & projection bounds
  have hsp_R_eq : rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) =
      rieszP R₀ (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) := by
    unfold rieszP cInt
    congr 1
    exact circleIntegral.integral_congr (by positivity) fun z hz => by rw [hR_eq z (hsp_nonEig hz)]
  have hsp_bound : ∀ z ∈ sphere (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2), ‖R z‖ ≤ C_circ / Ps ^ 2 := by
    intro z hz
    have hdist : ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖ = ρ := by
      rw [mem_sphere, dist_eq_norm] at hz
      have heq : z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ) =
          (z - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) / ((Ps ^ 2 : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hPs0.ne']
      rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0), hz]
      field_simp
    have hΩ_re : Ω₁ - ρ ≤ (z / ((Ps ^ 2 : ℝ) : ℂ)).re := by
      have h1 := (abs_le.mp (Complex.abs_re_le_norm (z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)))).1
      rw [Complex.sub_re, Complex.ofReal_re, hdist] at h1; linarith only [h1]
    have hz_re : -(c_strip * a) ≤ z.re := by
      have he : z.re = Ps ^ 2 * (z / ((Ps ^ 2 : ℝ) : ℂ)).re := by
        have h1 : z = ((Ps ^ 2 : ℝ) : ℂ) * (z / ((Ps ^ 2 : ℝ) : ℂ)) :=
          (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hPs0).ne')).symm
        conv_lhs => rw [h1]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [he]
      have hpos1 : 0 ≤ Ps ^ 2 * (z / ((Ps ^ 2 : ℝ) : ℂ)).re :=
        mul_nonneg (sq_nonneg Ps) (by linarith only [hΩ_re, hρ_lt, hΩ₁])
      have hpos2 : 0 ≤ c_strip * a := mul_nonneg hcs0.le ha.le
      linarith only [hpos1, hpos2]
    have hz_lo : A₀ * a ^ 2 ≤ ‖z‖ := by
      have h1 : (Ω₁ - ρ) * Ps ^ 2 ≤ ‖z‖ := by
        have h2 := Complex.abs_re_le_norm (z / ((Ps ^ 2 : ℝ) : ℂ))
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)] at h2
        rw [← le_div_iff₀ (sq_pos_of_pos hPs0)]
        linarith only [hΩ_re, le_abs_self (z / ((Ps ^ 2 : ℝ) : ℂ)).re, h2]
      -- Since `A₀ * a ^ 2 ≤ Ps ^ 2 / a ^ 12 ≤ (Ω₁ - ρ) * Ps ^ 2`
      have h2 : A₀ * a ^ 2 ≤ (Ω₁ - ρ) * Ps ^ 2 := by
        have h3 : (Ω₁ - 3 * ρ) ≤ Ω₁ - ρ := by linarith only [hρ]
        have h4 : a ^ (-(12 : ℤ)) ≤ Ω₁ - ρ := hΩ_lo_disc.trans h3
        rw [show a ^ (-(12 : ℤ)) = 1 / a ^ 12 by rw [zpow_neg, one_div]; norm_cast,
          div_le_iff₀ (by positivity)] at h4
        have hPs_sq : Ps ≤ Ps ^ 2 := by nlinarith only [hPs1]
        have h5 : A₀ * a ^ 14 ≤ Ps ^ 2 := hA0_a14_Ps.trans hPs_sq
        have h6 : (A₀ * a ^ 2) * a ^ 12 ≤ ((Ω₁ - ρ) * Ps ^ 2) * a ^ 12 := by
          have heq : (A₀ * a ^ 2) * a ^ 12 = A₀ * a ^ 14 := by ring
          have heq2 : ((Ω₁ - ρ) * Ps ^ 2) * a ^ 12 = Ps ^ 2 * ((Ω₁ - ρ) * a ^ 12) := by ring
          rw [heq, heq2]
          exact h5.trans (le_mul_of_one_le_right (sq_nonneg Ps) h4)
        exact le_of_mul_le_mul_right h6 (by positivity)
      exact h2.trans h1
    exact (hoff_R z hz_re hz_lo hdist.ge).2.2.2.1 hdist
  have hPf_norm : ‖rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)‖ ≤ C_out := by
    have h1 : ‖rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)‖ ≤
        ρ * Ps ^ 2 * (C_circ / Ps ^ 2) := by
      have hpi : 0 < Real.pi := Real.pi_pos
      have hint := circleIntegral.norm_integral_le_of_norm_le_const (f := fun z => (1 : ℂ) • R z)
        (c := ((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (R := ρ * Ps ^ 2) (C := C_circ / Ps ^ 2) (by positivity)
        (fun z hz => by rw [one_smul]; exact hsp_bound z hz)
      have hnorm_fac : ‖((2 * (Real.pi : ℂ) * I)⁻¹)‖ = (2 * Real.pi)⁻¹ := by
        rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hpi, show ‖(2 : ℂ)‖ = 2 by norm_num]
      calc ‖rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)‖
          = ‖(2 * (Real.pi : ℂ) * I)⁻¹ •
              ∮ z in C(((Ps ^ 2 * Ω₁ : ℝ) : ℂ), ρ * Ps ^ 2), (1 : ℂ) • R z‖ := rfl
        _ = (2 * Real.pi)⁻¹ *
              ‖∮ z in C(((Ps ^ 2 * Ω₁ : ℝ) : ℂ), ρ * Ps ^ 2), (1 : ℂ) • R z‖ := by
            rw [norm_smul, hnorm_fac]
        _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (ρ * Ps ^ 2) * (C_circ / Ps ^ 2)) :=
            mul_le_mul_of_nonneg_left hint (by positivity)
        _ = ρ * Ps ^ 2 * (C_circ / Ps ^ 2) := by field_simp [hpi.ne']
    have h2 : ρ * Ps ^ 2 * (C_circ / Ps ^ 2) = ρ * C_circ := by field_simp
    rw [h2] at h1
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hPf_idem : rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) *
      rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) =
      rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) := by
    rw [hsp_R_eq]; exact rieszP_idem HR₀ hR₀o hR₀d (by positivity) hsp_nonEig
  have hPf_rank : Module.finrank ℂ (LinearMap.range
      (rieszP R (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2) :
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) = 1 := by
    rw [hsp_R_eq]; exact hrank0
  -- Exact spectrum characterization in `{Re z ≥ -c_strip a, |z| ≥ A₀ a²}`
  have hspec_iff : ∀ z : ℂ, -(c_strip * a) ≤ z.re → A₀ * a ^ 2 ≤ ‖z‖ →
      (z ∉ nonEig (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)) ↔
        z = (lam_f : ℂ)) := by
    intro z hzre hzlo
    constructor
    · intro hnot
      by_cases hfar : ρ ≤ ‖z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)‖
      · exact False.elim (hnot (hoff_R z hzre hzlo hfar).1)
      · push Not at hfar
        have hz_ball : dist z (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) < ρ * Ps ^ 2 := by
          rw [dist_eq_norm]
          have heq : z - ((Ps ^ 2 * Ω₁ : ℝ) : ℂ) =
              ((Ps ^ 2 : ℝ) : ℂ) * (z / ((Ps ^ 2 : ℝ) : ℂ) - (Ω₁ : ℂ)) := by
            push_cast; field_simp [Complex.ofReal_ne_zero.mpr hPs0.ne']
          rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hPs0)]
          nlinarith only [hfar, sq_pos_of_pos hPs0]
        -- `z ∉ nonEig` means `∃ w ≠ 0, L w = z • w`!
        have heig : ∃ w : (ouDomain ha).prod (ouDomain ha),
            (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
            coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
              z • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
          by_contra hno
          push Not at hno
          exact hnot fun w hw => by by_contra hw0; exact hno w hw0 hw
        obtain ⟨w, hw0, hw⟩ := heig
        rw [hlam_uniq w z hw0 hw hz_ball, ← hz₀_eq_lam, hz₀_real]
    · rintro rfl hmem
      exact hu₀_ne (hmem u₀ (by rw [← hz₀_real]; exact hu₀_eig))
  -- 1D geometric eigenspace + no Jordan chain of length 2 (via rank-1 Riesz projection `Π_f`)
  have hsimp_alg : ∃ u₀ : (ouDomain ha).prod (ouDomain ha),
      (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ≠ 0 ∧
      coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u₀ =
        (lam_f : ℂ) • (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
      (∀ u : (ouDomain ha).prod (ouDomain ha),
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u =
          (lam_f : ℂ) • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
        ∃ c : ℂ, u = c • u₀) ∧
      (∀ w u : (ouDomain ha).prod (ouDomain ha),
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u =
          (lam_f : ℂ) • (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w -
          (lam_f : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
          (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →
        coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w =
          (lam_f : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) := by
    have hu₀_eig' : coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) u₀ =
        (lam_f : ℂ) • (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) := by
      rw [← hz₀_real]; exact hu₀_eig
    set P_f := rieszP R₀ (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)
    have hR₀c_sp : ContinuousOn R₀ (sphere (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) (ρ * Ps ^ 2)) :=
      hR₀d.continuousOn.mono hsp_nonEig
    have hlam_dist : dist (lam_f : ℂ) (((Ps ^ 2 * Ω₁ : ℝ) : ℂ)) < ρ * Ps ^ 2 := by
      rw [← hz₀_real]; exact mem_ball.mp hz₀_ball
    have hPu₀ : P_f (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) =
        (u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) :=
      rieszP_eigen_in HR₀ (by positivity) hsp_nonEig hR₀c_sp u₀ hu₀_eig' hlam_dist
    have hrange_eq : LinearMap.range (P_f :
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
        (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) =
        Submodule.span ℂ {(u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} := by
      have hle : Submodule.span ℂ {(u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} ≤
          LinearMap.range (P_f :
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
            (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) := by
        rw [Submodule.span_singleton_le_iff_mem]; exact ⟨_, hPu₀⟩
      have hfin_span : Module.finrank ℂ
          (Submodule.span ℂ {(u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))}) = 1 :=
        finrank_span_singleton hu₀_ne
      have : FiniteDimensional ℂ (LinearMap.range (P_f :
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))) :=
        Module.finite_of_finrank_pos (by omega)
      exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hrank0])).symm
    refine ⟨u₀, hu₀_ne, hu₀_eig', ?_, ?_⟩
    · intro u hu
      have hPu := rieszP_eigen_in HR₀ (by positivity) hsp_nonEig hR₀c_sp u hu hlam_dist
      have hmem : (u : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∈
          Submodule.span ℂ {(u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} := by
        rw [← hrange_eq]; exact ⟨_, hPu⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      exact ⟨c, Subtype.ext hc.symm⟩
    · intro w u hu hwu
      have hPu := rieszP_eigen_in HR₀ (by positivity) hsp_nonEig hR₀c_sp u hu hlam_dist
      obtain ⟨hmem_w, hcomm_w⟩ := rieszP_T_comm HR₀ (by positivity) hsp_nonEig hR₀c_sp w
      have hPw_span : P_f (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∈
          Submodule.span ℂ {(u₀ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))} := by
        rw [← hrange_eq]; exact ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPw_span
      have hsub_eq : (⟨P_f (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)), hmem_w⟩ :
          (ouDomain ha).prod (ouDomain ha)) = c • u₀ := Subtype.ext hc.symm
      have hP_eq : P_f (coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) w -
          (lam_f : ℂ) • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) = 0 := by
        rw [map_sub, map_smul, ← hcomm_w, hsub_eq, map_smul, hu₀_eig', smul_comm c (lam_f : ℂ),
          ← hc, sub_self]
      rw [hwu, hPu] at hP_eq
      rw [hP_eq] at hwu
      exact sub_eq_zero.mp hwu
  refine ⟨ha, Pr, R, Ps, lam_f, hPs0, hPE, hPμ, hPμ0, hPF, HR, ⟨ξm, hξm, hmax, hPs_eq⟩,
    hlam_pos, hlam_asy, hlam_lt_ρ, hspec_iff, hsp_nonEig,
    fun z hz => (hsp_bound z hz).trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (sq_nonneg Ps)),
    hPf_norm, hPf_idem, hPf_rank, hsimp_alg, fun z hzre hzlo hfar => ?_⟩
  obtain ⟨hzL, h1, h2, -, h3⟩ := hoff_R z hzre hzlo hfar
  exact ⟨hzL, h1, h2, h3⟩

end FastTransferTheorem

end ThermoBlowup.SpecChain
