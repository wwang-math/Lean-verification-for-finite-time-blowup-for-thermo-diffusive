/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track S (Part 7a): `InitialStateInputs` Part (1) (N14), `TubeImpliesInputs` Split, and Integral Helpers

1. Literal split `def`s `initialStateInputs_part1`, `initialStateInputs_part2`, assembly
   `initialStateInputs_of_parts`, and **`initialStateInputs_part1_final`** (N14 Part (1):
   `|S.pinCoeff .frame1|`, `|S.pinCoeff .frame2|`, `|S.kMode .frame1|`, `|S.kMode .frame2|`,
   `|S.kMode .fast|` bounded by `Nk(a)`).
2. Literal split `def`s `tubeImpliesInputs_part1`, `tubeImpliesInputs_part2`,
   `tubeImpliesInputs_part3`, and assembly `tubeImpliesInputs_of_parts` for
   `Dyn.VIIC.Need.TubeImpliesInputs`.
3. Clean calculus & integration helpers (`integral_gw_Ioi`, `integral_Ioi_eq_zero_of_hasDerivAt_zero`,
   `cauchy_schwarz_setIntegral`) used by `FinS7b.lean` to prove `tubeImpliesInputs_part1_final`.
-/
import ThermoBlowup.DynVIIC10
import ThermoBlowup.DynVIIC7
import ThermoBlowup.FastColumnNorms
import ThermoBlowup.FinS1c

open Real Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final.S

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Modes ThermoBlowup.FastCol ThermoBlowup.Dyn.PF

/-! ### 1. Literal split & assembly for `Dyn.VIIC.Need.InitialStateInputs` (N14) -/

/-- Part (1) of `Dyn.VIIC.Need.InitialStateInputs`: static modal pin/kMode bounds (Track S). -/
def initialStateInputs_part1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∃ (Nk : PosPoly) (βk : ℝ), βmin ≤ βk ∧
    ∀ β (hβ : βmin ≤ β), βk ≤ β →
      let a := refA ν β
      let S := PF.five β hβ
      |S.pinCoeff .frame1| ≤ Nk.eval a ∧ |S.pinCoeff .frame2| ≤ Nk.eval a ∧
      |S.kMode .frame1| ≤ Nk.eval a ∧ |S.kMode .frame2| ≤ Nk.eval a ∧
      |S.kMode .fast| ≤ Nk.eval a

/-- Part (2) of `Dyn.VIIC.Need.InitialStateInputs`: initial `(I0)` modal bounds, transversality,
and initial phase-velocity estimate (Track M/D). -/
def initialStateInputs_part2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∀ (Ncent : PosPoly) (βcent : ℝ), IsMainsecBound PF C Ncent βcent →
  ∀ (sc : ShootingConstants),
    sc.cuts = C →
    (∀ a ≥ 0, Ncent.eval a * sc.Pf.recip a ≤ 1 / 4) →
    ∃ β0 : ℝ, βmin ≤ β0 ∧
      ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
        β0 ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus →
        ∀ (α : Fin 4 → ℝ),
          InAlphaRange ρ sc.M0 sc.Pf sc.Pamp (refA ν β₀) (refP ν β₀) β₀ α →
          let Fconst := fun (_ : ℝ) X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X
          let Tconst := fun (_ : ℝ) X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X
          let y₀ := initStateOfAlpha PF β₀ K₀ hβ₀ α
          let k₀ := pinFnAt wPin ν β₀
            (y₀.remRu PF ρ χ Fconst Tconst hβ₀) (y₀.remRv PF ρ χ Fconst Tconst hβ₀)
          let y₀m : ChartState := ⟨β₀, K₀, familyH0 PF β₀ hβ₀ α, k₀, 0⟩
          let a₀ := refA ν β₀
          let P₀ := refP ν β₀
          let Δ₀ := deltaScale sc.M0 ρ a₀ β₀
          let calS₀ := ambientS P₀ Δ₀
          y0FnNorm a₀ P₀ C.M (profEvalE ν β₀)
            (y₀m.filtWu PF ρ χ Fconst Tconst hβ₀) (y₀m.filtWv PF ρ χ Fconst Tconst hβ₀) ≤ Δ₀ / 8 ∧
          x2Norm a₀ (y₀m.remRu PF ρ χ Fconst Tconst hβ₀) (y₀m.remRv PF ρ χ Fconst Tconst hβ₀) ≤
            (1 / 2) * calS₀ ∧
          1 / 2 ≤ y₀m.dPhaseG PF ρ χ Fconst Tconst hβ₀ ∧
          (∀ (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₁ : ℝ),
            ChartCtx ν ρ (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)
              τmax F T y 0 s₁ →
            y.IsChartTrajOn' PF ρ χ βmin K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
            y.β 0 = β₀ → y.K 0 = K₀ → y.h 0 = familyH0 PF β₀ hβ₀ α → y.τ 0 = 0 →
            y.k 0 = k₀ →
            |derivWithin y.h (Icc 0 s₁) 0| ≤ (1 / 2) * Δ₀)

/-- Assembly of Parts (1)–(2) into the literal `Dyn.VIIC.Need.InitialStateInputs`. -/
theorem initialStateInputs_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (h1 : initialStateInputs_part1 PF ρ C χ)
    (h2 : initialStateInputs_part2 PF ρ C χ) :
    Dyn.VIIC.Need.InitialStateInputs PF ρ C χ :=
  fun hν1 hν2 hρ hpL hχ hK2 => ⟨h1 hν1 hν2 hρ hpL hχ hK2, h2 hν1 hν2 hρ hpL hχ hK2⟩

/-- **Track S Item S-g (1) (`initialStateInputs_part1 Φ.PF ρ C χ`, N14 Part 1)**. -/
theorem initialStateInputs_part1_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) :
    initialStateInputs_part1 Φ.PF ρ C χ := by
  intro _ hν2 _ _ _ _
  have hν1 : 1 / 2 ≤ ν := Φ.hν1
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω : Continuous wPin := Φ.hwPin.1.continuous
  have hωs : ∀ η, 1 ≤ |η| → wPin η = 0 := Φ.hwPin.2.1
  have hd₀ : ∫ η, wPin η * deriv innerTheta η ≠ 0 := Φ.hwPin.2.2
  obtain ⟨Ω₁, hFastEig⟩ := Φ.isNamed.named.fast
  let cL : ℝ := min (Ω₁ / 2) 1
  let CΛ : ℝ := max (2 * Ω₁) 100
  obtain ⟨hcL0, β_flam, hflam⟩ := hFastEig.bounds hνI
  have hcL1 : cL ≤ 1 := min_le_right _ _
  have hCΛ : 100 ≤ CΛ := le_max_right _ _
  obtain ⟨C_fn, hCfn1, hfn_all⟩ := fastcol_norms_family hcL0 hcL1 hCΛ hω hωs hd₀
  obtain ⟨K_fn, _, hfn_K⟩ := hfn_all 0 2 1 le_rfl le_rfl zero_le_one
  obtain ⟨β_fn, hfn⟩ := hfn_K K_fn le_rfl
  let Nk : PosPoly := PosPoly.const (max C_fn 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  refine ⟨Nk, max Φ.β₁ (max β_flam β_fn), le_max_left _ _, fun β hβ hβs => ?_⟩
  simp only [max_le_iff] at hβs
  obtain ⟨_, hβ_flam, hβ_fn⟩ := hβs
  let a := refA ν β
  let P := refP ν β
  let D := Φ.PF.coupled β hβ
  let S := Φ.PF.five β hβ
  have hNk_ge1 : (1 : ℝ) ≤ Nk.eval a := by
    simp only [Nk, PosPoly.eval_const]; exact le_max_right _ _
  have hNk_geC : C_fn ≤ Nk.eval a := by
    simp only [Nk, PosPoly.eval_const]; exact le_max_left _ _
  have hk_le_pin : ∀ j ∈ unstableModes, |S.kMode j| ≤ |S.pinCoeff j| := fun j hj => by
    unfold FiveModeData.kMode
    have hP0 : 0 < P := S.hP_pos
    have hlam0 : 0 < S.eig j := S.heig_pos j hj
    have hden0 : 0 < S.eig j + P := add_pos hlam0 hP0
    rw [abs_div, abs_mul, abs_of_pos hP0, abs_of_pos hden0, div_le_iff₀ hden0]
    have h1 : P * |S.pinCoeff j| ≤ (S.eig j + P) * |S.pinCoeff j| :=
      mul_le_mul_of_nonneg_right (by linarith only [hlam0]) (abs_nonneg _)
    linarith only [h1]
  have hp1 : |S.pinCoeff .frame1| = 1 := by
    unfold FiveModeData.pinCoeff; rw [S.hnorm_frame1, abs_one]
  have hp2 : |S.pinCoeff .frame2| = 1 := by
    unfold FiveModeData.pinCoeff; rw [S.hnorm_frame2, abs_one]
  have hp_fast : |S.pinCoeff .fast| ≤ C_fn := by
    have hfl := hflam β hβ_flam
    have heig_eq : S.eig .fast = Φ.lam .fast β := Φ.isNamed.eig_eq β hβ .fast
    have hlo : cL * P ^ 2 ≤ S.eig .fast := by rw [heig_eq]; exact hfl.1
    have hhi : S.eig .fast ≤ CΛ * P ^ 2 := by rw [heig_eq]; exact hfl.2
    have hn1 : ‖(S.phi .fast : H2Space a).1‖ ≤ 1 := (norm_fst_le _).trans S.hnorm_fast.le
    have hn2 : ‖(S.phi .fast : H2Space a).2‖ ≤ 1 := (norm_snd_le _).trans S.hnorm_fast.le
    have hfn_f := (hfn β hβ_fn ν hν1 hν2 D (S.phi .fast) (S.eig .fast) (S.hphi_eig .fast)
      hlo hhi hn1 hn2 P _ _ rfl rfl rfl).2.2.2.2.1
    rw [← norm_pinX_eq_abs_pinCoeff S .fast]; exact hfn_f
  dsimp only
  refine ⟨hp1.le.trans hNk_ge1, hp2.le.trans hNk_ge1,
    (hk_le_pin .frame1 (by simp [unstableModes])).trans (hp1.le.trans hNk_ge1),
    (hk_le_pin .frame2 (by simp [unstableModes])).trans (hp2.le.trans hNk_ge1),
    (hk_le_pin .fast (by simp [unstableModes])).trans (hp_fast.trans hNk_geC)⟩

/-! ### 2. Literal split & assembly for `Dyn.VIIC.Need.TubeImpliesInputs` -/

/-- Part (1) of `Dyn.VIIC.Need.TubeImpliesInputs`: amplitude-column lower bound
`1/2 ≤ P ‖χ_amp‖_{Y₀}` and central-column `Y₀` regularity (Track S). -/
def tubeImpliesInputs_part1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∃ βt : ℝ, βmin ≤ βt ∧
    ∀ β (hβ : βmin ≤ β), βt ≤ β →
      let a := refA ν β; let P := refP ν β; let S := PF.five β hβ
      1 / 2 ≤ P * y0FnNorm a P C.M (profEvalE ν β) (S.chiU .amp) (S.chiV .amp) ∧
      ∀ i ∈ centralModes,
        BddAbove ((fun x => max |S.chiU i x| |S.chiV i x|) '' stripSet P C.M) ∧
        AEStronglyMeasurable (fun x => √(profEvalE ν β x) * S.chiU i x) (volume.restrict (Ioi 0)) ∧
        IntegrableOn (fun x => (√(profEvalE ν β x) * S.chiU i x) ^ 2 * gw a x) (Ioi 0)

/-- Part (2) of `Dyn.VIIC.Need.TubeImpliesInputs`: `Y₀` regularity of filtered field `W`
on a classical solution (Track D/M). -/
def tubeImpliesInputs_part2 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∃ βt : ℝ, βmin ≤ βt ∧
    ∀ (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β),
      βt ≤ y.β → Continuous (F y.τ) → Continuous (T y.τ) →
      let a := y.a ν; let P := y.P ν
      let Wu := y.filtWu PF ρ χ F T hβ; let Wv := y.filtWv PF ρ χ F T hβ
      BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) ∧
      AEStronglyMeasurable (fun x => √(profEvalE ν y.β x) * Wu x) (volume.restrict (Ioi 0)) ∧
      IntegrableOn (fun x => (√(profEvalE ν y.β x) * Wu x) ^ 2 * gw a x) (Ioi 0)

/-- Part (3) of `Dyn.VIIC.Need.TubeImpliesInputs`: `σ(D V)` and `σ((1 - χ_s) F_a)` bounds
(paper lines 30520–30523). -/
def tubeImpliesInputs_part3 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)
    (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ) : Prop :=
  2 / 3 < ν → ν < 1 → 2 ≤ ρ → pExp ρ < ν⁻¹ → IsPhysCutoff C.R χ → CutsK2 PF C →
  ∃ (Nσ : PosPoly) (βt : ℝ), βmin ≤ βt ∧
    ∀ (M₀ CD CG : PosPoly) (F T : ℝ → ℝ → ℝ) (y : ChartState) (hβ : βmin ≤ y.β),
      βt ≤ y.β →
      1 / 2 ≤ y.A → y.A ≤ 2 → C.Kminus / 2 ≤ y.K → y.K ≤ C.Kplus →
      let a := y.a ν; let P := y.P ν; let Δ := deltaScale M₀ ρ a y.β
      let S := PF.five y.β hβ
      let Wu := y.filtWu PF ρ χ F T hβ; let Wv := y.filtWv PF ρ χ F T hβ
      let DVu := dilOp (y.cutVu ν ρ χ F); let DVv := dilOp (y.cutVv ν ρ χ T)
      let DWu := dilOp Wu; let DWv := dilOp Wv
      let xc := cutPoint (-C.K) P
      y.gaugeG PF ρ χ F T hβ = 0 →
      |y.modeQ PF ρ χ F T hβ .weak| + |y.modeQ PF ρ χ F T hβ .amp| ≤ P * Δ →
      prepFnNorm a P C.H C.Jsp C.Kin (fun x => DWu x / (P * Δ)) (fun x => DWv x / (P * Δ)) ≤
        CD.eval a →
      (∀ x ∈ Icc 0 xc,
        |DVu x| ≤ CG.eval a * y.mu ν * P * Δ / gwNu a ν x ∧
        |DVv x| ≤ CG.eval a * Δ * (1 + x ^ 2 / gw a x)) →
      (∀ x ≥ xc, |DVu x| + |DVv x| ≤ CG.eval a * P * Δ * (1 + x) ^ 4) →
      |S.sigmaFn DVu DVv| ≤ Nσ.eval a * (CD.eval a + CG.eval a + 1) * P ^ (-(1 / 2 : ℝ)) * Δ ∧
      |S.sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν y.β x)
        (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν y.β x)| ≤ P ^ (-C.H)

/-- Assembly of Parts (1)–(3) into the literal `Dyn.VIIC.Need.TubeImpliesInputs`. -/
theorem tubeImpliesInputs_of_parts {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (h1 : tubeImpliesInputs_part1 PF ρ C χ)
    (h2 : tubeImpliesInputs_part2 PF ρ C χ)
    (h3 : tubeImpliesInputs_part3 PF ρ C χ) :
    Dyn.VIIC.Need.TubeImpliesInputs PF ρ C χ := by
  intro hν1 hν2 hρ hpL hχ hK2
  obtain ⟨β1, hβ1, hp1⟩ := h1 hν1 hν2 hρ hpL hχ hK2
  obtain ⟨β2, hβ2, hp2⟩ := h2 hν1 hν2 hρ hpL hχ hK2
  obtain ⟨Nσ, β3, hβ3, hp3⟩ := h3 hν1 hν2 hρ hpL hχ hK2
  refine ⟨Nσ, max (max β1 β2) β3, (hβ1.trans (le_max_left _ _)).trans (le_max_left _ _),
    fun β hβ hβs => hp1 β hβ (((le_max_left _ _).trans (le_max_left _ _)).trans hβs),
    fun F T y hβ hβs hFc hTc => hp2 F T y hβ (((le_max_right _ _).trans (le_max_left _ _)).trans hβs) hFc hTc,
    fun M₀ CD CG F T y hβ hβs => hp3 M₀ CD CG F T y hβ ((le_max_right _ _).trans hβs)⟩

/-! ### 3. Integration-by-parts and Cauchy–Schwarz helpers for `FinS7b` -/

/-- Exact half-line Gaussian integral `∫₀^∞ exp(-b x²/2) dx = √(π / (2 b))`. -/
lemma integral_gw_Ioi {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi (0 : ℝ), gw b x = √(π / (2 * b)) := by
  have heq : (fun x => gw b x) = fun x => Real.exp (-(b / 2) * x ^ 2) := by
    funext x; unfold gw; congr 1; ring
  rw [heq, integral_gaussian_Ioi (b / 2)]
  have h1 : Real.sqrt (π / (b / 2)) / 2 = Real.sqrt (π / (2 * b)) := by
    have h2 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc Real.sqrt (π / (b / 2)) / 2
        = Real.sqrt (π / (b / 2)) / Real.sqrt 4 := by rw [← h2]
      _ = Real.sqrt ((π / (b / 2)) / 4) := (Real.sqrt_div (by positivity) 4).symm
      _ = Real.sqrt (π / (2 * b)) := by congr 1; field_simp [hb.ne']; ring
  exact h1

/-- Integration by parts on `(0, ∞)` with vanishing boundary terms at `0` and `+∞`. -/
lemma integral_Ioi_eq_zero_of_hasDerivAt_zero {F f : ℝ → ℝ}
    (hFc : ContinuousOn F (Ici 0)) (hF0 : F 0 = 0)
    (hd : ∀ x > 0, HasDerivAt F (f x) x)
    (hlim : Tendsto F atTop (𝓝 0))
    (hf : IntegrableOn f (Ioi 0)) :
    ∫ x in Ioi (0 : ℝ), f x = 0 := by
  have ht1 : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, f x) atTop (𝓝 (∫ x in Ioi (0 : ℝ), f x)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_id
  have ht2 : Tendsto (fun R : ℝ => ∫ x in (0 : ℝ)..R, f x) atTop (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hf.mono_set Ioc_subset_Ioi_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR
      (hFc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1) hint
    rw [hftc, hF0, sub_zero]
  exact tendsto_nhds_unique ht1 ht2

/-- Elementary Cauchy–Schwarz inequality for set integrals:
`∫_s |g x * h x| ≤ √(∫_s g x ^ 2) * √(∫_s h x ^ 2)`. -/
lemma cauchy_schwarz_setIntegral {s : Set ℝ} {g h : ℝ → ℝ}
    (hg : IntegrableOn (fun x => g x ^ 2) s)
    (hh : IntegrableOn (fun x => h x ^ 2) s)
    (hgh : IntegrableOn (fun x => |g x * h x|) s) :
    ∫ x in s, |g x * h x| ≤ √(∫ x in s, g x ^ 2) * √(∫ x in s, h x ^ 2) := by
  let A : ℝ := ∫ x in s, g x ^ 2
  let B : ℝ := ∫ x in s, h x ^ 2
  let C : ℝ := ∫ x in s, |g x * h x|
  have hA0 : 0 ≤ A := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have hB0 : 0 ≤ B := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)
  have hC0 : 0 ≤ C := setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => abs_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t => by
    have hnn : ∀ x : ℝ, 0 ≤ t ^ 2 * g x ^ 2 - 2 * t * |g x * h x| + h x ^ 2 := fun x => by
      have h1 : t ^ 2 * g x ^ 2 - 2 * t * |g x * h x| + h x ^ 2 =
          (t * |g x| - |h x|) ^ 2 := by
        rw [abs_mul]; ring_nf; rw [sq_abs, sq_abs]
      rw [h1]; exact sq_nonneg _
    have h1 : IntegrableOn (fun x => t ^ 2 * g x ^ 2) s := hg.const_mul (t ^ 2)
    have h2 : IntegrableOn (fun x => 2 * t * |g x * h x|) s := hgh.const_mul (2 * t)
    have h12 : IntegrableOn (fun x => t ^ 2 * g x ^ 2 - 2 * t * |g x * h x|) s := h1.sub h2
    have hge : 0 ≤ ∫ x in s, (t ^ 2 * g x ^ 2 - 2 * t * |g x * h x| + h x ^ 2) :=
      setIntegral_nonneg_of_ae (Eventually.of_forall hnn)
    rw [integral_add h12 hh, integral_sub h1 h2, integral_const_mul, integral_const_mul] at hge
    exact hge
  have hC2 : C ^ 2 ≤ A * B := by
    by_cases hA_zero : A = 0
    · have hC_zero : C = 0 := by
        by_contra hC_ne
        have hC_pos : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hC_ne)
        have hq := hquad ((B + 1) / (2 * C))
        rw [hA_zero, mul_zero, zero_sub] at hq
        have heq : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
        linarith only [hq, heq]
      rw [hC_zero, hA_zero]; norm_num
    · have hA_pos : 0 < A := lt_of_le_of_ne hA0 (Ne.symm hA_zero)
      have hq := hquad (C / A)
      have hmul := mul_le_mul_of_nonneg_left hq hA_pos.le
      have heq : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      linarith only [hmul, heq]
  calc C = √(C ^ 2) := (Real.sqrt_sq hC0).symm
    _ ≤ √(A * B) := Real.sqrt_le_sqrt hC2
    _ = √A * √B := Real.sqrt_mul hA0 B

end ThermoBlowup.Dyn.Final.S
