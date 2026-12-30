/-
Copyright (c) 2026. All rights reserved.

# Task Q2 (round 9), part 3: Lemma `burnlowv4:scalar`, equation `burnlowv4:renergy`, for the
constructed family (`burnlowv4_renergy_family`)

Assembles `burnlow_renergy_at` (`BurnLowREnergy2.lean`) on the constructed family with the exact
quantifier pattern and profile identifications of `burnlowv4_local_SE_family`:
for fixed `ν ∈ [1/2, 1)` and `0 < ρ ≤ 1/32`, there are fixed `C, D ≥ 0` and `β₀` such that for
all `β ≥ β₀` and all `z` on the circle `‖z‖ = ρ a`:
* `IsHS b (Φ z ∘L Sr) ∧ hsNorm b (Φ z ∘L Sr) ≤ C * a ^ D / √Ps`;
* `IsHS b (SE ∘L Φ z ∘L Sr) ∧ hsNorm b (SE ∘L Φ z ∘L Sr) ≤ C * a ^ D`;
* `Summable (fun n => formNormSq ha (Φ z (Sr (b n)))) ∧ ∑' n, formNormSq ha (Φ z (Sr (b n))) ≤ (C * a ^ D) ^ 2`.
-/
import ThermoBlowup.BurnLowREnergy2
import ThermoBlowup.BurnLowLocalFam

open MeasureTheory Set Filter Topology Complex Metric
open scoped ComplexConjugate InnerProductSpace ENNReal

namespace ThermoBlowup.BurnLowREnergy

section FamilyArith

/-- Pointwise global diagonal bound from `CommonHyp.fuel_point_kernel` on `‖z‖ = ρ a`,
`1 ≤ a`, `0 < ρ ≤ 1/32`: `A + (8a + |z|) B (C₁ + C₂) ≤ 16 + 27 C_p / ρ + 288 (1 + C_p)`. -/
lemma fuel_point_circle_arith {a ρ Cp A B C₁ C₂ : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hCp : 0 ≤ Cp) (hz : ‖z‖ = ρ * a)
    (_hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hC10 : 0 ≤ C₁) (hC20 : 0 ≤ C₂)
    (hA : A ^ 8 ≤ 2 ^ 22 / a ^ 4) (hB : B ^ 4 ≤ 9 / a ^ 3)
    (hC1 : C₁ ^ 4 ≤ 5 * a * Cp ^ 4 / ‖z‖ ^ 4)
    (hC2 : C₂ ^ 4 ≤ 116352 * (1 + Cp) ^ 4 / (a + ‖z‖) ^ 3) :
    A + (8 * a + ‖z‖) * B * (C₁ + C₂) ≤ 16 + 27 * Cp / ρ + 288 * (1 + Cp) := by
  have ha0 : 0 < a := by linarith
  have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha1
  have hAle : A ≤ 16 := by
    have h1 : A ^ 8 ≤ (16 : ℝ) ^ 8 := by
      calc A ^ 8 ≤ 2 ^ 22 / a ^ 4 := hA
        _ ≤ 2 ^ 22 / 1 := div_le_div_of_nonneg_left (by norm_num) one_pos ha4
        _ ≤ 16 ^ 8 := by norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h1
  have hBC1 : a * B * C₁ ≤ 3 * Cp / ρ := by
    have h4 : (a * B * C₁) ^ 4 ≤ (3 * Cp / ρ) ^ 4 := by
      have h1 : (a * B * C₁) ^ 4 = a ^ 4 * B ^ 4 * C₁ ^ 4 := by ring
      rw [h1]
      have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
      calc a ^ 4 * B ^ 4 * C₁ ^ 4
          ≤ a ^ 4 * (9 / a ^ 3) * (5 * a * Cp ^ 4 / (ρ * a) ^ 4) := by
            rw [← hz]; gcongr
        _ = 45 * Cp ^ 4 / (ρ ^ 4 * a ^ 2) := by field_simp; ring
        _ ≤ 45 * Cp ^ 4 / (ρ ^ 4 * 1) := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            nlinarith [pow_pos hρ0 4]
        _ ≤ (3 * Cp / ρ) ^ 4 := by
            rw [mul_one, div_pow, mul_pow]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith [pow_nonneg hCp 4]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have hBC2 : a * B * C₂ ≤ 32 * (1 + Cp) := by
    have h4 : (a * B * C₂) ^ 4 ≤ (32 * (1 + Cp)) ^ 4 := by
      have h1 : (a * B * C₂) ^ 4 = a ^ 4 * B ^ 4 * C₂ ^ 4 := by ring
      rw [h1]
      have ha2 : 1 ≤ a ^ 2 := one_le_pow₀ ha1
      have hC2' : C₂ ^ 4 ≤ 116352 * (1 + Cp) ^ 4 / a ^ 3 :=
        hC2.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ ha0.le (by linarith [norm_nonneg z]) 3))
      calc a ^ 4 * B ^ 4 * C₂ ^ 4
          ≤ a ^ 4 * (9 / a ^ 3) * (116352 * (1 + Cp) ^ 4 / a ^ 3) := by gcongr
        _ = 1047168 * (1 + Cp) ^ 4 / a ^ 2 := by field_simp; ring
        _ ≤ 1047168 * (1 + Cp) ^ 4 / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos ha2
        _ ≤ (32 * (1 + Cp)) ^ 4 := by
            rw [div_one, mul_pow]
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + Cp) 4]
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h4
  have h8z : 8 * a + ‖z‖ ≤ 9 * a := by rw [hz]; nlinarith
  have hBsum : (8 * a + ‖z‖) * B * (C₁ + C₂) ≤ 9 * (a * B * C₁ + a * B * C₂) := by
    have h1 : (8 * a + ‖z‖) * B * (C₁ + C₂) ≤ (9 * a) * B * (C₁ + C₂) := by
      have : 0 ≤ B * (C₁ + C₂) := by positivity
      nlinarith
    linarith
  have h9 : 9 * (3 * Cp / ρ) = 27 * Cp / ρ := by ring
  linarith

/-- Polynomial absorption for `burnlowv4_renergy_family`: with `D = Dr + 2` and `a ≥ 1`, `Ps ≥ 1`,
both `Kc a^{Dr+1} ≤ C a^D` and `2 E_tot ≤ (C a^D)^2` hold for a fixed `C` independent of `a, Ps`. -/
lemma renergy_poly_arith {a Ps Z Kc Dr KN Cglob ρ ν μ : ℝ} {z : ℂ}
    (ha1 : 1 ≤ a) (hPs1 : 1 ≤ Ps) (hDr : 0 ≤ Dr) (hKc : 0 ≤ Kc) (hKN : 0 ≤ KN)
    (hCglob : 0 ≤ Cglob) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hz : ‖z‖ = ρ * a) (hZ0 : 0 ≤ Z) (hZ : Z + 1 ≤ (KN + 97) * a) :
    let D := Dr + 2
    let C := Kc + Real.sqrt (4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) +
        2 * Cglob + 4 * Kc ^ 2)
    let E_tot := 2016 * Real.exp 1 * (Z + 1) * (1 + 2 * Crho) + Cglob * (1 / Ps ^ 20) +
        (|z.re| + (1 - ν) * a / 2 + μ) * ((Kc * a ^ (Dr + 1)) ^ 2 / Ps)
    0 ≤ C ∧
      Kc * a ^ (Dr + 1) ≤ C * a ^ D ∧
      Real.sqrt E_tot ≤ C * a ^ D ∧
      2 * E_tot ≤ (C * a ^ D) ^ 2 := by
  intro D C E_tot
  have ha0 : 0 < a := by linarith
  have hCrho0 := Crho_nonneg
  have hB0 : 0 ≤ 4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) + 2 * Cglob + 4 * Kc ^ 2 := by
    positivity
  have hC0 : 0 ≤ C := by positivity
  have hKcC : Kc ≤ C := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hsqC : Real.sqrt (4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) +
      2 * Cglob + 4 * Kc ^ 2) ≤ C := le_add_of_nonneg_left hKc
  have hpow_le : a ^ (Dr + 1) ≤ a ^ D :=
    Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp [D]; linarith)
  have h1 : Kc * a ^ (Dr + 1) ≤ C * a ^ D :=
    mul_le_mul hKcC hpow_le (Real.rpow_nonneg ha0.le _) hC0
  have ha2D : (a ^ D) ^ 2 = a ^ (2 * D) := by
    rw [← Real.rpow_natCast (a ^ D) 2, ← Real.rpow_mul ha0.le]; congr 1; push_cast; ring
  have h1_le_2D : 1 ≤ a ^ (2 * D) := Real.one_le_rpow ha1 (by dsimp [D]; linarith)
  have ha_le_2D : a ≤ a ^ (2 * D) := by
    calc a = a ^ (1 : ℝ) := (Real.rpow_one a).symm
      _ ≤ a ^ (2 * D) := Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp [D]; linarith)
  have ha3_le_2D : a * (a ^ (Dr + 1)) ^ 2 ≤ a ^ (2 * D) := by
    have e : a * (a ^ (Dr + 1)) ^ 2 = a ^ (2 * Dr + 3) := by
      rw [← Real.rpow_natCast (a ^ (Dr + 1)) 2, ← Real.rpow_mul ha0.le,
        ← Real.rpow_one_add' ha0.le (by positivity)]
      congr 1; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le ha1 (by dsimp [D]; linarith)
  have hcz : |z.re| + (1 - ν) * a / 2 + μ ≤ 2 * a := by
    have hre : |z.re| ≤ ρ * a := (Complex.abs_re_le_norm z).trans hz.le
    nlinarith
  have hP20 : 1 / Ps ^ 20 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ hPs1
  have hT1 : 2 * (2016 * Real.exp 1 * (Z + 1) * (1 + 2 * Crho)) ≤
      4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) * a ^ (2 * D) := by
    have h1' : 2 * (2016 * Real.exp 1 * (Z + 1) * (1 + 2 * Crho)) =
        4032 * Real.exp 1 * (1 + 2 * Crho) * (Z + 1) := by ring
    rw [h1']
    calc 4032 * Real.exp 1 * (1 + 2 * Crho) * (Z + 1)
        ≤ 4032 * Real.exp 1 * (1 + 2 * Crho) * ((KN + 97) * a) := by gcongr
      _ = 4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) * a := by ring
      _ ≤ 4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) * a ^ (2 * D) := by gcongr
  have hT2 : 2 * (Cglob * (1 / Ps ^ 20)) ≤ 2 * Cglob * a ^ (2 * D) := by
    calc 2 * (Cglob * (1 / Ps ^ 20)) ≤ 2 * (Cglob * 1) := by gcongr
      _ = 2 * Cglob * 1 := by ring
      _ ≤ 2 * Cglob * a ^ (2 * D) := by gcongr
  have hT3 : 2 * ((|z.re| + (1 - ν) * a / 2 + μ) * ((Kc * a ^ (Dr + 1)) ^ 2 / Ps)) ≤
      4 * Kc ^ 2 * a ^ (2 * D) := by
    have hdiv : (Kc * a ^ (Dr + 1)) ^ 2 / Ps ≤ (Kc * a ^ (Dr + 1)) ^ 2 :=
      div_le_self (sq_nonneg _) hPs1
    have hcz0 : 0 ≤ |z.re| + (1 - ν) * a / 2 + μ := by
      have : 0 ≤ 1 - ν := by linarith
      positivity
    calc 2 * ((|z.re| + (1 - ν) * a / 2 + μ) * ((Kc * a ^ (Dr + 1)) ^ 2 / Ps))
        ≤ 2 * ((2 * a) * (Kc * a ^ (Dr + 1)) ^ 2) := by gcongr
      _ = 4 * Kc ^ 2 * (a * (a ^ (Dr + 1)) ^ 2) := by rw [mul_pow]; ring
      _ ≤ 4 * Kc ^ 2 * a ^ (2 * D) := by gcongr
  have h2E : 2 * E_tot ≤ (C * a ^ D) ^ 2 := by
    have hC2 : 4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) + 2 * Cglob + 4 * Kc ^ 2 ≤ C ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqC 2
      rwa [Real.sq_sqrt hB0] at this
    calc 2 * E_tot
        = 2 * (2016 * Real.exp 1 * (Z + 1) * (1 + 2 * Crho)) + 2 * (Cglob * (1 / Ps ^ 20)) +
            2 * ((|z.re| + (1 - ν) * a / 2 + μ) * ((Kc * a ^ (Dr + 1)) ^ 2 / Ps)) := by
          dsimp [E_tot]; ring
      _ ≤ (4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) + 2 * Cglob + 4 * Kc ^ 2) *
            a ^ (2 * D) := by linarith
      _ ≤ C ^ 2 * a ^ (2 * D) := mul_le_mul_of_nonneg_right hC2 (Real.rpow_nonneg ha0.le _)
      _ = (C * a ^ D) ^ 2 := by rw [mul_pow, ha2D]
  have hE0 : 0 ≤ E_tot := by
    have : 0 ≤ 1 - ν := by linarith
    positivity
  have hsqE : Real.sqrt E_tot ≤ C * a ^ D := by
    rw [Real.sqrt_le_iff]
    exact ⟨mul_nonneg hC0 (Real.rpow_nonneg ha0.le _), by linarith⟩
  exact ⟨hC0, h1, hsqE, h2E⟩

end FamilyArith

section BurnLowREnergyFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- Per-`β` assembly helper for `burnlowv4_renergy_family`, keeping the main theorem compact. -/
private lemma burnlowv4_renergy_at_z {a ν ρ Ps Z ε M₀ Cglob Kc Dr KN : ℝ}
    (ha : 0 < a) (ha400 : 400 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32)
    (Pr : CoupledProfile) (hμ0 : 0 ≤ Pr.μ) (hμ1 : Pr.μ ≤ 1) (hPEc : Continuous Pr.E)
    {Φ : ℂ → Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)}
    (HΦ : IsResolventOn (commonLin ha hν1 hν2.le Pr.Vm) (nonEig (commonLin ha hν1 hν2.le Pr.Vm)) Φ)
    {V : ℝ → ℝ} {hV : Measurable V} {KV : ℝ} {hK0 : 0 ≤ KV} {hK : ∀ x, |V x| ≤ KV}
    {μc : ℝ} {Fd : ouDomain ha} {hvec : Lp ℂ 2 (ouMeasure a)}
    (H : CommonHyp ha hν1 hν2.le V hV hK0 hK μc Fd hvec) (hVm : Pr.Vm.f = V)
    {C₁ : ℝ} (hC₁0 : 0 ≤ C₁) (hPf : ‖commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ C₁)
    (hCglob_eq : Cglob = 16 + 27 * C₁ / ρ + 288 * (1 + C₁))
    (hPs : 0 < Ps) (hPs1 : 1 ≤ Ps) (hZ : 23 ≤ Z) (hZP : Z + 3 + |innerC0| ≤ Ps / 2)
    (haZ : 2 * a * (Z + 1) ≤ Ps) (hZ_a : Z + 1 ≤ (KN + 97) * a) (hKN : 0 ≤ KN)
    (hhot : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2))
    (hε0 : 0 ≤ ε) (hcold : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ ε)
    (hM₀ : 0 ≤ M₀) (hεA : ε * Real.exp (8 + 6 * a) * (1 + M₀ + 2 * a) ≤ 1 / 4)
    (hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * a + 2) ≤ Ps)
    (hDr : 0 ≤ Dr) (hKc : 0 ≤ Kc)
    (hRi : IntegrableOn (fun x => (Pr.Sr (ν := ν) (by linarith)).f x ^ 2) (Ioi 0))
    (hRtot : ∫ x in Ioi 0, (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ (1 + 2 * Crho) * Ps)
    (hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z,
      (Pr.Sr (ν := ν) (by linarith)).f x ^ 2 ≤ 1 / Ps ^ 20)
    {z : ℂ} (hz : ‖z‖ = ρ * a)
    (hser : serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) ≠ 0)
    (hev : ‖serSol1 ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1))) /
      serSol ν a 0 (z - Pr.μ - a) (xof Ps innerC0 (-(Z + 1)))‖ ≤ M₀)
    (hHS0 : BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤
        Kc * a ^ (Dr + 1) / Real.sqrt Ps) :
    let D := Dr + 2
    let C := Kc + Real.sqrt (4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) +
        2 * Cglob + 4 * Kc ^ 2)
    (BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ C * a ^ D / Real.sqrt Ps) ∧
    (BasisTrace.IsHS (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op :
            Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        (((Pr.SE.op : Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)).comp (Φ z)).comp
          ((Pr.Sr (ν := ν) (by linarith)).op :
            Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a))) ≤ C * a ^ D) ∧
    (Summable (fun n => formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hermiteBasis ha n)))) ∧
      ∑' n, formNormSq ha (Φ z (((Pr.Sr (ν := ν) (by linarith)).op :
          Lp ℂ 2 (ouMeasure a) →L[ℂ] Lp ℂ 2 (ouMeasure a)) (hermiteBasis ha n))) ≤
        (C * a ^ D) ^ 2) := by
  intro D C
  have ha1 : 1 ≤ a := by linarith
  have hzpos : 0 < ‖z‖ := by rw [hz]; positivity
  have hz0 : z ≠ 0 := norm_pos_iff.mp hzpos
  have hzs : ‖z‖ ≤ a / 32 := by rw [hz]; nlinarith
  have hz16 : -(a / 16) ≤ z.re := by
    have := (abs_le.mp (Complex.abs_re_le_norm z)).1
    linarith
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) :=
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz16 hz0
  have hΦeq := fuel_resolvent_eq H Pr.Vm hVm HΦ hzΦ hz0 hz16
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure a)) -
      commonProj hvec (Fd : Lp ℂ 2 (ouMeasure a))‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf)
  have hCglob0 : 0 ≤ Cglob := by rw [hCglob_eq]; positivity
  have hcol : ∀ y, 0 ≤ y → ∃ j : Lp ℂ 2 (ouMeasure a), j ∈ formDomain ha ∧
      (∀ g : Lp ℂ 2 (ouMeasure a), conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) y =
        inner ℂ j g) ∧
      ‖conjRep ha j y‖ ≤ Cglob := by
    intro y hy
    obtain ⟨j, hjf, hjg, hpt⟩ := H.fuel_point_kernel hz0 hz16 hy
    obtain ⟨A, B, C1, C2, hA0, hB0, hC10, hC20, hA, hB, hC1, hC2, hbound⟩ := hpt y hy
    refine ⟨j, hjf, fun g => by rw [hΦeq]; exact hjg g, hbound.trans ?_⟩
    rw [hCglob_eq]
    have hC1' : C1 ^ 4 ≤ 5 * a * C₁ ^ 4 / ‖z‖ ^ 4 :=
      hC1.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hPf 4) (by positivity))
        (by positivity))
    have hC2' : C2 ^ 4 ≤ 116352 * (1 + C₁) ^ 4 / (a + ‖z‖) ^ 3 :=
      hC2.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hr 4) (by norm_num))
        (by positivity))
    exact fuel_point_circle_arith ha1 hρ0 hρ1 hC₁0 hz hA0 hB0 hC10 hC20 hA hB hC1' hC2'
  have hCrho0 := Crho_nonneg
  have hres := burnlow_renergy_at Pr ha ha400 hν1 hν2.le hμ0 hμ1 hPEc HΦ hzΦ hzs hPs hZ hZP haZ
    hhot hε0 hcold hM₀ hser hev hεA hPbig hCglob0 hcol (by positivity) hHS0
    (by positivity) (by positivity) hRi hRtot hRtail
  obtain ⟨-, h1, hsqE, h2E⟩ := renergy_poly_arith ha1 hPs1 hDr hKc hKN hCglob0 hρ0 hρ1
    hν1 hν2.le hμ0 hμ1 hz (by linarith) hZ_a
  refine ⟨⟨hres.1.1, hres.1.2.trans (div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg _))⟩,
    ⟨hres.2.1.1, hres.2.1.2.trans hsqE⟩,
    ⟨hres.2.2.1, hres.2.2.2.trans h2E⟩⟩

set_option maxHeartbeats 4000000 in
/-- **Task Q2.B: Lemma `burnlowv4:scalar`, equation `burnlowv4:renergy`, for the constructed
family**: for fixed `ν ∈ [1/2, 1)` and `0 < ρ ≤ 1/32` there are fixed `C, D ≥ 0` and `β₀` such
that for all `β ≥ β₀`, with the coupled profile, the fuel resolvent `Φ`, and the maximum-defined
scale `Ps`, uniformly on the circle `Γ_ρ = {|z| = ρa}`:
* `IsHS b (Φ z ∘L Sr) ∧ hsNorm b (Φ z ∘L Sr) ≤ C * a ^ D / √Ps`;
* `IsHS b (SE ∘L Φ z ∘L Sr) ∧ hsNorm b (SE ∘L Φ z ∘L Sr) ≤ C * a ^ D`;
* `Summable (fun n => formNormSq ha (Φ z (Sr (b n)))) ∧ ∑' n, formNormSq ha (Φ z (Sr (b n))) ≤ (C * a ^ D) ^ 2`. -/
theorem burnlowv4_renergy_family (hF : ColdFamily K K') {ν ρ : ℝ} (hν1 : 1 / 2 ≤ ν)
    (hν2 : ν < 1) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (Φ : ℂ → Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (Ps : ℝ) (hPs : 0 < Ps),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (commonLin ha hν1 hν2.le P.Vm) (nonEig (commonLin ha hν1 hν2.le P.Vm)) Φ ∧
        (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤
            asmW K K' β ν (mZero K K' β ν) ξm) ∧ Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
        ∀ z : ℂ, ‖z‖ = ρ * (mZero K K' β ν).2.2.2.1 →
          (BasisTrace.IsHS (hermiteBasis ha)
              ((Φ z).comp ((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
            BasisTrace.hsNorm (hermiteBasis ha)
              ((Φ z).comp ((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
              C * (mZero K K' β ν).2.2.2.1 ^ D / Real.sqrt Ps) ∧
          (BasisTrace.IsHS (hermiteBasis ha)
              (((P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ z)).comp
                ((P.Sr (ν := ν) (by linarith)).op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
            BasisTrace.hsNorm (hermiteBasis ha)
              (((P.SE.op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).comp (Φ z)).comp
                ((P.Sr (ν := ν) (by linarith)).op :
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                  Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
              C * (mZero K K' β ν).2.2.2.1 ^ D) ∧
          (Summable (fun n => formNormSq ha (Φ z (((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (hermiteBasis ha n)))) ∧
            ∑' n, formNormSq ha (Φ z (((P.Sr (ν := ν) (by linarith)).op :
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
                Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) (hermiteBasis ha n))) ≤
              (C * (mZero K K' β ν).2.2.2.1 ^ D) ^ 2) := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨μ₀, hμ₀d⟩ : ∃ μ₀ : ℝ, μ₀ = (1 - ν) / 400 := ⟨_, rfl⟩
  have hμ₀ : 0 < μ₀ := by rw [hμ₀d]; linarith
  have hμ₀s : μ₀ ≤ (1 - ν) / 400 := hμ₀d.le
  have hμ₀1 : μ₀ ≤ 1 := by rw [hμ₀d]; linarith
  have hρle1 : ρ ≤ 1 := by linarith
  obtain ⟨hΩo, hΩK, hΩ0, hΩs, hΩ1, hΩ2⟩ := lowAnnulus_facts hρ0 hρle1 (B := 3 / 2) le_rfl
  obtain ⟨β₁, Kc₀, -, hmain⟩ :=
    lowv4_threshold_family hF hν1 hν2 hμ₀ hμ₀s hΩo hΩK hΩ0 hΩs hΩ1 hΩ2
  obtain ⟨A₀, M₀, hA₀, hM₀1, hout⟩ := local_outer (ν := ν) (μ₀ := μ₀) hν0 hμ₀.le
    (Kb := lowAnnulusCl ρ (3 / 2)) (isCompact_lowAnnulusCl ρ (3 / 2))
    (fun b hb => lowAnnulusCl_ne hρ0 hb) (fun b hb => by have := hb.1; linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max M₀ (max (2 / ρ) (3 * (3 / 2 : ℝ) + 3)) := ⟨_, rfl⟩
  have hM₀M : M₀ ≤ M := by rw [hM]; exact le_max_left _ _
  have hM1 : 1 ≤ M := hM₀1.trans hM₀M
  have hM₀0 : 0 ≤ M₀ := by linarith
  have hMρ : 2 ≤ M * ρ := by
    have : 2 / ρ ≤ M := by rw [hM]; exact (le_max_left _ _).trans (le_max_right _ _)
    rw [div_le_iff₀ hρ0] at this; linarith
  have hM3 : 3 * (3 / 2 : ℝ) + 3 ≤ M := by
    rw [hM]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hMB : 2 * (3 / 2 : ℝ) ≤ M := by linarith
  obtain ⟨KN, hKN0, hdata⟩ := family_scale_data hF (12 * M + 30) (by linarith)
  obtain ⟨C₀, hC₀, β₂, hdat⟩ := hdata (KN + 96) (by linarith)
  obtain ⟨β₃, hfuel⟩ := fuelcommonv4_family_uniform hF
  obtain ⟨β₄, hscale⟩ := asm_scale hF
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (12 * resN) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; exact Real.sqrt_nonneg _
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ, Cf = 2 + 5 * M ^ 4 * C₁ ^ 4 + 116352 * (1 + C₁) ^ 4 := ⟨_, rfl⟩
  have hCf0 : 0 ≤ Cf := by rw [hCf]; positivity
  obtain ⟨L₀, hL₀1, herr⟩ := reduction_error_eventually M innerC0 C₀ Cf (KN + 96) hM1
    (by linarith) hC₀.le hCf0
  obtain ⟨Ar, Cr₀, Dr, hAr, hCr₀, hDr, hfree⟩ := fl_free_ratio (B := 3 / 2) hν0 hρ0 hρle1
  have hCrho0 := Crho_nonneg
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ,
      Kc = 5 * (6 * (KN + 97) * Real.sqrt Crho + 1) * (Cr₀ + 1) + Cf := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  obtain ⟨Cglob, hCglob⟩ : ∃ Cglob : ℝ, Cglob = 16 + 27 * C₁ / ρ + 288 * (1 + C₁) := ⟨_, rfl⟩
  have hCglob0 : 0 ≤ Cglob := by rw [hCglob]; positivity
  obtain ⟨C, hCd⟩ : ∃ C : ℝ,
      C = Kc + Real.sqrt (4032 * Real.exp 1 * (KN + 97) * (1 + 2 * Crho) +
        2 * Cglob + 4 * Kc ^ 2) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by rw [hCd]; positivity
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℝ,
      L₁ = max (6 * 3000 * (KN + 97) * (2 * M₀ + 23)) ((4 * (1 + M₀) + 8) / 6) := ⟨_, rfl⟩
  refine ⟨C, Dr + 2, hC0, by linarith,
    max (max (max β₁ β₂) (max β₃ β₄))
      (Real.exp (max (max (max L₀ L₁) A₀) (max (8 * M + 400) Ar))),
    fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  have hlogβ : max (max (max L₀ L₁) A₀) (max (8 * M + 400) Ar) ≤ Real.log β := by
    rw [Real.le_log_iff_exp_le hβ0]; exact hβe
  simp only [max_le_iff] at hlogβ
  obtain ⟨⟨⟨hlL₀, hlL₁⟩, hlA₀⟩, hlM, hlAr⟩ := hlogβ
  obtain ⟨ha, Pr, Γ, Φ, R, hPE, hPμ, hPμ0, hPF, hPEc, hPFc, -, -, HΦ, -, -⟩ := hmain β hβ₁
  obtain ⟨ξm, hξm, hmax, hbox, hGt, Fa, hPs0, hβP, -, hla, ha3, hPstar, hrel, hhot, hc0, htail,
    hcold⟩ := hdat β hβ₂ ν hνI
  obtain ⟨ha', _hEm, _KEf, _hEK, hcn, H, -, hPf, -⟩ := hfuel β hβ₃ ν hνI
  obtain ⟨-, ξm', hξm', hmax', -, hratio⟩ := hscale β hβ₄ ν hνI _ hbox hGt
  set Ps := asmP K K' β ν (mZero K K' β ν) ξm with hPsd
  have hlogP : Real.log β ≤ Real.log Ps := Real.log_le_log hβ0 hβP
  have hPs' : asmP K K' β ν (mZero K K' β ν) ξm' = Ps := by
    have h1 := hmax ξm' hξm'
    have h2 := hmax' ξm hξm
    simp only [hPsd, asmP]; rw [le_antisymm h1 h2]
  have hcz : 1 ≤ cutZ β := by unfold cutZ; have := Fa.hlog; linarith
  have hεs : 10 ^ 28 * asmEps K K' β ν ≤ 1 := by
    have hcz5 : 1 ≤ cutZ β ^ 5 := one_le_pow₀ hcz
    have h1 : 10 ^ 25 * asmEps K K' β ν * 1 ≤ 10 ^ 25 * asmEps K K' β ν * cutZ β ^ 5 :=
      mul_le_mul_of_nonneg_left hcz5 (by have := Fa.hε0; positivity)
    linarith [Fa.hsmall]
  have hPup : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    rw [hPs'] at hratio
    have hPb := Fa.Pb_pos
    have := (abs_le.mp (hratio.trans hεs)).2
    rw [div_sub_one hPb.ne', div_le_iff₀ hPb] at this
    linarith
  have hLP : L₀ ≤ Real.log Ps := le_trans hlL₀ hlogP
  have hLP1 : L₁ ≤ Real.log Ps := le_trans hlL₁ hlogP
  have ha400 : 400 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha64 : 64 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have ha1 : 1 ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haA : A₀ ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haM : 8 * M ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  have haR : Ar ≤ (mZero K K' β ν).2.2.2.1 := by linarith
  obtain ⟨hwin, hfin⟩ := herr (mZero K K' β ν).2.2.2.1 Ps ν
    (10 * Pstar (mZero K K' β ν).2.2.2.1) hPs0 hLP ha64 ha3 hνI (by have := Fa.Pb_pos; positivity)
    (by linarith)
  have hVm : Pr.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x; show Pr.μ - Pr.E x = _; rw [hPE, hPμ]
  have hzΦ : ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → z ≠ 0 →
      z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) := fun z hz hz0 =>
    mem_nonEig_commonLin ha hν1 hν2.le H Pr.Vm hVm hz hz0
  have hPf' : ‖commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ C₁ := by
    rw [hC₁]; exact hPf
  have hr : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
      commonProj (nullH ha' hνI.1 hνI.2 hcn) (hcn.toH ha')‖ ≤ 1 + C₁ :=
    (norm_sub_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le hPf')
  have hΦadj : ∀ z : ℂ, z ∈ nonEig (commonLin ha hν1 hν2.le Pr.Vm) → z ≠ 0 →
      -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → (mZero K K' β ν).2.2.2.1 ≤ M * ‖z‖ →
      ∀ g, ContinuousLinearMap.adjoint (Φ z) g ∈ formDomain ha ∧
        ∀ t, 0 ≤ t → ‖conjRep ha (ContinuousLinearMap.adjoint (Φ z) g) t‖ ≤ Cf * ‖g‖ := by
    intro z hzΦ' hz0 hzre hzM g
    obtain ⟨hmem, hpt⟩ := fuel_adjoint_point H Pr.Vm hVm HΦ hzΦ' hz0 hzre g
    refine ⟨hmem, fun t ht => (hpt t ht).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
    have hzn' : (mZero K K' β ν).2.2.2.1 / M ≤ ‖z‖ := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [hCf]
    exact fuel_const_le (by linarith) hM1 hzn' (norm_nonneg _) hPf' (norm_nonneg _) hr
  have hP1w : 1 ≤ Ps := hwin.2.2.2.2.2.2.2.2.1
  have htail13 := htail.trans
    (Real.rpow_le_rpow_of_exponent_le (z := -(13 : ℝ)) hP1w (by linarith))
  have htail21 : (∫ η in (innerC0 - Ps)..(-(KN * Real.log Ps)),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) +
      (∫ η in Ioi (KN * Real.log Ps),
        momQ K K' β ν (mZero K K' β ν) Ps η * momF K K' β ν (mZero K K' β ν) Ps η) ≤
      Ps ^ (-(((20 : ℕ) : ℝ) + 1)) := by
    refine htail.trans (Real.rpow_le_rpow_of_exponent_le hP1w ?_); push_cast; linarith
  have hlog1 : 1 ≤ Real.log Ps := le_trans hL₀1 hLP
  have hlogPa : Real.log Ps ≤ (mZero K K' β ν).2.2.2.1 := log_le_a_of_Pstar ha400 hPs0 hPup
  have hPμI : Pr.μ ∈ Icc (0 : ℝ) 1 := ⟨hPμ0.1, hPμ0.2.trans hμ₀1⟩
  have hkum : ∀ b ∈ lowAnnulus ρ (3 / 2), ∀ X ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) X,
      ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
          (mZero K K' β ν).2.2.2.1) x‖ ≤
        Cr₀ * (mZero K K' β ν).2.2.2.1 ^ Dr *
          Real.exp (-((mZero K K' β ν).2.2.2.1 * (X ^ 2 - x ^ 2) / (2 * ν))) *
          ‖freeH ν (mZero K K' β ν).2.2.2.1 (2 * (mZero K K' β ν).2.2.2.1 * b - Pr.μ -
            (mZero K K' β ν).2.2.2.1) X‖ :=
    fun b hb X hX x hx => hfree _ haR Pr.μ hPμI b hb X hX x hx
  have hcol := fl_column_annulus_at hν1 hν2 hμ₀1 ha Pr hPE hPμ0 hPF hPEc hPFc HΦ hCf0 hM₀1
    hM₀M haM hMρ hMB hzΦ hΦadj (hout _ haA) hmax Fa hPs0 ha64 hPstar hrel hhot hc0 htail13
    hcold hKN0 hlog1 hwin hfin htail21 ha3 ha400 hM3 hρ0 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    (by positivity) hkum
  obtain ⟨hRi, hRtot⟩ := fl_total_reaction Fa Pr hν0 hPF hPFc hPs0 hP1w hKN0 hlog1 hc0 htail21
    hrel hC₀.le hwin.2.2.2.2.2.1 hwin.2.1 hwin.2.2.1
  -- Window `Z' = (KN + 96) log Ps - 1` (so `Z' + 1 = (KN + 96) log Ps`, `tailSet` mass `≤ Ps^{-20}`)
  set Z := (KN + 96) * Real.log Ps - 1 with hZd
  have hKNZ : KN * Real.log Ps ≤ Z := by rw [hZd]; nlinarith only [hlog1]
  have hFR : ∀ x, 0 < x → Pr.F x = asmR K K' β ν (mZero K K' β ν) x := by
    intro x hx0; rw [hPF]; unfold profE asmR; rw [max_eq_left hx0.le]
  obtain ⟨-, hT⟩ := family_tail_mass_pow (k := 20) Fa hPs0 hKNZ (by positivity) hc0 htail21 hFR
  have hRtail : ∫ x in Ioi 0 ∩ tailSet Ps innerC0 Z,
      (Pr.Sr hν0).f x ^ 2 ≤ 1 / Ps ^ 20 := by
    have hSf : (fun x => (Pr.Sr hν0).f x ^ 2) = fun x => ν⁻¹ * Pr.F x := by
      funext x; exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hν0.le) (Pr.hF0 x))
    rw [hSf]
    exact hT
  have hZ23 : 23 ≤ Z := by rw [hZd]; nlinarith only [hKN0, hlog1]
  have hZ_a : Z + 1 ≤ (KN + 97) * (mZero K K' β ν).2.2.2.1 := by
    rw [hZd]; nlinarith only [hKN0, hlogPa, ha1]
  have hZ0 : 0 ≤ (KN + 96) * Real.log Ps := by positivity
  have hZle : (KN + 96) * Real.log Ps ≤ (KN + 96) * (mZero K K' β ν).2.2.2.1 :=
    mul_le_mul_of_nonneg_left hlogPa (by linarith only [hKN0])
  have hcolC := fl_col_const_le ha1 hZ0 hZle hKN0.le hCr₀.le hDr hCf0
  rw [← hKc] at hcolC
  -- Arithmetic checks for `burnlow_renergy_at`
  have hLp : 6 * 3000 * (KN + 97) * (2 * M₀ + 23) ≤ Real.log Ps :=
    (by rw [hL₁]; exact le_max_left _ _ : _ ≤ L₁).trans hLP1
  have hLe : 4 * (1 + M₀) + 8 ≤ 6 * Real.log Ps := by
    have h1 : (4 * (1 + M₀) + 8) / 6 ≤ L₁ := by rw [hL₁]; exact le_max_right _ _
    linarith only [h1, hLP1]
  have hpoly := burnlow_poly_arith (by linarith only [hKN0] : (0 : ℝ) ≤ KN + 96) hM₀0 hlog1
    (by linarith only [hLp])
  rw [Real.exp_log hPs0] at hpoly
  have hPbig : 3000 * (Z + 1) * (2 * M₀ + 7 * (mZero K K' β ν).2.2.2.1 + 2) ≤ Ps := by
    refine le_trans ?_ hpoly
    have hZ1 : Z + 1 ≤ (KN + 96) * Real.log Ps + 1 := by rw [hZd]; linarith only []
    have h7a : 7 * (mZero K K' β ν).2.2.2.1 ≤ 21 * Real.log Ps := by linarith only [ha3]
    have : 0 ≤ Z + 1 := by linarith only [hZ23]
    gcongr
  have hc₀ := innerC0_bounds
  have hc₀2 : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc₀.1], by linarith only [hc₀.2]⟩
  have hZP : Z + 3 + |innerC0| ≤ Ps / 2 := by
    nlinarith only [hPbig, hZ23, hc₀2, hM₀0, ha400]
  have haZ : 2 * (mZero K K' β ν).2.2.2.1 * (Z + 1) ≤ Ps := by
    nlinarith only [hPbig, hZ23, hM₀0, ha400]
  have hhot' : ∀ η ∈ Icc 0 Ps, 1 / 9 ≤ Pr.E (xof Ps innerC0 η) / (ν * Ps ^ 2) := by
    intro η hη
    have hx : 0 ≤ xof Ps innerC0 η := by
      unfold xof
      have h1 : -(1 : ℝ) ≤ (η - innerC0) / Ps := by
        rw [le_div_iff₀ hPs0]; linarith only [hη.1, hc₀.2, hP1w]
      linarith only [h1]
    rw [hPE, profE_xof hx]; exact hhot η hη
  have hcold' : ∀ x ∈ Icc 0 (xof Ps innerC0 (-Z)), Pr.E x ≤ Ps ^ (-(30 : ℝ)) := by
    intro x hx
    rw [hPE]; unfold profE; rw [max_eq_left hx.1]
    have h1 := hcold x ⟨hx.1, hx.2.trans (by
      unfold xof
      have h2 := div_le_div_of_nonneg_right
        (show -Z - innerC0 ≤ -(KN * Real.log Ps) - innerC0 by linarith only [hKNZ]) hPs0.le
      linarith only [h2])⟩
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hP1w (by linarith only [hM1]))
  have hεA := burnlow_eps_arith (by linarith only [ha400]) hPs0 ha3 hM₀0 hLe
  refine ⟨ha, Pr, Φ, Ps, hPs0, hPE, hPμ, hPF, HΦ, ⟨ξm, hξm, hmax, rfl⟩, fun z hz => ?_⟩
  -- Map `z` to `b = z / (2a) ∈ lowAnnulus ρ (3/2)`
  set b := z / (2 * ((mZero K K' β ν).2.2.2.1 : ℂ)) with hbd
  have ha0c : ((mZero K K' β ν).2.2.2.1 : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbz : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b = z := by rw [hbd]; field_simp
  have hbn : ‖b‖ = ρ / 2 := by
    rw [hbd, norm_div, hz, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      Complex.norm_ofNat]
    field_simp
  have hbΩ : b ∈ lowAnnulus ρ (3 / 2) := by
    refine ⟨?_, by rw [hbn]; linarith only [hρ0], by rw [hbn]; linarith only [hρ1]⟩
    have h1 := (abs_le.mp (Complex.abs_re_le_norm b)).1
    rw [hbn] at h1; linarith only [h1, hρ1]
  have hbc : b ∈ lowAnnulusCl ρ (3 / 2) := lowAnnulus_subset ρ (3 / 2) hbΩ
  obtain ⟨hV, -⟩ := hout (mZero K K' β ν).2.2.2.1 haA b hbc Pr.μ hPμ0
  have hxc : 1 / 2 ≤ xof Ps innerC0 (-(Z + 1)) := by
    unfold xof
    have h1 : -(1 / 2 : ℝ) ≤ (-(Z + 1) - innerC0) / Ps := by
      have habs := le_abs_self innerC0
      rw [le_div_iff₀ hPs0]; linarith only [hZP, habs]
    linarith only [h1]
  obtain ⟨hser0, -, hev0, -⟩ := hV _ hxc
  have hzb : 2 * ((mZero K K' β ν).2.2.2.1 : ℂ) * b - (mZero K K' β ν).2.2.2.1 - Pr.μ =
      z - Pr.μ - (mZero K K' β ν).2.2.2.1 := by rw [hbz]; ring
  rw [hzb] at hser0 hev0
  obtain ⟨hHS_is, hHS_bd⟩ := hcol b hbΩ
  rw [hbz] at hHS_is hHS_bd
  have hHS0 : BasisTrace.IsHS (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ∧
      BasisTrace.hsNorm (hermiteBasis ha)
        ((Φ z).comp ((Pr.Sr hν0).op : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) →L[ℂ]
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))) ≤
        Kc * (mZero K K' β ν).2.2.2.1 ^ (Dr + 1) / Real.sqrt Ps :=
    ⟨hHS_is, hHS_bd.trans (div_le_div_of_nonneg_right hcolC (Real.sqrt_nonneg _))⟩
  rw [hCd]
  exact burnlowv4_renergy_at_z ha ha400 hν1 hν2 hρ0 hρ1 Pr hPμI.1 hPμI.2 hPEc HΦ H hVm
    hC₁0 hPf' hCglob hPs0 hP1w hZ23 hZP haZ hZ_a hKN0.le hhot' (by positivity) hcold'
    hM₀0 hεA hPbig hDr hKc0 hRi hRtot hRtail hz hser0 hev0 hHS0

end BurnLowREnergyFamily

end ThermoBlowup.BurnLowREnergy
