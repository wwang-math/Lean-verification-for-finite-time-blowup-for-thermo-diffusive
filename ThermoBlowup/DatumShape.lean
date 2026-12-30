import ThermoBlowup.DatumProfile
import ThermoBlowup.DatumPerturb

/-!
# Fuel and temperature in the selected datum

This file proves the description of the datum at the start of Section `combined:consequences` of the paper (subsection "Fuel
and temperature in the selected datum"). With

`Θ₀ = (β₀/(ρK₀))^{1/(ρ−1)}`, `q₀ = β₀/K₀ = ρΘ₀^{ρ−1}`, `λ₀ = β₀ log β₀ · exp(−½Θ₀^ρ + h₀)`

the datum of `(rc9:datum)` is `F₀ = χ(f + z_u)/(νq₀)`, `T₀ = χ[Θ₀ + (w₀ − 2 log(β₀ log β₀) − 2h₀ + z_v)/q₀]` in the variable
`x = |X|/λ₀`. The structure `DatumDescription` lists what the text says about it, and `datum_description` proves it
(`DatumForm`) for the final family and all coefficients in the range `(rc9:ranges)`: `o(1)` means "at most `ε` for all `β₀ ≥ β_*(ε, δ)`", "the pocket
up to a thin layer" means `|X| ≤ (1 − δ)λ₀`, and the constants `c`, `C` do not depend on `β₀`, `K₀`, `ε`, `δ`.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.DatumShape

open ThermoBlowup ThermoBlowup.Dyn.Final

/-! ### The description -/

/-- **Fuel and temperature in the selected datum.** Here `β₀`, `K₀`, `h₀` are the parameters, `z = (z_u, z_v)` is the
perturbation and `(F₀, T₀)` the datum; `f = profF ν β₀`, `w₀ = profW ν β₀` is the reference profile, `d₀ = max w₀ − w₀` its
depth, `P = refP ν β₀`; `R` is the radius of the cutoff `χ`, and `X₁` the bound of the support of `z`. -/
structure DatumDescription (ν : ℝ) (ρ : ℕ) (R X₁ : ℝ) (χ : ℝ → ℝ) (c Cc ε δ β₀ K₀ h₀ : ℝ) (zu zv F₀ T₀ : ℝ → ℝ) :
    Prop where
  /-- `q₀ = β₀/K₀ = ρΘ₀^{ρ−1}`. -/
  conversion : β₀ / K₀ = ρ * dTheta ρ β₀ K₀ ^ (ρ - 1)
  /-- `h₀` is a small phase. -/
  phase : |h₀| ≤ ε
  /-- `P ≍ β₀ log β₀`. -/
  scaleP : β₀ * Real.log β₀ ≤ refP ν β₀ ∧ refP ν β₀ ≤ 4 * (β₀ * Real.log β₀)
  /-- `λ₀ ≤ exp(−cβ₀^p)`, and `λ₀` is exponentially small in `Θ₀^ρ`. -/
  lam_le : 0 < dLam ρ β₀ K₀ h₀ ∧ dLam ρ β₀ K₀ h₀ ≤ Real.exp (-(c * β₀ ^ pExp ρ)) ∧
    dLam ρ β₀ K₀ h₀ ≤ Real.exp (-(dTheta ρ β₀ K₀ ^ ρ / 4))
  /-- The datum: `F₀ = (f + z_u)/(νq₀)` for `|X| ≤ R`, multiplied by the cutoff `χ` for `R ≤ |X| ≤ 2R`. -/
  fuel_eq : ∀ X, F₀ X = χ X * ((profF ν β₀ (|X| / dLam ρ β₀ K₀ h₀) + zu (|X| / dLam ρ β₀ K₀ h₀)) / (ν * (β₀ / K₀)))
  /-- The datum: `T₀ = Θ₀ + (w₀ − 2 log(β₀ log β₀) − 2h₀ + z_v)/q₀` for `|X| ≤ R`, multiplied by `χ`. -/
  temp_eq : ∀ X, T₀ X = χ X * (dTheta ρ β₀ K₀ + (profW ν β₀ (|X| / dLam ρ β₀ K₀ h₀) -
    2 * Real.log (β₀ * Real.log β₀) - 2 * h₀ + zv (|X| / dLam ρ β₀ K₀ h₀)) / (β₀ / K₀))
  /-- `z` is supported in `|X| ≤ X₁λ₀`. -/
  z_support : ∀ x ≥ X₁, zu x = 0 ∧ zv x = 0
  /-- `z` is small compared with the profile. -/
  z_small : ∀ x ≥ 0, |zu x| ≤ ε * profF ν β₀ x ∧ |zv x| ≤ ε * (1 + refDepth ν β₀ x)
  /-- `f(0) = νβ₀`. -/
  centre : profF ν β₀ 0 = ν * β₀
  /-- The concentration of the fuel at the centre, and in the pocket up to a thin layer at its edge, is `K₀ + o(1)`. -/
  fuel_pocket : ∀ X, |X| ≤ (1 - δ) * dLam ρ β₀ K₀ h₀ → |F₀ X - K₀| ≤ ε
  /-- Behind the thin layer the fuel is `o(1)`. -/
  fuel_outside : ∀ X, (1 + δ) * dLam ρ β₀ K₀ h₀ ≤ |X| → F₀ X ≤ ε
  /-- The fuel is exponentially small in `β₀` for `|X| ≥ 2λ₀`. -/
  fuel_far : ∀ X, 2 * dLam ρ β₀ K₀ h₀ ≤ |X| → F₀ X ≤ β₀⁻¹ * Real.exp (-(c * refP ν β₀))
  /-- The fuel is positive at least up to `|X| = R`. -/
  fuel_pos : ∀ X, |X| ≤ R → 0 < F₀ X
  /-- The integral of the fuel over the pocket is `2K₀λ₀(1 + o(1))`. -/
  pocket_integral : |(∫ X in (-dLam ρ β₀ K₀ h₀)..(dLam ρ β₀ K₀ h₀), F₀ X) - 2 * K₀ * dLam ρ β₀ K₀ h₀| ≤
    ε * dLam ρ β₀ K₀ h₀
  /-- For `X₁λ₀ ≤ |X| ≤ R` the fuel is `Lf(|X|/λ₀)/q₀`. -/
  fuel_hot_eq : ∀ X, X₁ * dLam ρ β₀ K₀ h₀ ≤ |X| → |X| ≤ R →
    F₀ X = profF ν β₀ (|X| / dLam ρ β₀ K₀ h₀) / (ν * (β₀ / K₀))
  /-- `β₀⁻¹e^{−CP log P} ≤ Lf(x)/q₀ ≤ β₀⁻¹e^{−cP}` for `2 ≤ x ≤ 2R/λ₀`. -/
  fuel_hot : ∀ x, 2 ≤ x → x ≤ 2 * R / dLam ρ β₀ K₀ h₀ →
    β₀⁻¹ * Real.exp (-(Cc * (refP ν β₀ * Real.log (refP ν β₀)))) ≤ profF ν β₀ x / (ν * (β₀ / K₀)) ∧
      profF ν β₀ x / (ν * (β₀ / K₀)) ≤ β₀⁻¹ * Real.exp (-(c * refP ν β₀))
  /-- The total fuel lies between `cRβ₀⁻¹e^{−CP log P}` and `CRβ₀⁻¹e^{−cP}`. -/
  total_fuel : c * R * β₀⁻¹ * Real.exp (-(Cc * (refP ν β₀ * Real.log (refP ν β₀)))) ≤ ∫ X, F₀ X ∧
    ∫ X, F₀ X ≤ Cc * R * β₀⁻¹ * Real.exp (-(c * refP ν β₀))
  /-- The pocket contains a vanishing fraction of the total fuel. -/
  pocket_fraction : (∫ X in (-dLam ρ β₀ K₀ h₀)..(dLam ρ β₀ K₀ h₀), F₀ X) ≤ ε * ∫ X, F₀ X
  /-- The temperature differs from `Θ₀` by at most a power of `log β₀` for `|X| ≤ λ₀`. -/
  temp_pocket : ∀ X, |X| ≤ dLam ρ β₀ K₀ h₀ → |T₀ X - dTheta ρ β₀ K₀| ≤ Cc * Real.log β₀
  /-- `T₀ = Θ₀ − q₀⁻¹[2 log(|X|/λ₀) + O(1)]` between the reaction layer and `|X| = R`. -/
  temp_hot : ∀ X, dLam ρ β₀ K₀ h₀ ≤ |X| → |X| ≤ R →
    |β₀ / K₀ * (T₀ X - dTheta ρ β₀ K₀) + 2 * Real.log (|X| / dLam ρ β₀ K₀ h₀)| ≤ Cc
  /-- At `|X| = R` the temperature has decreased to `(1 − ρ⁻¹)Θ₀ + o(1)`. -/
  temp_edge : ∀ X, |X| = R → |T₀ X - (1 - 1 / (ρ : ℝ)) * dTheta ρ β₀ K₀| ≤ ε
  /-- The datum vanishes for `|X| ≥ 2R`. -/
  vanish : ∀ X, 2 * R ≤ |X| → F₀ X = 0 ∧ T₀ X = 0
  /-- `‖F₀‖_∞ ≤ C`. -/
  fuel_sup : ∀ X, 0 ≤ F₀ X ∧ F₀ X ≤ Cc
  /-- `‖T₀‖_∞` is of the order of `Θ₀`. -/
  temp_sup : (∀ X, 0 ≤ T₀ X ∧ T₀ X ≤ Cc * dTheta ρ β₀ K₀) ∧ dTheta ρ β₀ K₀ / 2 ≤ T₀ 0

/-! ### Integrals -/

/-- The integral over the pocket of a function that is close to `K` up to a thin layer. -/
private lemma pocket_int {F : ℝ → ℝ} {lam δ₁ ε₁ K M : ℝ} (hF : Continuous F) (hlam : 0 < lam) (hδ0 : 0 ≤ δ₁) (hδ1 : δ₁ ≤ 1)
    (h1 : ∀ X, |X| ≤ (1 - δ₁) * lam → |F X - K| ≤ ε₁) (h2 : ∀ X, |X| ≤ lam → |F X - K| ≤ M) :
    |(∫ X in (-lam)..lam, F X) - 2 * K * lam| ≤ (2 * ε₁ + 2 * δ₁ * M) * lam := by
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - δ₁) * lam := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; exact mul_nonneg (by linarith only [hδ1]) hlam.le
  have hrl : r ≤ lam := by rw [hr]; nlinarith only [hδ0, hlam]
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun X => F X - K) volume a b := fun a b =>
    (hF.sub continuous_const).intervalIntegrable a b
  have e1 : (∫ X in (-lam)..lam, F X) - 2 * K * lam = ∫ X in (-lam)..lam, (F X - K) := by
    rw [intervalIntegral.integral_sub (hF.intervalIntegrable _ _) intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul, sub_neg_eq_add, two_mul]
    ring
  have e2 : ∫ X in (-lam)..lam, (F X - K) = (∫ X in (-lam)..(-r), (F X - K)) + (∫ X in (-r)..r, (F X - K)) +
      ∫ X in r..lam, (F X - K) := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hint (-lam) (-r)) (hint (-r) r)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hint (-lam) r) (hint r lam)
    linarith only [a1, a2]
  have key : ∀ a b C : ℝ, a ≤ b → (∀ X ∈ Ioc a b, |F X - K| ≤ C) → |∫ X in a..b, (F X - K)| ≤ C * (b - a) := by
    intro a b C hab h
    have h3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := fun X => F X - K) (C := C)
      (fun X hX => by rw [uIoc_of_le hab] at hX; exact h X hX)
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h3
    exact h3
  have b1 := key (-lam) (-r) M (by linarith only [hrl]) fun X hX =>
    h2 X (abs_le.mpr ⟨hX.1.le, by linarith only [hX.2, hr0, hlam]⟩)
  have b2 := key (-r) r ε₁ (by linarith only [hr0]) fun X hX => h1 X (by rw [← hr]; exact abs_le.mpr ⟨hX.1.le, hX.2⟩)
  have b3 := key r lam M hrl fun X hX => h2 X (abs_le.mpr ⟨by linarith only [hX.1, hr0, hlam], hX.2⟩)
  have hε : 0 ≤ ε₁ := (abs_nonneg _).trans (h1 0 (by rw [abs_zero, ← hr]; exact hr0))
  rw [e1, e2]
  have hrd : lam - r = δ₁ * lam := by rw [hr]; ring
  have b1' : |∫ X in (-lam)..(-r), (F X - K)| ≤ M * (δ₁ * lam) := by rw [← hrd]; exact b1.trans (le_of_eq (by ring))
  have b3' : |∫ X in r..lam, (F X - K)| ≤ M * (δ₁ * lam) := by rw [← hrd]; exact b3
  have b2' : |∫ X in (-r)..r, (F X - K)| ≤ ε₁ * (2 * lam) :=
    b2.trans (mul_le_mul_of_nonneg_left (by linarith only [hrl]) hε)
  have t1 := abs_add_le ((∫ X in (-lam)..(-r), (F X - K)) + ∫ X in (-r)..r, (F X - K)) (∫ X in r..lam, (F X - K))
  have t2 := abs_add_le (∫ X in (-lam)..(-r), (F X - K)) (∫ X in (-r)..r, (F X - K))
  calc _ ≤ M * (δ₁ * lam) + ε₁ * (2 * lam) + M * (δ₁ * lam) := by linarith only [t1, t2, b1', b2', b3']
    _ = _ := by ring

/-- An upper bound for the integral of a function with two levels. -/
private lemma total_le {F : ℝ → ℝ} {r S M m : ℝ} (hF : Integrable F) (hr : 0 ≤ r) (hS0 : 0 ≤ S) (hM0 : 0 ≤ M) (hm0 : 0 ≤ m)
    (hS : ∀ X, S ≤ |X| → F X = 0) (hM : ∀ X, F X ≤ M) (hm : ∀ X, r ≤ |X| → F X ≤ m) :
    ∫ X, F X ≤ 2 * r * M + 2 * S * m := by
  have i1 : Integrable ((Icc (-r) r).indicator fun _ : ℝ => M) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have i2 : Integrable ((Icc (-S) S).indicator fun _ : ℝ => m) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
  have h1 : ∫ X, F X ≤ ∫ X, ((Icc (-r) r).indicator (fun _ : ℝ => M) X + (Icc (-S) S).indicator (fun _ : ℝ => m) X) := by
    refine integral_mono hF (i1.add i2) fun X => ?_
    show F X ≤ (Icc (-r) r).indicator (fun _ : ℝ => M) X + (Icc (-S) S).indicator (fun _ : ℝ => m) X
    have n1 : 0 ≤ (Icc (-r) r).indicator (fun _ : ℝ => M) X := indicator_nonneg (fun _ _ => hM0) X
    have n2 : 0 ≤ (Icc (-S) S).indicator (fun _ : ℝ => m) X := indicator_nonneg (fun _ _ => hm0) X
    by_cases h : |X| ≤ r
    · have : X ∈ Icc (-r) r := abs_le.mp h
      rw [indicator_of_mem this]
      linarith only [hM X, n2]
    · push Not at h
      by_cases h' : |X| ≤ S
      · have : X ∈ Icc (-S) S := abs_le.mp h'
        rw [indicator_of_mem this]
        linarith only [hm X h.le, n1]
      · push Not at h'
        rw [hS X h'.le]; linarith only [n1, n2]
  rw [integral_add i1 i2, integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc, setIntegral_const,
    setIntegral_const] at h1
  simp only [measureReal_def, Real.volume_Icc, smul_eq_mul] at h1
  rw [ENNReal.toReal_ofReal (by linarith only [hr]), ENNReal.toReal_ofReal (by linarith only [hS0])] at h1
  linarith only [h1]

/-- A lower bound for the integral of a nonnegative function. -/
private lemma total_ge {F : ℝ → ℝ} {R m : ℝ} (hF : Integrable F) (h0 : ∀ X, 0 ≤ F X) (hR : 0 < R)
    (hm : ∀ X, R / 2 ≤ X → X ≤ R → m ≤ F X) : R / 2 * m ≤ ∫ X, F X := by
  have h1 : ∫ _ in Icc (R / 2) R, m ≤ ∫ X in Icc (R / 2) R, F X :=
    setIntegral_mono_on (integrableOn_const (by simp)) hF.integrableOn measurableSet_Icc fun X hX => hm X hX.1 hX.2
  have h2 : ∫ X in Icc (R / 2) R, F X ≤ ∫ X, F X := setIntegral_le_integral hF (ae_of_all _ h0)
  rw [setIntegral_const, smul_eq_mul] at h1
  simp only [measureReal_def, Real.volume_Icc] at h1
  rw [ENNReal.toReal_ofReal (by linarith only [hR])] at h1
  linarith only [h1, h2]

/-! ### The description from pointwise facts -/

/-- The facts about the profile, the perturbation and the scales from which the description follows (`B = Θ₀^ρ`,
`lam = λ₀`, `Th = Θ₀`; `ε₁`, `δ₁`, `A` are auxiliary parameters). -/
private structure Facts (ν : ℝ) (ρ : ℕ) (R X₁ : ℝ) (χ : ℝ → ℝ) (Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam : ℝ)
    (f w d zu zv F T : ℝ → ℝ) : Prop where
  hν1 : 1 / 2 ≤ ν
  hν2 : ν ≤ 1
  hρ : 2 ≤ ρ
  hR : 0 < R
  hX : 2 ≤ X₁
  hχ1 : ∀ X, |X| ≤ R → χ X = 1
  hχ0 : ∀ X, 2 * R ≤ |X| → χ X = 0
  hχ : ∀ X, 0 ≤ χ X ∧ χ X ≤ 1
  hKm : 0 < Km
  hK1 : Km ≤ K
  hK2 : K ≤ Kp
  hCbd : 0 < Cbd
  hε0 : 0 < ε₁
  hε1 : ε₁ ≤ 1 / 2
  hδ0 : 0 < δ₁
  hδ1 : δ₁ ≤ δ
  hδ2 : δ < 1
  hβ : 1 < β
  hlog : 1 ≤ Real.log β
  hP1 : 1 ≤ P
  hPlo : β * Real.log β ≤ P
  hPhi : P ≤ 4 * (β * Real.log β)
  hP57 : 57 ≤ P
  hKP : Real.exp (-(P * Real.log P)) ≤ Km
  hKβ : 4 * Kp ≤ β
  hA : 12 ≤ A
  hAB : A * (P * Real.log P + Real.log β + 1) ≤ B
  hTh : 0 < Th
  hThB : β / K * Th = ρ * B
  hThlog : 24 * Kp * Real.log β ≤ Th
  hh : |h| ≤ ε₁
  hlam : lam = β * Real.log β * Real.exp (-(1 / 2) * B + h)
  hf0 : f 0 = ν * β
  hfpos : ∀ x ≥ 0, 0 < f x
  hpocket : ∀ x ∈ Icc (0 : ℝ) (1 - δ₁), |f x - ν * β| ≤ ε₁ * β
  hlayer : ∀ x, 1 + δ ≤ x → x ≤ 2 → f x ≤ β⁻¹ ^ 2
  hfar : ∀ x, 2 ≤ x → x ≤ 2 * R / lam → f x ≤ β⁻¹ ^ 2 * Real.exp (-(P / 25))
  hlow : ∀ x ≥ 2, Real.exp (-(8 * (P * Real.log P))) ≤ f x
  hzu : ∀ x ≥ 0, |zu x| ≤ ε₁ * f x
  hzv : ∀ x ≥ 0, |zv x| ≤ ε₁ * (1 + d x)
  hz0 : ∀ x ≥ X₁, zu x = 0 ∧ zv x = 0
  hd : ∀ x ≥ 0, 0 ≤ d x
  hd1 : ∀ x ∈ Icc (0 : ℝ) 1, d x ≤ P + 20
  hdw : ∀ x ≥ 0, |d x + w x - 2 * Real.log (β * Real.log β)| ≤ 14
  hw : ∀ x ≥ 1, |w x - 2 * Real.log (β * Real.log β) + 2 * Real.log x| ≤ 36
  hF : ∀ X, F X = χ X * ((f (|X| / lam) + zu (|X| / lam)) / (ν * (β / K)))
  hT : ∀ X, T X = χ X * (Th + (w (|X| / lam) - 2 * Real.log (β * Real.log β) - 2 * h + zv (|X| / lam)) / (β / K))
  hFc : Continuous F
  hFi : Integrable F
  hF0 : ∀ X, 0 ≤ F X
  hFC : ∀ X, F X ≤ Cbd
  hT0 : ∀ X, 0 ≤ T X
  hTC : ∀ X, T X ≤ Cbd * Th

namespace Facts

variable {ν : ℝ} {ρ : ℕ} {R X₁ : ℝ} {χ : ℝ → ℝ} {Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam : ℝ}
  {f w d zu zv F T : ℝ → ℝ}

private lemma K0 (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) : 0 < K :=
  lt_of_lt_of_le H.hKm H.hK1

private lemma lam0 (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) : 0 < lam := by
  have h1 := H.hβ
  have h2 := H.hlog
  rw [H.hlam]
  have : 0 < Real.log β := by linarith only [h2]
  have : 0 < β := by linarith only [h1]
  positivity

/-- `P log P ≥ 0` and the size of `B`. -/
private lemma PlP0 (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) :
    0 ≤ P * Real.log P :=
  mul_nonneg (by linarith only [H.hP1]) (Real.log_nonneg H.hP1)

private lemma lam_le (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) :
    lam ≤ Real.exp (-(B / 4)) := by
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hl0 : 0 < Real.log β := by linarith only [H.hlog]
  rw [H.hlam]
  have e1 : β * Real.log β = Real.exp (Real.log β + Real.log (Real.log β)) := by
    rw [Real.exp_add, Real.exp_log hβ0, Real.exp_log hl0]
  rw [e1, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : Real.log (Real.log β) ≤ Real.log β := (Real.log_le_sub_one_of_pos hl0).trans (by linarith only)
  have h2 := (abs_le.mp H.hh).2
  have h3 := H.PlP0
  have h4 : 12 * (P * Real.log P + Real.log β + 1) ≤ B :=
    (mul_le_mul_of_nonneg_right H.hA (by linarith only [h3, hl0])).trans H.hAB
  linarith only [h1, h2, h3, h4, H.hε1, hl0]

/-- `Mλ₀ ≤ β⁻¹e^{−9P log P}` for every constant `M`, if `A` is large. -/
private lemma lam_tiny (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {M : ℝ} (hM : 0 < M)
    (hMA : 4 * (9 + |Real.log M|) ≤ A) : M * lam ≤ β⁻¹ * Real.exp (-(9 * (P * Real.log P))) := by
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hl0 : 0 < Real.log β := by linarith only [H.hlog]
  have h3 := H.PlP0
  have e1 : β⁻¹ * Real.exp (-(9 * (P * Real.log P))) = Real.exp (-Real.log β + -(9 * (P * Real.log P))) := by
    rw [Real.exp_add, Real.exp_neg (Real.log β), Real.exp_log hβ0]
  have e2 : M * Real.exp (-(B / 4)) = Real.exp (Real.log M + -(B / 4)) := by rw [Real.exp_add, Real.exp_log hM]
  refine (mul_le_mul_of_nonneg_left H.lam_le hM.le).trans ?_
  rw [e1, e2]
  refine Real.exp_le_exp.mpr ?_
  have h4 : 4 * (9 + |Real.log M|) * (P * Real.log P + Real.log β + 1) ≤ B :=
    (mul_le_mul_of_nonneg_right hMA (by linarith only [h3, hl0])).trans H.hAB
  have h5 := le_abs_self (Real.log M)
  have h6 : |Real.log M| ≤ |Real.log M| * (P * Real.log P + Real.log β + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith only [h3, hl0])
  linarith only [h4, h5, h6, h3, hl0]

private lemma e9_le (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) :
    Real.exp (-(9 * (P * Real.log P))) ≤ Real.exp (-(P / 25)) := by
  refine Real.exp_le_exp.mpr (neg_le_neg ?_)
  have h1 : 1 ≤ Real.log P := by
    rw [Real.le_log_iff_exp_le (by linarith only [H.hP1])]
    have := Real.exp_one_lt_d9
    linarith only [this, H.hP57]
  have h2 : P * 1 ≤ P * Real.log P := mul_le_mul_of_nonneg_left h1 (by linarith only [H.hP1])
  linarith only [h2, H.hP1]

/-- The conversion factor. -/
private lemma conv (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (t : ℝ) :
    t / (ν * (β / K)) = K / (ν * β) * t := by
  have h1 := H.K0
  have h2 : 0 < β := by linarith only [H.hβ]
  have h3 : 0 < ν := by linarith only [H.hν1]
  field_simp

private lemma conv_le (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) :
    0 < K / (ν * β) ∧ K / (ν * β) ≤ 2 * Kp / β := by
  have h1 := H.K0
  have h2 : 0 < β := by linarith only [H.hβ]
  have h3 : 0 < ν := by linarith only [H.hν1]
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) h2]
  have h4 : K * β ≤ Kp * β := mul_le_mul_of_nonneg_right H.hK2 h2.le
  have h5 : 0 < Kp * β := mul_pos (lt_of_lt_of_le h1 H.hK2) h2
  have h6 : Kp * β * 1 ≤ Kp * β * (2 * ν) := mul_le_mul_of_nonneg_left (by linarith only [H.hν1]) h5.le
  linarith only [h4, h6]

private lemma x0 (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (X : ℝ) : 0 ≤ |X| / lam :=
  div_nonneg (abs_nonneg X) H.lam0.le

private lemma fz (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {x : ℝ} (hx : 0 ≤ x) :
    f x / 2 ≤ f x + zu x ∧ f x + zu x ≤ 2 * f x := by
  have h1 := H.hfpos x hx
  have h2 := abs_le.mp (H.hzu x hx)
  have h3 : ε₁ * f x ≤ 1 / 2 * f x := mul_le_mul_of_nonneg_right H.hε1 h1.le
  constructor <;> linarith only [h1, h2.1, h2.2, h3]

/-- `F ≤ 4Kp f/β`. -/
private lemma F_le (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (X : ℝ) :
    F X ≤ 4 * Kp / β * f (|X| / lam) := by
  obtain ⟨h1, h2⟩ := H.fz (H.x0 X)
  obtain ⟨c1, c2⟩ := H.conv_le
  have h3 := H.hfpos _ (H.x0 X)
  rw [H.hF X, H.conv]
  have h4 : 0 ≤ K / (ν * β) * (f (|X| / lam) + zu (|X| / lam)) := mul_nonneg c1.le (by linarith only [h1, h3])
  calc _ ≤ 1 * (K / (ν * β) * (f (|X| / lam) + zu (|X| / lam))) := mul_le_mul_of_nonneg_right (H.hχ X).2 h4
    _ ≤ 1 * (2 * Kp / β * (2 * f (|X| / lam))) := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le_one
        exact mul_le_mul c2 h2 (by linarith only [h1, h3]) (c1.le.trans c2)
    _ = _ := by ring

private lemma lam_le_R (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T)
    (hMA : 4 * (9 + |Real.log (2 * X₁ / R)|) ≤ A) : 2 * X₁ * lam ≤ R := by
  have hR := H.hR
  have hX := H.hX
  have hβ1 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ H.hβ.le
  have h1 := H.lam_tiny (M := 2 * X₁ / R) (by positivity) hMA
  have h2 : β⁻¹ * Real.exp (-(9 * (P * Real.log P))) ≤ 1 * 1 := by
    refine mul_le_mul hβ1 (Real.exp_le_one_iff.mpr ?_) (Real.exp_pos _).le zero_le_one
    linarith only [H.PlP0]
  have h3 : 2 * X₁ / R * lam ≤ 1 := by linarith only [h1, h2]
  rw [div_mul_eq_mul_div, div_le_one hR] at h3
  exact h3

/-- The fuel in the pocket. -/
private lemma pocket (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (hlR : lam ≤ R) {X : ℝ}
    (hX : |X| ≤ (1 - δ₁) * lam) : |F X - K| ≤ 6 * Kp * ε₁ := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hx : |X| / lam ≤ 1 - δ₁ := by rwa [div_le_iff₀ hl]
  have h1 := H.hpocket _ ⟨H.x0 X, hx⟩
  have h2 := H.hzu _ (H.x0 X)
  have h3 := H.hfpos _ (H.x0 X)
  have hXR : |X| ≤ R := by
    refine hX.trans (le_trans ?_ hlR)
    exact mul_le_of_le_one_left hl.le (by linarith only [H.hδ0])
  rw [H.hF X, H.hχ1 X hXR, one_mul, H.conv]
  obtain ⟨c1, c2⟩ := H.conv_le
  set t := f (|X| / lam)
  set z := zu (|X| / lam)
  have h4 : t ≤ 2 * β := by
    have h5 := (abs_le.mp h1).2
    have h6 : ν * β ≤ 1 * β := mul_le_mul_of_nonneg_right H.hν2 hβ0.le
    have h7 : ε₁ * β ≤ 1 / 2 * β := mul_le_mul_of_nonneg_right H.hε1 hβ0.le
    linarith only [h5, h6, h7, hβ0]
  have h5 : |z| ≤ ε₁ * (2 * β) := h2.trans (mul_le_mul_of_nonneg_left h4 H.hε0.le)
  have e1 : K / (ν * β) * (t + z) - K = K / (ν * β) * ((t - ν * β) + z) := by field_simp; ring
  rw [e1, abs_mul, abs_of_pos c1]
  have h6 : |t - ν * β + z| ≤ 3 * (ε₁ * β) := by
    have := abs_add_le (t - ν * β) z
    linarith only [this, h1, h5]
  calc K / (ν * β) * |t - ν * β + z| ≤ 2 * Kp / β * (3 * (ε₁ * β)) :=
        mul_le_mul c2 h6 (abs_nonneg _) (c1.le.trans c2)
    _ = 6 * Kp * ε₁ * (β / β) := by ring
    _ = 6 * Kp * ε₁ := by rw [div_self hβ0.ne', mul_one]

/-- The fuel at distance `≥ 2λ₀`. -/
private lemma far (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {X : ℝ}
    (hX : 2 * lam ≤ |X|) : F X ≤ β⁻¹ * Real.exp (-(P / 25)) := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hβi : 0 < β⁻¹ := inv_pos.mpr hβ0
  by_cases h2R : 2 * R ≤ |X|
  · rw [H.hF X, H.hχ0 X h2R, zero_mul]; positivity
  · push Not at h2R
    have h1 : 2 ≤ |X| / lam := by rwa [le_div_iff₀ hl]
    have h2 : |X| / lam ≤ 2 * R / lam := div_le_div_of_nonneg_right h2R.le hl.le
    have h3 := H.hfar _ h1 h2
    have hKp : 0 < Kp := lt_of_lt_of_le H.K0 H.hK2
    calc F X ≤ 4 * Kp / β * f (|X| / lam) := H.F_le X
      _ ≤ 4 * Kp / β * (β⁻¹ ^ 2 * Real.exp (-(P / 25))) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * Kp * β⁻¹ * (β⁻¹ * β⁻¹ * Real.exp (-(P / 25))) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 * (β⁻¹ * 1 * Real.exp (-(P / 25))) := by
          have h4 : 4 * Kp * β⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hβ0]; exact H.hKβ
          have h5 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ H.hβ.le
          refine mul_le_mul h4 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hβi.le) (Real.exp_pos _).le)
            (by positivity) zero_le_one
      _ = _ := by ring

/-- The fuel behind the layer. -/
private lemma outside (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {X : ℝ}
    (hX : (1 + δ) * lam ≤ |X|) : F X ≤ β⁻¹ := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hβi : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hKp : 0 < Kp := lt_of_lt_of_le H.K0 H.hK2
  rcases le_total (2 * lam) |X| with h | h
  · refine (H.far h).trans ?_
    exact mul_le_of_le_one_right hβi.le (Real.exp_le_one_iff.mpr (by linarith only [H.hP1]))
  · have h1 : 1 + δ ≤ |X| / lam := by rwa [le_div_iff₀ hl]
    have h2 : |X| / lam ≤ 2 := by rwa [div_le_iff₀ hl]
    have h3 := H.hlayer _ h1 h2
    calc F X ≤ 4 * Kp / β * f (|X| / lam) := H.F_le X
      _ ≤ 4 * Kp / β * β⁻¹ ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * Kp * β⁻¹ * (β⁻¹ * β⁻¹) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 * (β⁻¹ * 1) := by
          have h4 : 4 * Kp * β⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hβ0]; exact H.hKβ
          have h5 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ H.hβ.le
          exact mul_le_mul h4 (mul_le_mul_of_nonneg_left h5 hβi.le) (by positivity) zero_le_one
      _ = _ := by ring

/-- Two-sided bounds of `Lf/q₀` on the hot side. -/
private lemma hot (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {x : ℝ}
    (hx : 2 ≤ x) : β⁻¹ * Real.exp (-(9 * (P * Real.log P))) ≤ f x / (ν * (β / K)) ∧
      (x ≤ 2 * R / lam → f x / (ν * (β / K)) ≤ β⁻¹ * Real.exp (-(P / 25))) := by
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hβi : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hν0 : 0 < ν := by linarith only [H.hν1]
  have hKp : 0 < Kp := lt_of_lt_of_le H.K0 H.hK2
  obtain ⟨c1, c2⟩ := H.conv_le
  have hfx := H.hfpos x (by linarith only [hx])
  rw [H.conv]
  refine ⟨?_, fun hx2 => ?_⟩
  · have h1 := H.hlow x hx
    have h2 : Km * β⁻¹ ≤ K / (ν * β) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hβ0 (by positivity)]
      have h3 : Km * (ν * β) ≤ K * (1 * β) :=
        mul_le_mul H.hK1 (mul_le_mul_of_nonneg_right H.hν2 hβ0.le) (by positivity) H.K0.le
      linarith only [h3]
    have e : Real.exp (-(9 * (P * Real.log P))) = Real.exp (-(P * Real.log P)) * Real.exp (-(8 * (P * Real.log P))) := by
      rw [← Real.exp_add]; congr 1; ring
    calc β⁻¹ * Real.exp (-(9 * (P * Real.log P))) = Real.exp (-(P * Real.log P)) * β⁻¹ *
          Real.exp (-(8 * (P * Real.log P))) := by rw [e]; ring
      _ ≤ Km * β⁻¹ * Real.exp (-(8 * (P * Real.log P))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.hKP hβi.le) (Real.exp_pos _).le
      _ ≤ K / (ν * β) * f x := mul_le_mul h2 h1 (Real.exp_pos _).le c1.le
  · have h3 := H.hfar x hx hx2
    calc K / (ν * β) * f x ≤ 2 * Kp / β * (β⁻¹ ^ 2 * Real.exp (-(P / 25))) :=
          mul_le_mul c2 h3 hfx.le (c1.le.trans c2)
      _ = 2 * Kp * β⁻¹ * (β⁻¹ * β⁻¹ * Real.exp (-(P / 25))) := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 * (β⁻¹ * 1 * Real.exp (-(P / 25))) := by
          have h4 : 2 * Kp * β⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one hβ0]; linarith only [H.hKβ, hKp]
          have h5 : β⁻¹ ≤ 1 := inv_le_one_of_one_le₀ H.hβ.le
          refine mul_le_mul h4 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 hβi.le) (Real.exp_pos _).le)
            (by positivity) zero_le_one
      _ = _ := by ring

private lemma F_hot (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {X : ℝ}
    (hX : X₁ * lam ≤ |X|) (hXR : |X| ≤ R) : F X = f (|X| / lam) / (ν * (β / K)) := by
  have h1 : X₁ ≤ |X| / lam := by rwa [le_div_iff₀ H.lam0]
  rw [H.hF X, H.hχ1 X hXR, one_mul, (H.hz0 _ h1).1, add_zero]

/-- The temperature in the pocket. -/
private lemma temp_in (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (hlR : lam ≤ R) {X : ℝ}
    (hX : |X| ≤ lam) : |T X - Th| ≤ 12 * Kp * Real.log β := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hq0 : 0 < β / K := div_pos hβ0 H.K0
  have hx1 : |X| / lam ≤ 1 := by rwa [div_le_one hl]
  have hx0 := H.x0 X
  have h1 := H.hd _ hx0
  have h2 := H.hd1 _ ⟨hx0, hx1⟩
  have h3 := abs_le.mp (H.hdw _ hx0)
  have h4 := H.hzv _ hx0
  have h5 := abs_le.mp H.hh
  have hKp : 0 < Kp := lt_of_lt_of_le H.K0 H.hK2
  rw [H.hT X, H.hχ1 X (hX.trans hlR), one_mul, add_sub_cancel_left, abs_div, abs_of_pos hq0, div_le_iff₀ hq0]
  have h6 : |zv (|X| / lam)| ≤ 1 / 2 * (P + 21) := by
    refine h4.trans ?_
    exact mul_le_mul H.hε1 (by linarith only [h2]) (by linarith only [h1]) (by norm_num)
  have h7 := abs_le.mp h6
  have h8 : |w (|X| / lam) - 2 * Real.log (β * Real.log β) - 2 * h + zv (|X| / lam)| ≤ 3 * P := by
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3.1, h3.2, h5.1, h5.2, h7.1, h7.2, H.hε1, H.hP57]
  refine h8.trans ?_
  have h9 : 1 ≤ Kp / K := by rw [one_le_div H.K0]; exact H.hK2
  have hl0 : 0 ≤ β * Real.log β := mul_nonneg hβ0.le (by linarith only [H.hlog])
  calc 3 * P ≤ 12 * (β * Real.log β) * 1 := by linarith only [H.hPhi]
    _ ≤ 12 * (β * Real.log β) * (Kp / K) := mul_le_mul_of_nonneg_left h9 (by positivity)
    _ = 12 * Kp * Real.log β * (β / K) := by ring

/-- The temperature on the hot side. -/
private lemma temp_out (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) {X : ℝ}
    (hX : lam ≤ |X|) (hXR : |X| ≤ R) :
    |β / K * (T X - Th) + 2 * Real.log (|X| / lam)| ≤ 90 + 2 * Real.log X₁ := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hq0 : 0 < β / K := div_pos hβ0 H.K0
  have hx1 : 1 ≤ |X| / lam := by rwa [one_le_div hl]
  have hx0 := H.x0 X
  have h1 := H.hd _ hx0
  have h3 := abs_le.mp (H.hdw _ hx0)
  have h4 := H.hzv _ hx0
  have h5 := abs_le.mp H.hh
  have h6 := abs_le.mp (H.hw _ hx1)
  have hX1 : 0 ≤ Real.log X₁ := Real.log_nonneg (by linarith only [H.hX])
  have e : β / K * (T X - Th) = w (|X| / lam) - 2 * Real.log (β * Real.log β) - 2 * h + zv (|X| / lam) := by
    rw [H.hT X, H.hχ1 X hXR, one_mul, add_sub_cancel_left]
    exact mul_div_cancel₀ _ hq0.ne'
  rw [e]
  have h7 : |zv (|X| / lam)| ≤ 51 + 2 * Real.log X₁ := by
    rcases le_total X₁ (|X| / lam) with h | h
    · rw [(H.hz0 _ h).2, abs_zero]; linarith only [hX1]
    · have h8 : Real.log (|X| / lam) ≤ Real.log X₁ := Real.log_le_log (by linarith only [hx1]) h
      have h9 : d (|X| / lam) ≤ 50 + 2 * Real.log X₁ := by linarith only [h3.2, h6.1, h8]
      refine h4.trans ?_
      calc ε₁ * (1 + d (|X| / lam)) ≤ 1 * (1 + d (|X| / lam)) :=
            mul_le_mul_of_nonneg_right (by linarith only [H.hε1]) (by linarith only [h1])
        _ ≤ _ := by linarith only [h9]
  have h8 := abs_le.mp h7
  rw [abs_le]
  constructor <;> linarith only [h6.1, h6.2, h5.1, h5.2, h8.1, h8.2, H.hε1, hX1]

/-- The temperature at `|X| = R`. -/
private lemma temp_R (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h P Th B lam f w d zu zv F T) (hlR : lam ≤ R) {X : ℝ}
    (hX : |X| = R) :
    |T X - (1 - 1 / (ρ : ℝ)) * Th| ≤ Kp * (4 * Real.log β + (92 + 2 * Real.log X₁ + 2 * |Real.log R|)) / β := by
  have hl := H.lam0
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hl0 : 0 < Real.log β := by linarith only [H.hlog]
  have hq0 : 0 < β / K := div_pos hβ0 H.K0
  have hρ0 : (0 : ℝ) < ρ := by have := H.hρ; exact_mod_cast (by omega : 0 < ρ)
  have hKp : 0 < Kp := lt_of_lt_of_le H.K0 H.hK2
  have h1 := H.temp_out (X := X) (by rw [hX]; exact hlR) hX.le
  rw [hX] at h1
  have e1 : Real.log (R / lam) = Real.log R - (Real.log β + Real.log (Real.log β)) + B / 2 - h := by
    rw [Real.log_div H.hR.ne' hl.ne', H.hlam, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
      Real.log_mul hβ0.ne' hl0.ne']
    ring
  rw [e1] at h1
  have h2 : β / K * (T X - (1 - 1 / (ρ : ℝ)) * Th) = β / K * (T X - Th) + B := by
    have h3 := H.hThB
    have e2 : β / K * (T X - (1 - 1 / (ρ : ℝ)) * Th) = β / K * (T X - Th) + (β / K * Th) / ρ := by ring
    rw [e2, h3, mul_div_cancel_left₀ _ hρ0.ne']
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp H.hh
  have h6 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg H.hlog
  have h7 : Real.log (Real.log β) ≤ Real.log β := (Real.log_le_sub_one_of_pos hl0).trans (by linarith only)
  have h8 := neg_abs_le (Real.log R)
  have h9 := le_abs_self (Real.log R)
  have h10 : |β / K * (T X - (1 - 1 / (ρ : ℝ)) * Th)| ≤ 4 * Real.log β + (92 + 2 * Real.log X₁ + 2 * |Real.log R|) := by
    rw [h2, abs_le]
    constructor <;> linarith only [h4.1, h4.2, h5.1, h5.2, h6, h7, h8, h9, hl0, H.hε1]
  rw [abs_mul, abs_of_pos hq0] at h10
  have hX1 : 0 ≤ Real.log X₁ := Real.log_nonneg (by linarith only [H.hX])
  have h11 : 0 ≤ 4 * Real.log β + (92 + 2 * Real.log X₁ + 2 * |Real.log R|) := by
    have := abs_nonneg (Real.log R); linarith only [this, hX1, hl0]
  rw [le_div_iff₀ hβ0]
  have h12 : |T X - (1 - 1 / (ρ : ℝ)) * Th| * β = K * (β / K * |T X - (1 - 1 / (ρ : ℝ)) * Th|) := by
    have := H.K0.ne'
    field_simp
  rw [h12]
  calc K * (β / K * |T X - (1 - 1 / (ρ : ℝ)) * Th|) ≤ K * (4 * Real.log β + (92 + 2 * Real.log X₁ + 2 * |Real.log R|)) :=
        mul_le_mul_of_nonneg_left h10 H.K0.le
    _ ≤ _ := mul_le_mul_of_nonneg_right H.hK2 h11

end Facts

/-! ### Assembly -/

/-- The description follows from the facts, for constants `c`, `C` and thresholds that satisfy the listed inequalities. -/
private theorem desc {ν : ℝ} {ρ : ℕ} {R X₁ : ℝ} {χ : ℝ → ℝ} {Km Kp Cbd ε₁ δ δ₁ A β K h ε c Cc : ℝ}
    {zu zv F T : ℝ → ℝ}
    (H : Facts ν ρ R X₁ χ Km Kp Cbd ε₁ δ δ₁ A β K h (refP ν β) (dTheta ρ β K) (chartB ρ β K) (dLam ρ β K h)
      (profF ν β) (profW ν β) (refDepth ν β) zu zv F T)
    (hε : 0 < ε) (hεa : ε₁ ≤ ε) (hεb : 6 * Kp * ε₁ ≤ ε) (hεc : 2 * (6 * Kp * ε₁) + 2 * δ₁ * (Cbd + Kp) ≤ ε)
    (hβε : β⁻¹ ≤ ε) (hedge : Kp * (4 * Real.log β + (92 + 2 * Real.log X₁ + 2 * |Real.log R|)) / β ≤ ε)
    (hA1 : 4 * (9 + |Real.log (2 * X₁ / R)|) ≤ A) (hA2 : 4 * (9 + |Real.log (4 * Cbd / R)|) ≤ A)
    (hA3 : 4 * (9 + |Real.log (2 * (2 * Kp + ε) / (ε * R))|) ≤ A)
    (hc1 : c ≤ 1 / 25) (hcB : c * β ^ pExp ρ ≤ chartB ρ β K / 4)
    (hC9 : 9 ≤ Cc) (hC1 : 12 * Kp ≤ Cc) (hC2 : 90 + 2 * Real.log X₁ ≤ Cc) (hC3 : Cbd ≤ Cc) :
    DatumDescription ν ρ R X₁ χ c Cc ε δ β K h zu zv F T := by
  have hβ0 : 0 < β := by linarith only [H.hβ]
  have hβi : 0 < β⁻¹ := inv_pos.mpr hβ0
  have hl0 : 0 < Real.log β := by linarith only [H.hlog]
  have hK0 := H.K0
  have hKp : 0 < Kp := lt_of_lt_of_le hK0 H.hK2
  have hR := H.hR
  have hlam := H.lam0
  have hPl := H.PlP0
  have hP1 := H.hP1
  have hthB : dTheta ρ β K ^ ρ = chartB ρ β K := dTheta_pow H.hρ hβ0 hK0
  have hl2 := H.lam_le_R hA1
  have hlR : dLam ρ β K h ≤ R := by
    refine le_trans ?_ hl2
    exact le_mul_of_one_le_left hlam.le (by linarith only [H.hX])
  -- comparison of the exponentials
  have ex1 : Real.exp (-(refP ν β / 25)) ≤ Real.exp (-(c * refP ν β)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right hc1 (by linarith only [hP1] : 0 ≤ refP ν β)
    linarith only [this]
  have ex2 : Real.exp (-(Cc * (refP ν β * Real.log (refP ν β)))) ≤ Real.exp (-(9 * (refP ν β * Real.log (refP ν β)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hC9 hPl))
  -- the pocket integral
  have hpk := pocket_int (F := F) (lam := dLam ρ β K h) (δ₁ := δ₁) (ε₁ := 6 * Kp * ε₁) (K := K) (M := Cbd + Kp) H.hFc hlam
    H.hδ0.le (by linarith only [H.hδ1, H.hδ2]) (fun X hX => H.pocket hlR hX) (fun X _ => by
      have h1 := H.hF0 X
      have h2 := H.hFC X
      rw [abs_le]; constructor <;> linarith only [h1, h2, hK0, H.hK2, hKp, H.hCbd])
  have hpk' : |(∫ X in (-dLam ρ β K h)..(dLam ρ β K h), F X) - 2 * K * dLam ρ β K h| ≤ ε * dLam ρ β K h :=
    hpk.trans (mul_le_mul_of_nonneg_right hεc hlam.le)
  -- the lower bound of the total fuel
  have hlow : R / 2 * (β⁻¹ * Real.exp (-(9 * (refP ν β * Real.log (refP ν β))))) ≤ ∫ X, F X := by
    refine total_ge H.hFi H.hF0 hR fun X h1 h2 => ?_
    have hXa : |X| = X := abs_of_nonneg (by linarith only [h1, hR])
    have h3 : X₁ * dLam ρ β K h ≤ |X| := by rw [hXa]; linarith only [h1, hl2]
    have h4 : X₁ ≤ |X| / dLam ρ β K h := by rwa [le_div_iff₀ hlam]
    rw [H.F_hot h3 (by rw [hXa]; exact h2)]
    exact (H.hot (by linarith only [h4, H.hX])).1
  refine
    { conversion := q_eq H.hρ hβ0 hK0
      phase := H.hh.trans hεa
      scaleP := ⟨H.hPlo, H.hPhi⟩
      lam_le := ⟨hlam, H.lam_le.trans (Real.exp_le_exp.mpr (by linarith only [hcB])), by rw [hthB]; exact H.lam_le⟩
      fuel_eq := H.hF
      temp_eq := H.hT
      z_support := H.hz0
      z_small := fun x hx => ⟨(H.hzu x hx).trans (mul_le_mul_of_nonneg_right hεa (H.hfpos x hx).le),
        (H.hzv x hx).trans (mul_le_mul_of_nonneg_right hεa (by linarith only [H.hd x hx]))⟩
      centre := H.hf0
      fuel_pocket := fun X hX => (H.pocket hlR (hX.trans
        (mul_le_mul_of_nonneg_right (by linarith only [H.hδ1]) hlam.le))).trans hεb
      fuel_outside := fun X hX => (H.outside hX).trans hβε
      fuel_far := fun X hX => (H.far hX).trans (mul_le_mul_of_nonneg_left ex1 hβi.le)
      fuel_pos := fun X hX => ?_
      pocket_integral := hpk'
      fuel_hot_eq := fun X h1 h2 => H.F_hot h1 h2
      fuel_hot := fun x h1 h2 => ⟨(mul_le_mul_of_nonneg_left ex2 hβi.le).trans (H.hot h1).1,
        ((H.hot h1).2 h2).trans (mul_le_mul_of_nonneg_left ex1 hβi.le)⟩
      total_fuel := ⟨?_, ?_⟩
      pocket_fraction := ?_
      temp_pocket := fun X hX => (H.temp_in hlR hX).trans (mul_le_mul_of_nonneg_right hC1 hl0.le)
      temp_hot := fun X h1 h2 => (H.temp_out h1 h2).trans hC2
      temp_edge := fun X hX => (H.temp_R hlR hX).trans hedge
      vanish := fun X hX => ⟨by rw [H.hF X, H.hχ0 X hX, zero_mul], by rw [H.hT X, H.hχ0 X hX, zero_mul]⟩
      fuel_sup := fun X => ⟨H.hF0 X, (H.hFC X).trans hC3⟩
      temp_sup := ⟨fun X => ⟨H.hT0 X, (H.hTC X).trans (mul_le_mul_of_nonneg_right hC3 H.hTh.le)⟩, ?_⟩ }
  · -- positivity
    have h1 := H.hfpos _ (H.x0 X)
    have h2 := (H.fz (H.x0 X)).1
    rw [H.hF X, H.hχ1 X hX, one_mul]
    exact div_pos (by linarith only [h1, h2]) (mul_pos (by linarith only [H.hν1]) (div_pos hβ0 hK0))
  · -- the lower bound of the total fuel
    refine le_trans ?_ hlow
    have h1 : c * R ≤ R / 2 := by nlinarith only [hc1, hR]
    calc c * R * β⁻¹ * Real.exp (-(Cc * (refP ν β * Real.log (refP ν β))))
        = c * R * (β⁻¹ * Real.exp (-(Cc * (refP ν β * Real.log (refP ν β))))) := by ring
      _ ≤ R / 2 * (β⁻¹ * Real.exp (-(9 * (refP ν β * Real.log (refP ν β))))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left ex2 hβi.le) (by positivity) (by positivity)
  · -- the upper bound of the total fuel
    have h1 := total_le (F := F) (r := 2 * dLam ρ β K h) (S := 2 * R) (M := Cbd) (m := β⁻¹ * Real.exp (-(refP ν β / 25)))
      H.hFi (by linarith only [hlam]) (by linarith only [hR]) H.hCbd.le (by positivity)
      (fun X hX => by rw [H.hF X, H.hχ0 X hX, zero_mul]) H.hFC (fun X hX => H.far hX)
    have h2 := H.lam_tiny (M := 4 * Cbd / R) (div_pos (by linarith only [H.hCbd]) hR) hA2
    have h3 : 4 * Cbd * dLam ρ β K h ≤ R * (β⁻¹ * Real.exp (-(refP ν β / 25))) := by
      have h4 := h2.trans (mul_le_mul_of_nonneg_left H.e9_le hβi.le)
      rw [div_mul_eq_mul_div, div_le_iff₀ hR] at h4
      linarith only [h4]
    have h5 : 0 < R * (β⁻¹ * Real.exp (-(refP ν β / 25))) := by positivity
    calc ∫ X, F X ≤ 5 * (R * (β⁻¹ * Real.exp (-(refP ν β / 25)))) := by linarith only [h1, h3]
      _ ≤ Cc * (R * (β⁻¹ * Real.exp (-(c * refP ν β)))) := by
          refine mul_le_mul (by linarith only [hC9]) ?_ h5.le (by linarith only [hC9])
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ex1 hβi.le) hR.le
      _ = _ := by ring
  · -- the fraction of the pocket
    have h1 := (abs_le.mp hpk').2
    have h2 := H.lam_tiny (M := 2 * (2 * Kp + ε) / (ε * R)) (by positivity) hA3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
    have h3 : 2 * K * dLam ρ β K h ≤ 2 * Kp * dLam ρ β K h :=
      mul_le_mul_of_nonneg_right (by linarith only [H.hK2]) hlam.le
    have h4 := mul_le_mul_of_nonneg_left hlow hε.le
    refine le_trans ?_ h4
    linarith only [h1, h2, h3]
  · -- the temperature at the centre
    have h1 := (abs_le.mp (H.temp_in hlR (X := 0) (by rw [abs_zero]; exact hlam.le))).1
    linarith only [h1, H.hThlog]

/-! ### The facts for the final family -/

/-- `24K_+ log β ≤ Θ₀` for all large `β`. -/
private lemma ev_theta {ρ : ℕ} (hρ : 2 ≤ ρ) {Kp : ℝ} (hKp : 0 < Kp) :
    ∀ᶠ β in atTop, ∀ K, 0 < K → K ≤ Kp → 24 * Kp * Real.log β ≤ dTheta ρ β K := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : (0 : ℝ) < (ρ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
    linarith only [this]
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = 1 / ((ρ : ℝ) - 1) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = ((ρ : ℝ) * Kp) ^ (-σ) / (24 * Kp) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by rw [hc₀]; have := Real.rpow_pos_of_pos (mul_pos hρ0 hKp) (-σ); positivity
  have h1 := (isLittleO_log_rpow_atTop hσ0).bound hc₀0
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with β h2 hβ K hK hKK
  have hβ0 : 0 < β := by linarith only [hβ]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.log_pos hβ), abs_of_pos (Real.rpow_pos_of_pos hβ0 _)] at h2
  have h3 : (β / ((ρ : ℝ) * Kp)) ^ σ ≤ dTheta ρ β K := by
    unfold dTheta
    rw [← hσ]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hβ0.le (by positivity)
      (mul_le_mul_of_nonneg_left hKK hρ0.le)) hσ0.le
  refine le_trans ?_ h3
  rw [Real.div_rpow hβ0.le (by positivity)]
  have h4 : ((ρ : ℝ) * Kp) ^ (-σ) = (((ρ : ℝ) * Kp) ^ σ)⁻¹ := Real.rpow_neg (by positivity) _
  calc 24 * Kp * Real.log β ≤ 24 * Kp * (c₀ * β ^ σ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = β ^ σ / ((ρ : ℝ) * Kp) ^ σ := by rw [hc₀, h4]; field_simp

/-- `Kp(4 log β + C₁)/β ≤ ε` for all large `β`. -/
private lemma ev_log_div (Kp C₁ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ β in atTop, Kp * (4 * Real.log β + C₁) / β ≤ ε := by
  have h1 : Tendsto (fun β : ℝ => Real.log β / β) atTop (𝓝 0) := by
    have := (isLittleO_log_rpow_atTop (r := 1) one_pos).tendsto_div_nhds_zero
    simpa only [Real.rpow_one] using this
  have h2 : Tendsto (fun β : ℝ => Kp * (4 * (Real.log β / β) + C₁ * β⁻¹)) atTop (𝓝 (Kp * (4 * 0 + C₁ * 0))) :=
    ((h1.const_mul 4).add (tendsto_inv_atTop_zero.const_mul C₁)).const_mul Kp
  rw [mul_zero, mul_zero, add_zero, mul_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds hε)] with β h
  refine le_trans (le_of_eq ?_) h
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **The description of the data `D(α)` of `(rc9:datum)`** for a profile family, the cuts `C` and the tube constants `M₀`,
`P_f`, `P_amp`. There are constants `c, C > 0` such that for all `ε > 0` and `δ ∈ (0, 1)`, all `β₀ ≥ β_*(ε, δ)`, all
`K₀ ∈ [K_-, K_+]` and all coefficients `α` in the range `(rc9:ranges)`, the datum `D(α)` has the properties listed in
`DatumDescription`. -/
def DatumForm {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (M₀ Pf Pamp : PosPoly) : Prop :=
  ∃ c Cc : ℝ, 0 < c ∧ 0 < Cc ∧ ∀ ε > 0, ∀ δ, 0 < δ → δ < 1 → ∃ βstar : ℝ, ∀ (β₀ K₀ : ℝ) (hβ₀ : βmin ≤ β₀),
    βstar ≤ β₀ → C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (refP ν β₀) β₀ α →
      DatumDescription ν ρ C.R (C.Xc + 1) χ c Cc ε δ β₀ K₀ (familyH0 PF β₀ hβ₀ α)
        (familyZ PF C β₀ hβ₀ α).1 (familyZ PF C β₀ hβ₀ α).2
        (familyF0 PF ρ C χ β₀ K₀ hβ₀ α) (familyT0 PF ρ C χ β₀ K₀ hβ₀ α)

set_option maxHeartbeats 1600000 in
/-- **The description of the datum for the final family.** -/
theorem datum_description {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) {ρ : ℕ} (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hadm : rc9_admissible_statement' Φ.PF ρ C χ)
    (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) :
    DatumForm Φ.PF ρ C χ M₀ Pf Pamp := by
  have hν := hνI Φ
  obtain ⟨hν1, hν2⟩ := hν
  have hp1 : 1 < pExp ρ := V.one_lt_pExp_of_ge_two hρ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hKm := C.hKminus_pos
  have hKp : 0 < C.Kplus := lt_of_lt_of_le hKm C.hKmp
  have hR := C.hR_pos
  have hXc := C.five_lt_Xc
  obtain ⟨Cbd, N, Ninit, Np, βs, hCbd, -, Hadm⟩ := hadm Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  -- the constants
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ) := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = ((ρ : ℝ) * C.Kminus) ^ (-pExp ρ) := ⟨_, rfl⟩
  have hκ₁0 : 0 < κ₁ := by rw [hκ₁]; exact Real.rpow_pos_of_pos (by positivity) _
  have hκ₂0 : 0 < κ₂ := by rw [hκ₂]; exact Real.rpow_pos_of_pos (by positivity) _
  have hXl : 0 ≤ Real.log (C.Xc + 1) := Real.log_nonneg (by linarith only [hXc])
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = 9 + 12 * C.Kplus + (90 + 2 * Real.log (C.Xc + 1)) + Cbd := ⟨_, rfl⟩
  refine ⟨min (1 / 25) (κ₁ / 4), Cc, lt_min (by norm_num) (by positivity), by rw [hCc]; positivity, ?_⟩
  intro ε hε δ hδ hδ1
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = min (min ε (1 / 2)) (min (ε / (6 * C.Kplus)) (ε / (24 * C.Kplus))) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact lt_min (lt_min hε (by norm_num)) (lt_min (by positivity) (by positivity))
  have q1 : ε₁ ≤ ε := by rw [hε₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have q2 : ε₁ ≤ 1 / 2 := by rw [hε₁]; exact (min_le_left _ _).trans (min_le_right _ _)
  have q3 : 6 * C.Kplus * ε₁ ≤ ε := by
    have : ε₁ ≤ ε / (6 * C.Kplus) := by rw [hε₁]; exact (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  have q4 : 24 * C.Kplus * ε₁ ≤ ε := by
    have : ε₁ ≤ ε / (24 * C.Kplus) := by rw [hε₁]; exact (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' (by positivity)] at this
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = min δ (ε / (4 * (Cbd + C.Kplus))) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; exact lt_min hδ (by positivity)
  have q5 : δ₁ ≤ δ := by rw [hδ₁]; exact min_le_left _ _
  have q6 : 4 * (Cbd + C.Kplus) * δ₁ ≤ ε := by
    have : δ₁ ≤ ε / (4 * (Cbd + C.Kplus)) := by rw [hδ₁]; exact min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at this
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 12 + 4 * (9 + |Real.log (2 * (C.Xc + 1) / C.R)|) + 4 * (9 + |Real.log (4 * Cbd / C.R)|) +
      4 * (9 + |Real.log (2 * (2 * C.Kplus + ε) / (ε * C.R))|) := ⟨_, rfl⟩
  have n1 := abs_nonneg (Real.log (2 * (C.Xc + 1) / C.R))
  have n2 := abs_nonneg (Real.log (4 * Cbd / C.R))
  have n3 := abs_nonneg (Real.log (2 * (2 * C.Kplus + ε) / (ε * C.R)))
  -- the profile
  obtain ⟨βa, -, ha⟩ := pocket_fuel hδ₁0 (lt_of_le_of_lt q5 hδ1) hε₁0
  obtain ⟨βb, hb⟩ := layer_fuel_upper hδ
  obtain ⟨βc, hc⟩ := hot_fuel_upper hν1 hν2 hp (|Real.log (2 * C.R)| + 1 + κ₂ / 2)
  obtain ⟨βd, hd⟩ := hot_fuel_lower
  obtain ⟨CG, -, βe, he⟩ := global_profile_bounds canonColdFamily
  obtain ⟨βf, hf⟩ := core_facts canonColdFamily
  obtain ⟨βg, -, hg⟩ := V.refDepth_bounds
  have hev : ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β) (refP ν β) β α →
        DatumDescription ν ρ C.R (C.Xc + 1) χ (min (1 / 25) (κ₁ / 4)) Cc ε δ β K₀ (familyH0 Φ.PF β hβ α)
          (familyZ Φ.PF C β hβ α).1 (familyZ Φ.PF C β hβ α).2
          (familyF0 Φ.PF ρ C χ β K₀ hβ α) (familyT0 Φ.PF ρ C χ β K₀ hβ α) := by
    filter_upwards [eventually_ge_atTop βs, eventually_ge_atTop βa, eventually_ge_atTop βb, eventually_ge_atTop βc,
      eventually_ge_atTop βd, eventually_ge_atTop βe, eventually_ge_atTop βf, eventually_ge_atTop βg,
      Terminal.ev_scales ⟨hν1, hν2⟩, ev_P_scale ⟨hν1, hν2⟩, ev_PlogP_le ⟨hν1, hν2⟩ hρ hKp (A := A) (by rw [hA]; positivity),
      ev_theta hρ hKp, ev_log_div C.Kplus (92 + 2 * Real.log (C.Xc + 1) + 2 * |Real.log C.R|) hε,
      familyZ_fuel_small Φ hF hρ C M₀ Pf Pamp hPf hPamp hε₁0,
      familyZ_temp_small Φ hρ hp C hχ hK2 hadm M₀ Pf Pamp hPf hPamp hε₁0,
      eventually_ge_atTop (max (max 57 (4 * C.Kplus)) (max ε⁻¹ |Real.log C.Kminus|))] with
      β bs ba bb bc bd be bf bg ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ sP hAB hTh hedge hzu hzv bm hβ K₀ hK1 hK2' α hα
    have t1 : 57 ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans bm
    have t2 : 4 * C.Kplus ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans bm
    have t3 : ε⁻¹ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans bm
    have t4 : |Real.log C.Kminus| ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans bm
    have hβ0 : 0 < β := by linarith only [s1]
    have hK0 : 0 < K₀ := lt_of_lt_of_le hKm hK1
    have hP57 : 57 ≤ refP ν β := t1.trans s5
    have hP0 : 0 < refP ν β := by linarith only [hP57]
    have hlogP1 : 1 ≤ Real.log (refP ν β) := by
      have := Real.log_le_log hβ0 s5
      linarith only [this, s2]
    obtain ⟨hz1, hz2, hz3⟩ := hzv hβ α hα
    have hzf := hzu hβ α hα
    have hAd := (Hadm β K₀ hβ bs hK1 hK2').2 α hα
    dsimp only at hAd
    obtain ⟨hF0, hT0, hcap, -⟩ := hAd
    have hTB := hAB K₀ hK0 hK2'
    have hlamE : (initStateOfAlpha Φ.PF β K₀ hβ α).lam ρ = dLam ρ β K₀ (familyH0 Φ.PF β hβ α) :=
      dLam_eq hρ _ s1 hK0
    have hh1 : |familyH0 Φ.PF β hβ α| ≤ 1 := hz3.trans (q2.trans (by norm_num))
    have hcalW : calW β = 2 * Real.log (β * Real.log β) := by
      rw [Real.log_mul hβ0.ne' (by linarith only [s2])]; unfold calW; ring
    obtain ⟨-, g2, g3, g4, g5, g6⟩ := hg ν ⟨hν1, hν2⟩ β bg
    -- the size of `B`
    have hB1 : κ₁ * β ^ pExp ρ ≤ chartB ρ β K₀ := by
      have h1 : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ ≤ chartB ρ β K₀ := by
        unfold chartB
        exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hβ0.le (by positivity)
          (mul_le_mul_of_nonneg_left hK2' hρ0.le)) (by linarith only [hp1])
      rw [Real.div_rpow hβ0.le (by positivity)] at h1
      rw [hκ₁, Real.rpow_neg (by positivity)]
      refine le_trans (le_of_eq ?_) h1
      ring
    have hB2 : chartB ρ β K₀ ≤ κ₂ * β ^ pExp ρ := by
      have h1 : chartB ρ β K₀ ≤ (β / ((ρ : ℝ) * C.Kminus)) ^ pExp ρ := by
        unfold chartB
        exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hβ0.le (by positivity)
          (mul_le_mul_of_nonneg_left hK1 hρ0.le)) (by linarith only [hp1])
      rw [Real.div_rpow hβ0.le (by positivity)] at h1
      rw [hκ₂, Real.rpow_neg (by positivity)]
      refine h1.trans (le_of_eq ?_)
      ring
    have hβp : 1 ≤ β ^ pExp ρ := Real.one_le_rpow s1.le (by linarith only [hp1])
    have Hfacts : Facts ν ρ C.R (C.Xc + 1) χ C.Kminus C.Kplus Cbd ε₁ δ δ₁ A β K₀ (familyH0 Φ.PF β hβ α) (refP ν β)
        (dTheta ρ β K₀) (chartB ρ β K₀) (dLam ρ β K₀ (familyH0 Φ.PF β hβ α)) (profF ν β) (profW ν β) (refDepth ν β)
        (familyZ Φ.PF C β hβ α).1 (familyZ Φ.PF C β hβ α).2
        (familyF0 Φ.PF ρ C χ β K₀ hβ α) (familyT0 Φ.PF ρ C χ β K₀ hβ α) := by
      refine
        { hν1 := hν1, hν2 := hν2, hρ := hρ, hR := hR, hX := by linarith only [hXc], hχ1 := hχ.2.2.2.1
          hχ0 := hχ.2.2.2.2, hχ := hχ.2.2.1, hKm := hKm, hK1 := hK1, hK2 := hK2', hCbd := hCbd, hε0 := hε₁0, hε1 := q2
          hδ0 := hδ₁0, hδ1 := q5, hδ2 := hδ1, hβ := s1, hlog := by linarith only [s2], hP1 := by linarith only [hP57]
          hPlo := sP.1, hPhi := sP.2, hP57 := hP57, hKP := ?_, hKβ := t2, hA := by rw [hA]; linarith only [n1, n2, n3]
          hAB := hTB, hTh := dTheta_pos hρ hβ0 hK0, hThB := ?_, hThlog := hTh K₀ hK0 hK2', hh := hz3, hlam := ?_
          hf0 := ?_, hfpos := fun x hx => (he β be ν ⟨hν1, hν2⟩ x hx).1, hpocket := ha ν ⟨hν1, hν2⟩ β ba
          hlayer := hb β bb ν ⟨hν1, hν2⟩, hfar := fun x h1 h2 => hc β bc x h1 ?_, hlow := hd ν ⟨hν1, hν2⟩ β bd
          hzu := hzf, hzv := hz1, hz0 := hz2, hd := g2, hd1 := g5, hdw := fun x _ => ?_, hw := fun x hx => ?_
          hF := fun X => ?_, hT := fun X => ?_, hFc := hF0.smooth.continuous
          hFi := hF0.smooth.continuous.integrable_of_hasCompactSupport hF0.compactSupport
          hF0 := hF0.nonneg, hFC := fun X => (hcap X).1, hT0 := hT0.nonneg, hTC := fun X => (hcap X).2 }
      · -- `e^{−P log P} ≤ K_-`
        rw [← Real.le_log_iff_exp_le hKm]
        have h1 := neg_abs_le (Real.log C.Kminus)
        have h2 : refP ν β * 1 ≤ refP ν β * Real.log (refP ν β) := mul_le_mul_of_nonneg_left hlogP1 hP0.le
        linarith only [h1, h2, t4, s5]
      · rw [← dTheta_pow hρ hβ0 hK0]; exact q_mul_dTheta hρ hβ0 hK0
      · unfold dLam; rw [dTheta_pow hρ hβ0 hK0]
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, k1, -⟩ := hf β bf ν ⟨hν1, hν2⟩
        have e1 : profF ν β 0 = asmF canonK canonK' β ν (mZero canonK canonK' β ν) 0 := by unfold profF; rw [abs_zero]
        rw [e1, k1, mul_comm]
      · -- the range of `x`
        have hl0 : 0 < dLam ρ β K₀ (familyH0 Φ.PF β hβ α) := by
          unfold dLam; have : 0 < Real.log β := by linarith only [s2]
          positivity
        have h3 : Real.log x ≤ Real.log (2 * C.R / dLam ρ β K₀ (familyH0 Φ.PF β hβ α)) :=
          Real.log_le_log (by linarith only [h1]) h2
        have h4 : -(chartB ρ β K₀ / 2) - 1 ≤ Real.log (dLam ρ β K₀ (familyH0 Φ.PF β hβ α)) := by
          unfold dLam
          have hlb : 0 < Real.log β := by linarith only [s2]
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_mul hβ0.ne' hlb.ne',
            dTheta_pow hρ hβ0 hK0]
          have h5 := (abs_le.mp hh1).1
          have h6 : 0 ≤ Real.log (Real.log β) := Real.log_nonneg (by linarith only [s2])
          linarith only [h5, h6, hlb]
        rw [Real.log_div (by positivity) hl0.ne'] at h3
        have h5 := le_abs_self (Real.log (2 * C.R))
        have h6 : (|Real.log (2 * C.R)| + 1) * 1 ≤ (|Real.log (2 * C.R)| + 1) * β ^ pExp ρ :=
          mul_le_mul_of_nonneg_left hβp (by positivity)
        linarith only [h3, h4, h5, h6, hB2]
      · have e1 : refDepth ν β x + profW ν β x = sSup (profW ν β '' Ici 0) := by unfold refDepth; ring
        rw [e1, ← hcalW]; exact g4
      · have h1 := abs_le.mp (g6 x hx)
        have h2 := abs_le.mp g3
        have h3 := abs_le.mp g4
        have hx0 : 0 < x := by linarith only [hx]
        have h4 : Real.log x ≤ Real.log (1 + x) := Real.log_le_log hx0 (by linarith only)
        have h5 : Real.log (1 + x) ≤ Real.log x + Real.log 2 := by
          rw [← Real.log_mul hx0.ne' (by norm_num)]
          exact Real.log_le_log (by positivity) (by linarith only [hx])
        have h6 := Real.log_two_lt_d9
        rw [← hcalW, abs_le]
        constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4, h5, h6]
      · show (ν⁻¹ / (β / K₀)) * χ X * (profF ν β (|X| / (initStateOfAlpha Φ.PF β K₀ hβ α).lam ρ) +
          (familyZ Φ.PF C β hβ α).1 (|X| / (initStateOfAlpha Φ.PF β K₀ hβ α).lam ρ)) = _
        rw [hlamE]
        simp only [div_eq_mul_inv, mul_inv]
        ring
      · show χ X * (dTheta ρ β K₀ + (profW ν β (|X| / (initStateOfAlpha Φ.PF β K₀ hβ α).lam ρ) -
          (calW β + 2 * familyH0 Φ.PF β hβ α) +
          (familyZ Φ.PF C β hβ α).2 (|X| / (initStateOfAlpha Φ.PF β K₀ hβ α).lam ρ)) / (β / K₀)) = _
        rw [hlamE, hcalW]
        ring
    refine desc Hfacts hε q1 q3 ?_ ?_ hedge (by rw [hA]; linarith only [n1, n2, n3]) (by rw [hA]; linarith only [n1, n2, n3])
      (by rw [hA]; linarith only [n1, n2, n3]) (min_le_left _ _) ?_ (by rw [hCc]; linarith only [hKp, hXl, hCbd])
      (by rw [hCc]; linarith only [hKp, hXl, hCbd]) (by rw [hCc]; linarith only [hKp, hXl, hCbd])
      (by rw [hCc]; linarith only [hKp, hXl, hCbd])
    · linarith only [q4, q6]
    · exact inv_le_of_inv_le₀ hε t3
    · have h1 : min (1 / 25) (κ₁ / 4) * β ^ pExp ρ ≤ κ₁ / 4 * β ^ pExp ρ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith only [hβp])
      linarith only [h1, hB1]
  obtain ⟨βstar, h⟩ := eventually_atTop.mp hev
  exact ⟨βstar, fun β₀ K₀ hβ₀ hb h1 h2 α hα => h β₀ hb hβ₀ K₀ h1 h2 α hα⟩

end ThermoBlowup.Dyn.DatumShape
