/-
# Theorem `coldregv3:theorem`: the edge errors and the centroid (values)

This file proves the size bounds of the exact edge errors (`coldregv3:edge-errors`,
`coldregv3:edge-az`, without the parameter derivatives) and of the cold centroid
(`coldregv3:centroid`, first inequality) for the solution of `cold_region_bvp`, in the matching
regime `|a - a_c(β)| ≤ 1`:

> Define the exact edge errors by `f(ℓ) = λ_K h e^{e₁}`, `-f'(ℓ)/(Pf(ℓ)) = (1 + e₂)/h`,
> `w'(ℓ)/P = 1 + e₃`. They obey `|e_i| ≤ CaZ/P`. Moreover
> `G_cold = β∫₀^ℓ (ξ - 1)e^{w(ξ)}U(ξ) dξ` satisfies `|G_cold| ≤ CβPq`.

Here `f = βνU`, `λ_K = βνk_ξ/P`, `k_ξ = -U_K'(ζ)`, so `e₁ = log(U(ℓ)/(k_ξh/P))` and
`e₂ = h(-U'(ℓ)/U(ℓ))/P - 1`. The proof follows Step 5 of the paper: `e₁ = e₁⁰ + χ(ℓ)`,
`e₂ = e₂⁰ - hψ(ℓ)/P`, `e₃ = e₃⁰ - I(ℓ)/P`, where `e₁⁰, e₂⁰` are the Kummer edge errors
(`kummer_edge`, size `≤ 4ε`, `ε ≤ 20aZ/P`) and `e₃⁰ = W'(ℓ)/P - 1` (`e3_bound`); the reaction
corrections are of size `Cq`, `Chq`, `Cβq`, which are `o(aZ/P)` because `P ≤ 32βa` and
`q ≤ C₀β⁻⁶`. The constants are explicit: `100` for the edge errors and `200` for the centroid.
-/
import ThermoBlowup.ColdRegionRegime

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

/-! ### Size of `P_*` -/

lemma Pstar_ge_pow4 {a : ℝ} (ha : 1 ≤ a) : a ^ 4 / 384 ≤ Pstar a := by
  obtain ⟨hlo, -⟩ := Pstar_bounds ha
  have hs1 : 1 ≤ √a := by rw [show (1 : ℝ) = √1 from sqrt_one.symm]; exact sqrt_le_sqrt ha
  have he := pow4_le_exp (x := a / 2) (by linarith)
  have hE : exp (a / 2) ≤ √a * exp (a / 2) := le_mul_of_one_le_left (exp_pos _).le hs1
  have : (a / 2) ^ 4 / 24 = a ^ 4 / 384 := by ring
  linarith

/-- Near the matching root, `P_*(a) ≤ 32βa`: if `|P_*(a_c) - βa_c| ≤ 2β`, `a_c ≥ 100` and
`|a - a_c| ≤ 1`. -/
lemma Pstar_le_of_near {a ac β : ℝ} (hac : 100 ≤ ac) (ha : |a - ac| ≤ 1) (hβ : 0 < β)
    (hP : |Pstar ac - β * ac| ≤ 2 * β) : Pstar a ≤ 32 * β * a := by
  have ha' := abs_le.mp ha
  have ha1 : 1 ≤ a := by linarith
  have hac1 : 1 ≤ ac := by linarith
  obtain ⟨-, hhi⟩ := Pstar_bounds ha1
  obtain ⟨hlo, -⟩ := Pstar_bounds hac1
  have hPac : Pstar ac ≤ β * ac + 2 * β := by linarith [(abs_le.mp hP).2]
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have hs : √a ≤ 2 * √ac := by
    rw [← h4, ← sqrt_mul (by norm_num)]
    exact sqrt_le_sqrt (by linarith)
  have he : exp (a / 2) ≤ 2 * exp (ac / 2) := by
    have h1 : exp (a / 2) ≤ exp (ac / 2 + 1 / 2) := exp_le_exp.mpr (by linarith)
    rw [exp_add] at h1
    have h2 := exp_half_lt_two
    nlinarith [exp_pos (ac / 2)]
  have hmul : ac + 2 ≤ 2 * a := by linarith
  calc Pstar a ≤ 4 * √a * exp (a / 2) := hhi
    _ ≤ 4 * (2 * √ac) * (2 * exp (ac / 2)) := by gcongr
    _ = 16 * (√ac * exp (ac / 2)) := by ring
    _ ≤ 16 * Pstar ac := by linarith
    _ ≤ 16 * (β * (ac + 2)) := by linarith
    _ ≤ 16 * (β * (2 * a)) := by
        have := mul_le_mul_of_nonneg_left hmul hβ.le
        linarith
    _ = 32 * β * a := by ring

/-! ### The centroid, abstract form -/

lemma kernelB_self {P ℓ : ℝ} : kernelB P ℓ ℓ = 1 / P + 1 / P ^ 2 := by
  simp [kernelB]

namespace ColdData

variable {ν a μ ℓ P CB : ℝ} {UK UK' : ℝ → ℝ}

/-- **The centroid bound** (abstract form): if `e^w ≤ Λe^{-d}` and `0 ≤ U ≤ 2` on `[0, ℓ]`, then
`|β∫₀^ℓ (ξ - 1)e^wU| ≤ 2βΛ C_B B(ℓ)` (by the `j = 0` kernel estimate at `ξ = ℓ`). -/
lemma centroid_bound (hD : ColdData ν a μ ℓ P CB UK UK') {β Λ : ℝ} (hβ : 0 ≤ β) (hΛ : 0 ≤ Λ)
    {w U : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 ℓ)) (hU : ContinuousOn U (Icc 0 ℓ))
    (hwb : ∀ ξ ∈ Icc 0 ℓ, exp (w ξ) ≤ Λ * exp (-depth a ℓ ξ))
    (hU0 : ∀ ξ ∈ Icc 0 ℓ, 0 ≤ U ξ) (hU2 : ∀ ξ ∈ Icc 0 ℓ, U ξ ≤ 2) :
    |β * ∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * exp (w ξ) * U ξ| ≤ 2 * β * Λ * CB * kernelB P ℓ ℓ := by
  have hℓ := hD.hℓ
  have hint : IntervalIntegrable (fun ξ => (ξ - 1) * exp (w ξ) * U ξ) volume 0 ℓ := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hℓ.le]
    exact ((continuousOn_id.sub continuousOn_const).mul hw.rexp).mul hU
  have hint2 : IntervalIntegrable (fun ξ => 2 * Λ * (exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) *
      exp (-depth a ℓ ξ))) volume 0 ℓ := by
    have := continuous_depth a ℓ
    exact (by fun_prop : Continuous fun ξ => 2 * Λ * (exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) *
      exp (-depth a ℓ ξ))).intervalIntegrable _ _
  have h1 := intervalIntegral.abs_integral_le_integral_abs (f := fun ξ =>
    (ξ - 1) * exp (w ξ) * U ξ) (μ := volume) hℓ.le
  have h2 : ∫ ξ in (0 : ℝ)..ℓ, |(ξ - 1) * exp (w ξ) * U ξ| ≤
      ∫ ξ in (0 : ℝ)..ℓ, 2 * Λ * (exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) * exp (-depth a ℓ ξ)) := by
    apply intervalIntegral.integral_mono_on hℓ.le hint.abs hint2
    intro ξ hξ
    rw [abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (hU0 ξ hξ)]
    have hξ1 : |ξ - 1| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2, hD.hℓ1]
    have hg : 1 ≤ exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) := by
      apply one_le_exp
      have : 0 ≤ ℓ ^ 2 - ξ ^ 2 := by nlinarith [hξ.1, hξ.2]
      have := mul_nonneg hD.ha.le this
      linarith
    have hd := exp_pos (-depth a ℓ ξ)
    calc |ξ - 1| * exp (w ξ) * U ξ ≤ 1 * (Λ * exp (-depth a ℓ ξ)) * 2 := by
          apply mul_le_mul (mul_le_mul hξ1 (hwb ξ hξ) (exp_pos _).le (by norm_num))
            (hU2 ξ hξ) (hU0 ξ hξ) (by positivity)
      _ = 2 * Λ * (1 * exp (-depth a ℓ ξ)) := by ring
      _ ≤ 2 * Λ * (exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) * exp (-depth a ℓ ξ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hg hd.le
  have h3 : ∫ ξ in (0 : ℝ)..ℓ, 2 * Λ * (exp (a * (ℓ ^ 2 - ξ ^ 2) / 2) * exp (-depth a ℓ ξ)) ≤
      2 * Λ * (CB * kernelB P ℓ ℓ) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hD.kernel0 ℓ ⟨hℓ.le, le_rfl⟩) (by positivity)
  rw [abs_mul, abs_of_nonneg hβ]
  calc β * |∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * exp (w ξ) * U ξ| ≤
      β * (2 * Λ * (CB * kernelB P ℓ ℓ)) :=
        mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hβ
    _ = 2 * β * Λ * CB * kernelB P ℓ ℓ := by ring

end ColdData

/-! ### The Kummer edge errors in the regime -/

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The Kummer edge errors in the regime** (`coldregv3:Kedge`): with `k_ξ = -U_K'(ζ) > 0`,
`h = z + Z`, `|e₁⁰| = |log(U_K(ℓ)/(k_ξh/P))| ≤ 80aZ/P` and
`|e₂⁰| = |ρ_K(ℓ)/(P/h) - 1| ≤ 80aZ/P`. -/
theorem kummer_edge_regime (hF : ColdFamily K K') {c₀ β ν a z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hβ : |c₀| + 1000 ≤ log β) (ha : log β ≤ a) (hz : |z - c₀| ≤ 1) :
    0 < -UKc' K K' ν c₀ a z (xiM c₀ a z) ∧
      |log (UKc K ν c₀ a z (ellC c₀ β a) /
          (-UKc' K K' ν c₀ a z (xiM c₀ a z) * (z + cutZ β) / Pstar a))| ≤
        80 * a * cutZ β / Pstar a ∧
      |(-UKc' K K' ν c₀ a z (ellC c₀ β a) / UKc K ν c₀ a z (ellC c₀ β a)) /
          (Pstar a / (z + cutZ β)) - 1| ≤ 80 * a * cutZ β / Pstar a := by
  have hβ' : |c₀| + 400 ≤ log β := by linarith
  obtain ⟨ha4, hh, hZ0, hZ1⟩ := regime_numeric hβ' ha hz
  have hc := abs_nonneg c₀
  have hc1 := le_abs_self c₀
  have ha1000 : 1000 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP4 := Pstar_ge_pow4 (by linarith : (1 : ℝ) ≤ a)
  have hZe : cutZ β = 6 * log β := rfl
  set P := Pstar a with hPdef
  set Z := cutZ β with hZdef
  set ℓ := ellC c₀ β a with hℓdef
  set h := z + Z with hhdef
  have hP480 : 480 * a ^ 2 ≤ P := by
    have h1 : 1000000 ≤ a ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    nlinarith
  have hP1000 : 1000 ≤ P := by
    have : 0 ≤ a * (480 * a - 1) := mul_nonneg ha0.le (by linarith)
    linarith
  have hP0 : 0 < P := by linarith
  have hZa : Z ≤ 6 * a := by rw [hZe]; linarith
  have hZbig : |c₀| + 1 ≤ Z := by rw [hZe]; linarith
  have hz1 := abs_le.mp hz
  have hhZ : h ≤ 2 * Z := by rw [hhdef]; linarith
  have hh0 : 0 < h := by linarith
  have hhP : h ≤ P := by
    have : 0 ≤ a * (480 * a - 12) := mul_nonneg ha0.le (by linarith)
    linarith
  -- `ℓ`, `ζ`, `b` as in `coldData_regime`
  have hℓe : ℓ = 1 - (Z + c₀) / P := rfl
  have hZP : (Z + c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ hP0]
    have : 0 ≤ a * (480 * a - 14) := mul_nonneg ha0.le (by linarith)
    linarith
  have hℓ2 : 1 / 2 ≤ ℓ := by rw [hℓe]; linarith
  set ζ := xiM c₀ a z with hζdef
  have hζe : ζ = 1 + (z - c₀) / P := rfl
  have hζℓ : ζ - ℓ = h / P := by rw [hζe, hℓe, hhdef]; field_simp; ring
  have hP1 : 1 / P ≤ 1 := by rw [div_le_one hP0]; linarith
  have hζ2 : 1 / 2 ≤ ζ := by
    rw [hζe]
    have h2 : -1 / P ≤ (z - c₀) / P := div_le_div_of_nonneg_right hz1.1 hP0.le
    have e : -1 / P = -(1 / P) := by ring
    have h3 : 1 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
    linarith
  have hζ2' : ζ ≤ 2 := by
    rw [hζe]
    have h2 : (z - c₀) / P ≤ 1 / P := div_le_div_of_nonneg_right hz1.2 hP0.le
    linarith
  set r := √(a / ν) with hrdef
  have hr20 : 20 ≤ r := by
    rw [hrdef, show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; linarith [hν.2]
  have hr0 : 0 < r := by linarith
  set b := bM ν c₀ a z with hbdef
  have hbe : b = ζ * r := rfl
  have hb1 : 1 ≤ b := by
    rw [hbe]
    have := mul_le_mul hζ2 hr20 (by norm_num) (by linarith)
    linarith
  obtain ⟨hσmem, hσb⟩ := hF.sigmaOf_spec hb1
  set σ := sigmaOf K b with hσdef
  have hσ0 : 0 < σ := hσmem.1
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by
    have := hF.isFirstZero hσ0
    rwa [hσb] at this
  -- `k_ξ > 0`
  set k := -UKc' K K' ν c₀ a z ζ with hkdef
  have hke : k = -(r * K' σ (ζ * r)) := rfl
  have hk : 0 < k := by
    rw [hke, ← hbe]
    have h1 := (hsol.cold_signs hσ0 hbz).2
    have h2 : r * K' σ b < 0 := mul_neg_of_pos_of_neg hr0 h1
    linarith
  have hℓζ : ζ - h / P = ℓ := by linarith [hζℓ]
  have hmem0 : ∀ ξ ∈ Icc (ζ - h / P) ζ, 0 ≤ ξ := fun ξ hξ => by
    rw [hℓζ] at hξ; linarith [hξ.1]
  have hζ0 : UKc K ν c₀ a z ζ = 0 := by
    show K σ (ζ * r) = 0
    rw [← hbe]; exact hbz.2.1
  -- the size of `ε`
  have hX : 0 ≤ a / P := div_nonneg ha0.le hP0.le
  have hhν : h / ν ≤ 4 * Z := by
    rw [div_le_iff₀ hν0]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ Z) (sub_nonneg.mpr hν.1)
    linarith
  have hhP1 : h / P ≤ 1 := by rw [div_le_one hP0]; exact hhP
  have hhP0 : 0 ≤ h / P := div_nonneg hh0.le hP0.le
  have hT1 : a * ζ / (ν * P) * h ≤ 8 * a * Z / P := by
    have e : a * ζ / (ν * P) * h = a / P * (ζ * (h / ν)) := by field_simp
    rw [e]
    have h1 : ζ * (h / ν) ≤ 2 * (4 * Z) :=
      mul_le_mul hζ2' hhν (div_nonneg hh0.le hν0.le) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hX
    have e2 : a / P * (2 * (4 * Z)) = 8 * a * Z / P := by ring
    linarith
  have hT2 : a / (ν * P ^ 2) * h ^ 2 ≤ 4 * a * Z / P := by
    have e : a / (ν * P ^ 2) * h ^ 2 = a / P * ((h / P) * (h / ν)) := by field_simp
    rw [e]
    have h1 : h / P * (h / ν) ≤ 1 * (4 * Z) :=
      mul_le_mul hhP1 hhν (div_nonneg hh0.le hν0.le) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 hX
    have e2 : a / P * (1 * (4 * Z)) = 4 * a * Z / P := by ring
    linarith
  have hT3 : muK K ν c₀ a z / (ν * P ^ 2) * h ^ 2 ≤ 8 * a * Z / P := by
    have e : muK K ν c₀ a z / (ν * P ^ 2) * h ^ 2 = a / P * (σ * ((h / P) * (h / ν))) := by
      show a * σ / (ν * P ^ 2) * h ^ 2 = a / P * (σ * ((h / P) * (h / ν)))
      field_simp
    rw [e]
    have h1 : h / P * (h / ν) ≤ 1 * (4 * Z) :=
      mul_le_mul hhP1 hhν (div_nonneg hh0.le hν0.le) (by norm_num)
    have h2 : σ * (h / P * (h / ν)) ≤ 2 * (1 * (4 * Z)) :=
      mul_le_mul hσmem.2 h1 (mul_nonneg hhP0 (div_nonneg hh0.le hν0.le)) (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 hX
    have e2 : a / P * (2 * (1 * (4 * Z))) = 8 * a * Z / P := by ring
    linarith
  have hεb : a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 + muK K ν c₀ a z / (ν * P ^ 2) * h ^ 2
      ≤ 20 * a * Z / P := by
    have e : 8 * a * Z / P + 4 * a * Z / P + 8 * a * Z / P = 20 * a * Z / P := by ring
    linarith
  have hsmall : a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 +
      muK K ν c₀ a z / (ν * P ^ 2) * h ^ 2 ≤ 1 / 4 := by
    have h1 : 20 * a * Z / P ≤ 1 / 4 := by
      rw [div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_left hZa (by linarith : (0 : ℝ) ≤ 20 * a)
      linarith
    linarith
  have hμ0 : 0 ≤ muK K ν c₀ a z := mul_nonneg ha0.le hσ0.le
  obtain ⟨-, he1, he2⟩ := kummer_edge (a := a) (μ := muK K ν c₀ a z) (ζ := ζ) hν0 hP0 hh0 hk
    (UK := UKc K ν c₀ a z) (UK' := UKc' K K' ν c₀ a z)
    (fun ξ hξ => (kummer_physical ha0 hν0 hsol (hmem0 ξ hξ)).1)
    (fun ξ hξ => (kummer_physical ha0 hν0 hsol (hmem0 ξ hξ)).2)
    hζ0 (by rw [hkdef, neg_neg]) (by positivity) (by positivity) (by positivity) hsmall
  rw [hℓζ] at he1 he2
  have h4 : 4 * (a * ζ / (ν * P) * h + a / (ν * P ^ 2) * h ^ 2 +
      muK K ν c₀ a z / (ν * P ^ 2) * h ^ 2) ≤ 80 * a * Z / P := by
    have e : 4 * (20 * a * Z / P) = 80 * a * Z / P := by ring
    linarith
  exact ⟨hk, he1.trans h4, he2.trans h4⟩

end ColdFamily

/-! ### The theorem -/

/-- **The edge errors and the centroid** (values): with `e₁ = log(U(ℓ)/(k_ξh/P))`,
`e₂ = h(-U'(ℓ)/U(ℓ))/P - 1`, `e₃ = w'(ℓ)/P - 1` and
`G_cold = β∫₀^ℓ (ξ - 1)e^wU`: `|e_i| ≤ 100aZ/P` and `|G_cold| ≤ 200βPq`. -/
def ColdRegionEdge (K K' : ℝ → ℝ → ℝ) (ν c₀ β a z θ : ℝ) (U U' w w' : ℝ → ℝ) : Prop :=
  |log (U (ellC c₀ β a) / (-UKc' K K' ν c₀ a z (xiM c₀ a z) * (z + cutZ β) / Pstar a))| ≤
      100 * a * cutZ β / Pstar a ∧
    |(z + cutZ β) * (-U' (ellC c₀ β a) / U (ellC c₀ β a)) / Pstar a - 1| ≤
      100 * a * cutZ β / Pstar a ∧
    |w' (ellC c₀ β a) / Pstar a - 1| ≤ 100 * a * cutZ β / Pstar a ∧
    |β * ∫ ξ in (0 : ℝ)..ellC c₀ β a, (ξ - 1) * exp (w ξ) * U ξ| ≤
      200 * β * Pstar a * (exp θ / (ν * Pstar a ^ 2))

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2000000 in
/-- **Theorem `coldregv3:theorem`: the edge errors and the centroid** (values, in the matching
regime `|a - a_c(β)| ≤ 1`): the solution of the cold boundary problem satisfies
`|e_i| ≤ 100aZ/P` (`coldregv3:edge-az`, without derivatives) and `|G_cold| ≤ 200βPq`
(`coldregv3:centroid`, first inequality). -/
theorem cold_region_edge_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ c₀ : ℝ, |c₀| ≤ M → ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      exp θ / (ν * Pstar a ^ 2) ≤ C₀ / β ^ 6 →
      ∃ U U' w w' : ℝ → ℝ, ColdRegionSol K K' ν c₀ β a z θ U U' w w' ∧
        ColdRegionEdge K K' ν c₀ β a z θ U U' w w' := by
  obtain ⟨β₁, hA, -, hroot⟩ := hF.coldA_spec
  set A := coldA K K' with hAdef
  obtain ⟨β₂, -, hmain⟩ := hF.cold_region_bvp_unif M C₀
  set M₁ := exp (|M| + 1000) with hM₁
  set M₂ := 200000 * |C₀| + 1 with hM₂
  refine ⟨max (max β₁ β₂) (max M₁ M₂) + 1, ?_⟩
  intro c₀ hc₀ β hβ ν hν a z θ ha hz hq
  have hm1 := le_max_left (max β₁ β₂) (max M₁ M₂)
  have hm2 := le_max_right (max β₁ β₂) (max M₁ M₂)
  have hm3 := le_max_left β₁ β₂
  have hm4 := le_max_right β₁ β₂
  have hm5 := le_max_left M₁ M₂
  have hm6 := le_max_right M₁ M₂
  have hβ₁ : β₁ < β := by linarith
  have hβ₂ : β₂ ≤ β := by linarith
  have hβe : M₁ ≤ β := by linarith
  have hβC : M₂ ≤ β := by linarith
  rw [hM₁] at hβe
  rw [hM₂] at hβC
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) hβe
  have hβ1 : 1 ≤ β := by linarith [abs_nonneg C₀]
  have hc := abs_nonneg c₀
  have hlogβ : |c₀| + 1000 ≤ log β := by
    have hcM : |c₀| + 1000 ≤ |M| + 1000 := by linarith [le_abs_self M]
    rw [← log_exp (|c₀| + 1000)]
    exact log_le_log (exp_pos _) ((exp_le_exp.mpr hcM).trans hβe)
  obtain ⟨-, hAc, -, hac, hPac, -⟩ := hroot ν hν c₀ β hβ₁
  have hll : log (log β) ≤ log β / 2 := log_le_half (by linarith)
  have hla : log β ≤ a := by
    have h1 := (abs_le.mp hac).1
    have h2 := (abs_le.mp ha).1
    linarith
  obtain ⟨U, U', w, w', hsol⟩ := hmain c₀ hc₀ β hβ₂ ν hν a z θ hla hz hq
  refine ⟨U, U', w, w', hsol, ?_⟩
  obtain ⟨hode, -, -, -, -, hφ, hfuel, hI, -⟩ := hsol
  -- the regime facts
  have ha1000 : 1000 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hPβ : Pstar a ≤ 32 * β * a := Pstar_le_of_near (by linarith) ha hβ0 hPac
  obtain ⟨hk, he1, he2⟩ := hF.kummer_edge_regime hν hlogβ hla hz
  have hD := hF.coldData_regime hν (by linarith) hla hz
  obtain ⟨ha4, hh, hZ0, hZ1⟩ := regime_numeric (by linarith : |c₀| + 400 ≤ log β) hla hz
  have hZe : cutZ β = 6 * log β := rfl
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  set P := Pstar a with hPdef
  set Z := cutZ β with hZdef
  set ℓ := ellC c₀ β a with hℓdef
  set h := z + Z with hhdef
  set E := exp θ with hEdef
  set q := E / (ν * P ^ 2) with hqdef
  have hE0 : 0 < E := exp_pos θ
  have hq0 : 0 < q := by positivity
  have hZbig : 6000 ≤ Z := by rw [hZe]; linarith
  have hz1 := abs_le.mp hz
  have hhZ : h ≤ 2 * Z := by rw [hhdef]; linarith [le_abs_self c₀]
  have hP270 := (Pstar_large ha4).1
  have hP1 : 1 ≤ P := by
    have : 0 ≤ a * (270 * a - 1) := mul_nonneg ha0.le (by linarith)
    linarith
  -- `ℓ ∈ [1/2, 1]` and `a(1 - ℓ) ≤ 1/4`
  have hℓe : ℓ = 1 - (Z + c₀) / P := rfl
  have hZP : (Z + c₀) / P ≤ 1 / 2 := by
    rw [div_le_iff₀ hP0]
    have : 0 ≤ a * (135 * a - 7) := mul_nonneg ha0.le (by linarith)
    linarith
  have hℓ1 : ℓ ≤ 1 := by rw [hℓe]; linarith [div_nonneg hZ0 hP0.le]
  have hℓ2 : 1 / 2 ≤ ℓ := by rw [hℓe]; linarith
  have hℓmem : ℓ ∈ Icc 0 ℓ := ⟨by linarith, le_rfl⟩
  -- the smallness of `q`
  have hC0 : 0 < C₀ := by
    have h1 : 0 < C₀ / β ^ 6 := lt_of_lt_of_le hq0 hq
    exact (div_pos_iff_of_pos_right (by positivity)).mp h1
  have hβ5 : β ≤ β ^ 5 := le_self_pow₀ hβ1 (by norm_num)
  have hq5 : q ≤ 1 / (200000 * β ^ 5) := by
    have h1 : C₀ ≤ β / 200000 := by
      rw [abs_of_pos hC0] at hβC; rw [le_div_iff₀ (by norm_num)]; linarith
    calc q ≤ C₀ / β ^ 6 := hq
      _ ≤ (β / 200000) / β ^ 6 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / (200000 * β ^ 5) := by field_simp
  have hqβ : q ≤ 1 / (200000 * β) := by
    calc q ≤ 1 / (200000 * β ^ 5) := hq5
      _ ≤ 1 / (200000 * β) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith
  have hβq : β * q ≤ 1 / (200000 * β) := by
    have h1 : β * q ≤ β * (1 / (200000 * β ^ 5)) := mul_le_mul_of_nonneg_left hq5 hβ0.le
    have e : β * (1 / (200000 * β ^ 5)) = 1 / (200000 * β ^ 4) := by field_simp
    have hβ4 : β ≤ β ^ 4 := le_self_pow₀ hβ1 (by norm_num)
    have h2 : 1 / (200000 * β ^ 4) ≤ 1 / (200000 * β) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    linarith
  -- `aZ/P ≥ 1/β`
  have haZP : 1 / β ≤ a * Z / P := by
    rw [div_le_div_iff₀ hβ0 hP0]
    have h1 : P ≤ 32 * β * a := hPβ
    have h2 : 32 * β * a ≤ a * Z * β := by
      have := mul_le_mul_of_nonneg_left (by linarith : (32 : ℝ) ≤ Z)
        (mul_nonneg ha0.le hβ0.le)
      linarith
    linarith
  have hinvβ : 1 / (200000 * β) ≤ 1 / 200000 * (a * Z / P) := by
    rw [show 1 / (200000 * β) = 1 / 200000 * (1 / β) by field_simp]
    exact mul_le_mul_of_nonneg_left haZP (by norm_num)
  have haZP0 : 0 ≤ a * Z / P := by positivity
  -- the bounds of the solution at `ℓ`
  obtain ⟨hU0, hUK, hχ0, hχ, hψ0, hψ⟩ := hfuel ℓ hℓmem
  obtain ⟨hw', hI0, hI1⟩ := hI ℓ hℓmem
  have hB : kernelB P ℓ ℓ ≤ 2 / P := by
    rw [kernelB_self]
    have : 1 / P ^ 2 ≤ 1 / P := by
      apply div_le_div_of_nonneg_left (by norm_num) hP0
      nlinarith
    have e : 2 / P = 1 / P + 1 / P := by ring
    linarith
  have hUKpos := hD.pos ℓ hℓmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `e₁ = e₁⁰ + χ(ℓ)`
    set k := -UKc' K K' ν c₀ a z (xiM c₀ a z) with hkdef
    have hkh : 0 < k * h / P := by positivity
    have e : log (U ℓ / (k * h / P)) = log (UKc K ν c₀ a z ℓ / (k * h / P)) +
        log (U ℓ / UKc K ν c₀ a z ℓ) := by
      rw [← log_mul (div_pos hUKpos hkh).ne' (div_pos hU0 hUKpos).ne']
      congr 1
      field_simp
    rw [e]
    have h1 : 800 * q ≤ 20 * (a * Z / P) := by
      have := hqβ.trans hinvβ
      linarith
    calc |log (UKc K ν c₀ a z ℓ / (k * h / P)) + log (U ℓ / UKc K ν c₀ a z ℓ)| ≤
        |log (UKc K ν c₀ a z ℓ / (k * h / P))| + |log (U ℓ / UKc K ν c₀ a z ℓ)| :=
          abs_add_le _ _
      _ ≤ 80 * a * Z / P + 800 * q := by
          rw [abs_of_nonneg hχ0]; exact add_le_add he1 hχ
      _ ≤ 100 * a * Z / P := by
          have e1 : 80 * a * Z / P = 80 * (a * Z / P) := by ring
          have e2 : 100 * a * Z / P = 100 * (a * Z / P) := by ring
          linarith
  · -- `e₂ = e₂⁰ - hψ(ℓ)/P`
    have e : h * (-U' ℓ / U ℓ) / P - 1 =
        ((-UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) / (P / h) - 1) -
          h / P * (U' ℓ / U ℓ - UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) := by
      have hh0 : h ≠ 0 := by linarith
      field_simp
      ring
    rw [e]
    have hψb : h / P * (U' ℓ / U ℓ - UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) ≤
        20 * (a * Z / P) := by
      have hhP : 0 ≤ h / P := div_nonneg (by linarith) hP0.le
      have h1 := mul_le_mul_of_nonneg_left hψ hhP
      have h2 : 800 * P ^ 2 * q * kernelB P ℓ ℓ ≤ 800 * P ^ 2 * q * (2 / P) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have h3 : h / P * (800 * P ^ 2 * q * (2 / P)) = 1600 * h * q := by
        field_simp; norm_num
      have h4 : 1600 * h * q ≤ 3200 * Z * q := by
        have := mul_le_mul_of_nonneg_right hhZ hq0.le
        linarith
      have h5 : 3200 * Z * q ≤ 20 * (a * Z / P) := by
        have h8 : 1 / (32 * β) ≤ a / P := by
          rw [div_le_div_iff₀ (by positivity) hP0]
          linarith
        have h9 : q ≤ 32 / 200000 * (a / P) := by
          calc q ≤ 1 / (200000 * β) := hqβ
            _ = 32 / 200000 * (1 / (32 * β)) := by field_simp
            _ ≤ 32 / 200000 * (a / P) := mul_le_mul_of_nonneg_left h8 (by norm_num)
        have h10 : 3200 * Z * q ≤ 3200 * Z * (32 / 200000 * (a / P)) :=
          mul_le_mul_of_nonneg_left h9 (by linarith)
        have e2 : 3200 * Z * (32 / 200000 * (a / P)) = 0.512 * (a * Z / P) := by ring
        linarith
      have h11 : h / P * (800 * P ^ 2 * q * kernelB P ℓ ℓ) ≤
          h / P * (800 * P ^ 2 * q * (2 / P)) := mul_le_mul_of_nonneg_left h2 hhP
      linarith
    have hψb0 : 0 ≤ h / P * (U' ℓ / U ℓ - UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) :=
      mul_nonneg (div_nonneg (by linarith) hP0.le) hψ0
    have e2 : 80 * a * Z / P = 80 * (a * Z / P) := by ring
    have e3 : 100 * a * Z / P = 100 * (a * Z / P) := by ring
    rw [e2] at he2
    rw [e3]
    calc |((-UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) / (P / h) - 1) -
          h / P * (U' ℓ / U ℓ - UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ)| ≤
        |(-UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ) / (P / h) - 1| +
          |h / P * (U' ℓ / U ℓ - UKc' K K' ν c₀ a z ℓ / UKc K ν c₀ a z ℓ)| := abs_sub _ _
      _ ≤ 80 * (a * Z / P) + 20 * (a * Z / P) := by
          rw [abs_of_nonneg hψb0]; exact add_le_add he2 hψb
      _ = 100 * (a * Z / P) := by ring
  · -- `e₃ = e₃⁰ - I(ℓ)/P`
    have hW1 : Wd a 1 = P := Wd_one ha0
    have ha1ℓ : a * (1 - ℓ) ≤ 1 / 4 := by
      rw [hℓe, show 1 - (1 - (Z + c₀) / P) = (Z + c₀) / P by ring, ← mul_div_assoc,
        div_le_iff₀ hP0]
      have := mul_le_mul_of_nonneg_left hZ1 ha0.le
      linarith
    have he3 := e3_bound (by linarith) hℓ1 ha1ℓ
    rw [← hPdef] at he3
    have e : w' ℓ / P - 1 = (Wd a ℓ / P - 1) - β * innerI a (fun t => exp (w t) * U t) ℓ / P := by
      rw [hw']; field_simp; ring
    rw [e]
    have h1 : 3 * a * (1 - ℓ) ≤ 6 * (a * Z / P) := by
      rw [hℓe, show 1 - (1 - (Z + c₀) / P) = (Z + c₀) / P by ring]
      have : Z + c₀ ≤ 2 * Z := by linarith [le_abs_self c₀]
      have h2 : (Z + c₀) / P ≤ 2 * Z / P := div_le_div_of_nonneg_right this hP0.le
      have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 3 * a)
      have e2 : 3 * a * (2 * Z / P) = 6 * (a * Z / P) := by ring
      linarith
    have h2 : β * innerI a (fun t => exp (w t) * U t) ℓ / P ≤ 2 * (a * Z / P) := by
      have h3 : 800 * β * P ^ 2 * q * kernelB P ℓ ℓ ≤ 800 * β * P ^ 2 * q * (2 / P) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      have h4 : 800 * β * P ^ 2 * q * (2 / P) / P = 1600 * (β * q) := by field_simp; norm_num
      have h5 : β * innerI a (fun t => exp (w t) * U t) ℓ / P ≤
          800 * β * P ^ 2 * q * (2 / P) / P :=
        div_le_div_of_nonneg_right (hI1.trans h3) hP0.le
      have h6 := hβq.trans hinvβ
      linarith
    have hI0' : 0 ≤ β * innerI a (fun t => exp (w t) * U t) ℓ / P := div_nonneg hI0 hP0.le
    have e3 : 100 * a * Z / P = 100 * (a * Z / P) := by ring
    rw [e3]
    calc |(Wd a ℓ / P - 1) - β * innerI a (fun t => exp (w t) * U t) ℓ / P| ≤
        |Wd a ℓ / P - 1| + |β * innerI a (fun t => exp (w t) * U t) ℓ / P| := abs_sub _ _
      _ ≤ 6 * (a * Z / P) + 2 * (a * Z / P) := by
          rw [abs_of_nonneg hI0']; exact add_le_add (he3.trans h1) h2
      _ ≤ 100 * (a * Z / P) := by linarith
  · -- the centroid
    have hwc : ContinuousOn w (Icc 0 ℓ) := fun ξ hξ =>
      (hode ξ hξ).2.2.1.continuousAt.continuousWithinAt
    have hUc : ContinuousOn U (Icc 0 ℓ) := fun ξ hξ =>
      (hode ξ hξ).1.continuousAt.continuousWithinAt
    have haZ1 : a * Z / P ≤ 1 := by
      rw [div_le_one hP0]
      have := mul_le_mul_of_nonneg_left (by linarith : Z ≤ 6 * a) ha0.le
      linarith
    have h800 : 800 * β * q ≤ 1 := by
      have := hβq.trans hinvβ
      linarith
    have hwb : ∀ ξ ∈ Icc 0 ℓ, exp (w ξ) ≤ exp (θ + 1) * exp (-depth a ℓ ξ) := by
      intro ξ hξ
      have := (hφ ξ hξ).2
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have hU2 : ∀ ξ ∈ Icc 0 ℓ, U ξ ≤ 2 := by
      intro ξ hξ
      obtain ⟨hU0', hUK', -, hχ', -, -⟩ := hfuel ξ hξ
      have hK1 := hD.le_one ξ hξ
      have hKp := hD.pos ξ hξ
      have h1 : U ξ / UKc K ν c₀ a z ξ ≤ exp (1 / 2) := by
        rw [← exp_log (div_pos hU0' hKp)]
        apply exp_le_exp.mpr
        have : 800 * q ≤ 1 / 2 := by
          have := hqβ.trans hinvβ
          linarith
        linarith
      rw [div_le_iff₀ hKp] at h1
      have h2 := exp_half_lt_two
      have h3 := mul_le_mul_of_nonneg_right h2.le hKp.le
      linarith
    have hcen := hD.centroid_bound hβ0.le (exp_pos (θ + 1)).le hwc hUc hwb
      (fun ξ hξ => (hfuel ξ hξ).1.le) hU2
    refine hcen.trans ?_
    have he1' : exp 1 < 2.72 := by linarith [exp_one_lt_d9]
    have hexp : exp (θ + 1) = E * exp 1 := exp_add θ 1
    have h1 : 2 * β * exp (θ + 1) * 16 * kernelB P ℓ ℓ ≤ 2 * β * exp (θ + 1) * 16 * (2 / P) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have e : 2 * β * exp (θ + 1) * 16 * (2 / P) = 64 * exp 1 * ν * (β * P * q) := by
      rw [hexp, hqdef]; field_simp; norm_num
    have h2 : 64 * exp 1 * ν * (β * P * q) ≤ 200 * (β * P * q) := by
      have h3 : 64 * exp 1 * ν ≤ 200 := by
        have := mul_le_mul_of_nonneg_left hν.2 (by positivity : (0 : ℝ) ≤ 64 * exp 1)
        linarith
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have e2 : 200 * β * P * q = 200 * (β * P * q) := by ring
    rw [e2]
    linarith

/-- `cold_region_edge_unif` at a single `c₀`. -/
theorem cold_region_edge (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      exp θ / (ν * Pstar a ^ 2) ≤ C₀ / β ^ 6 →
      ∃ U U' w w' : ℝ → ℝ, ColdRegionSol K K' ν c₀ β a z θ U U' w w' ∧
        ColdRegionEdge K K' ν c₀ β a z θ U U' w w' := by
  obtain ⟨β₀, h⟩ := hF.cold_region_edge_unif |c₀| C₀
  exact ⟨β₀, h c₀ le_rfl⟩

end ColdFamily

end ThermoBlowup
