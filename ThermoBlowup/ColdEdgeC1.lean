/-
# The edge errors and the centroid with their parameter derivatives
(Theorem `coldregv3:theorem`, Steps 5 and 6, in the paper's regime, with the cut `Z` fixed)

* `edge_ivp_regime`: in the regime, the scaled Kummer profile
  `y(t) = (P/k_ξ)U_K(ζ - t/P)`, `y₁ = -U_K'(ζ - t/P)/k_ξ` solves the edge problem
  `y'' = -(κ₁ - κ₂t)y' - δ_μ y`, `y(0) = 0`, `y'(0) = 1`, with `κ₁ = aζ/(νP)`, `κ₂ = a/(νP²)`,
  `δ_μ = μ/(νP²)`;
* `edge_coef_bounds`: the arithmetic of the coefficient derivatives (the paper's
  `|∂κ₁| ≤ Ca/P`, `|∂κ₂| ≤ Ca/P²`, `|∂δ_μ| ≤ Cδ_μ` along curves);
* `kummer_edge_deriv_curve`: the Kummer edge errors `e₁⁰ = log(U_K(ℓ)/(k_ξh/P))` and
  `e₂⁰ = hρ_K(ℓ)/P - 1` are differentiable along curves of `(a, z)` (with `Z` fixed), with
  derivatives at most `1400(ah/P)(|a'| + |z'|)`;
* `ColdClass.temp_eq`, `e3_deriv_curve`: `w' = W' - βI` for class solutions, and the
  derivative of `e₃⁰ = W'(ℓ)/P - 1` along curves of `a`;
* `cold_edge_curve`: the exact edge errors `e₁ = e₁⁰ + χ(ℓ)`, `e₂ = e₂⁰ - hψ(ℓ)/P`,
  `e₃ = e₃⁰ - I(ℓ)/P` are differentiable along any differentiable curve of `(a, z, θ, β)`, with
  `|∂e_i| ≤ 1400(ah/P)(|a'| + |z'|) + 1300(h + β)qT` (`coldregv3:edge-az`, `coldregv3:edge-other`);
* `cold_centroid_curve`: the centroid `G = β∫₀^ℓ(ξ - 1)e^wU` is differentiable along such
  curves, with `|∂G| ≤ 3500βPqT` (`coldregv3:centroid`).
Here `T = 13100a|a'| + 80a|z'| + 4|θ'| + |β'|/β` and `q = e^θ/(νP²)`.
-/
import ThermoBlowup.ColdRegimeC1

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-- The scaled edge profile `y(t) = (P/k_ξ)U_K(ζ - t/P)`. -/
noncomputable def edgeY (K K' : ℝ → ℝ → ℝ) (ν c₀ a z t : ℝ) : ℝ :=
  Pstar a / (-UKc' K K' ν c₀ a z (xiM c₀ a z)) * UKc K ν c₀ a z (xiM c₀ a z - t / Pstar a)

/-- Its derivative `y₁(t) = -U_K'(ζ - t/P)/k_ξ`. -/
noncomputable def edgeY₁ (K K' : ℝ → ℝ → ℝ) (ν c₀ a z t : ℝ) : ℝ :=
  -UKc' K K' ν c₀ a z (xiM c₀ a z - t / Pstar a) / (-UKc' K K' ν c₀ a z (xiM c₀ a z))

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **The scaled edge problem in the regime** (Step 5): for `a ≥ 400`, `|z - c₀| ≤ 1` and
`0 ≤ T ≤ P/4`, `k_ξ = -U_K'(ζ) > 0`, `U_K > 0` on `[0, ζ)`, and `(y, y₁)` solves
`y' = y₁`, `y₁' = -(κ₁ - κ₂t)y₁ - δ_μ y` on `[0, T]` with `y(0) = 0`, `y₁(0) = 1`. -/
theorem edge_ivp_regime (hF : ColdFamily K K') {ν c₀ a z T : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : 400 ≤ a) (hz : |z - c₀| ≤ 1) (hT : 0 ≤ T) (hTP : T ≤ Pstar a / 4) :
    0 < -UKc' K K' ν c₀ a z (xiM c₀ a z) ∧
    (∀ ξ ∈ Ico 0 (xiM c₀ a z), 0 < UKc K ν c₀ a z ξ) ∧
    (∀ t ∈ Icc 0 T, HasDerivAt (fun t => edgeY K K' ν c₀ a z t) (edgeY₁ K K' ν c₀ a z t) t ∧
      HasDerivAt (fun t => edgeY₁ K K' ν c₀ a z t)
        (-(a * xiM c₀ a z / (ν * Pstar a) - a / (ν * Pstar a ^ 2) * t) *
            edgeY₁ K K' ν c₀ a z t -
          muK K ν c₀ a z / (ν * Pstar a ^ 2) * edgeY K K' ν c₀ a z t) t) ∧
    edgeY K K' ν c₀ a z 0 = 0 ∧ edgeY₁ K K' ν c₀ a z 0 = 1 := by
  obtain ⟨hP270, -, -⟩ := Pstar_large ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  set P := Pstar a with hPdef
  have hP0 : 0 < P := by nlinarith
  have hP4 : 4 ≤ P := by nlinarith
  set ζ := xiM c₀ a z with hζdef
  have hζe : ζ = 1 + (z - c₀) / P := rfl
  have hz1 := abs_le.mp hz
  have hζ2 : 1 / 2 ≤ ζ := by
    rw [hζe]
    have h2 : -1 / P ≤ (z - c₀) / P := div_le_div_of_nonneg_right hz1.1 hP0.le
    have e : -1 / P = -(1 / P) := by ring
    have h3 : 1 / P ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; linarith
    linarith
  set r := √(a / ν) with hrdef
  have hr20 : 20 ≤ r := by
    rw [hrdef, show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hr0 : 0 < r := by linarith
  set b := bM ν c₀ a z with hbdef
  have hbe : b = ζ * r := rfl
  have hb1 : 1 ≤ b := by rw [hbe]; nlinarith
  obtain ⟨hσmem, hσb⟩ := hF.sigmaOf_spec hb1
  set σ := sigmaOf K b with hσdef
  have hσ0 : 0 < σ := hσmem.1
  have hsol := hF σ hσ0
  have hbz : IsFirstZero (K σ) b := by
    have := hF.isFirstZero hσ0
    rwa [hσb] at this
  set k := -UKc' K K' ν c₀ a z ζ with hkdef
  have hke : k = -(r * K' σ (ζ * r)) := rfl
  have hk : 0 < k := by
    rw [hke, ← hbe]
    have h2 : r * K' σ b < 0 := mul_neg_of_pos_of_neg hr0 (hsol.cold_signs hσ0 hbz).2
    linarith
  have hUKpos : ∀ ξ ∈ Ico 0 ζ, 0 < UKc K ν c₀ a z ξ := by
    intro ξ hξ
    show 0 < K σ (ξ * r)
    exact hbz.2.2 _ ⟨mul_nonneg hξ.1 hr0.le, by rw [hbe]; exact mul_lt_mul_of_pos_right hξ.2 hr0⟩
  refine ⟨hk, hUKpos, fun t ht => ?_, ?_, ?_⟩
  · -- the equations
    have hξ0 : 0 ≤ ζ - t / P := by
      have : t / P ≤ 1 / 4 := by rw [div_le_iff₀ hP0]; linarith [ht.2]
      linarith
    obtain ⟨d1, d2⟩ := kummer_physical ha0 hν0 hsol hξ0
    have hg : HasDerivAt (fun t => ζ - t / P) (-(1 / P)) t := by
      have := ((hasDerivAt_id' t).div_const P).const_sub ζ
      simpa using this
    have e1 := (d1.comp t hg).const_mul (P / k)
    have e2 := ((d2.comp t hg).neg).div_const k
    constructor
    · refine e1.congr_deriv ?_
      show P / k * (r * K' σ ((ζ - t / P) * r) * -(1 / P)) =
        -(r * K' σ ((ζ - t / P) * r)) / k
      field_simp
    · refine e2.congr_deriv ?_
      show -((a * (ζ - t / P) * (r * K' σ ((ζ - t / P) * r)) - a * σ * K σ ((ζ - t / P) * r)) / ν *
          -(1 / P)) / k = -(a * ζ / (ν * P) - a / (ν * P ^ 2) * t) *
            (-(r * K' σ ((ζ - t / P) * r)) / k) - a * σ / (ν * P ^ 2) * (P / k * K σ ((ζ - t / P) * r))
      field_simp
      try ring
  · show P / k * K σ ((ζ - 0 / P) * r) = 0
    rw [zero_div, sub_zero, ← hbe, hbz.2.1, mul_zero]
  · show -(r * K' σ ((ζ - 0 / P) * r)) / k = 1
    rw [zero_div, sub_zero, ← hke, div_self hk.ne']

end ColdFamily

lemma abs_div_nuP_le {x ν P B : ℝ} (hν1 : 1 / 2 ≤ ν) (hP : 0 < P) (hx : |x| ≤ B) :
    |x / (ν * P)| ≤ 2 * B / P := by
  have hν0 : 0 < ν := by linarith
  rw [abs_div, abs_of_pos (mul_pos hν0 hP), div_le_div_iff₀ (mul_pos hν0 hP) hP]
  have hB : 0 ≤ B := (abs_nonneg x).trans hx
  have h1 : |x| * P ≤ B * P := mul_le_mul_of_nonneg_right hx hP.le
  have h2 : 0 ≤ B * P * (2 * ν - 1) := mul_nonneg (mul_nonneg hB hP.le) (by linarith)
  nlinarith

lemma abs_div_nuP2_le {x ν P B : ℝ} (hν1 : 1 / 2 ≤ ν) (hP : 0 < P) (hx : |x| ≤ B) :
    |x / (ν * P ^ 2)| ≤ 2 * B / P ^ 2 := by
  have := abs_div_nuP_le (P := P ^ 2) hν1 (by positivity) hx
  exact this

lemma abs_div_nuP3_le {x ν P B : ℝ} (hν1 : 1 / 2 ≤ ν) (hP : 0 < P) (hx : |x| ≤ B) :
    |x / (ν * P ^ 3)| ≤ 2 * B / P ^ 3 := by
  have := abs_div_nuP_le (P := P ^ 3) hν1 (by positivity) hx
  exact this

set_option maxHeartbeats 2000000 in
/-- The arithmetic of the coefficient derivatives of the edge problem (Step 5):
`|∂κ₁| ≤ 10au/P`, `|∂κ₂| ≤ 6au/P²`, `|∂δ_μ| ≤ 16au/P²`, `κ₁ + κ₂h + δ_μh ≤ 10a/P`
(`u = |a'| + |z'|`), hence the bounds of `edge_errors_deriv` are at most `1400(ah/P)u`. -/
lemma edge_coef_bounds {ν a P Pa ζ zc a' z' μ μ' h : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha : 1 ≤ a) (hP : a ≤ P) (hPa0 : 0 ≤ Pa) (hPa : Pa ≤ P) (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2)
    (hzc : |zc| ≤ 1) (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2 * a) (hμ' : |μ'| ≤ 2 * μ * (|a'| + |z'|))
    (hh1 : 1 ≤ h) (hhP : h ≤ P) :
    36 * (|(a' * ζ + a * (z' / P - zc * (Pa * a') / P ^ 2)) / (ν * P) -
          a * ζ * (Pa * a') / (ν * P ^ 2)| * h +
        |a' / (ν * P ^ 2) - 2 * a * (Pa * a') / (ν * P ^ 3)| * h ^ 2 +
        |μ' / (ν * P ^ 2) - 2 * μ * (Pa * a') / (ν * P ^ 3)| * h ^ 2) +
      21 * |z'| * (a * ζ / (ν * P) + a / (ν * P ^ 2) * h + μ / (ν * P ^ 2) * h) ≤
    1400 * a * h / P * (|a'| + |z'|) := by
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  set u := |a'| + |z'| with hu
  have hA0 := abs_nonneg a'
  have hZ0 := abs_nonneg z'
  have hu0 : 0 ≤ u := by linarith
  have ha'u : |a'| ≤ u := by linarith
  have hz'u : |z'| ≤ u := by linarith
  have hau : u ≤ a * u := by nlinarith
  -- `ζ'`
  have hζ' : |z' / P - zc * (Pa * a') / P ^ 2| ≤ u / P := by
    have h1 : |z' / P| = |z'| / P := by rw [abs_div, abs_of_pos hP0]
    have h2 : |zc * (Pa * a') / P ^ 2| ≤ |a'| / P := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hPa0,
        abs_of_pos (by positivity : (0 : ℝ) < P ^ 2), div_le_div_iff₀ (by positivity) hP0]
      have k1 : |zc| * (Pa * |a'|) ≤ 1 * (P * |a'|) :=
        mul_le_mul hzc (mul_le_mul_of_nonneg_right hPa hA0) (by positivity) zero_le_one
      nlinarith
    have h3 := abs_sub (z' / P) (zc * (Pa * a') / P ^ 2)
    have e : |z'| / P + |a'| / P = u / P := by rw [hu]; ring
    linarith
  -- `κ₁'`
  have hk1a : |(a' * ζ + a * (z' / P - zc * (Pa * a') / P ^ 2)) / (ν * P)| ≤ 2 * (3 * a * u) / P := by
    apply abs_div_nuP_le hν1 hP0
    have t1 := abs_add_le (a' * ζ) (a * (z' / P - zc * (Pa * a') / P ^ 2))
    rw [abs_mul, abs_mul, abs_of_nonneg hζ0, abs_of_pos ha0] at t1
    have k1 : |a'| * ζ ≤ 2 * (a * u) := by nlinarith
    have k2 : a * |z' / P - zc * (Pa * a') / P ^ 2| ≤ a * u := by
      have : u / P ≤ u := div_le_self hu0 hP1
      have := mul_le_mul_of_nonneg_left (hζ'.trans this) ha0.le
      linarith
    linarith
  have hk1b : |a * ζ * (Pa * a') / (ν * P ^ 2)| ≤ 2 * (2 * a * u) / P := by
    have := abs_div_nuP2_le (x := a * ζ * (Pa * a')) (B := 2 * a * P * u) hν1 hP0 (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hζ0, abs_of_nonneg hPa0]
      have k1 : ζ * (Pa * |a'|) ≤ 2 * (P * u) :=
        mul_le_mul hζ2 (mul_le_mul hPa ha'u hA0 hP0.le) (by positivity) (by norm_num)
      nlinarith)
    refine this.trans (le_of_eq ?_)
    field_simp
  have hk1 : |(a' * ζ + a * (z' / P - zc * (Pa * a') / P ^ 2)) / (ν * P) -
      a * ζ * (Pa * a') / (ν * P ^ 2)| ≤ 10 * a * u / P := by
    have := abs_sub ((a' * ζ + a * (z' / P - zc * (Pa * a') / P ^ 2)) / (ν * P))
      (a * ζ * (Pa * a') / (ν * P ^ 2))
    have e : 2 * (3 * a * u) / P + 2 * (2 * a * u) / P = 10 * a * u / P := by ring
    linarith
  -- `κ₂'`
  have hk2 : |a' / (ν * P ^ 2) - 2 * a * (Pa * a') / (ν * P ^ 3)| ≤ 6 * a * u / P ^ 2 := by
    have h1 := abs_div_nuP2_le (x := a') hν1 hP0 ha'u
    have h2 := abs_div_nuP3_le (x := 2 * a * (Pa * a')) (B := 2 * a * P * u) hν1 hP0 (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ha0,
        abs_of_nonneg hPa0]
      have := mul_le_mul hPa ha'u hA0 hP0.le
      nlinarith)
    have e : 2 * (2 * a * P * u) / P ^ 3 = 4 * a * u / P ^ 2 := by field_simp; ring
    have h3 := abs_sub (a' / (ν * P ^ 2)) (2 * a * (Pa * a') / (ν * P ^ 3))
    have h4 : 2 * u / P ^ 2 ≤ 2 * (a * u) / P ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have e2 : 2 * (a * u) / P ^ 2 + 4 * a * u / P ^ 2 = 6 * a * u / P ^ 2 := by ring
    linarith
  -- `δ'`
  have hdd : |μ' / (ν * P ^ 2) - 2 * μ * (Pa * a') / (ν * P ^ 3)| ≤ 16 * a * u / P ^ 2 := by
    have h1 := abs_div_nuP2_le (x := μ') (B := 4 * a * u) hν1 hP0 (by
      have : 2 * μ * u ≤ 2 * (2 * a) * u := by nlinarith
      linarith)
    have h2 := abs_div_nuP3_le (x := 2 * μ * (Pa * a')) (B := 4 * a * P * u) hν1 hP0 (by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hμ0,
        abs_of_nonneg hPa0]
      have k1 := mul_le_mul hPa ha'u hA0 hP0.le
      have k2 : μ * (Pa * |a'|) ≤ 2 * a * (P * u) := mul_le_mul hμ2 k1 (by positivity) (by positivity)
      nlinarith)
    have e : 2 * (4 * a * P * u) / P ^ 3 = 8 * a * u / P ^ 2 := by field_simp; ring
    have h3 := abs_sub (μ' / (ν * P ^ 2)) (2 * μ * (Pa * a') / (ν * P ^ 3))
    have e2 : 2 * (4 * a * u) / P ^ 2 + 8 * a * u / P ^ 2 = 16 * a * u / P ^ 2 := by ring
    linarith
  -- the coefficients
  have hc1 : a * ζ / (ν * P) ≤ 4 * a / P := by
    rw [div_le_div_iff₀ (by positivity) hP0]
    have k1 : a * ζ * P ≤ a * 2 * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ2 ha0.le) hP0.le
    have k2 : 0 ≤ a * P * (4 * ν - 2) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hc2 : a / (ν * P ^ 2) * h ≤ 2 * a / P := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP0]
    have k1 : a * h * P ≤ a * P * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhP ha0.le) hP0.le
    have k2 : 0 ≤ a * P * P * (2 * ν - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hc3 : μ / (ν * P ^ 2) * h ≤ 4 * a / P := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP0]
    have k0 : μ * h ≤ 2 * a * P := mul_le_mul hμ2 hhP (by linarith) (by positivity)
    have k1 : μ * h * P ≤ 2 * a * P * P := mul_le_mul_of_nonneg_right k0 hP0.le
    have k2 : 0 ≤ 2 * a * P * P * (2 * ν - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- assembling
  have hhP' : h / P ≤ 1 := by rw [div_le_one hP0]; exact hhP
  have s1 : |(a' * ζ + a * (z' / P - zc * (Pa * a') / P ^ 2)) / (ν * P) -
      a * ζ * (Pa * a') / (ν * P ^ 2)| * h ≤ 10 * (a * h / P * u) := by
    have := mul_le_mul_of_nonneg_right hk1 (by linarith : (0 : ℝ) ≤ h)
    have e : 10 * a * u / P * h = 10 * (a * h / P * u) := by ring
    linarith
  have s2 : |a' / (ν * P ^ 2) - 2 * a * (Pa * a') / (ν * P ^ 3)| * h ^ 2 ≤ 6 * (a * h / P * u) := by
    have := mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ h ^ 2)
    have e : 6 * a * u / P ^ 2 * h ^ 2 = 6 * (a * h / P * u) * (h / P) := by field_simp
    have k : 6 * (a * h / P * u) * (h / P) ≤ 6 * (a * h / P * u) :=
      mul_le_of_le_one_right (by positivity) hhP'
    linarith
  have s3 : |μ' / (ν * P ^ 2) - 2 * μ * (Pa * a') / (ν * P ^ 3)| * h ^ 2 ≤
      16 * (a * h / P * u) := by
    have := mul_le_mul_of_nonneg_right hdd (by positivity : (0 : ℝ) ≤ h ^ 2)
    have e : 16 * a * u / P ^ 2 * h ^ 2 = 16 * (a * h / P * u) * (h / P) := by field_simp
    have k : 16 * (a * h / P * u) * (h / P) ≤ 16 * (a * h / P * u) :=
      mul_le_of_le_one_right (by positivity) hhP'
    linarith
  have s4 : |z'| * (a * ζ / (ν * P) + a / (ν * P ^ 2) * h + μ / (ν * P ^ 2) * h) ≤
      10 * (a * h / P * u) := by
    have k1 : a * ζ / (ν * P) + a / (ν * P ^ 2) * h + μ / (ν * P ^ 2) * h ≤ 10 * a / P := by
      have e1 : 4 * a / P + 2 * a / P + 4 * a / P = 10 * a / P := by ring
      linarith
    have k2 := mul_le_mul hz'u k1 (by positivity) hu0
    have e : u * (10 * a / P) ≤ 10 * (a * h / P * u) := by
      have h5 : a / P ≤ a * h / P :=
        div_le_div_of_nonneg_right (le_mul_of_one_le_right ha0.le hh1) hP0.le
      have h6 := mul_le_mul_of_nonneg_left h5 hu0
      have e7 : u * (10 * a / P) = 10 * (u * (a / P)) := by ring
      have e8 : 10 * (a * h / P * u) = 10 * (u * (a * h / P)) := by ring
      rw [e7, e8]
      linarith
    linarith
  have e : 1400 * a * h / P * u = 1400 * (a * h / P * u) := by ring
  rw [e]
  have hX : 0 ≤ a * h / P * u := by positivity
  linarith


/-- The smallness of the edge coefficients on `[0, T]`, `T ≤ 8a`. -/
lemma edge_small_alg {ν a P ζ μ T : ℝ} (hν1 : 1 / 2 ≤ ν) (ha : 400 ≤ a) (hP : 270 * a ^ 2 ≤ P)
    (hζ0 : 0 ≤ ζ) (hζ2 : ζ ≤ 2) (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2 * a) (hT0 : 0 ≤ T) (hT : T ≤ 8 * a) :
    0 ≤ a * ζ / (ν * P) ∧ 0 ≤ a / (ν * P ^ 2) ∧ 0 ≤ μ / (ν * P ^ 2) ∧
      a * ζ / (ν * P) * T + a / (ν * P ^ 2) * T ^ 2 + μ / (ν * P ^ 2) * T ^ 2 ≤ 1 / 4 := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by nlinarith
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have k1 : a * ζ / (ν * P) * T ≤ 32 * a ^ 2 / P := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hP0]
    have h1 : a * ζ * T ≤ a * 2 * (8 * a) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hζ2 ha0.le) hT hT0 (by positivity)
    have h2 : 0 ≤ a ^ 2 * P * (64 * ν - 32) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have k2 : a / (ν * P ^ 2) * T ^ 2 ≤ 128 * a ^ 3 / P ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : T ^ 2 ≤ (8 * a) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    have h2 : a * T ^ 2 ≤ a * (8 * a) ^ 2 := mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ a ^ 3 * P ^ 2 * (128 * ν - 64) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have k3 : μ / (ν * P ^ 2) * T ^ 2 ≤ 256 * a ^ 3 / P ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : T ^ 2 ≤ (8 * a) ^ 2 := pow_le_pow_left₀ hT0 hT 2
    have h2 : μ * T ^ 2 ≤ 2 * a * (8 * a) ^ 2 := mul_le_mul hμ2 h1 (by positivity) (by positivity)
    have h3 : 0 ≤ a ^ 3 * P ^ 2 * (256 * ν - 128) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have k4 : 32 * a ^ 2 / P ≤ 32 / 270 := by
    rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
  have k5 : 384 * a ^ 3 / P ^ 2 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (270 * a ^ 2) ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hP 2
    have h2 : 38400 * a ^ 3 ≤ (270 * a ^ 2) ^ 2 := by nlinarith
    nlinarith
  have e : 128 * a ^ 3 / P ^ 2 + 256 * a ^ 3 / P ^ 2 = 384 * a ^ 3 / P ^ 2 := by ring
  linarith


lemma six_le_36 {S K x : ℝ} (hS : 0 ≤ S) (hK : 0 ≤ K) :
    6 * S + 4 * |x| * K ≤ 36 * S + 21 * |x| * K := by
  have := mul_nonneg (abs_nonneg x) hK
  nlinarith

namespace ColdFamily

variable {K K' : ℝ → ℝ → ℝ}

/-- `0 ≤ μ = aσ(b) ≤ 2a` in the regime. -/
lemma muK_bounds (hF : ColdFamily K K') {ν c₀ a z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (ha : 400 ≤ a) (hz : |z - c₀| ≤ 1) : 0 ≤ muK K ν c₀ a z ∧ muK K ν c₀ a z ≤ 2 * a := by
  obtain ⟨hP270, -, -⟩ := Pstar_large ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP0 : 0 < Pstar a := by nlinarith
  have hz1 := abs_le.mp hz
  have hζ2 : 1 / 2 ≤ xiM c₀ a z := by
    show 1 / 2 ≤ 1 + (z - c₀) / Pstar a
    have h2 : -1 / Pstar a ≤ (z - c₀) / Pstar a := div_le_div_of_nonneg_right hz1.1 hP0.le
    have e : -1 / Pstar a = -(1 / Pstar a) := by ring
    have h3 : 1 / Pstar a ≤ 1 / 2 := by rw [div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
    linarith
  have hr20 : 20 ≤ √(a / ν) := by
    rw [show (20 : ℝ) = √400 by
      rw [show (400 : ℝ) = 20 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    apply sqrt_le_sqrt
    rw [le_div_iff₀ hν0]; nlinarith [hν.2]
  have hb1 : 1 ≤ bM ν c₀ a z := by
    show 1 ≤ xiM c₀ a z * √(a / ν)
    nlinarith
  obtain ⟨hσmem, -⟩ := hF.sigmaOf_spec hb1
  exact ⟨mul_nonneg ha0.le hσmem.1.le, by
    show a * sigmaOf K (bM ν c₀ a z) ≤ 2 * a
    nlinarith [hσmem.2]⟩

/-- `0 ≤ ζ ≤ 2` and `1/2 ≤ ℓ ≤ 1`, `ζ - h/P = ℓ` in the regime with a fixed cut. -/
lemma xi_ell_facts {c₀ Z a z : ℝ} (ha : 400 ≤ a) (hz : |z - c₀| ≤ 1) (hZ0 : 0 ≤ Z + c₀)
    (hZ1 : Z + c₀ ≤ 7 * a) :
    0 ≤ xiM c₀ a z ∧ xiM c₀ a z ≤ 2 ∧ 1 / 2 ≤ ellZ c₀ Z a ∧ ellZ c₀ Z a ≤ 1 ∧
      xiM c₀ a z - (z + Z) / Pstar a = ellZ c₀ Z a := by
  obtain ⟨hP270, -, -⟩ := Pstar_large ha
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < Pstar a := by nlinarith
  have hz1 := abs_le.mp hz
  have h1 : |(z - c₀) / Pstar a| ≤ 1 := by
    rw [abs_div, abs_of_pos hP0, div_le_one hP0]; nlinarith
  have h2 := abs_le.mp h1
  have h3 : (Z + c₀) / Pstar a ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; nlinarith
  have h4 : 0 ≤ (Z + c₀) / Pstar a := div_nonneg hZ0 hP0.le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show 0 ≤ 1 + (z - c₀) / Pstar a; linarith
  · show 1 + (z - c₀) / Pstar a ≤ 2; linarith
  · show 1 / 2 ≤ 1 - (Z + c₀) / Pstar a; linarith
  · show 1 - (Z + c₀) / Pstar a ≤ 1; linarith
  · show 1 + (z - c₀) / Pstar a - (z + Z) / Pstar a = 1 - (Z + c₀) / Pstar a
    field_simp; ring

set_option maxHeartbeats 8000000 in
/-- **The Kummer edge errors along curves** (Step 5, `coldregv3:edge-az` for `e₁⁰`, `e₂⁰`): along
a curve `t ↦ (a, z)` (cut `Z` fixed) with `|∂μ| ≤ 2μ(|a'| + |z'|)`, the edge errors
`e₁⁰ = log(U_K(ℓ)/(k_ξh/P))` and `e₂⁰ = h(-U_K'(ℓ)/U_K(ℓ))/P - 1`, `h = z + Z`, are
differentiable, with derivatives at most `1400(ah/P)(|a'| + |z'|)`. -/
theorem kummer_edge_deriv_curve (hF : ColdFamily K K') {ν c₀ Z : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    {a z : ℝ → ℝ} {t₀ a' z' μ' : ℝ} (ha : HasDerivAt a a' t₀) (hz : HasDerivAt z z' t₀)
    (hμ : HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀)
    (hμ' : |μ'| ≤ 2 * muK K ν c₀ (a t₀) (z t₀) * (|a'| + |z'|))
    (ha4 : 401 < a t₀) (hz0 : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) (hh0 : 64 < z t₀ + Z) (hZ0 : 0 ≤ Z + c₀)
    (hZ1 : Z + c₀ < 7 * a t₀) :
    ∃ D₁ D₂ : ℝ,
      HasDerivAt (fun t => log (UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) /
        (-UKc' K K' ν c₀ (a t) (z t) (xiM c₀ (a t) (z t)) * (z t + Z) / Pstar (a t)))) D₁ t₀ ∧
      |D₁| ≤ 1400 * a t₀ * (z t₀ + Z) / Pstar (a t₀) * (|a'| + |z'|) ∧
      HasDerivAt (fun t => (z t + Z) * (-UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) /
        UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t))) / Pstar (a t) - 1) D₂ t₀ ∧
      |D₂| ≤ 1400 * a t₀ * (z t₀ + Z) / Pstar (a t₀) * (|a'| + |z'|) := by
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large (by linarith : (400 : ℝ) ≤ a t₀)
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = z t₀ + Z + 1 := ⟨_, rfl⟩
  -- the regime near `t₀`
  have hac : ContinuousAt a t₀ := ha.continuousAt
  have hzc : ContinuousAt z t₀ := hz.continuousAt
  have ev1 : ∀ᶠ t in 𝓝 t₀, a t₀ - 1 < a t := hac.tendsto.eventually (lt_mem_nhds (by linarith))
  have ev2 : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := hz0
  have ev3 : ∀ᶠ t in 𝓝 t₀, 64 < z t + Z := by
    have : ContinuousAt (fun t => z t + Z) t₀ := by fun_prop
    exact this.tendsto.eventually (lt_mem_nhds hh0)
  have ev4 : ∀ᶠ t in 𝓝 t₀, z t < z t₀ + 1 := hzc.tendsto.eventually (gt_mem_nhds (by linarith))
  have ev5 : ∀ᶠ t in 𝓝 t₀, Z + c₀ < 7 * a t := by
    have : ContinuousAt (fun t => 7 * a t) t₀ := by fun_prop
    exact this.tendsto.eventually (lt_mem_nhds hZ1)
  obtain ⟨ρ₀, hρ₀, hball⟩ :=
    Metric.eventually_nhds_iff.mp (ev1.and (ev2.and (ev3.and (ev4.and ev5))))
  have hreg : ∀ r ∈ ball t₀ ρ₀, 400 ≤ a r ∧ |z r - c₀| ≤ 1 ∧ 64 < z r + Z ∧ z r + Z ≤ T ∧
      T ≤ Pstar (a r) / 4 ∧ T ≤ 8 * a r ∧ Z + c₀ ≤ 7 * a r := by
    intro r hr
    obtain ⟨h1, h2, h3, h4, h5⟩ := hball (mem_ball.mp hr)
    have har : 400 ≤ a r := by linarith
    obtain ⟨hP, -, -⟩ := Pstar_large har
    have hz1 := abs_le.mp hz0.self_of_nhds
    have hT8 : T ≤ 8 * a r := by linarith
    refine ⟨har, h2, h3, by linarith, ?_, hT8, h5.le⟩
    nlinarith
  -- the edge problem at each parameter
  have hivp : ∀ r ∈ ball t₀ ρ₀, _ := fun r hr =>
    edge_ivp_regime hF (z := z r) (c₀ := c₀) (T := T) hν (hreg r hr).1 (hreg r hr).2.1
      (by linarith [(hreg r hr).2.2.1, (hreg r hr).2.2.2.1]) (hreg r hr).2.2.2.2.1
  -- the derivatives of the coefficients
  set Pa := Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1 with hPa
  have hPd : HasDerivAt (fun t => Pstar (a t)) (Pa * a') t₀ := (hasDerivAt_Pstar ha0).comp t₀ ha
  have hζd : HasDerivAt (fun t => xiM c₀ (a t) (z t))
      (z' / Pstar (a t₀) - (z t₀ - c₀) * (Pa * a') / Pstar (a t₀) ^ 2) t₀ := by
    have h1 := ((hz.sub_const c₀).div hPd hP0.ne').const_add 1
    refine h1.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    try ring
  have hκ₁ : HasDerivAt (fun t => a t * xiM c₀ (a t) (z t) / (ν * Pstar (a t)))
      ((a' * xiM c₀ (a t₀) (z t₀) + a t₀ * (z' / Pstar (a t₀) - (z t₀ - c₀) * (Pa * a') / Pstar (a t₀) ^ 2)) /
        (ν * Pstar (a t₀)) - a t₀ * xiM c₀ (a t₀) (z t₀) * (Pa * a') / (ν * Pstar (a t₀) ^ 2)) t₀ := by
    have h1 := (ha.mul hζd).div (hPd.const_mul ν) (mul_pos hν0 hP0).ne'
    refine h1.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    try ring
  have hκ₂ : HasDerivAt (fun t => a t / (ν * Pstar (a t) ^ 2))
      (a' / (ν * Pstar (a t₀) ^ 2) - 2 * a t₀ * (Pa * a') / (ν * Pstar (a t₀) ^ 3)) t₀ := by
    have h1 := ha.div ((hPd.pow 2).const_mul ν) (mul_pos hν0 (pow_pos hP0 2)).ne'
    refine h1.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    try ring
  have hδ : HasDerivAt (fun t => muK K ν c₀ (a t) (z t) / (ν * Pstar (a t) ^ 2))
      (μ' / (ν * Pstar (a t₀) ^ 2) - 2 * muK K ν c₀ (a t₀) (z t₀) * (Pa * a') / (ν * Pstar (a t₀) ^ 3)) t₀ := by
    have h1 := hμ.div ((hPd.pow 2).const_mul ν) (mul_pos hν0 (pow_pos hP0 2)).ne'
    refine h1.congr_deriv ?_
    try simp only [Pi.mul_apply, Pi.pow_apply]
    field_simp
    try ring
  have hhd : HasDerivAt (fun t => z t + Z) z' t₀ := hz.add_const Z
  -- the abstract theorem
  have hT0 : 0 ≤ T := by rw [hTdef]; linarith
  have hcoef : ∀ r ∈ ball t₀ ρ₀, 0 ≤ a r * xiM c₀ (a r) (z r) / (ν * Pstar (a r)) ∧
      0 ≤ a r / (ν * Pstar (a r) ^ 2) ∧ 0 ≤ muK K ν c₀ (a r) (z r) / (ν * Pstar (a r) ^ 2) ∧
      a r * xiM c₀ (a r) (z r) / (ν * Pstar (a r)) * T + a r / (ν * Pstar (a r) ^ 2) * T ^ 2 +
        muK K ν c₀ (a r) (z r) / (ν * Pstar (a r) ^ 2) * T ^ 2 ≤ 1 / 4 := by
    intro r hr
    obtain ⟨har, hzr, -, -, -, hT8, hZr⟩ := hreg r hr
    obtain ⟨hPr, -, -⟩ := Pstar_large har
    obtain ⟨hμ0, hμ2⟩ := muK_bounds hF hν har hzr
    obtain ⟨hζ0, hζ2, -, -, -⟩ := xi_ell_facts har hzr hZ0 hZr
    exact edge_small_alg hν.1 har hPr hζ0 hζ2 hμ0 hμ2 hT0 hT8
  obtain ⟨D₁, D₂, hD₁, hb₁, hD₂, hb₂⟩ := edge_errors_deriv (T := T) (ρ₀ := ρ₀)
    (κ₁ := fun t => a t * xiM c₀ (a t) (z t) / (ν * Pstar (a t)))
    (κ₂ := fun t => a t / (ν * Pstar (a t) ^ 2))
    (δ := fun t => muK K ν c₀ (a t) (z t) / (ν * Pstar (a t) ^ 2)) (h := fun t => z t + Z)
    (y := fun t r => edgeY K K' ν c₀ (a r) (z r) t)
    (y₁ := fun t r => edgeY₁ K K' ν c₀ (a r) (z r) t) hT0 hρ₀ hcoef
    (fun r hr => (hivp r hr).2.2.1) (fun r hr => (hivp r hr).2.2.2.1)
    (fun r hr => (hivp r hr).2.2.2.2) hκ₁ hκ₂ hδ hhd
    (fun r hr => ⟨by linarith [(hreg r hr).2.2.1], (hreg r hr).2.2.2.1⟩)
  -- the identification with the edge errors
  have hid : ∀ r ∈ ball t₀ ρ₀,
      edgeY K K' ν c₀ (a r) (z r) (z r + Z) / (z r + Z) =
        UKc K ν c₀ (a r) (z r) (ellZ c₀ Z (a r)) /
          (-UKc' K K' ν c₀ (a r) (z r) (xiM c₀ (a r) (z r)) * (z r + Z) / Pstar (a r)) ∧
      (z r + Z) * edgeY₁ K K' ν c₀ (a r) (z r) (z r + Z) /
          edgeY K K' ν c₀ (a r) (z r) (z r + Z) - 1 =
        (z r + Z) * (-UKc' K K' ν c₀ (a r) (z r) (ellZ c₀ Z (a r)) /
          UKc K ν c₀ (a r) (z r) (ellZ c₀ Z (a r))) / Pstar (a r) - 1 := by
    intro r hr
    obtain ⟨har, hzr, hhr, -, -, -, hZr⟩ := hreg r hr
    obtain ⟨hPr, -, -⟩ := Pstar_large har
    have hPr0 : 0 < Pstar (a r) := by nlinarith
    obtain ⟨hk, hUKpos, -, -, -⟩ := hivp r hr
    obtain ⟨hζ0, -, hℓ12, -, hζℓ⟩ := xi_ell_facts har hzr hZ0 hZr
    have hℓζ : ellZ c₀ Z (a r) < xiM c₀ (a r) (z r) := by
      rw [← hζℓ]; have : 0 < (z r + Z) / Pstar (a r) := div_pos (by linarith) hPr0
      linarith
    have hU := hUKpos _ ⟨by linarith, hℓζ⟩
    have hh0' : z r + Z ≠ 0 := by linarith
    have hk' : UKc' K K' ν c₀ (a r) (z r) (xiM c₀ (a r) (z r)) ≠ 0 := (neg_pos.mp hk).ne
    unfold edgeY edgeY₁
    rw [hζℓ]
    constructor
    · field_simp
    · field_simp
  -- the bounds
  have hz0' : |z t₀ - c₀| ≤ 1 := hz0.self_of_nhds
  obtain ⟨hμ0, hμ2⟩ := muK_bounds hF (a := a t₀) hν (by linarith) hz0'
  obtain ⟨hζ0, hζ2, -, -, -⟩ := xi_ell_facts (a := a t₀) (by linarith) hz0' hZ0 hZ1.le
  have hPa0 : 0 ≤ Pa := by rw [hPa]; positivity
  have hPaP : Pa ≤ Pstar (a t₀) := by
    rw [hPa]
    have h1 : 1 / (2 * a t₀) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h5 := mul_le_mul_of_nonneg_left h1 hP0.le
    nlinarith
  have hhP : z t₀ + Z ≤ Pstar (a t₀) := by
    have := abs_le.mp hz0.self_of_nhds
    nlinarith
  have hcb := edge_coef_bounds (ν := ν) (a := a t₀) (P := Pstar (a t₀)) (Pa := Pa)
    (ζ := xiM c₀ (a t₀) (z t₀)) (zc := z t₀ - c₀) (a' := a') (z' := z')
    (μ := muK K ν c₀ (a t₀) (z t₀)) (μ' := μ') (h := z t₀ + Z) hν.1 hν.2 (by linarith)
    (by nlinarith) hPa0 hPaP hζ0 hζ2 hz0' hμ0 hμ2 hμ' (by linarith) hhP
  have hh0' : 0 ≤ z t₀ + Z := by linarith
  obtain ⟨k1, k2, k3, -⟩ := hcoef t₀ (mem_ball_self hρ₀)
  refine ⟨D₁, D₂, hD₁.congr_of_eventuallyEq ?_, ?_, hD₂.congr_of_eventuallyEq ?_, hb₂.trans hcb⟩
  · filter_upwards [ball_mem_nhds t₀ hρ₀] with r hr
    rw [(hid r hr).1]
  · refine hb₁.trans (le_trans (six_le_36 ?_ ?_) hcb)
    · exact add_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) hh0')
        (mul_nonneg (abs_nonneg _) (sq_nonneg _))) (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    · exact add_nonneg (add_nonneg k1 (mul_nonneg k2 hh0')) (mul_nonneg k3 hh0')
  · filter_upwards [ball_mem_nhds t₀ hρ₀] with r hr
    exact (hid r hr).2.symm

end ColdFamily



/-! ### The temperature flux of a class solution and the edge error `e₃⁰` along curves -/

/-- A class solution satisfies `w' = W' - I` with `0 ≤ I ≤ 2βe^{θ+1}C_BB` (from `cold_bvp` and
uniqueness in the class). -/
lemma ColdClass.temp_eq {ν a μ ℓ P CB β θ : ℝ} {UK UK' U U' w w' : ℝ → ℝ}
    (hD : ColdData ν a μ ℓ P CB UK UK') (hβ : 0 < β)
    (hS1 : 9 * exp (θ + 1) * CB / (ν * P ^ 2) ≤ 1 / 2)
    (hS2 : 27 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 / 2)
    (hcl : ColdClass ν a μ ℓ β θ U U' w w') :
    ∀ ξ ∈ Icc 0 ℓ, w' ξ = Wd a ξ - β * innerI a (fun t => exp (w t) * U t) ξ ∧
      0 ≤ β * innerI a (fun t => exp (w t) * U t) ξ ∧
      β * innerI a (fun t => exp (w t) * U t) ξ ≤ 2 * β * exp (θ + 1) * CB * kernelB P ℓ ξ := by
  obtain ⟨U₀, U₀', w₀, w₀', hode, hU0, hU'0, hw'0, hwℓ, hφb, -, hIb, -⟩ := hD.cold_bvp hβ hS1 hS2
  have hφ1 : 18 * β * exp (θ + 1) * CB / P ^ 2 ≤ 1 := by
    have e : 18 * β * exp (θ + 1) * CB / P ^ 2 = 2 / 3 * (27 * β * exp (θ + 1) * CB / P ^ 2) := by
      ring
    rw [e]; linarith
  have h₀ : ColdClass ν a μ ℓ β θ U₀ U₀' w₀ w₀' :=
    ⟨hode, hU0, hU'0, hw'0, hwℓ, fun ξ hξ => ⟨(hφb ξ hξ).1, (hφb ξ hξ).2.trans hφ1⟩⟩
  have e := ColdClass.unique hD hβ hS1 hS2 hcl h₀
  intro ξ hξ
  have hI : innerI a (fun t => exp (w t) * U t) ξ = innerI a (fun t => exp (w₀ t) * U₀ t) ξ := by
    unfold innerI
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hξ.1] at ht
    have ht' : t ∈ Icc 0 ℓ := ⟨ht.1, ht.2.trans hξ.2⟩
    simp only [(e t ht').1, (e t ht').2.2.1]
  rw [hI, (e ξ hξ).2.2.2]
  exact hIb ξ hξ


/-- **The edge error `e₃⁰ = W'(ℓ)/P - 1` along a curve of `a`** (cut fixed): differentiable, with
`|∂e₃⁰| ≤ 6a(Z + c₀)|a'|/P`. -/
theorem e3_deriv_curve {c₀ Z t₀ a' : ℝ} {a : ℝ → ℝ} (ha : HasDerivAt a a' t₀) (ha4 : 400 ≤ a t₀)
    (hZ0 : 0 ≤ Z + c₀) (hZ1 : Z + c₀ ≤ 7 * a t₀) :
    ∃ D : ℝ, HasDerivAt (fun t => Wd (a t) (ellZ c₀ Z (a t)) / Pstar (a t) - 1) D t₀ ∧
      |D| ≤ 6 * a t₀ * (Z + c₀) / Pstar (a t₀) * |a'| := by
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large ha4
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  -- `dℓ/da`
  obtain ⟨ℓa, hℓa, hℓab⟩ := hasDerivAt_ellZ (c₀ := c₀) (Z := Z) (a := fun x => x)
    (hasDerivAt_id' (a t₀)) (by linarith) hZ0
  simp only [abs_one, mul_one] at hℓab
  have hZP : (Z + c₀) / Pstar (a t₀) ≤ 1 / 2 := by rw [div_le_iff₀ hP0]; nlinarith
  have hZP' : 0 ≤ (Z + c₀) / Pstar (a t₀) := div_nonneg hZ0 hP0.le
  have hℓe : ellZ c₀ Z (a t₀) = 1 - (Z + c₀) / Pstar (a t₀) := rfl
  have hℓ12 : 1 / 2 ≤ ellZ c₀ Z (a t₀) := by rw [hℓe]; linarith
  have hℓ1 : ellZ c₀ Z (a t₀) ≤ 1 := by rw [hℓe]; linarith
  obtain ⟨D, hD, hDb, hlog⟩ := e3_log_deriv (ℓ := fun x => ellZ c₀ Z x) ha0 hℓa hℓ12 hℓ1
  have hc := (hD.comp t₀ ha).exp
  -- `W'(ℓ)/P > 0` near `t₀`
  have hℓc : ContinuousAt (fun t => ellZ c₀ Z (a t)) t₀ :=
    (hℓa.continuousAt).comp (f := a) ha.continuousAt
  have hpos : ∀ᶠ t in 𝓝 t₀, 0 < Wd (a t) (ellZ c₀ Z (a t)) / Pstar (a t) := by
    filter_upwards [ha.continuousAt.tendsto.eventually (lt_mem_nhds ha0),
      hℓc.tendsto.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < ellZ c₀ Z (a t₀)))] with t h1 h2
    rw [Wd_eq_jPow, Pstar_eq_jPow]
    have := jPow_pos 0 (a t * ellZ c₀ Z (a t) ^ 2)
    have := jPow_pos 0 (a t)
    positivity
  have hf : HasDerivAt (fun t => Wd (a t) (ellZ c₀ Z (a t)) / Pstar (a t))
      (Wd (a t₀) (ellZ c₀ Z (a t₀)) / Pstar (a t₀) * (D * a')) t₀ := by
    have h1 := hc.congr_of_eventuallyEq (f₁ := fun t => Wd (a t) (ellZ c₀ Z (a t)) / Pstar (a t))
      (by filter_upwards [hpos] with t ht; exact (exp_log ht).symm)
    rwa [Function.comp_apply, exp_log hpos.self_of_nhds] at h1
  refine ⟨_, hf.sub_const 1, ?_⟩
  -- the bounds
  set f₀ := Wd (a t₀) (ellZ c₀ Z (a t₀)) / Pstar (a t₀) with hf₀
  have hf0 : 0 < f₀ := hpos.self_of_nhds
  have hlogℓ : |log (ellZ c₀ Z (a t₀))| ≤ 7 / 10 := by
    have h1 : log (ellZ c₀ Z (a t₀)) ≤ 0 := log_nonpos (by linarith) hℓ1
    have h2 : log (1 / 2) ≤ log (ellZ c₀ Z (a t₀)) := log_le_log (by norm_num) hℓ12
    rw [one_div, log_inv] at h2
    have := Real.log_two_lt_d9
    rw [abs_of_nonpos h1]; linarith
  have h1ℓ : 1 - ellZ c₀ Z (a t₀) ^ 2 ≤ 2 * ((Z + c₀) / Pstar (a t₀)) := by
    rw [hℓe]; nlinarith
  have h1ℓ0 : 0 ≤ 1 - ellZ c₀ Z (a t₀) ^ 2 := by nlinarith
  have haZ : a t₀ * ((Z + c₀) / Pstar (a t₀)) ≤ 7 / 270 := by
    rw [← mul_div_assoc, div_le_div_iff₀ hP0 (by norm_num)]; nlinarith
  have hlogf : |log f₀| ≤ 1 := by
    refine hlog.trans ?_
    have : a t₀ / 2 * (1 - ellZ c₀ Z (a t₀) ^ 2) ≤ a t₀ * ((Z + c₀) / Pstar (a t₀)) := by
      nlinarith
    linarith
  have hf3 : f₀ ≤ 3 := by
    have h1 : f₀ = exp (log f₀) := (exp_log hf0).symm
    have h2 : exp (log f₀) ≤ exp 1 := exp_le_exp.mpr ((le_abs_self _).trans hlogf)
    have h3 := Real.exp_one_lt_d9
    linarith
  have hℓa' : |ℓa| ≤ (Z + c₀) / Pstar (a t₀) := by rw [le_div_iff₀ hP0]; exact hℓab
  have hDb' : |D| ≤ 2 * a t₀ * ((Z + c₀) / Pstar (a t₀)) := by
    refine hDb.trans ?_
    have k1 : 2 * |ℓa| + a t₀ * |ℓa| ≤ (2 + a t₀) * ((Z + c₀) / Pstar (a t₀)) := by
      have := mul_le_mul_of_nonneg_left hℓa' (by linarith : (0 : ℝ) ≤ 2 + a t₀)
      linarith
    have k2 : (a t₀ / 4 + 1 / 2) * (1 - ellZ c₀ Z (a t₀) ^ 2) ≤
        (a t₀ / 4 + 1 / 2) * (2 * ((Z + c₀) / Pstar (a t₀))) :=
      mul_le_mul_of_nonneg_left h1ℓ (by positivity)
    nlinarith
  rw [abs_mul, abs_mul, abs_of_pos hf0]
  calc f₀ * (|D| * |a'|) ≤ 3 * (2 * a t₀ * ((Z + c₀) / Pstar (a t₀)) * |a'|) :=
        mul_le_mul hf3 (mul_le_mul_of_nonneg_right hDb' (abs_nonneg _)) (by positivity)
          (by norm_num)
    _ = 6 * a t₀ * (Z + c₀) / Pstar (a t₀) * |a'| := by ring


/-- The arithmetic of `∂(hψ(ℓ)/P)`. -/
lemma hpsi_alg {h ψ P z' Dψ Pa a' : ℝ} (hh : 0 ≤ h) (hψ : 0 ≤ ψ) (hP : 0 < P) :
    |((z' * ψ + h * Dψ) * P - h * ψ * (Pa * a')) / P ^ 2| ≤
      |z'| * ψ / P + h * |Dψ| / P + h * ψ * (|Pa| * |a'|) / P ^ 2 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < P ^ 2)]
  have t1 := abs_sub ((z' * ψ + h * Dψ) * P) (h * ψ * (Pa * a'))
  have t2 := abs_add_le (z' * ψ) (h * Dψ)
  have e1 : |(z' * ψ + h * Dψ) * P| = |z' * ψ + h * Dψ| * P := by rw [abs_mul, abs_of_pos hP]
  have e2 : |h * ψ * (Pa * a')| = h * ψ * (|Pa| * |a'|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hψ]
  have e3 : |z' * ψ| = |z'| * ψ := by rw [abs_mul, abs_of_nonneg hψ]
  have e4 : |h * Dψ| = h * |Dψ| := by rw [abs_mul, abs_of_nonneg hh]
  have e5 : |z'| * ψ / P + h * |Dψ| / P + h * ψ * (|Pa| * |a'|) / P ^ 2 =
      ((|z'| * ψ + h * |Dψ|) * P + h * ψ * (|Pa| * |a'|)) / P ^ 2 := by field_simp
  rw [e5, div_le_div_iff_of_pos_right (by positivity)]
  have k : |z' * ψ + h * Dψ| * P ≤ (|z'| * ψ + h * |Dψ|) * P :=
    mul_le_mul_of_nonneg_right (by rw [← e3, ← e4]; exact t2) hP.le
  linarith

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The edge errors along curves** (`coldregv3:edge-az`, `coldregv3:edge-other`, derivative
parts): for class solutions along a curve `t ↦ (a, z, θ, β)` in the regime (cut `Z` fixed,
`|∂μ| ≤ 2μ(|a'| + |z'|)`), the exact edge errors `e₁ = log(U(ℓ)/(k_ξh/P))`,
`e₂ = h(-U'(ℓ)/U(ℓ))/P - 1`, `e₃ = w'(ℓ)/P - 1` are differentiable, with derivatives at most
`1400(ah/P)(|a'| + |z'|) + 1300(h + β)qT`, `T = 13100a|a'| + 80a|z'| + 4|θ'| + |β'|/β`. -/
theorem cold_edge_curve (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ Z : ℝ, ∀ {a z θ β : ℝ → ℝ}
      {t₀ a' z' θ' β' μ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ → HasDerivAt β β' t₀ →
      HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀ →
      |μ'| ≤ 2 * muK K ν c₀ (a t₀) (z t₀) * (|a'| + |z'|) →
      A < a t₀ → (∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) → 64 < z t₀ + Z → 0 ≤ Z + c₀ → Z + c₀ < 7 * a t₀ →
      0 < β t₀ → 20000 * (1 + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) < 1 →
      ∀ U U' w w' : ℝ → ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ Z (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) →
      (∃ D₁ : ℝ, HasDerivAt (fun t => log (U t (ellZ c₀ Z (a t)) /
          (-UKc' K K' ν c₀ (a t) (z t) (xiM c₀ (a t) (z t)) * (z t + Z) / Pstar (a t)))) D₁ t₀ ∧
        |D₁| ≤ 1400 * a t₀ * (z t₀ + Z) / Pstar (a t₀) * (|a'| + |z'|) +
          1300 * ((z t₀ + Z) + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) ∧
      (∃ D₂ : ℝ, HasDerivAt (fun t => (z t + Z) * (-U' t (ellZ c₀ Z (a t)) /
          U t (ellZ c₀ Z (a t))) / Pstar (a t) - 1) D₂ t₀ ∧
        |D₂| ≤ 1400 * a t₀ * (z t₀ + Z) / Pstar (a t₀) * (|a'| + |z'|) +
          1300 * ((z t₀ + Z) + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) ∧
      (∃ D₃ : ℝ, HasDerivAt (fun t => w' t (ellZ c₀ Z (a t)) / Pstar (a t) - 1) D₃ t₀ ∧
        |D₃| ≤ 1400 * a t₀ * (z t₀ + Z) / Pstar (a t₀) * (|a'| + |z'|) +
          1300 * ((z t₀ + Z) + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
            (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀)) := by
  obtain ⟨A₁, hA₁, hcc⟩ := cold_corrections_curve hF hY
  refine ⟨max A₁ 401, le_max_of_le_left hA₁, ?_⟩
  intro ν hν c₀ Z a z θ β t₀ a' z' θ' β' μ' ha hz hθ hβd hμ hμ' hA hz0 hh0 hZ0 hZ1 hβ0 hq
    U U' w w' hcl
  have hA1 : A₁ < a t₀ := lt_of_le_of_lt (le_max_left _ _) hA
  have ha401 : 401 < a t₀ := lt_of_le_of_lt (le_max_right _ _) hA
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large (by linarith : (400 : ℝ) ≤ a t₀)
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) := ⟨_, rfl⟩
  rw [← hq₀] at hq ⊢
  have hq0 : 0 < q₀ := by rw [hq₀]; positivity
  have he1 : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := exp_pos 1
  -- the corrections
  obtain ⟨hcx, ⟨Dψ, hψd, hψb⟩, ⟨DI, hId, hIb⟩, -⟩ :=
    hcc ν hν c₀ Z ha hz hθ hβd hμ hA1 hz0 hh0 hZ0 hZ1 hβ0 (by rw [← hq₀]; exact hq) U U' w w' hcl
  rw [← hq₀] at hψb hIb
  obtain ⟨Dχ, -, hχd, -, hχb, -⟩ := hcx 1 ⟨zero_le_one, le_rfl⟩
  rw [← hq₀] at hχb
  simp only [mul_one] at hχd
  -- the Kummer edge errors
  obtain ⟨D₁k, D₂k, hD₁, hb₁, hD₂, hb₂⟩ :=
    kummer_edge_deriv_curve hF hν ha hz hμ hμ' ha401 hz0 hh0 hZ0 hZ1
  obtain ⟨D₃k, hD₃, hb₃⟩ := e3_deriv_curve (c₀ := c₀) (Z := Z) ha (by linarith) hZ0 hZ1.le
  -- the regime near `t₀`
  have hac : ContinuousAt a t₀ := ha.continuousAt
  have hzc : ContinuousAt z t₀ := hz.continuousAt
  have hθc : ContinuousAt θ t₀ := hθ.continuousAt
  have hβc : ContinuousAt β t₀ := hβd.continuousAt
  have hPc0 : ContinuousAt Pstar (a t₀) := (hasDerivAt_Pstar ha0).continuousAt
  have ev_a : ∀ᶠ t in 𝓝 t₀, 400 ≤ a t :=
    (hac.tendsto.eventually (lt_mem_nhds (by linarith : (400 : ℝ) < a t₀))).mono fun t h => h.le
  have ev_z : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := by
    exact hz0
  have ev_h : ∀ᶠ t in 𝓝 t₀, 64 ≤ z t + Z := by
    have : ContinuousAt (fun t => z t + Z) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hh0)).mono fun t h => h.le
  have ev_Z : ∀ᶠ t in 𝓝 t₀, Z + c₀ ≤ 7 * a t := by
    have : ContinuousAt (fun t => 7 * a t) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hZ1)).mono fun t h => h.le
  have ev_β : ∀ᶠ t in 𝓝 t₀, 0 < β t := hβc.tendsto.eventually (lt_mem_nhds hβ0)
  have hβq : 0 < β t₀ * q₀ := mul_pos hβ0 hq0
  have hq1 : 20000 * q₀ < 1 := by nlinarith
  have hq2 : 20000 * (β t₀ * q₀) < 1 := by nlinarith
  have hS1v : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) < 1 / 2 := by
    have e : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) = 144 * exp 1 * q₀ := by
      rw [hq₀, exp_add]; ring
    rw [e]; nlinarith
  have hS2v : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 < 1 / 2 := by
    have e : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 =
        432 * exp 1 * ν * (β t₀ * q₀) := by
      rw [hq₀, exp_add]; field_simp; norm_num
    rw [e]
    have : exp 1 * ν ≤ exp 1 := by nlinarith [hν.2]
    nlinarith
  have ev_S : ∀ᶠ t in 𝓝 t₀, 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
      27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2 := by
    have hden1 : ν * Pstar (a t₀) ^ 2 ≠ 0 := (mul_pos hν0 (pow_pos hP0 2)).ne'
    have hden2 : Pstar (a t₀) ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
    have c1 : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2)) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => ν * Pstar (a t) ^ 2) t₀) hden1
    have c2 : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => Pstar (a t) ^ 2) t₀) hden2
    filter_upwards [c1.tendsto.eventually (gt_mem_nhds hS1v),
      c2.tendsto.eventually (gt_mem_nhds hS2v)] with t h1 h2
    exact ⟨h1.le, h2.le⟩
  have ev_D : ∀ᶠ t in 𝓝 t₀, ColdData ν (a t) (muK K ν c₀ (a t) (z t)) (ellZ c₀ Z (a t))
      (Pstar (a t)) 16 (UKc K ν c₀ (a t) (z t)) (UKc' K K' ν c₀ (a t) (z t)) := by
    filter_upwards [ev_a, ev_h, ev_Z, ev_z] with t h1 h2 h3 h4
    exact (hF.coldDataH_regimeZ hν h1 h2 hZ0 h3 h4).1
  -- the edge values at `t₀`
  have hD₀ := ev_D.self_of_nhds
  have hcl₀ := hcl.self_of_nhds
  obtain ⟨-, hUb, -⟩ := ColdClass.regime_bounds hD₀ hβ0 hS1v.le hS2v.le hcl₀
  have hℓ0 : 0 < ellZ c₀ Z (a t₀) := hD₀.hℓ
  obtain ⟨-, -, -, hψle, hψge⟩ := hUb (ellZ c₀ Z (a t₀)) ⟨hℓ0.le, le_rfl⟩
  rw [kernelB_self] at hψle
  set ψ₀ := U' t₀ (ellZ c₀ Z (a t₀)) / U t₀ (ellZ c₀ Z (a t₀)) -
    UKc' K K' ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) /
      UKc K ν c₀ (a t₀) (z t₀) (ellZ c₀ Z (a t₀)) with hψ₀
  have hψ32 : ψ₀ ≤ 32 * exp 1 * Pstar (a t₀) * q₀ := by
    refine hψle.trans ?_
    have hP1 : 1 ≤ Pstar (a t₀) := by nlinarith
    have h0 : 1 / Pstar (a t₀) ^ 2 ≤ 1 / Pstar (a t₀) := by
      rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith only [hP1]
    have e2 : 2 / Pstar (a t₀) = 1 / Pstar (a t₀) + 1 / Pstar (a t₀) := by ring
    have h1 : 1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2 ≤ 2 / Pstar (a t₀) := by
      linarith only [h0, e2]
    have e : exp (θ t₀ + 1) * 16 / ν * (2 / Pstar (a t₀)) = 32 * exp 1 * Pstar (a t₀) * q₀ := by
      rw [hq₀, exp_add]; field_simp; try norm_num
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by have := hν0.le; positivity)
  -- abbreviations
  set T₀ := 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ with hT₀
  set h₀ := z t₀ + Z with hh₀
  have hT0 : 0 ≤ T₀ := by
    have := mul_nonneg ha0.le (abs_nonneg a'); have := mul_nonneg ha0.le (abs_nonneg z')
    have := div_nonneg (abs_nonneg β') hβ0.le; have := abs_nonneg θ'
    rw [hT₀]; linarith
  have haT : |a'| ≤ T₀ := by
    have := mul_nonneg ha0.le (abs_nonneg z'); have := div_nonneg (abs_nonneg β') hβ0.le
    have := abs_nonneg θ'
    have : |a'| ≤ a t₀ * |a'| := by nlinarith [abs_nonneg a']
    rw [hT₀]; nlinarith [abs_nonneg a']
  have hzT : |z'| ≤ T₀ := by
    have := mul_nonneg ha0.le (abs_nonneg a'); have := div_nonneg (abs_nonneg β') hβ0.le
    have := abs_nonneg θ'
    have : |z'| ≤ a t₀ * |z'| := by nlinarith [abs_nonneg z']
    rw [hT₀]; nlinarith [abs_nonneg z']
  have hh1 : 1 ≤ h₀ := by rw [hh₀]; linarith
  have hB0 : 0 ≤ 1400 * a t₀ * h₀ / Pstar (a t₀) * (|a'| + |z'|) := by
    have := abs_nonneg a'; have := abs_nonneg z'; positivity
  have hqT : 0 ≤ q₀ * T₀ := mul_nonneg hq0.le hT0
  refine ⟨?_, ?_, ?_⟩
  ------------------------------------------------------------------
  -- `e₁ = χ(ℓ) + e₁⁰`
  · refine ⟨_, (hχd.add hD₁).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [ev_D, ev_S, ev_β, hcl, ev_a, ev_z, ev_h] with t hDt hSt hβt hclt hat hzt hht
      obtain ⟨-, hUbt, -⟩ := ColdClass.regime_bounds hDt hβt hSt.1 hSt.2 hclt
      have hℓt : ellZ c₀ Z (a t) ∈ Icc 0 (ellZ c₀ Z (a t)) := ⟨hDt.hℓ.le, le_rfl⟩
      have hU := (hUbt _ hℓt).1
      have hK := hDt.pos _ hℓt
      obtain ⟨hk, -, -, -, -⟩ := edge_ivp_regime hF (T := 0) hν hat hzt le_rfl
        (by have := Pstar_pos (by linarith : (0 : ℝ) < a t); linarith)
      have hP : 0 < Pstar (a t) := Pstar_pos (by linarith)
      have hX : 0 < -UKc' K K' ν c₀ (a t) (z t) (xiM c₀ (a t) (z t)) * (z t + Z) / Pstar (a t) :=
        div_pos (mul_pos hk (by linarith)) hP
      show log (U t (ellZ c₀ Z (a t)) / _) = log (U t (ellZ c₀ Z (a t)) /
        UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t))) + log (UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) / _)
      rw [log_div hU.ne' hX.ne', log_div hU.ne' hK.ne', log_div hK.ne' hX.ne']
      ring
    · have e1 := abs_add_le Dχ D₁k
      have k1 : Dχ ≤ Dχ := le_rfl
      have k2 : 1200 * q₀ * T₀ ≤ 1300 * (h₀ + β t₀) * q₀ * T₀ := by
        have j : 1200 ≤ 1300 * (h₀ + β t₀) := by nlinarith
        have := mul_le_mul_of_nonneg_right j hqT
        linarith
      have hb1' : |D₁k| ≤ 1400 * a t₀ * h₀ / Pstar (a t₀) * (|a'| + |z'|) := hb₁
      linarith
  ------------------------------------------------------------------
  -- `e₂ = e₂⁰ - hψ(ℓ)/P`
  · have hPd : HasDerivAt (fun t => Pstar (a t))
        ((Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a') t₀ :=
      (hasDerivAt_Pstar ha0).comp t₀ ha
    have hhψ := ((hz.add_const Z).mul hψd).div hPd hP0.ne'
    refine ⟨_, (hD₂.sub hhψ).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_), ?_⟩
    · show (z t + Z) * (-U' t (ellZ c₀ Z (a t)) / U t (ellZ c₀ Z (a t))) / Pstar (a t) - 1 =
        ((z t + Z) * (-UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) /
          UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t))) / Pstar (a t) - 1) -
        (z t + Z) * (U' t (ellZ c₀ Z (a t)) / U t (ellZ c₀ Z (a t)) -
          UKc' K K' ν c₀ (a t) (z t) (ellZ c₀ Z (a t)) /
            UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t))) / Pstar (a t)
      ring
    · have hh0' : 0 ≤ h₀ := by linarith
      have k := hpsi_alg (z' := z') (Dψ := Dψ) (Pa := Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1)
        (a' := a') hh0' hψge hP0
      have hPa : |Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1| ≤ Pstar (a t₀) := by
        have h1 : 1 / (2 * a t₀) ≤ 1 / 8 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have h2 : 0 ≤ Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1 := by positivity
        rw [abs_of_nonneg h2]
        have h5 := mul_le_mul_of_nonneg_left h1 hP0.le
        nlinarith
      -- the three terms
      have k1 : |z'| * ψ₀ / Pstar (a t₀) ≤ 88 * q₀ * T₀ := by
        rw [div_le_iff₀ hP0]
        have j1 := mul_le_mul hzT hψ32 hψge hT0
        have j2 := mul_le_mul_of_nonneg_right he1.le
          (by positivity : (0 : ℝ) ≤ T₀ * Pstar (a t₀) * q₀)
        nlinarith
      have k2 : h₀ * |Dψ| / Pstar (a t₀) ≤ 320 * h₀ * q₀ * T₀ := by
        rw [div_le_iff₀ hP0]
        have := mul_le_mul_of_nonneg_left hψb hh0'
        nlinarith
      have k3 : h₀ * ψ₀ * (|Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1| * |a'|) /
          Pstar (a t₀) ^ 2 ≤ 88 * h₀ * q₀ * T₀ := by
        rw [div_le_iff₀ (by positivity)]
        have j1 := mul_le_mul hPa haT (abs_nonneg _) hP0.le
        have j2 := mul_le_mul hψ32 j1 (by positivity) (by positivity)
        have j3 := mul_le_mul_of_nonneg_left j2 hh0'
        have j4 := mul_le_mul_of_nonneg_right he1.le
          (by positivity : (0 : ℝ) ≤ h₀ * (Pstar (a t₀) * q₀ * (Pstar (a t₀) * T₀)))
        nlinarith
      have e1 := abs_sub D₂k (((z' * ψ₀ + h₀ * Dψ) * Pstar (a t₀) -
        h₀ * ψ₀ * ((Pstar (a t₀) * (1 / 2 + 1 / (2 * a t₀)) + 1) * a')) / Pstar (a t₀) ^ 2)
      have hb2' : |D₂k| ≤ 1400 * a t₀ * h₀ / Pstar (a t₀) * (|a'| + |z'|) := hb₂
      have k4 : 88 * q₀ * T₀ + 320 * h₀ * q₀ * T₀ + 88 * h₀ * q₀ * T₀ ≤
          1300 * (h₀ + β t₀) * q₀ * T₀ := by
        have j : 88 + 320 * h₀ + 88 * h₀ ≤ 1300 * (h₀ + β t₀) := by nlinarith
        have := mul_le_mul_of_nonneg_right j hqT
        linarith
      try simp only [Pi.mul_apply]
      try rw [← hψ₀]
      try rw [← hh₀]
      linarith
  ------------------------------------------------------------------
  -- `e₃ = e₃⁰ - I(ℓ)/P`
  · refine ⟨_, (hD₃.sub hId).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [ev_D, ev_S, ev_β, hcl] with t hDt hSt hβt hclt
      have hte := (ColdClass.temp_eq hDt hβt hSt.1 hSt.2 hclt) (ellZ c₀ Z (a t))
        ⟨hDt.hℓ.le, le_rfl⟩
      show w' t (ellZ c₀ Z (a t)) / Pstar (a t) - 1 =
        (Wd (a t) (ellZ c₀ Z (a t)) / Pstar (a t) - 1) -
          β t * innerI (a t) (fun s => exp (w t s) * U t s) (ellZ c₀ Z (a t)) / Pstar (a t)
      rw [hte.1]
      ring
    · have e1 := abs_sub D₃k DI
      have k1 : 6 * a t₀ * (Z + c₀) / Pstar (a t₀) * |a'| ≤
          1400 * a t₀ * h₀ / Pstar (a t₀) * (|a'| + |z'|) := by
        have hz1 := abs_le.mp hz0.self_of_nhds
        have hZh : Z + c₀ ≤ 2 * h₀ := by rw [hh₀]; linarith
        have j1 : 6 * a t₀ * (Z + c₀) / Pstar (a t₀) ≤ 1400 * a t₀ * h₀ / Pstar (a t₀) :=
          div_le_div_of_nonneg_right (by nlinarith) hP0.le
        have j2 : |a'| ≤ |a'| + |z'| := by linarith [abs_nonneg z']
        exact mul_le_mul j1 j2 (abs_nonneg _) (by positivity)
      have k2 : 800 * β t₀ * q₀ * T₀ ≤ 1300 * (h₀ + β t₀) * q₀ * T₀ := by
        have j : 800 * β t₀ ≤ 1300 * (h₀ + β t₀) := by nlinarith
        have := mul_le_mul_of_nonneg_right j hqT
        linarith
      linarith

end ColdFamily


/-! ### The localized centroid -/

/-- The weighted integral behind the centroid derivative: if `|f| ≤ Θe^{-d}(G + Hd)` on
`[0, 1]` and `∫₀^1 e^{c(1-x²)/2}e^{-d/2} ≤ B₀`, then `|∫₀^1 f| ≤ 2Θ(G + H)B₀`. -/
lemma centroid_int_bound {f d : ℝ → ℝ} {Θ c₁ B₀ H G : ℝ} (cf : ContinuousOn f (Icc 0 1))
    (cd : ContinuousOn d (Icc 0 1)) (hd : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ d x)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ Θ * exp (-d x) * (G + H * d x)) (hG : 0 ≤ G)
    (hH : 0 ≤ H) (hΘ : 0 ≤ Θ) (hc₁ : 0 ≤ c₁)
    (hK0 : ∫ x in (0 : ℝ)..1, exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2) ≤ B₀) :
    |∫ x in (0 : ℝ)..1, f x| ≤ 2 * Θ * (G + H) * B₀ := by
  have hk : ContinuousOn (fun x => exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2)) (Icc 0 1) :=
    ((by fun_prop : Continuous fun x : ℝ => exp (c₁ * (1 ^ 2 - x ^ 2) / 2)).continuousOn).mul
      (cd.neg.div_const 2).rexp
  calc |∫ x in (0 : ℝ)..1, f x| ≤
      ∫ x in (0 : ℝ)..1, 2 * Θ * (G + H) * (exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2)) := by
        apply abs_integral_le_of_abs_le zero_le_one cf (continuousOn_const.mul hk)
        intro x hx
        refine (hf x hx).trans ?_
        have hdx := hd x hx
        have h1 : G + H * d x ≤ (G + H) * (1 + d x) := by nlinarith
        have h2 := one_add_mul_exp_neg_le_half hdx
        have h3 : 1 ≤ exp (c₁ * (1 ^ 2 - x ^ 2) / 2) :=
          one_le_exp (div_nonneg (mul_nonneg hc₁ (by nlinarith [hx.1, hx.2])) (by norm_num))
        have h4 := exp_pos (-d x / 2)
        calc Θ * exp (-d x) * (G + H * d x) ≤ Θ * exp (-d x) * ((G + H) * (1 + d x)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = Θ * (G + H) * ((1 + d x) * exp (-d x)) := by ring
          _ ≤ Θ * (G + H) * (2 * exp (-d x / 2)) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ Θ * (G + H) * (2 * (exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith
          _ = 2 * Θ * (G + H) * (exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2)) := by ring
    _ = 2 * Θ * (G + H) * ∫ x in (0 : ℝ)..1,
          exp (c₁ * (1 ^ 2 - x ^ 2) / 2) * exp (-d x / 2) := intervalIntegral.integral_const_mul _ _
    _ ≤ 2 * Θ * (G + H) * B₀ := mul_le_mul_of_nonneg_left hK0 (by positivity)

/-- The arithmetic of the centroid derivative. -/
lemma centroid_final_alg {β β' ℓ ℓ' I DI W G A T : ℝ} (hβ : 0 < β) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hW : 0 ≤ W) (hI : |I| ≤ W) (hDI : |DI| ≤ W * (G + A))
    (hbr : |β'| / β + |ℓ'| + G + A ≤ 5 * T) :
    |β' * (ℓ * I) + β * (ℓ' * I + ℓ * DI)| ≤ 5 * W * β * T := by
  have t1 := abs_add_le (β' * (ℓ * I)) (β * (ℓ' * I + ℓ * DI))
  have t2 := abs_add_le (ℓ' * I) (ℓ * DI)
  rw [abs_mul, abs_mul, abs_of_nonneg hℓ0, abs_mul, abs_of_pos hβ] at t1
  rw [abs_mul, abs_mul, abs_of_nonneg hℓ0] at t2
  have k1 : |β'| * (ℓ * |I|) ≤ |β'| * W := by
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    calc ℓ * |I| ≤ 1 * W := mul_le_mul hℓ1 hI (abs_nonneg _) zero_le_one
      _ = W := one_mul W
  have k2 : |ℓ'| * |I| ≤ |ℓ'| * W := mul_le_mul_of_nonneg_left hI (abs_nonneg _)
  have k3 : ℓ * |DI| ≤ W * (G + A) := by
    calc ℓ * |DI| ≤ 1 * (W * (G + A)) :=
          mul_le_mul hℓ1 hDI (abs_nonneg _) zero_le_one
      _ = W * (G + A) := one_mul _
  have k4 : β * (|ℓ' * I| + |ℓ * DI|) ≤ β * (|ℓ'| * W + W * (G + A)) := by
    apply mul_le_mul_of_nonneg_left _ hβ.le
    rw [abs_mul, abs_mul, abs_of_nonneg hℓ0]; linarith
  have e : |β'| * W + β * (|ℓ'| * W + W * (G + A)) = W * β * (|β'| / β + |ℓ'| + G + A) := by
    field_simp
    ring
  have k5 := mul_le_mul_of_nonneg_left hbr (mul_nonneg hW hβ.le)
  have k6 : β * |ℓ' * I + ℓ * DI| ≤ β * (|ℓ' * I| + |ℓ * DI|) :=
    mul_le_mul_of_nonneg_left (abs_add_le _ _) hβ.le
  nlinarith

namespace ColdFamily

variable {K K' Y Y' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 8000000 in
/-- **The localized centroid along curves** (`coldregv3:centroid`, derivative part): for class
solutions along a curve `t ↦ (a, z, θ, β)` in the regime (cut `Z` fixed), the cold centroid
`G_cold = β∫₀^ℓ (ξ - 1)e^wU` is differentiable, with `|∂G_cold| ≤ 3500βPqT`,
`T = 13100a|a'| + 80a|z'| + 4|θ'| + |β'|/β` (so `≤ CH_pβPq` for `p = a, z, θ, D_β`). -/
theorem cold_centroid_curve (hF : ColdFamily K K') (hY : ColdVarFamily K Y Y') :
    ∃ A ≥ (400 : ℝ), ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ Z : ℝ, ∀ {a z θ β : ℝ → ℝ}
      {t₀ a' z' θ' β' μ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ → HasDerivAt β β' t₀ →
      HasDerivAt (fun t => muK K ν c₀ (a t) (z t)) μ' t₀ →
      A < a t₀ → (∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1) → 64 < z t₀ + Z → 0 ≤ Z + c₀ → Z + c₀ < 7 * a t₀ →
      0 < β t₀ → 20000 * (1 + β t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) < 1 →
      ∀ U U' w w' : ℝ → ℝ → ℝ, (∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
        (ellZ c₀ Z (a t)) (β t) (θ t) (U t) (U' t) (w t) (w' t)) →
      ∃ DG : ℝ, HasDerivAt (fun t => β t * ∫ ξ in (0 : ℝ)..ellZ c₀ Z (a t),
          (ξ - 1) * exp (w t ξ) * U t ξ) DG t₀ ∧
        |DG| ≤ 3500 * β t₀ * Pstar (a t₀) * (exp (θ t₀) / (ν * Pstar (a t₀) ^ 2)) *
          (13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀) := by
  obtain ⟨A₁, hA₁, hcc⟩ := cold_corrections_curve hF hY
  refine ⟨A₁, hA₁, ?_⟩
  intro ν hν c₀ Z a z θ β t₀ a' z' θ' β' μ' ha hz hθ hβd hμ hA hz0 hh0 hZ0 hZ1 hβ0 hq
    U U' w w' hcl
  have ha400 : 400 < a t₀ := lt_of_le_of_lt hA₁ hA
  have hν0 : 0 < ν := by linarith [hν.1]
  have ha0 : 0 < a t₀ := by linarith
  obtain ⟨hP270, -, -⟩ := Pstar_large ha400.le
  have hP0 : 0 < Pstar (a t₀) := by nlinarith
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = exp (θ t₀) / (ν * Pstar (a t₀) ^ 2) := ⟨_, rfl⟩
  obtain ⟨-, -, -, ⟨Dwf, Dlf, hWf, hLf, hDb⟩⟩ :=
    hcc ν hν c₀ Z ha hz hθ hβd hμ hA hz0 hh0 hZ0 hZ1 hβ0 hq U U' w w' hcl
  rw [← hq₀] at hq hDb ⊢
  have hq0 : 0 < q₀ := by rw [hq₀]; positivity
  have he1 : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hβq : 0 < β t₀ * q₀ := mul_pos hβ0 hq0
  have hq1 : 20000 * q₀ < 1 := by nlinarith
  have hq2 : 20000 * (β t₀ * q₀) < 1 := by nlinarith
  set T₀ := 13100 * a t₀ * |a'| + 80 * a t₀ * |z'| + 4 * |θ'| + |β'| / β t₀ with hT₀
  have haz := mul_nonneg ha0.le (abs_nonneg z')
  have haa := mul_nonneg ha0.le (abs_nonneg a')
  have hbb := div_nonneg (abs_nonneg β') hβ0.le
  have hθ0 := abs_nonneg θ'
  have hT0 : 0 ≤ T₀ := by rw [hT₀]; linarith
  -- the regime near `t₀`
  have hac : ContinuousAt a t₀ := ha.continuousAt
  have hzc : ContinuousAt z t₀ := hz.continuousAt
  have hθc : ContinuousAt θ t₀ := hθ.continuousAt
  have hβc : ContinuousAt β t₀ := hβd.continuousAt
  have hPc0 : ContinuousAt Pstar (a t₀) := (hasDerivAt_Pstar ha0).continuousAt
  have ev_a : ∀ᶠ t in 𝓝 t₀, 400 ≤ a t :=
    (hac.tendsto.eventually (lt_mem_nhds ha400)).mono fun t h => h.le
  have ev_z : ∀ᶠ t in 𝓝 t₀, |z t - c₀| ≤ 1 := by
    exact hz0
  have ev_h : ∀ᶠ t in 𝓝 t₀, 64 ≤ z t + Z := by
    have : ContinuousAt (fun t => z t + Z) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hh0)).mono fun t h => h.le
  have ev_Z : ∀ᶠ t in 𝓝 t₀, Z + c₀ ≤ 7 * a t := by
    have : ContinuousAt (fun t => 7 * a t) t₀ := by fun_prop
    exact (this.tendsto.eventually (lt_mem_nhds hZ1)).mono fun t h => h.le
  have ev_β : ∀ᶠ t in 𝓝 t₀, 0 < β t := hβc.tendsto.eventually (lt_mem_nhds hβ0)
  have ev_θ : ∀ᶠ t in 𝓝 t₀, θ t < θ t₀ + 1 := hθc.tendsto.eventually (gt_mem_nhds (by linarith))
  have hS1v : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) < 1 / 2 := by
    have e : 9 * exp (θ t₀ + 1) * 16 / (ν * Pstar (a t₀) ^ 2) = 144 * exp 1 * q₀ := by
      rw [hq₀, exp_add]; ring
    rw [e]; nlinarith
  have hS2v : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 < 1 / 2 := by
    have e : 27 * β t₀ * exp (θ t₀ + 1) * 16 / Pstar (a t₀) ^ 2 =
        432 * exp 1 * ν * (β t₀ * q₀) := by
      rw [hq₀, exp_add]; field_simp; norm_num
    rw [e]
    have : exp 1 * ν ≤ exp 1 := mul_le_of_le_one_right (exp_pos 1).le hν.2
    nlinarith
  have ev_S : ∀ᶠ t in 𝓝 t₀, 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2) ≤ 1 / 2 ∧
      27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2 ≤ 1 / 2 := by
    have hden1 : ν * Pstar (a t₀) ^ 2 ≠ 0 := (mul_pos hν0 (pow_pos hP0 2)).ne'
    have hden2 : Pstar (a t₀) ^ 2 ≠ 0 := (pow_pos hP0 2).ne'
    have c1 : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16 / (ν * Pstar (a t) ^ 2)) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 9 * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => ν * Pstar (a t) ^ 2) t₀) hden1
    have c2 : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16 / Pstar (a t) ^ 2) t₀ :=
      (by fun_prop : ContinuousAt (fun t => 27 * β t * exp (θ t + 1) * 16) t₀).div
        (by fun_prop : ContinuousAt (fun t => Pstar (a t) ^ 2) t₀) hden2
    filter_upwards [c1.tendsto.eventually (gt_mem_nhds hS1v),
      c2.tendsto.eventually (gt_mem_nhds hS2v)] with t h1 h2
    exact ⟨h1.le, h2.le⟩
  have ev_D : ∀ᶠ t in 𝓝 t₀, ColdData ν (a t) (muK K ν c₀ (a t) (z t)) (ellZ c₀ Z (a t))
      (Pstar (a t)) 16 (UKc K ν c₀ (a t) (z t)) (UKc' K K' ν c₀ (a t) (z t)) := by
    filter_upwards [ev_a, ev_h, ev_Z, ev_z] with t h1 h2 h3 h4
    exact (hF.coldDataH_regimeZ hν h1 h2 hZ0 h3 h4).1
  -- pointwise facts on the pulled-back class solutions near `t₀`
  have ev_pt : ∀ᶠ t in 𝓝 t₀, 0 < ellZ c₀ Z (a t) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      0 < U t (ellZ c₀ Z (a t) * x) ∧ U t (ellZ c₀ Z (a t) * x) ≤ 2 ∧
      w t (ellZ c₀ Z (a t) * x) ≤ θ t + 1 - pbD (ellZ c₀ Z (a t) ^ 2 * a t) x := by
    filter_upwards [ev_D, ev_S, ev_β, hcl] with t hDt hSt hβt hclt
    obtain ⟨-, hUbt, -⟩ := ColdClass.regime_bounds hDt hβt hSt.1 hSt.2 hclt
    refine ⟨hDt.hℓ, fun x hx => ?_⟩
    have hmem : ellZ c₀ Z (a t) * x ∈ Icc 0 (ellZ c₀ Z (a t)) :=
      ⟨mul_nonneg hDt.hℓ.le hx.1, by nlinarith [hx.2, hDt.hℓ]⟩
    obtain ⟨hU, -, hlog, -, -⟩ := hUbt _ hmem
    have hK := hDt.pos _ hmem
    have hK1 := hDt.le_one _ hmem
    refine ⟨hU, ?_, ?_⟩
    · have h4 : log (U t (ellZ c₀ Z (a t) * x) / UKc K ν c₀ (a t) (z t) (ellZ c₀ Z (a t) * x)) ≤
          log 2 := by
        have := Real.log_two_gt_d9
        linarith [hSt.1]
      rw [Real.log_le_log_iff (div_pos hU hK) two_pos, div_le_iff₀ hK] at h4
      nlinarith
    · have h1 := (hclt.cls _ hmem).2
      rw [depth_scale hDt.hℓ, ← pbD_eq_depth, mul_comm (a t)] at h1
      linarith
  -- the uniform derivative of the integrand
  obtain ⟨ℓ', hℓd, hℓ'b⟩ := hasDerivAt_ellZ (c₀ := c₀) (Z := Z) ha (by linarith) hZ0
  have hℓ'7 : |ℓ'| * Pstar (a t₀) ≤ 7 * a t₀ * |a'| :=
    hℓ'b.trans (mul_le_mul_of_nonneg_right hZ1.le (abs_nonneg _))
  have hs4 : |ℓ'| ≤ |a'| / 4 := by
    have h1 : 28 * a t₀ ≤ Pstar (a t₀) := by nlinarith only [hP270, ha400]
    have h2 : |a'| * (28 * a t₀) ≤ |a'| * Pstar (a t₀) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    by_contra h
    push Not at h
    have h3 : |a'| / 4 * Pstar (a t₀) < |ℓ'| * Pstar (a t₀) := mul_lt_mul_of_pos_right h hP0
    linarith only [h2, h3, hℓ'7]
  have hD₀ := ev_D.self_of_nhds
  have hℓ0 : 0 < ellZ c₀ Z (a t₀) := hD₀.hℓ
  have hℓ1 : ellZ c₀ Z (a t₀) ≤ 1 := hD₀.hℓ1
  have hc10 : 0 < ellZ c₀ Z (a t₀) ^ 2 * a t₀ := mul_pos (pow_pos hℓ0 2) ha0
  set Dmax := pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) 0 with hDmax
  have hdle : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x ∧
      pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x ≤ Dmax := by
    intro x hx
    rw [hDmax, pbD_eq_depth, pbD_eq_depth]
    exact ⟨depth_nonneg hc10.le hx, depth_anti hc10.le le_rfl hx.1⟩
  have hD0 : 0 ≤ Dmax := (hdle 0 ⟨le_rfl, zero_le_one⟩).1
  set E₂ := 2400 * β t₀ * q₀ * T₀ with hE₂
  set E₁ := 1200 * q₀ * T₀ with hE₁
  set KL := 1300 * a t₀ * |a'| + 8 * a t₀ * |z'| with hKL
  have hE₂0 : 0 ≤ E₂ := by rw [hE₂]; positivity
  have hE₁0 : 0 ≤ E₁ := by rw [hE₁]; positivity
  have hKL0 : 0 ≤ KL := by rw [hKL]; linarith
  set Asum := |θ'| + E₂ + 2 * |a'| * Dmax + KL + E₁ with hAsum
  have hAsum0 : 0 ≤ Asum := by rw [hAsum]; have := abs_nonneg a'; positivity
  have hsumb : ∀ x ∈ Icc (0 : ℝ) 1, |Dwf x + Dlf x| ≤ Asum := by
    intro x hx
    obtain ⟨h1, h2⟩ := hDb x hx
    have h3 := abs_add_le (Dwf x) (Dlf x)
    have h4 : 2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x ≤ 2 * |a'| * Dmax :=
      mul_le_mul_of_nonneg_left (hdle x hx).2 (by positivity)
    rw [hAsum]; linarith
  set M := θ t₀ + 2 + log 2 with hM
  have hsum := hWf.add hLf
  have hsumM : ∀ᶠ t in 𝓝 t₀, ∀ x ∈ Icc (0 : ℝ) 1,
      w t (ellZ c₀ Z (a t) * x) + log (U t (ellZ c₀ Z (a t) * x)) ≤ M := by
    filter_upwards [ev_pt, ev_θ, ev_D] with t ⟨hℓt, hpt⟩ hθt hDt x hx
    obtain ⟨hU, hU2, hw⟩ := hpt x hx
    have hd : 0 ≤ pbD (ellZ c₀ Z (a t) ^ 2 * a t) x := by
      rw [pbD_eq_depth]; exact depth_nonneg (mul_pos (pow_pos hℓt 2) hDt.ha).le hx
    have hlog : log (U t (ellZ c₀ Z (a t) * x)) ≤ log 2 := log_le_log hU hU2
    rw [hM]; linarith
  have hexp := hsum.expComp (M := M) (A := Asum + exp M) (by positivity) hsumM
    (fun x hx => (hsumb x hx).trans (by linarith [exp_pos M])) (by linarith)
  have hf1 := (UDeriv.mul_left hℓd (s := Icc (0 : ℝ) 1) (g := fun x : ℝ => x) (A := 1)
    (fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2)).sub
    (UDeriv.const (s := Icc (0 : ℝ) 1) (r₀ := t₀) (fun _ : ℝ => (1 : ℝ)))
  -- the bounds at `t₀`
  obtain ⟨hℓt₀, hpt₀⟩ := ev_pt.self_of_nhds
  have hfx : ∀ x ∈ Icc (0 : ℝ) 1, |ellZ c₀ Z (a t₀) * x - 1| ≤ 1 := by
    intro x hx
    rw [abs_le]; constructor <;> nlinarith [hx.1, hx.2]
  have hexpb : ∀ x ∈ Icc (0 : ℝ) 1, exp (w t₀ (ellZ c₀ Z (a t₀) * x) +
      log (U t₀ (ellZ c₀ Z (a t₀) * x))) ≤ exp M := fun x hx =>
    exp_le_exp.mpr (hsumM.self_of_nhds x hx)
  set B := 1 + |ℓ'| + exp M + exp M * Asum with hB
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hprod := hf1.mul hexp hB0
    (fun x hx => (hfx x hx).trans (by
      rw [hB]; have := abs_nonneg ℓ'; have := exp_pos M
      have := mul_nonneg (exp_pos M).le hAsum0; linarith))
    (fun x hx => by
      simp only [sub_zero]
      rw [abs_mul, abs_of_nonneg hx.1]
      have := mul_le_of_le_one_right (abs_nonneg ℓ') hx.2
      rw [hB]; have := exp_pos M; nlinarith [mul_nonneg (exp_pos M).le hAsum0])
    (fun x hx => by
      rw [abs_of_pos (exp_pos _)]
      refine (hexpb x hx).trans ?_
      rw [hB]; nlinarith [mul_nonneg (exp_pos M).le hAsum0, abs_nonneg ℓ'])
    (fun x hx => by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have := mul_le_mul (hexpb x hx) (hsumb x hx) (abs_nonneg _) (exp_pos M).le
      rw [hB]; nlinarith [abs_nonneg ℓ', exp_pos M])
  -- continuity of the integrand near `t₀`
  have hFc : ∀ᶠ t in 𝓝 t₀, ContinuousOn (fun x => (ellZ c₀ Z (a t) * x - 1) *
      exp (w t (ellZ c₀ Z (a t) * x) + log (U t (ellZ c₀ Z (a t) * x)))) (Icc 0 1) := by
    filter_upwards [ev_pt, hcl] with t ⟨hℓt, hpt⟩ hclt
    have hmap : MapsTo (fun x => ellZ c₀ Z (a t) * x) (Icc (0 : ℝ) 1) (Icc 0 (ellZ c₀ Z (a t))) :=
      fun x hx => ⟨mul_nonneg hℓt.le hx.1, by nlinarith [hx.2]⟩
    have cw : ContinuousOn (w t) (Icc 0 (ellZ c₀ Z (a t))) :=
      fun ξ hξ => ((hclt.ode ξ hξ).2.2.1).continuousAt.continuousWithinAt
    have cU : ContinuousOn (U t) (Icc 0 (ellZ c₀ Z (a t))) :=
      fun ξ hξ => ((hclt.ode ξ hξ).1).continuousAt.continuousWithinAt
    have hlin : ContinuousOn (fun x : ℝ => ellZ c₀ Z (a t) * x) (Icc 0 1) :=
      (continuous_const.mul continuous_id).continuousOn
    have cw' := cw.comp hlin hmap
    have cU' := cU.comp hlin hmap
    have cl : ContinuousOn (fun x => log (U t (ellZ c₀ Z (a t) * x))) (Icc 0 1) :=
      cU'.log fun x hx => (hpt x hx).1.ne'
    exact ((hlin.sub continuousOn_const)).mul (cw'.add cl).rexp
  have hint := UDeriv.integral zero_le_one hprod hFc (hprod.continuousOn hFc)
  have hId := hint.hasDerivAt (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
  have hG := hβd.mul (hℓd.mul hId)
  refine ⟨_, hG.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [ev_pt] with t ⟨hℓt, hpt⟩
    show β t * ∫ ξ in (0 : ℝ)..ellZ c₀ Z (a t), (ξ - 1) * exp (w t ξ) * U t ξ =
      β t * (ellZ c₀ Z (a t) * ∫ x in (0 : ℝ)..1, (ellZ c₀ Z (a t) * x - 1) *
        exp (w t (ellZ c₀ Z (a t) * x) + log (U t (ellZ c₀ Z (a t) * x))))
    congr 1
    have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun ξ => (ξ - 1) * exp (w t ξ) * U t ξ) hℓt.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at h
    have h' : (∫ ξ in (0 : ℝ)..ellZ c₀ Z (a t), (ξ - 1) * exp (w t ξ) * U t ξ) =
        ellZ c₀ Z (a t) * ∫ x in (0 : ℝ)..1, (ellZ c₀ Z (a t) * x - 1) *
          exp (w t (ellZ c₀ Z (a t) * x)) * U t (ellZ c₀ Z (a t) * x) := by
      rw [h, ← mul_assoc, mul_inv_cancel₀ hℓt.ne', one_mul]
    rw [h']
    refine congrArg (fun I => ellZ c₀ Z (a t) * I) (intervalIntegral.integral_congr fun x hx => ?_)
    rw [uIcc_of_le zero_le_one] at hx
    rw [exp_add, exp_log (hpt x hx).1]
    ring
  · -- the bound
    have hDH₀ := hF.coldDataH_regimeZ hν ha400.le hh0.le hZ0 hZ1.le hz0.self_of_nhds
    obtain ⟨-, hK0', -, -, -, -, -, -⟩ := pb_kernels hν0 hℓ0 hℓ1 hP0 hDH₀.2.1 hDH₀.2.2
    have hK01 := hK0' 1 ⟨zero_le_one, le_rfl⟩
    rw [mul_one, kernelB_self] at hK01
    have cd : ContinuousOn (fun x => pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) (Icc 0 1) := by
      have : (fun x => pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) =
          depth (ellZ c₀ Z (a t₀) ^ 2 * a t₀) 1 := funext (pbD_eq_depth _)
      rw [this]; exact (continuous_depth _ _).continuousOn
    have hEb : ∀ x ∈ Icc (0 : ℝ) 1, exp (w t₀ (ellZ c₀ Z (a t₀) * x) +
        log (U t₀ (ellZ c₀ Z (a t₀) * x))) ≤
        2 * exp (θ t₀ + 1) * exp (-pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) := by
      intro x hx
      obtain ⟨hU, hU2, hw⟩ := hpt₀ x hx
      rw [exp_add, exp_log hU]
      have h1 : exp (w t₀ (ellZ c₀ Z (a t₀) * x)) ≤
          exp (θ t₀ + 1) * exp (-pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      have := exp_pos (w t₀ (ellZ c₀ Z (a t₀) * x))
      nlinarith [exp_pos (θ t₀ + 1), exp_pos (-pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x)]
    have hΘ0 : 0 ≤ 2 * exp (θ t₀ + 1) := by positivity
    -- `|I₀| ≤ 4e^{θ+1}B₀`
    have hI0 := centroid_int_bound (G := 1) (H := 0) (hFc.self_of_nhds) cd
      (fun x hx => (hdle x hx).1) (fun x hx => by
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have := mul_le_mul (hfx x hx) (hEb x hx) (exp_pos _).le zero_le_one
        linarith) zero_le_one le_rfl hΘ0 hc10.le hK01
    -- `|DI| ≤ 4e^{θ+1}(G + 2|a'|)B₀`
    set Gc := |ℓ'| + |θ'| + E₂ + KL + E₁ with hGc
    have hGc0 : 0 ≤ Gc := by rw [hGc]; positivity
    have hDI := centroid_int_bound (G := Gc) (H := 2 * |a'|) (hprod.continuousOn hFc) cd
      (fun x hx => (hdle x hx).1) (fun x hx => by
        obtain ⟨b1, b2⟩ := hDb x hx
        have hE := hEb x hx
        have hE0 := exp_pos (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x)))
        simp only [sub_zero]
        have t1 := abs_add_le ((ℓ' * x) * exp (w t₀ (ellZ c₀ Z (a t₀) * x) +
          log (U t₀ (ellZ c₀ Z (a t₀) * x)))) ((ellZ c₀ Z (a t₀) * x - 1) *
            (exp (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x))) *
              (Dwf x + Dlf x)))
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.1, abs_of_pos hE0] at t1
        have k1 : |ℓ'| * x ≤ |ℓ'| := mul_le_of_le_one_right (abs_nonneg _) hx.2
        have k2 := abs_add_le (Dwf x) (Dlf x)
        have k3 : |Dwf x + Dlf x| ≤ Gc - |ℓ'| + 2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x := by
          rw [hGc]; linarith
        have k4 : |ellZ c₀ Z (a t₀) * x - 1| * (exp (w t₀ (ellZ c₀ Z (a t₀) * x) +
            log (U t₀ (ellZ c₀ Z (a t₀) * x))) * |Dwf x + Dlf x|) ≤
            exp (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x))) *
              (Gc - |ℓ'| + 2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x) := by
          have j1 := mul_le_mul_of_nonneg_left k3 hE0.le
          have j2 : 0 ≤ exp (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x))) *
              |Dwf x + Dlf x| := by positivity
          have j3 := mul_le_of_le_one_left j2 (hfx x hx)
          linarith
        have k5 : |ℓ'| * x * exp (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x)))
            ≤ |ℓ'| * exp (w t₀ (ellZ c₀ Z (a t₀) * x) + log (U t₀ (ellZ c₀ Z (a t₀) * x))) :=
          mul_le_mul_of_nonneg_right k1 hE0.le
        have hd := (hdle x hx).1
        have k6 : 0 ≤ Gc + 2 * |a'| * pbD (ellZ c₀ Z (a t₀) ^ 2 * a t₀) x := by positivity
        have k7 := mul_le_mul_of_nonneg_right hE k6
        nlinarith) hGc0 (by positivity) hΘ0 hc10.le hK01
    -- the arithmetic
    have hB₀ : 16 / ellZ c₀ Z (a t₀) * (1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2) ≤
        64 / Pstar (a t₀) := by
      have hP1 : 1 ≤ Pstar (a t₀) := by nlinarith
      have h0 : 1 / Pstar (a t₀) ^ 2 ≤ 1 / Pstar (a t₀) := by
        rw [div_le_div_iff₀ (by positivity) hP0]; nlinarith only [hP1]
      have h1 : 16 / ellZ c₀ Z (a t₀) ≤ 32 := by
        rw [div_le_iff₀ hℓ0]; have := hD₀.hℓ1
        obtain ⟨-, -, hℓ12, -, -⟩ := xi_ell_facts (a := a t₀) (z := z t₀) ha400.le hz0.self_of_nhds hZ0 hZ1.le
        linarith
      have e : 64 / Pstar (a t₀) = 32 * (2 / Pstar (a t₀)) := by ring
      have e2 : 2 / Pstar (a t₀) = 1 / Pstar (a t₀) + 1 / Pstar (a t₀) := by ring
      rw [e]
      exact mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
    set B₀ := 16 / ellZ c₀ Z (a t₀) * (1 / Pstar (a t₀) + 1 / Pstar (a t₀) ^ 2) with hB₀d
    have hB00 : 0 ≤ B₀ := by rw [hB₀d]; positivity
    have hW : 2 * (2 * exp (θ t₀ + 1)) * B₀ ≤ 4 * exp 1 * (ν * Pstar (a t₀) * q₀) * 64 := by
      have e : exp (θ t₀ + 1) = exp 1 * (ν * Pstar (a t₀) * q₀) * Pstar (a t₀) := by
        rw [hq₀, exp_add]; field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hB₀ (by positivity :
        (0 : ℝ) ≤ 2 * (2 * (exp 1 * (ν * Pstar (a t₀) * q₀) * Pstar (a t₀))))
      have e2 : 2 * (2 * (exp 1 * (ν * Pstar (a t₀) * q₀) * Pstar (a t₀))) * (64 / Pstar (a t₀)) =
          4 * exp 1 * (ν * Pstar (a t₀) * q₀) * 64 := by field_simp; ring
      linarith
    set W := 2 * (2 * exp (θ t₀ + 1)) * B₀ with hWd
    have hW0 : 0 ≤ W := by rw [hWd]; positivity
    have hI0' : |∫ x in (0 : ℝ)..1, (ellZ c₀ Z (a t₀) * x - 1) * exp (w t₀ (ellZ c₀ Z (a t₀) * x) +
        log (U t₀ (ellZ c₀ Z (a t₀) * x)))| ≤ W := by
      have := hI0; rw [add_zero, mul_one] at this; exact this
    have hDI' := hDI
    -- `|β'|/β + |ℓ'| + G + 2|a'| ≤ 5T₀`
    have haT : |a'| ≤ T₀ := by
      have : |a'| ≤ a t₀ * |a'| := by nlinarith [abs_nonneg a']
      rw [hT₀]; linarith
    have hbr : |β'| / β t₀ + |ℓ'| + Gc + 2 * |a'| ≤ 5 * T₀ := by
      have hE₂' : E₂ ≤ T₀ / 8 := by
        rw [hE₂]; have := mul_le_mul_of_nonneg_right hq2.le hT0; nlinarith
      have hE₁' : E₁ ≤ T₀ / 16 := by
        rw [hE₁]; have := mul_le_mul_of_nonneg_right hq1.le hT0; nlinarith
      have hKL' : KL ≤ T₀ / 10 := by rw [hKL, hT₀]; linarith
      have hθ' : |θ'| ≤ T₀ / 4 := by rw [hT₀]; linarith
      have hβ' : |β'| / β t₀ ≤ T₀ := by rw [hT₀]; linarith
      rw [hGc]; linarith
    -- assembling
    have hDI'' := hDI.trans (le_of_eq (show _ = W * (Gc + 2 * |a'|) by rw [hWd]; ring))
    have key := centroid_final_alg hβ0 hℓ0.le hℓ1 hW0 hI0' hDI'' hbr
    refine key.trans ?_
    have hν1 : exp 1 * ν ≤ exp 1 := mul_le_of_le_one_right (exp_pos 1).le hν.2
    have hPq : 0 ≤ Pstar (a t₀) * q₀ := by positivity
    have j1 : 5 * W * β t₀ * T₀ ≤ 5 * (4 * exp 1 * (ν * Pstar (a t₀) * q₀) * 64) * β t₀ * T₀ := by
      have := mul_le_mul_of_nonneg_right hW (by positivity : (0 : ℝ) ≤ 5 * β t₀ * T₀)
      linarith
    have j2 : exp 1 * ν * (Pstar (a t₀) * q₀ * β t₀ * T₀) ≤ 2.72 * (Pstar (a t₀) * q₀ * β t₀ * T₀) := by
      have h0 : 0 ≤ Pstar (a t₀) * q₀ * β t₀ * T₀ := by positivity
      have := mul_le_mul_of_nonneg_right hν1 h0
      have := mul_le_mul_of_nonneg_right he1.le h0
      linarith
    nlinarith

end ColdFamily

end ThermoBlowup
