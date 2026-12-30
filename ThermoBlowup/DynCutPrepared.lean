/-
Copyright (c) 2026. All rights reserved.

# Lemma `fimiv7:cutprepared`: the cutoff residual is a prepared source, along the chart

* `cutresU_annulus_cubic`, `far_reference_fuel`, `fuel_grad_le_cubic`: the fuel component of the
  residual at one point is at most `M(1 + x)³`;
* `cutres_fuel_cubic_chart`: along the chart, `|𝓘_{cut,u}(x)| ≤ N(a)P²(1 + x)³` for `x ≥ Ξ`;
* `Xi_ge_scale`: `Ξ = R/λ` is larger than every power of `P`;
* **`fimiv7_cutprepared_chart`**, **`fimiv7_cutprepared_bundled`**: `‖𝓘_cut‖_𝒢 ≤ P^{−H'}` for every `H'`
  (paper lines 26523–26580).
-/
import ThermoBlowup.DynCutSmall
import ThermoBlowup.DynRawValues

open Real Set Filter Topology MeasureTheory
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-- The hot fuel gradient bound in the form `|u_x| ≤ 2n_f(1 + x)³`. -/
lemma fuel_grad_le_cubic {nf δ P Jf a x d : ℝ} (hnf : 0 ≤ nf) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hP : 1 ≤ P) (hJf : 0 ≤ Jf) (ha0 : 0 ≤ a) (haP : a ≤ P) (hx : 1 ≤ x)
    (h : |-(x * d)| ≤ nf * δ ^ 2 * P ^ (-Jf - 1) *
      (x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ))) :
    |d| ≤ 2 * nf * (1 + x) ^ 3 := by
  have hP0 : 0 < P := by linarith
  have hx0 : 0 < x := by linarith
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0 hδ
  have hPJ : P ^ (-Jf - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hPJ0 : 0 ≤ P ^ (-Jf - 1) := Real.rpow_nonneg hP0.le _
  have haP1 : a / P ≤ 1 := by rw [div_le_one hP0]; exact haP
  have h72 : x ^ (7 / 2 : ℝ) = x * x ^ (5 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = 1 + 5 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h52 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ 3 := by
    have h1 : x ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow hx0.le (by linarith) (by norm_num)
    have h2 : (1 + x) ^ (5 / 2 : ℝ) ≤ (1 + x) ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
    have h3 : (1 + x) ^ (3 : ℝ) = (1 + x) ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h1.trans (h2.trans h3.le)
  have h520 : 0 ≤ x ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
  have hsum : x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) ≤ x * (2 * (1 + x) ^ 3) := by
    rw [h72]
    have h1 : a / P * (x * x ^ (5 / 2 : ℝ)) ≤ 1 * (x * x ^ (5 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right haP1 (by positivity)
    have h2 : x ^ (5 / 2 : ℝ) ≤ x * x ^ (5 / 2 : ℝ) := le_mul_of_one_le_left h520 hx
    have h3 := mul_le_mul_of_nonneg_left h52 hx0.le
    linarith
  have h2 : nf * δ ^ 2 * P ^ (-Jf - 1) ≤ nf := by
    have h3 : δ ^ 2 * P ^ (-Jf - 1) ≤ 1 * 1 := mul_le_mul hδ2 hPJ hPJ0 (by norm_num)
    have := mul_le_mul_of_nonneg_left h3 hnf
    linarith
  have hs0 : 0 ≤ x ^ (5 / 2 : ℝ) + a / P * x ^ (7 / 2 : ℝ) := by positivity
  have h4 := (mul_le_mul_of_nonneg_right h2 hs0).trans (mul_le_mul_of_nonneg_left hsum hnf)
  rw [abs_neg, abs_mul, abs_of_pos hx0] at h
  have h5 : x * |d| ≤ x * (2 * nf * (1 + x) ^ 3) := by linarith
  exact le_of_mul_le_mul_left h5 hx0

/-- The fuel component of the far reference term is at most `100010(1 + x)³`. -/
lemma far_reference_fuel {c μ b e a P f FaU SdU x : ℝ} (hx : 2 ≤ x)
    (hc : |c| ≤ 1) (hb : |b| ≤ 1) (he0 : 0 ≤ e) (he : e ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ a / 4) (haP : a ≤ P) (hP : 1 ≤ P)
    (hf0 : 0 ≤ f) (hPf : P * f ≤ (1 + x) ^ (1 / 4 : ℝ)) (hFaU : |FaU| ≤ 5 * (P * f))
    (hSdU : |SdU| ≤ 100000 * (1 + x) ^ (5 / 4 : ℝ)) :
    |c * FaU + 2 * μ * b * f + (e * f - e * SdU)| ≤ 100010 * (1 + x) ^ 3 := by
  have h1x : (1 : ℝ) ≤ 1 + x := by linarith
  have h3e : (1 + x) ^ (3 : ℝ) = (1 + x) ^ 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h14 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ 3 := by
    rw [← h3e]; exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have h54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ 3 := by
    rw [← h3e]; exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
  have hf1 : f ≤ P * f := le_mul_of_one_le_left hf0 hP
  have hμf : μ * f ≤ P * f / 4 := by
    have h1 : μ * f ≤ a / 4 * f := mul_le_mul_of_nonneg_right hμ hf0
    have h2 : a / 4 * f ≤ P / 4 * f := mul_le_mul_of_nonneg_right (by linarith) hf0
    linarith
  have t1 : |c * FaU| ≤ 5 * (P * f) := by
    rw [abs_mul]
    have := mul_le_mul hc hFaU (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  have t2 : |2 * μ * b * f| ≤ 2 * (μ * f) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * μ), abs_of_nonneg hf0]
    have := mul_le_mul_of_nonneg_left hb (by positivity : (0 : ℝ) ≤ 2 * μ)
    have h3 := mul_le_mul_of_nonneg_right this hf0
    linarith
  have t3 : |e * f| ≤ f := by
    rw [abs_mul, abs_of_nonneg he0, abs_of_nonneg hf0]
    exact mul_le_of_le_one_left hf0 he
  have t4 : |e * SdU| ≤ 100000 * (1 + x) ^ (5 / 4 : ℝ) := by
    rw [abs_mul, abs_of_nonneg he0]
    exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hSdU
  have hsum : |c * FaU + 2 * μ * b * f + (e * f - e * SdU)| ≤
      |c * FaU| + |2 * μ * b * f| + (|e * f| + |e * SdU|) := by
    have h1 := abs_add_le (c * FaU + 2 * μ * b * f) (e * f - e * SdU)
    have h2 := abs_add_le (c * FaU) (2 * μ * b * f)
    have h3 := abs_sub (e * f) (e * SdU)
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- The fuel component of the cutoff residual at one point `x ≥ 1` of the annulus is at most
`M(1 + x)³`. -/
lemma cutresU_annulus_cubic {ν lam L θ ξ1 ξ2 zu zv dzu E f q1 q2 Φu x P S₁ S₂ Kf Kv Ku Cp Mu : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hlam0 : 0 ≤ lam) (hlamL : lam ≤ L)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hξ1 : |ξ1| ≤ S₁) (hξ2 : |ξ2| ≤ S₂) (hx : 1 ≤ x)
    (hKf : 0 ≤ Kf) (hKv : 0 ≤ Kv) (hCp : 0 ≤ Cp)
    (hu : |zu| ≤ Kf * x ^ 2) (hf0 : 0 ≤ f) (hf : f ≤ Kf * x ^ 2)
    (hF0 : 0 ≤ f + zu) (hF : f + zu ≤ Kf * x ^ 2)
    (hv2 : zv ≤ 2) (hv : |zv| ≤ Kv * (1 + x))
    (hdu : |dzu| ≤ Ku * (1 + x) ^ 3)
    (hE0 : 0 ≤ E) (hE : E ≤ 6 * P ^ 2)
    (hp1 : E * Real.exp (zv + q1) ≤ Cp * P ^ 2) (hp2 : E * Real.exp (θ * zv + q2) ≤ Cp * P ^ 2)
    (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2) (hΦu : |Φu| ≤ Mu * (1 + x) ^ 3) :
    |-(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) +
        (θ * (-(E * (f * (Real.exp zv - 1 - zv) + zu * (Real.exp zv - 1)))) -
          (-(E * (f * (Real.exp (θ * zv) - 1 - θ * zv) +
            θ * zu * (Real.exp (θ * zv) - 1))))) +
        θ * (-(E * (f + zu) * Real.exp zv * (Real.exp q1 - 1)) -
          -(E * (f + θ * zu) * Real.exp (θ * zv) * (Real.exp q2 - 1))) -
        (1 - θ) * Φu| ≤
      (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku + 12 * P ^ 2 * Kf * (18 + Kv) + Kf * Cp * P ^ 2 + Mu) *
        (1 + x) ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have h1x : 1 ≤ 1 + x := by linarith
  have hS₁ : 0 ≤ S₁ := le_trans (abs_nonneg _) hξ1
  have hS₂ : 0 ≤ S₂ := le_trans (abs_nonneg _) hξ2
  have hL0 : 0 ≤ L := le_trans hlam0 hlamL
  have hν0 : 0 < ν := by linarith
  have hx2 : x ^ 2 ≤ (1 + x) ^ 3 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
    have h2 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
    linarith
  have hx3 : x ^ 2 * (1 + x) ≤ (1 + x) ^ 3 := by
    have h1 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
    have h2 : x ^ 2 * (1 + x) ≤ (1 + x) ^ 2 * (1 + x) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have h3 : (1 + x) ^ 2 * (1 + x) = (1 + x) ^ 3 := by ring
    linarith
  have hlam2 : lam ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlam0 hlamL 2
  have hzu3 : |zu| ≤ Kf * (1 + x) ^ 3 := hu.trans (mul_le_mul_of_nonneg_left hx2 hKf)
  -- the commutator
  have hau : |ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)| ≤
      (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku) * (1 + x) ^ 3 := by
    have h1 : |lam ^ 2 * ξ2 * zu| ≤ L ^ 2 * S₂ * (Kf * (1 + x) ^ 3) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam)]
      exact mul_le_mul (mul_le_mul hlam2 hξ2 (abs_nonneg _) (sq_nonneg L)) hzu3 (abs_nonneg _)
        (mul_nonneg (sq_nonneg L) hS₂)
    have h2 : |2 * lam * ξ1 * dzu| ≤ 2 * L * S₁ * (Ku * (1 + x) ^ 3) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * lam)]
      exact mul_le_mul (mul_le_mul (by linarith) hξ1 (abs_nonneg _) (by positivity)) hdu
        (abs_nonneg _) (by positivity)
    have h3 := (abs_add_le (lam ^ 2 * ξ2 * zu) (2 * lam * ξ1 * dzu)).trans (add_le_add h1 h2)
    rw [abs_mul, abs_of_pos hν0]
    have := mul_le_mul hν2 h3 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  -- the exponential nonlinearity
  have hN : ∀ w u' : ℝ, w ≤ 2 → |w| ≤ |zv| → |u'| ≤ |zu| →
      |E * (f * (Real.exp w - 1 - w) + u' * (Real.exp w - 1))| ≤
        6 * P ^ 2 * Kf * (18 + Kv) * (1 + x) ^ 3 := by
    intro w u' hw2 hw hu'
    have e1 := exp_sub_one_sub_abs_le hw2
    have e2 := exp_sub_one_abs_le hw2
    have h1 : |f * (Real.exp w - 1 - w)| ≤ Kf * x ^ 2 * (9 + Kv * (1 + x)) := by
      rw [abs_mul, abs_of_nonneg hf0]
      exact mul_le_mul hf (e1.trans (by linarith)) (abs_nonneg _) (by positivity)
    have h2 : |u' * (Real.exp w - 1)| ≤ Kf * x ^ 2 * 9 := by
      rw [abs_mul]
      exact mul_le_mul (hu'.trans hu) e2 (abs_nonneg _) (by positivity)
    have h3 := (abs_add_le (f * (Real.exp w - 1 - w)) (u' * (Real.exp w - 1))).trans
      (add_le_add h1 h2)
    rw [abs_mul, abs_of_nonneg hE0]
    have h4 := mul_le_mul hE h3 (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 6 * P ^ 2)
    have h5 : Kf * x ^ 2 * (9 + Kv * (1 + x)) + Kf * x ^ 2 * 9 ≤
        Kf * (18 + Kv) * (1 + x) ^ 3 := by
      have e : Kf * x ^ 2 * (9 + Kv * (1 + x)) + Kf * x ^ 2 * 9 =
          Kf * (18 * x ^ 2 + Kv * (x ^ 2 * (1 + x))) := by ring
      rw [e]
      have h6 : 18 * x ^ 2 + Kv * (x ^ 2 * (1 + x)) ≤ 18 * (1 + x) ^ 3 + Kv * (1 + x) ^ 3 := by
        have := mul_le_mul_of_nonneg_left hx3 hKv
        linarith
      have := mul_le_mul_of_nonneg_left h6 hKf
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 6 * P ^ 2)
    linarith
  have hθv2 : θ * zv ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hv2 hθ0
    linarith
  have hθv : |θ * zv| ≤ |zv| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have hθu : |θ * zu| ≤ |zu| := by
    rw [abs_mul, abs_of_nonneg hθ0]
    exact mul_le_of_le_one_left (abs_nonneg _) hθ1
  have hN1 := hN zv zu hv2 le_rfl le_rfl
  have hN2 := hN (θ * zv) (θ * zu) hθv2 hθv hθu
  -- the law correction
  have hLaw : ∀ g w q : ℝ, 0 ≤ g → g ≤ Kf * x ^ 2 → 0 ≤ q →
      E * Real.exp (w + q) ≤ Cp * P ^ 2 →
      0 ≤ E * g * Real.exp w * (Real.exp q - 1) ∧
        E * g * Real.exp w * (Real.exp q - 1) ≤ Kf * Cp * P ^ 2 * (1 + x) ^ 3 := by
    intro g w q hg0 hg hq hp
    have hq1' : 0 ≤ Real.exp q - 1 := by linarith [Real.one_le_exp hq]
    have hw0 : 0 < Real.exp w := Real.exp_pos w
    refine ⟨mul_nonneg (mul_nonneg (mul_nonneg hE0 hg0) hw0.le) hq1', ?_⟩
    have h1 : Real.exp w * (Real.exp q - 1) ≤ Real.exp (w + q) := by
      rw [Real.exp_add]
      have : Real.exp w * (Real.exp q - 1) = Real.exp w * Real.exp q - Real.exp w := by ring
      linarith
    have h2 : E * g * Real.exp w * (Real.exp q - 1) =
        g * (E * (Real.exp w * (Real.exp q - 1))) := by ring
    rw [h2]
    have h3 : E * (Real.exp w * (Real.exp q - 1)) ≤ Cp * P ^ 2 :=
      (mul_le_mul_of_nonneg_left h1 hE0).trans hp
    have h4 : 0 ≤ E * (Real.exp w * (Real.exp q - 1)) :=
      mul_nonneg hE0 (mul_nonneg hw0.le hq1')
    have h5 := mul_le_mul hg h3 h4 (by positivity : (0 : ℝ) ≤ Kf * x ^ 2)
    have h6 : Kf * x ^ 2 * (Cp * P ^ 2) ≤ Kf * (1 + x) ^ 3 * (Cp * P ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hx2 hKf
    linarith
  have hg0 : 0 ≤ f + θ * zu := by
    have h1 := mul_nonneg (sub_nonneg.mpr hθ1) hf0
    have h2 := mul_nonneg hθ0 hF0
    linarith
  have hg1 : f + θ * zu ≤ Kf * x ^ 2 := by
    have h1 := mul_nonneg (sub_nonneg.mpr hθ1) (sub_nonneg.mpr hf)
    have h2 := mul_nonneg hθ0 (sub_nonneg.mpr hF)
    linarith
  obtain ⟨hL1a, hL1b⟩ := hLaw (f + zu) zv q1 hF0 hF hq1 hp1
  obtain ⟨hL2a, hL2b⟩ := hLaw (f + θ * zu) (θ * zv) q2 hg0 hg1 hq2 hp2
  -- names for the pieces
  obtain ⟨N1, hN1d⟩ : ∃ N1 : ℝ, N1 = E * (f * (Real.exp zv - 1 - zv) +
      zu * (Real.exp zv - 1)) := ⟨_, rfl⟩
  obtain ⟨N2, hN2d⟩ : ∃ N2 : ℝ, N2 = E * (f * (Real.exp (θ * zv) - 1 - θ * zv) +
      θ * zu * (Real.exp (θ * zv) - 1)) := ⟨_, rfl⟩
  obtain ⟨L1, hL1d⟩ : ∃ L1 : ℝ, L1 = E * (f + zu) * Real.exp zv * (Real.exp q1 - 1) :=
    ⟨_, rfl⟩
  obtain ⟨L2, hL2d⟩ : ∃ L2 : ℝ, L2 = E * (f + θ * zu) * Real.exp (θ * zv) *
      (Real.exp q2 - 1) := ⟨_, rfl⟩
  rw [← hN1d] at hN1
  rw [← hN2d] at hN2
  rw [← hL1d] at hL1a hL1b
  rw [← hL2d] at hL2a hL2b
  rw [← hN1d, ← hN2d, ← hL1d, ← hL2d]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 6 * P ^ 2 * Kf * (18 + Kv) * (1 + x) ^ 3 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Kf * Cp * P ^ 2 * (1 + x) ^ 3 := ⟨_, rfl⟩
  rw [← hn] at hN1 hN2
  rw [← hl] at hL1b hL2b
  have hθ1' : |1 - θ| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hU : |-(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
      θ * (-L1 - -L2) - (1 - θ) * Φu| ≤
      (L ^ 2 * S₂ * Kf + 2 * L * S₁ * Ku) * (1 + x) ^ 3 + 2 * n + l + Mu * (1 + x) ^ 3 := by
    have e : -(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
        θ * (-L1 - -L2) - (1 - θ) * Φu =
        -(ν * (lam ^ 2 * ξ2 * zu + 2 * lam * ξ1 * dzu)) + (θ * (-N1) - (-N2)) +
        (θ * L2 - θ * L1) - (1 - θ) * Φu := by ring
    rw [e]
    refine five_term_abs hau ?_ ?_ (mul_nonneg hθ0 hL2a) ?_ (mul_nonneg hθ0 hL1a) ?_ ?_
    · rw [abs_mul, abs_neg, abs_of_nonneg hθ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hN1
    · rw [abs_neg]; exact hN2
    · exact (mul_le_of_le_one_left hL2a hθ1).trans hL2b
    · exact (mul_le_of_le_one_left hL1a hθ1).trans hL1b
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1').trans hΦu
  refine hU.trans (le_of_eq ?_)
  rw [hn, hl]; ring

set_option maxHeartbeats 6400000 in
/-- **The fuel component of the cutoff residual along the chart**: under the hot hypotheses of Theorem
`cutresv6:small` (value comparisons on `[b_h, 4Ξ]`, initial derivative hypotheses),
`|𝓘_{cut,u}(s, x)| ≤ N(a)P²(1 + x)³` for `x ≥ Ξ`. On the annulus `Ξ ≤ x ≤ 2Ξ` the commutator is bounded
with the envelope of the hot fuel gradient (`m_1 = 5/2`), the nonlinear differences stay on the physical
branch, and beyond `2Ξ` only the reference term is left. -/
theorem cutres_fuel_cubic_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nhin Nfin : PosPoly)
    {R Cm Cst Jf Kh Kg : ℝ} (hR : 0 < R) (hCm : 0 ≤ Cm) (hCst : 0 < Cst) (hJf : 0 ≤ Jf)
    (hKh : 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) (hKg : Kh < Kg)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) :
    ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) * (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) * (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-Jf) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁, ∀ x, (y.state s).Xi ρ R ≤ x →
          |cutResPaperU ν ρ χ F T y s x| ≤
            N.eval ((y.state s).a ν) * (y.state s).P ν ^ 2 * (1 + x) ^ 3 := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKh127 : (127 : ℝ) ≤ Kh := by linarith
  have hKh66 : 66 + 20 * pExp ρ ≤ Kh := by linarith
  obtain ⟨Nt, Ntq, βt, hβt1, htemp⟩ := hottempgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin
    (R := R) (Kh := Kh) (Kg := Kg) (Cm := Cm) (CF := Cst) (J := Jf) (q := 0) hR hKh66 hKg hCm
    hCst.le hJf le_rfl
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := hot_potential_chart_cut hν1 hν2 hρ hKm hKmp M₀ Ng
    (Re := 4 * R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨Nf, βf, hβf1, hfuelg⟩ := hotfuelgradv5_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hCp0 hJf
  obtain ⟨βk, hβk1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * R) (Re := 4 * R) (Cst := Cst) (Cp := Cp) (J := Jf)
    hKh hKg (by positivity) (by linarith) hCst hJf 0
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR
    (Kc := 21) le_rfl (192 * Kg)
  obtain ⟨βe, hfarenv⟩ := ref_far_envelopes
  obtain ⟨βsm, hsmooth⟩ := refProfile_contDiff canonColdFamily
  obtain ⟨S₁, hS₁0, hSχ1⟩ := physCutoff_deriv_bounded hχ
  obtain ⟨hχ2c, S₂, hS₂0, hSχ2⟩ := physCutoff_deriv2_bounded hχ
  obtain ⟨Nres, hNres⟩ := cutres_envelope Nf Nt (R := R) (S₁ := S₁) (S₂ := S₂) (Cst := Cst)
    (Cm := Cm) (Cp := Cp) hR.le hS₁0 hS₂0 hCm
  obtain ⟨βc, hβc1, hscal⟩ := chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng
    (|βe| + |βsm|)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = |βt| + |βp| + |βf| + |βk| + |βb| + |βc| + 18 := ⟨_, rfl⟩
  have hs_t : βt ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βt), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_p : βp ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βp), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_f : βf ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βf), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_k : βk ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βk), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_b : βb ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βb), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_c : βc ≤ βstar := by
    rw [hβstar]; linarith [le_abs_self (βc), abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  have hs_18 : (18 : ℝ) ≤ βstar := by
    rw [hβstar]; linarith [abs_nonneg (βt), abs_nonneg (βp), abs_nonneg (βf), abs_nonneg (βk), abs_nonneg (βb), abs_nonneg (βc)]
  refine ⟨Nres, βstar, by linarith, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 htv hfv hhin1 hhin2 hfin
  have hΞe : ∀ t : ℝ, 4 * R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hΞe2 : ∀ t : ℝ, 2 * R / (y.state t).lam ρ = 2 * (y.state t).Xi ρ R :=
    fun t => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ (hs_b.trans hβs₀) hctx hH1
  have hscals := hscal F₀ T₀ F T τmax y s₀ s₁ (hs_c.trans hβs₀) hctx hH1
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ (hs_p.trans hβs₀) hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨Fc, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (htv t ht x hx).2
    have hδ1' : Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) ≤ 1 := hδ1
    have hΔpos' : 0 < deltaScale M₀ ρ ((y.state t).a ν) (y.β t) := hΔpos
    have h50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hδ0 : 0 ≤ Nδ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) :=
      mul_nonneg (Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  have hpot1 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * R / (y.state t).lam ρ),
      profEvalE ν (y.β t) x * Real.exp ((y.state t).rawZv ν ρ T x +
        lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) ≤
        Cp * (y.state t).P ν ^ 2 := by
    intro t ht x hx
    have h := (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) 1 zero_le_one
      le_rfl).2
    rw [one_mul] at h
    exact h
  have hfuelc := hfuelg F₀ T₀ F T τmax y s₀ s₁ (hs_f.trans hβs₀) hctx hH1
    (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
    (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  obtain ⟨-, -, -, -, -, heps, -, -, -, hrefs, -, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ (hs_k.trans hβs₀) hctx hH1
      (fun t ht x hx => hfv t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩) hpot1
      (fun x hx => hfin x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  -- a fixed time
  intro s hs
  obtain ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hD, hprof, hdpos⟩ := hbas s hs
  obtain ⟨hDβ, hβ18, hlog1, hh1, hb1, hc1, he0, hB7, hW4, halog, hPβa⟩ := hscals s hs
  have hβ0 : 0 < y.β s := by linarith
  have ha50 : (50000 : ℝ) ≤ (y.state s).a ν := Fc.cf.ha
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have ha0 : (0 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP8 : (10 : ℝ) ^ 8 ≤ (y.state s).P ν := Fc.cf.hPb
  have hP1 : (1 : ℝ) ≤ (y.state s).P ν := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hlogP : Real.log ((y.state s).P ν) ≤ (y.state s).a ν := Fc.cf.hlogP
  have hP4 : ((y.state s).a ν) ^ 4 / 384 ≤ (y.state s).P ν := Pstar_ge_pow4 (a := (y.state s).a ν) ha1
  have hbigK : 768 * ((21 : ℝ) + 1) ≤ (y.state s).a ν := Fc.hbigK
  have hKga : 192 * Kg ≤ (y.state s).a ν := hD
  obtain ⟨-, -, hg2, haP⟩ := cut_scalar_facts (Kc := 21) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
    (Real.log_nonneg hP1) (by norm_num) hbigK (by linarith) hKg.le hKga
  have hΔpos' : 0 < deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := hΔpos
  have hδ1' : Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) ≤ 1 := hδ1
  have hδ0 : 0 ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) := mul_nonneg (Nδ.eval_nonneg ha0) hΔpos'.le
  have hΞdef : (y.state s).Xi ρ R = R / (y.state s).lam ρ := rfl
  have hΞ4 : 4 ≤ (y.state s).Xi ρ R := by
    rw [hΞdef, le_div_iff₀ hlam0]; linarith
  obtain ⟨-, -, -, hbh1, hbhg⟩ := hfacts s hs
  have hbh1' : 1 ≤ cutPoint Kh ((y.state s).P ν) := hbh1
  have hbhg' : cutPoint Kh ((y.state s).P ν) ≤ cutPoint Kg ((y.state s).P ν) := hbhg
  have hKf0 : 0 ≤ 50 * Cst * ((y.state s).a ν) := by positivity
  have hKu0 : 0 ≤ 2 * Nf.eval ((y.state s).a ν) := mul_nonneg (by norm_num) (Nf.eval_nonneg ha0)
  have hβe : βe ≤ y.β s := by
    linarith [le_abs_self βe, abs_nonneg βsm]
  have hβsm : βsm ≤ y.β s := by
    linarith [le_abs_self βsm, abs_nonneg βe]
  obtain ⟨⟨hμ0, hμa, -, -, -⟩, hfar_pt⟩ := hfarenv (y.β s) hβe ν hνI
  -- the chart scalars
  have hεabs : |(y.state s).eps ν ρ| ≤ 1 := heps s hs
  have hεdef : (y.state s).eps ν ρ =
      (y.state s).speedE ν ρ + Real.exp (2 * y.h s) * refMu ν (y.β s) := rfl
  have he1 : (y.state s).speedE ν ρ ≤ 1 := by
    have h1 : 0 ≤ Real.exp (2 * y.h s) * refMu ν (y.β s) :=
      mul_nonneg (Real.exp_pos _).le hμ0.le
    have h2 := (abs_le.mp hεabs).2
    linarith
  have hμa' : refMu ν (y.β s) ≤ ((y.state s).a ν) / 4 := hμa
  -- the annulus
  have hfu : ∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ R),
      |Dyn.dilOp ((y.state s).rawZu ν ρ F) x| ≤ Nf.eval ((y.state s).a ν) * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf - 1) *
        (x ^ (5 / 2 : ℝ) + (y.state s).a ν / (y.state s).P ν * x ^ (7 / 2 : ℝ)) :=
    fun x hx => (hfuelc s hs x ⟨hx.1, hx.2.trans_eq (hΞe2 s).symm⟩).2.1
  have hann : ∀ x ∈ Icc ((y.state s).Xi ρ R) (2 * (y.state s).Xi ρ R),
      |(y.state s).rawZu ν ρ F x| ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧ 0 ≤ Dyn.profF ν (y.β s) x ∧
      Dyn.profF ν (y.β s) x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      0 ≤ Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ∧
      Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 ∧
      (y.state s).rawZv ν ρ T x ≤ 2 ∧ |(y.state s).rawZv ν ρ T x| ≤ (Cm + 2) * (1 + x) ∧
      |deriv ((y.state s).rawZu ν ρ F) x| ≤ 2 * Nf.eval ((y.state s).a ν) * (1 + x) ^ 3 ∧
      0 ≤ profEvalE ν (y.β s) x ∧ profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp ((y.state s).rawZv ν ρ T x + lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x)) ≤
        Cp * (y.state s).P ν ^ 2 ∧
      profEvalE ν (y.β s) x * Real.exp (χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x +
        lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x)) ≤ Cp * (y.state s).P ν ^ 2 ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) ∧
      0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x) := by
    intro x hx
    have hx4 : 4 ≤ x := hΞ4.trans hx.1
    have hx0 : 0 < x := by linarith
    have hx1 : 1 ≤ x := by linarith
    have hxh : cutPoint Kh ((y.state s).P ν) ≤ x := by linarith
    have hxg : cutPoint Kg ((y.state s).P ν) ≤ x := by linarith
    have hx4Ξ : x ≤ 4 * (y.state s).Xi ρ R := by linarith [hx.2]
    have hmem4 : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R) := ⟨hxh, hx4Ξ⟩
    have hmem4' : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * R / (y.state s).lam ρ) := ⟨hxh, hx4Ξ.trans_eq (hΞe s).symm⟩
    obtain ⟨hF0, hFb⟩ := hfv s hs x hmem4
    obtain ⟨hvlo, hvhi⟩ := htv s hs x hmem4
    have hv2x := hv2 s hs x hmem4
    have hpotθ := hpotc s hs x hmem4' hv2x
    have hQ0 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) := by
      have h := (hpotθ 0 le_rfl zero_le_one).1
      rwa [zero_mul, add_zero] at h
    have hQ1 : 0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x) := by
      have h := (hpotθ 1 zero_le_one le_rfl).1
      rwa [one_mul] at h
    obtain ⟨c0, c1⟩ := hχ.2.2.1 ((y.state s).lam ρ * x)
    obtain ⟨hQ2, hP2⟩ := hpotθ (χ ((y.state s).lam ρ * x)) c0 c1
    have e3 : 2 * (y.state s).Xi ρ R = 2 * R * (1 / (y.state s).lam ρ) := by
      rw [hΞdef]; ring
    obtain ⟨-, hf0, hfb, -, hE⟩ := hrefs s hs x hxg (hx.2.trans_eq e3)
    have hfb' : refF canonK canonK' ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := hfb.trans_eq (hbar s hs x hx0)
    have hE' : 1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x := hE
    have hbarsq : Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) ≤ 50 * Cst * ((y.state s).a ν) * x ^ 2 :=
      barrier_le_sq hCst.le ha0 hδ0 hδ1' hP1 hJf hQ0 hx0 hE' hxh
    have hf0' : 0 ≤ Dyn.profF ν (y.β s) x := hf0
    have hfb'' : Dyn.profF ν (y.β s) x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := hfb'
    have hsum : Dyn.profF ν (y.β s) x + (y.state s).rawZu ν ρ F x = (y.state s).fullFuel ν ρ F x := fullFuel_eq ν ρ F y s x
    have hZuabs : |(y.state s).rawZu ν ρ F x| ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x) := by
      rw [abs_le]
      constructor <;> linarith
    obtain ⟨-, hvabs⟩ := temp_value_abs hCm hδ0 hδ1' hbh1' hx0 hvlo hvhi
    have hdu : |deriv ((y.state s).rawZu ν ρ F) x| ≤ 2 * Nf.eval ((y.state s).a ν) * (1 + x) ^ 3 :=
      fuel_grad_le_cubic (Nf.eval_nonneg ha0) hδ0 hδ1' hP1 hJf ha0 haP hx1
        (hfu x ⟨hxg, hx.2⟩)
    obtain ⟨-, -, -, -, -, -, -, hE6⟩ := hfar_pt x (by linarith)
    have hE6' : profEvalE ν (y.β s) x ≤ 6 * (y.state s).P ν ^ 2 := by
      have h1 : 6 * (y.state s).P ν ^ 2 / x ^ 2 ≤ 6 * (y.state s).P ν ^ 2 :=
        div_le_self (by positivity) (one_le_pow₀ hx1)
      exact hE6.trans h1
    have hpot1x := hpot1 s hs x hmem4'
    exact ⟨hZuabs.trans hbarsq, hf0', hfb''.trans hbarsq, by rw [hsum]; exact hF0,
      by rw [hsum]; exact hFb.trans hbarsq, hv2x, hvabs, hdu, (Real.exp_pos _).le, hE6',
      hpot1x, hP2, hQ1, hQ2⟩
  -- the residual beyond `Ξ`
  intro x hx
  have hx4 : 4 ≤ x := hΞ4.trans hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  obtain ⟨hfpos, hPf, hFaU, -, ⟨fd, hfd, hfdb⟩, -, -, -⟩ := hfar_pt x (by linarith)
  have hSU : refSdotU ν (y.β s) x = y.β s * fd := by
    show y.β s * deriv (fun β' => Dyn.profF ν β' x) (y.β s) = _
    rw [hfd.deriv]
  have hfu3 : |y.cVel ν s * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * (y.state s).b *
        Dyn.profF ν (y.β s) x + ((y.state s).speedE ν ρ * Dyn.profF ν (y.β s) x -
        (y.state s).speedE ν ρ * refSdotU ν (y.β s) x)| ≤ 100010 * (1 + x) ^ 3 :=
    far_reference_fuel (a := (y.state s).a ν) (P := (y.state s).P ν) (by linarith) hc1 hb1 he0 he1
      hμ0.le hμa' haP hP1 hfpos.le hPf hFaU (by rw [hSU]; exact hfdb)
  have hNr := hNres ((y.state s).a ν) ha1
  have hnf := Nf.eval_nonneg ha0
  have hnt := Nt.eval_nonneg ha0
  have hP2 : 1 ≤ (y.state s).P ν ^ 2 := one_le_pow₀ hP1
  have hp3 : (0 : ℝ) ≤ (1 + x) ^ 3 := by positivity
  -- the constant
  have hconst : (R / 4) ^ 2 * S₂ * (50 * Cst * (y.state s).a ν) + 2 * (R / 4) * S₁ *
      (2 * Nf.eval ((y.state s).a ν)) + 12 * (y.state s).P ν ^ 2 * (50 * Cst * (y.state s).a ν) *
      (18 + (Cm + 2)) + 50 * Cst * (y.state s).a ν * Cp * (y.state s).P ν ^ 2 + 100010 ≤
      Nres.eval ((y.state s).a ν) * (y.state s).P ν ^ 2 := by
    have hX : 0 ≤ (R / 4) ^ 2 * S₂ * (50 * Cst * (y.state s).a ν + (Cm + 2)) + 2 * (R / 4) * S₁ *
        (2 * Nf.eval ((y.state s).a ν) + Nt.eval ((y.state s).a ν)) + 100610 := by positivity
    have q1 := le_mul_of_one_le_right hX hP2
    have q2 := mul_le_mul_of_nonneg_right hNr (by positivity : (0 : ℝ) ≤ (y.state s).P ν ^ 2)
    have q3 : 0 ≤ (R / 4) ^ 2 * S₂ * (Cm + 2) := by positivity
    have q4 : 0 ≤ 2 * (R / 4) * S₁ * Nt.eval ((y.state s).a ν) := by positivity
    have q5 : 0 ≤ (y.state s).P ν ^ 2 * (50 * Cst * (y.state s).a ν) * (18 + (Cm + 2)) := by positivity
    have q6 : 0 ≤ 50 * Cst * (y.state s).a ν * Cp * (y.state s).P ν ^ 2 := by positivity
    linarith
  rcases le_or_gt x (2 * (y.state s).Xi ρ R) with h2 | h2
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a10, a11, a12, a13, a14, a15⟩ := hann x ⟨hx, h2⟩
    obtain ⟨c0, c1⟩ := hχ.2.2.1 ((y.state s).lam ρ * x)
    have key := cutresU_annulus_cubic (ν := ν) (lam := (y.state s).lam ρ) (L := R / 4)
      (θ := χ ((y.state s).lam ρ * x)) (ξ1 := deriv χ ((y.state s).lam ρ * x))
      (ξ2 := deriv (deriv χ) ((y.state s).lam ρ * x)) (zu := (y.state s).rawZu ν ρ F x)
      (zv := (y.state s).rawZv ν ρ T x) (dzu := deriv ((y.state s).rawZu ν ρ F) x)
      (E := profEvalE ν (y.β s) x) (f := Dyn.profF ν (y.β s) x)
      (q1 := lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x + (y.state s).rawZv ν ρ T x))
      (q2 := lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x +
        χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x))
      (Φu := y.cVel ν s * refFaU ν (y.β s) x + 2 * refMu ν (y.β s) * (y.state s).b *
        Dyn.profF ν (y.β s) x + ((y.state s).speedE ν ρ * Dyn.profF ν (y.β s) x -
        (y.state s).speedE ν ρ * refSdotU ν (y.β s) x)) (x := x) (P := (y.state s).P ν)
      (Kf := 50 * Cst * (y.state s).a ν) (Kv := Cm + 2) (Ku := 2 * Nf.eval ((y.state s).a ν))
      (Cp := Cp) (Mu := 100010) hν1 hν2.le hlam0.le hlam c0 c1 (hSχ1 _) (hSχ2 _) hx1 hKf0
      (by linarith) hCp0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 a12 a13 a14 a15 hfu3
    exact key.trans (mul_le_mul_of_nonneg_right hconst hp3)
  · have hout : 2 * R < |(y.state s).lam ρ * x| := by
      rw [abs_of_nonneg (by positivity)]
      have h3 : (y.state s).lam ρ * (2 * (y.state s).Xi ρ R) < (y.state s).lam ρ * x :=
        mul_lt_mul_of_pos_left h2 hlam0
      have h4 : (y.state s).lam ρ * (2 * (y.state s).Xi ρ R) = 2 * R := by
        rw [hΞdef]; field_simp
      linarith
    obtain ⟨h1, h2', h3⟩ := physCutoff_derivs_outer hχ hout
    have eU : cutResPaperU ν ρ χ F T y s x = -(y.cVel ν s * refFaU ν (y.β s) x +
        2 * refMu ν (y.β s) * (y.state s).b * Dyn.profF ν (y.β s) x +
        ((y.state s).speedE ν ρ * Dyn.profF ν (y.β s) x -
        (y.state s).speedE ν ρ * refSdotU ν (y.β s) x)) := by
      unfold cutResPaperU rGeoU nexpU lawLhU ChartState.cutVu ChartState.cutVv
      rw [h1, h2', h3]
      simp only [zero_mul, mul_zero, Real.exp_zero, refF0U]
      ring
    rw [eU, abs_neg]
    refine hfu3.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hconst) hp3)
    have : 0 ≤ (R / 4) ^ 2 * S₂ * (50 * Cst * (y.state s).a ν) + 2 * (R / 4) * S₁ *
      (2 * Nf.eval ((y.state s).a ν)) + 12 * (y.state s).P ν ^ 2 * (50 * Cst * (y.state s).a ν) *
      (18 + (Cm + 2)) + 50 * Cst * (y.state s).a ν * Cp * (y.state s).P ν ^ 2 := by positivity
    linarith

/-- **`Ξ = R/λ` is larger than any power of `P`**, with a polynomial factor in `a`: `λ² = e^{𝒲 − B + 2h}`,
`B ≥ 7β log β`, `P ≤ 2βa`, `a ≤ 3 log β`. -/
lemma Xi_ge_scale {R : ℝ} (hR : 0 < R) (N : PosPoly) {q : ℝ} (hq : 0 ≤ q) :
    ∃ D : ℝ, ∀ β a P B W h lam : ℝ, D ≤ β → 18 ≤ β → 1 ≤ Real.log β → 1 ≤ a → a ≤ 3 * Real.log β →
      0 ≤ P → P ≤ 2 * β * a → 7 * β * Real.log β ≤ B → W ≤ 4 * Real.log β → |h| ≤ 1 →
      lam = Real.exp ((W - B) / 2 + h) → N.eval a * P ^ q ≤ R / lam := by
  obtain ⟨β₀, hβ₀, h1⟩ := posPoly_prod_small N (PosPoly.const 1 one_pos) 0 (Real.exp 1 / R)
    (by positivity) (κ := 1) (η := 1) one_pos one_pos
  refine ⟨max β₀ (3 + 3 * q), fun β a P B W h lam hD hβ18 hlog ha1 ha hP0 hP hB hW hh hlam => ?_⟩
  have hβ0 : 0 < β := by linarith
  have hL := Real.log_le_self hβ0.le
  -- `N(a) ≤ (R/e)β`
  have h2 : N.eval a ≤ R * Real.exp (-1) * β := by
    have h3 := h1 β ((le_max_left _ _).trans hD) a ha1 ha
    rw [PosPoly.eval_const, pow_zero, mul_one, mul_one, Real.rpow_neg_one] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hβ0.le
    rw [inv_mul_cancel_right₀ hβ0.ne', one_mul] at h4
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ R * Real.exp (-1))
    have h6 : R * Real.exp (-1) * (N.eval a * (Real.exp 1 / R)) = N.eval a := by
      rw [Real.exp_neg]
      field_simp
    linarith
  -- `P ≤ β³`
  have h3 : P ≤ β ^ (3 : ℝ) := by
    have e1 : 2 * β * a ≤ 2 * β * (3 * β) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 2 * β * (3 * β) ≤ β * (β * β) := by
      have := mul_le_mul_of_nonneg_right (by linarith : (6 : ℝ) ≤ β) (mul_nonneg hβ0.le hβ0.le)
      linarith
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e3 : β ^ 3 = β * (β * β) := by ring
    linarith
  have h4 : P ^ q ≤ Real.exp (3 * q * Real.log β) := by
    refine (Real.rpow_le_rpow hP0 h3 hq).trans (le_of_eq ?_)
    rw [← Real.rpow_mul hβ0.le, Real.rpow_def_of_pos hβ0]
    congr 1; ring
  have h5 : N.eval a * P ^ q ≤ R * Real.exp (-1) * β * Real.exp (3 * q * Real.log β) :=
    mul_le_mul h2 h4 (Real.rpow_nonneg hP0 _) (by positivity)
  refine h5.trans ?_
  rw [hlam, div_eq_mul_inv, ← Real.exp_neg]
  have e : R * Real.exp (-1) * β * Real.exp (3 * q * Real.log β) =
      R * Real.exp (-1 + Real.log β + 3 * q * Real.log β) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_log hβ0]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hR.le
  have h6 : (3 + 3 * q) * Real.log β ≤ β * Real.log β :=
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hD) (by linarith)
  have h7 : 0 ≤ β * Real.log β := by positivity
  linarith [(abs_le.mp hh).2]

set_option maxHeartbeats 3200000 in
/-- **Lemma `fimiv7:cutprepared` (The cutoff residual is a prepared source)** along the chart of the
physical solution, for the constructed family. Assume the chart gauge (H1) and the hot part of the
regional hypotheses (H2) — the value comparisons on `[b_h, 4Ξ]` and the initial derivative hypotheses of
the hot gradient theorems, with `K_h ≥ 20(J_f + 2p + 4) + 7` and `K_g > K_h`; the resulting envelope of the
hot fuel gradient on the annulus has the power `m_1 = 5/2 < J + 1`. Let `𝓘_cut` be the full cutoff residual
`(cutresv6:residual)`. Then for every `H ≥ 0`, `J ≥ 4`, every prepared cut `K ≥ 0` and every `H' ≥ 0` there is a threshold such that, if `β(s₀)` is beyond it, at every time of the chart interval
`‖𝓘_cut‖_{𝒢^{H,J,K}} ≤ P^{−H'}`. The three parts are finite: both components are square integrable for the
common weight, they vanish on `[0, Ξ)`, `Ξ ≥ 4 > 3`, and `P^H(1 + x)^{−J}|𝓘_{cut,u}| ≤ P^{−H'}/2`
pointwise. -/
theorem fimiv7_cutprepared_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ Nhin Nfin : PosPoly)
    {R Cm Cst Jf Kh Kg : ℝ} (hR : 0 < R) (hCm : 0 ≤ Cm) (hCst : 0 < Cst) (hJf : 0 ≤ Jf)
    (hKh : 20 * (Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) (hKg : Kh < Kg)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff R χ) {H J K H' : ℝ} (hH : 0 ≤ H) (hJ : 4 ≤ J) (hK : 0 ≤ K)
    (hH' : 0 ≤ H') :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        s₀ ≤ s₁ → βstar ≤ y.β s₀ →
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁ →
        ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          -(Cm * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) * √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
            (y.state s).rawZv ν ρ T x ≤ Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))) →
        (∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ R),
          0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Cst * (y.state s).a ν * (Nδ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) ^ 2 * (y.state s).P ν ^ (-Jf) / (profEvalE ν (y.β s) x * Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) * √(cutPoint Kh ((y.state s).P ν) / x)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀))) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
          |deriv ((y.state s₀).rawZv ν ρ T) x| ≤ Nhin.eval ((y.state s₀).a ν) * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) * (1 + x) ^ (3 / 2 : ℝ)) →
        (∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ R),
          DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
          |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤ Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) * (Cst * (y.state s₀).a ν * (Nδ.eval ((y.state s₀).a ν) * deltaScale M₀ ρ ((y.state s₀).a ν) (y.β s₀)) ^ 2 * (y.state s₀).P ν ^ (-Jf) / (profEvalE ν (y.β s₀) x * Real.exp (lawQB ρ ((y.state s₀).B ρ) ((y.state s₀).yh ν x))) * √(cutPoint Kh ((y.state s₀).P ν) / x))) →
        ∀ s ∈ Icc s₀ s₁,
          IntegrableOn (fun x => cutResPaperU ν ρ χ F T y s x ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => cutResPaperV ν ρ χ F T y s x ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          (∀ x, 0 ≤ x → x < (y.state s).Xi ρ R →
            cutResPaperU ν ρ χ F T y s x = 0 ∧ cutResPaperV ν ρ χ F T y s x = 0) ∧
          4 ≤ (y.state s).Xi ρ R ∧
          (∀ x, 0 ≤ x → (y.state s).P ν ^ H * ((1 + x) ^ (-J) * |cutResPaperU ν ρ χ F T y s x|) ≤
            (y.state s).P ν ^ (-H') / 2) ∧
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H J K (cutResPaperU ν ρ χ F T y s)
            (cutResPaperV ν ρ χ F T y s) ≤ (y.state s).P ν ^ (-H') := by
  obtain ⟨β₁, hβ₁, h1⟩ := cutresv6_small_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin Nfin hR hCm hCst hJf
    hKh hKg hχ 0 (H := H' + 1) (by linarith)
  obtain ⟨N, β₂, hβ₂, h2⟩ := cutres_fuel_cubic_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ Nhin Nfin hR hCm hCst
    hJf hKh hKg hχ
  obtain ⟨D, hD⟩ := Xi_ge_scale hR ((PosPoly.const 2 two_pos).mul N) (q := H + H' + 2) (by linarith)
  obtain ⟨β₃, hβ₃, h3⟩ := chart_scalar_facts hν1 hν2 hρ hKm hKmp M₀ Ng (max D (8 + 4 / R))
  obtain ⟨β₄, h4⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max β₃ (max β₄ |innerC0|)), lt_of_lt_of_le hβ₁ ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hs01 hβs₀ hctx hH1 htv hfv hhin1 hhin2 hfin s hs
  simp only [max_le_iff] at hβs₀
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβs₀
  obtain ⟨-, -, i3, i4, -, k6, k7, -, -⟩ := h1 F₀ T₀ F T τmax y s₀ s₁ hs01 b1 hctx hH1 htv hfv hhin1
    hhin2 hfin s hs
  have hcub := h2 F₀ T₀ F T τmax y s₀ s₁ hs01 b2 hctx hH1 htv hfv hhin1 hhin2 hfin s hs
  obtain ⟨hDβ, hβ18, hlog1, hh1, -, -, -, hB7, hW4, halog, hPβa⟩ :=
    h3 F₀ T₀ F T τmax y s₀ s₁ b3 hctx hH1 s hs
  have hmono := beta_mono hctx (by linarith) (fun t ht => (hH1 t ht).2.2.1)
  have F0 := h4 (y.β s) (b4.trans (hmono s hs)) ν ⟨hν1, hν2.le⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (y.state s).a ν := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (y.state s).P ν := ⟨_, rfl⟩
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, Ξ = (y.state s).Xi ρ R := ⟨_, rfl⟩
  have ha5 : (50000 : ℝ) ≤ a := by rw [ha]; exact F0.ha
  have hP8 : (10 : ℝ) ^ 8 ≤ P := by rw [hP]; exact F0.hPb
  have hP1 : 4 ≤ P := by
    have : (4 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < P := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  -- `Ξ` is larger than any power of `P`
  have hΞN : (2 * N.eval a) * P ^ (H + H' + 2) ≤ Ξ := by
    have := hD (y.β s) a P ((y.state s).B ρ) (calW (y.β s)) (y.h s) ((y.state s).lam ρ)
      ((le_max_left _ _).trans hDβ) hβ18 hlog1 (by linarith) (by rw [ha]; exact halog)
      hP0.le (by rw [hP, ha]; exact hPβa) hB7 hW4 hh1 rfl
    rw [PosPoly.eval_mul, PosPoly.eval_const] at this
    rw [hΞ]; exact this
  have hN0 := N.eval_nonneg ha0
  have hΞ4 : 4 ≤ Ξ := by
    have h5 : (y.state s).lam ρ ≤ R / 4 := by
      have h6 : (y.state s).lam ρ ≤ Real.exp (-Real.log (8 + 4 / R)) := by
        show Real.exp ((calW (y.β s) - (y.state s).B ρ) / 2 + y.h s) ≤ _
        refine Real.exp_le_exp.mpr ?_
        have q1 : Real.log (8 + 4 / R) ≤ Real.log (y.β s) :=
          Real.log_le_log (by positivity) ((le_max_right _ _).trans hDβ)
        have q2 : 18 * Real.log (y.β s) ≤ y.β s * Real.log (y.β s) :=
          mul_le_mul_of_nonneg_right hβ18 (by linarith)
        linarith [(abs_le.mp hh1).2]
      rw [Real.exp_neg, Real.exp_log (by positivity)] at h6
      refine h6.trans ?_
      rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
      linarith
    rw [hΞ]
    show 4 ≤ R / (y.state s).lam ρ
    rw [le_div_iff₀ hlam0]; linarith
  -- the residual vanishes inside `Ξ`
  have hzero : ∀ x, 0 ≤ x → x < Ξ →
      cutResPaperU ν ρ χ F T y s x = 0 ∧ cutResPaperV ν ρ χ F T y s x = 0 := by
    intro x hx0 hx
    have hin : |(y.state s).lam ρ * x| < R := by
      rw [abs_of_nonneg (mul_nonneg hlam0.le hx0)]
      have h5 : (y.state s).lam ρ * x < (y.state s).lam ρ * Ξ := mul_lt_mul_of_pos_left hx hlam0
      have h6 : (y.state s).lam ρ * Ξ = R := by
        rw [hΞ]; show (y.state s).lam ρ * (R / (y.state s).lam ρ) = R; field_simp
      linarith
    obtain ⟨c1, c2, c3⟩ := physCutoff_derivs_inner hχ hin
    constructor
    · unfold cutResPaperU nexpU lawLhU ChartState.cutVu ChartState.cutVv
      rw [c1, c2, c3]
      ring_nf
    · unfold cutResPaperV nexpV lawLhV ChartState.cutVu ChartState.cutVv
      rw [c1, c2, c3]
      ring_nf
  have hPH' : 0 < P ^ (-H') := Real.rpow_pos_of_pos hP0 _
  -- the tail
  have htail : ∀ x, 0 ≤ x → P ^ H * ((1 + x) ^ (-J) * |cutResPaperU ν ρ χ F T y s x|) ≤ P ^ (-H') / 2 := by
    intro x hx0
    rcases lt_or_ge x Ξ with h | h
    · rw [(hzero x hx0 h).1, abs_zero, mul_zero, mul_zero]; positivity
    · have h5 := hcub x (by rw [← hΞ]; exact h)
      rw [← ha, ← hP] at h5
      have hx1 : 0 < 1 + x := by linarith
      have h6 : (1 + x) ^ (-J) * |cutResPaperU ν ρ χ F T y s x| ≤ N.eval a * P ^ 2 * (1 + x)⁻¹ := by
        have q1 : (1 + x) ^ (-J) ≤ (1 + x) ^ (-4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have q2 : (1 + x) ^ (-4 : ℝ) * (1 + x) ^ 3 = (1 + x)⁻¹ := by
          rw [← Real.rpow_natCast (1 + x) 3, ← Real.rpow_add hx1,
            show (-4 : ℝ) + ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
        have q3 := mul_le_mul q1 h5 (abs_nonneg _) (Real.rpow_nonneg hx1.le _)
        have q4 : (1 + x) ^ (-4 : ℝ) * (N.eval a * P ^ 2 * (1 + x) ^ 3) =
            N.eval a * P ^ 2 * ((1 + x) ^ (-4 : ℝ) * (1 + x) ^ 3) := by ring
        rw [q4, q2] at q3
        exact q3
      have hΞ0 : 0 < Ξ := by linarith
      have h7 : (1 + x)⁻¹ ≤ Ξ⁻¹ := inv_anti₀ hΞ0 (by linarith)
      have h8 : N.eval a * P ^ 2 * (1 + x)⁻¹ ≤ N.eval a * P ^ 2 * Ξ⁻¹ :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      have h9 : P ^ H * (N.eval a * P ^ 2 * Ξ⁻¹) ≤ P ^ (-H') / 2 := by
        have e1 : P ^ (H + H' + 2) = P ^ H * P ^ 2 * P ^ H' := by
          rw [show H + H' + 2 = H + 2 + H' by ring, Real.rpow_add hP0, Real.rpow_add hP0,
            Real.rpow_two]
        rw [Real.rpow_neg hP0.le]
        have hPH1 : 0 < P ^ H' := Real.rpow_pos_of_pos hP0 _
        have e2 : P ^ H * (N.eval a * P ^ 2 * Ξ⁻¹) = N.eval a * (P ^ H * P ^ 2) / Ξ := by
          rw [div_eq_mul_inv]; ring
        rw [e2, div_le_iff₀ hΞ0, inv_eq_one_div, div_div, div_mul_eq_mul_div,
          le_div_iff₀ (by positivity)]
        rw [e1] at hΞN
        linarith
      exact (mul_le_mul_of_nonneg_left (h6.trans h8) (Real.rpow_nonneg hP0.le _)).trans h9
  have hU : IntegrableOn (fun x => cutResPaperU ν ρ χ F T y s x ^ 2 * gw a x) (Ioi 0) := by
    rw [ha]
    refine i3.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul]
  have hV : IntegrableOn (fun x => cutResPaperV ν ρ χ F T y s x ^ 2 * gw a x) (Ioi 0) := by
    rw [ha]
    refine i4.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [pow_zero, one_mul]
  -- the Gaussian norm
  have hX : √(∫ x in Ioi 0, (cutResPaperU ν ρ χ F T y s x ^ 2 + cutResPaperV ν ρ χ F T y s x ^ 2) *
      gw a x) ≤ P ^ (-(H' + 1)) := by
    have e1 : ∫ x in Ioi 0, (cutResPaperU ν ρ χ F T y s x ^ 2 + cutResPaperV ν ρ χ F T y s x ^ 2) *
        gw a x = xNorm a (cutResPaperU ν ρ χ F T y s) ^ 2 + xNorm a (cutResPaperV ν ρ χ F T y s) ^ 2 := by
      have sq_eq : ∀ u : ℝ → ℝ, xNorm a u ^ 2 = ∫ x in Ioi 0, u x ^ 2 * gw a x := fun u =>
        Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioi fun x _ =>
          mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      rw [sq_eq, sq_eq, ← integral_add hU hV]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      ring
    rw [e1]
    have h5 := k7.trans k6
    simp only [pow_zero, one_mul] at h5
    rw [← ha, ← hP] at h5
    exact h5
  rw [← ha, ← hP, ← hΞ]
  refine ⟨hU, hV, hzero, hΞ4, htail, ?_⟩
  have key := prepNorm_le (a := a) (P := P) (H := H) (J := J) (Kc := K) (A := P ^ (-(H' + 1))) (S := 0)
    (T := P ^ (-H') / 2 / P ^ H) (gu := cutResPaperU ν ρ χ F T y s) (gv := cutResPaperV ν ρ χ F T y s)
    hP0.le hX (fun x hx => by
      obtain ⟨q1, q2⟩ := hzero x hx.1 (lt_of_le_of_lt hx.2 (by linarith))
      rw [q1, q2, abs_zero, add_zero])
    (fun x hx => by
      have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP0 _
      rcases le_or_gt 0 x with h | h
      · rw [le_div_iff₀' hPH]; exact htail x h
      · -- negative arguments: the cut point is positive
        exfalso
        have q1 : 1 + (K * Real.log P - innerC0) / P ≤ x := hx
        have q2 : innerC0 ≤ P := by
          have r1 : y.β s ≤ P := by rw [hP]; exact F0.hPβ
          linarith [le_abs_self innerC0, hmono s hs]
        have q3 : 0 ≤ K * Real.log P := mul_nonneg hK (Real.log_nonneg (by linarith))
        have q4 : -1 ≤ (K * Real.log P - innerC0) / P := by
          rw [le_div_iff₀ hP0]; linarith
        linarith)
  refine key.trans ?_
  have hPH : 0 < P ^ H := Real.rpow_pos_of_pos hP0 _
  have e2 : P ^ H * (P ^ (-H') / 2 / P ^ H) = P ^ (-H') / 2 := by field_simp
  have e3 : √P * P ^ (-(H' + 1)) ≤ P ^ (-H') / 2 := by
    have e4 : P ^ (-(H' + 1)) = P ^ (-H') * P⁻¹ := by
      rw [show -(H' + 1) = -H' + -1 by ring, Real.rpow_add hP0, Real.rpow_neg_one]
    rw [e4]
    have e5 : √P * (P ^ (-H') * P⁻¹) = P ^ (-H') * (√P / P) := by rw [div_eq_mul_inv]; ring
    have e6 : √P / P ≤ 1 / 2 := by
      have q1 : 2 ≤ √P := by
        rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hP1
      have q2 := Real.mul_self_sqrt hP0.le
      rw [div_le_div_iff₀ hP0 two_pos]
      have q3 := mul_le_mul_of_nonneg_right q1 (Real.sqrt_nonneg P)
      linarith
    rw [e5]
    have := mul_le_mul_of_nonneg_left e6 hPH'.le
    linarith
  rw [e2]
  linarith

/-- **Lemma `fimiv7:cutprepared` under the bundled hypotheses (H1), (H2)** (`RawRegional`): for every
`H ≥ 0`, `J ≥ 4`, prepared cut `K ≥ 0` and `H' ≥ 0`, if the hot cut satisfies
`K_h ≥ 20(J_f + 2p + 4) + 7`, then `‖𝓘_cut‖_{𝒢^{H,J,K}} ≤ P^{−H'}` on every chart interval that starts at a
large profile and on which the regional hypotheses hold. -/
theorem fimiv7_cutprepared_bundled {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (Q : RawParams) (hJf : 0 ≤ Q.Jf) {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) {Kh : ℝ}
    (hKh : 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh) {H J K H' : ℝ} (hH : 0 ≤ H) (hJ : 4 ≤ J) (hK : 0 ≤ K)
    (hH' : 0 ≤ H') :
    ∃ βstar : ℝ, 1 < βstar ∧
      ∀ (Kc Kout : ℝ) (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁,
          IntegrableOn (fun x => cutResPaperU ν ρ χ F T y s x ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          IntegrableOn (fun x => cutResPaperV ν ρ χ F T y s x ^ 2 * gw ((y.state s).a ν) x) (Ioi 0) ∧
          (∀ x, 0 ≤ x → x < (y.state s).Xi ρ Q.R →
            cutResPaperU ν ρ χ F T y s x = 0 ∧ cutResPaperV ν ρ χ F T y s x = 0) ∧
          4 ≤ (y.state s).Xi ρ Q.R ∧
          (∀ x, 0 ≤ x → (y.state s).P ν ^ H * ((1 + x) ^ (-J) * |cutResPaperU ν ρ χ F T y s x|) ≤
            (y.state s).P ν ^ (-H') / 2) ∧
          prepFnNorm ((y.state s).a ν) ((y.state s).P ν) H J K (cutResPaperU ν ρ χ F T y s)
            (cutResPaperV ν ρ χ F T y s) ≤ (y.state s).P ν ^ (-H') := by
  obtain ⟨βstar, hβ, h⟩ := fimiv7_cutprepared_chart hν1 hν2 hρ Q.hKm Q.hKmp Q.M₀ Q.Ng Q.Nδ Q.Nhin Q.Nfin
    Q.hR Q.hCm Q.hCst hJf hKh (lt_add_one Kh) hχ hH hJ hK hH'
  exact ⟨βstar, hβ, fun Kc Kout F₀ T₀ F T τmax y s₀ s₁ hb HR => h F₀ T₀ F T τmax y s₀ s₁ HR.le hb HR.ctx
    HR.gauge HR.hot_temp HR.hot_fuel HR.init_temp_near HR.init_temp_far HR.init_fuel⟩

end ThermoBlowup.DynCold
