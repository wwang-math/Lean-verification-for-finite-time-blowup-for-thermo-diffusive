/-
Copyright (c) 2026. All rights reserved.

# The raw field along the chart: bundled hypotheses and value envelopes

* `RawParams`, `RawRegional`: the conditional regional hypotheses of Theorem `rawprepv5:theorem` as one
  structure (`RawParams.Δ`, `.δ`, `.Fbar`: the scales `Δ`, `δ = N_δΔ` and the hot fuel barrier);
* `rawprep_bundled`: Theorem `rawprepv5:theorem` along the chart with these hypotheses;
* `rawvalue_regional`: the physical envelope of the raw field at one time from the regional bounds;
* **`raw_values_chart`**: `|V| ≤ N(a)PΔ(1 + x)²` along the chart (`(filteredprepv6:rawbound)`).
-/
import ThermoBlowup.DynRawPrep
import ThermoBlowup.DynColdGradPoint

open Real Set Filter Topology MeasureTheory
open ThermoBlowup ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### The conditional regional hypotheses of Theorem `rawprepv5:theorem` -/

/-- **The fixed data of the conditional regional hypotheses**: the bounds `K₋ ≤ K₊` of the fuel level,
the polynomial `M₀` of the scale `Δ = M₀(a)β^{1−p}`, the polynomials of the gauge, of the hot scale
`δ = N_δ(a)Δ`, of the strip values and of the initial data, the radius `R` of the physical cutoff, the
constants of the fuel cap and of the hot comparisons, and the hot fuel suppression order `J_f`. -/
structure RawParams where
  (Kminus Kplus : ℝ)
  (M₀ Ng Nδ Nval Ncin Ncgi Nsin Nhin Nfin : PosPoly)
  (R Cf Cm Cst Jf : ℝ)
  hKm : 0 < Kminus
  hKmp : Kminus ≤ Kplus
  hR : 0 < R
  hCf : 0 < Cf
  hCm : 0 ≤ Cm
  hCst : 0 < Cst

namespace RawParams

variable (Q : RawParams)

/-- The scale `Δ_s = M₀(a)β^{1−p}`. -/
noncomputable def Δ (ν : ℝ) (ρ : ℕ) (y : ChartState) : ℝ := deltaScale Q.M₀ ρ (y.a ν) y.β

/-- The hot scale `δ_s = N_δ(a)Δ_s`. -/
noncomputable def δ (ν : ℝ) (ρ : ℕ) (y : ChartState) : ℝ := Q.Nδ.eval (y.a ν) * Q.Δ ν ρ y

/-- The hot fuel barrier `C_*aδ²P^{−J_f}(Ee^{Q_B(y_h)})^{−1}(b_h/x)^{1/2}`, `b_h = x(K_h)`. -/
noncomputable def Fbar (ν : ℝ) (ρ : ℕ) (Kh : ℝ) (y : ChartState) (x : ℝ) : ℝ :=
  Q.Cst * y.a ν * Q.δ ν ρ y ^ 2 * y.P ν ^ (-Q.Jf) /
    (profEvalE ν y.β x * Real.exp (lawQB ρ (y.B ρ) (y.yh ν x))) * √(cutPoint Kh (y.P ν) / x)

end RawParams

/-- **The conditional regional hypotheses of Theorem `rawprepv5:theorem`** for a chart trajectory `y`
of the solution `(F, T)` on `[s₀, s₁]`, with cold cut `K_c`, hot cut `K_h` and strip width `K_out`:
the standing context, the gauge `(H1)`, the cold fuel cap, the strip values, the initialized hot
temperature and hot fuel comparisons, and the initial hypotheses of the four gradient results. -/
structure RawRegional (ν : ℝ) (ρ : ℕ) (Q : RawParams) (Kc Kh Kout : ℝ) (F₀ T₀ : ℝ → ℝ)
    (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ) : Prop where
  le : s₀ ≤ s₁
  ctx : ChartCtx ν ρ F₀ T₀ τmax F T y s₀ s₁
  gauge : ChartGaugeH1 ν ρ Q.Kminus Q.Kplus Q.M₀ Q.Ng y s₀ s₁
  cap : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s).P ν)),
    0 ≤ (y.state s).fullFuel ν ρ F x ∧ (y.state s).fullFuel ν ρ F x ≤ Q.Cf * y.β s
  strip : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ stripSet ((y.state s).P ν) Kout,
    |(y.state s).rawZu ν ρ F x| + |(y.state s).rawZv ν ρ T x| ≤
      Q.Nval.eval ((y.state s).a ν) * Q.Δ ν ρ (y.state s)
  hot_temp : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ Q.R),
    -(Q.Cm * Q.δ ν ρ (y.state s) * √(x / cutPoint Kh ((y.state s).P ν))) ≤
        (y.state s).rawZv ν ρ T x ∧
      (y.state s).rawZv ν ρ T x ≤
        Q.δ ν ρ (y.state s) * (2 - √(cutPoint Kh ((y.state s).P ν) / x))
  hot_fuel : ∀ s ∈ Icc s₀ s₁, ∀ x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ Q.R),
    0 ≤ (y.state s).fullFuel ν ρ F x ∧
      (y.state s).fullFuel ν ρ F x ≤ Q.Fbar ν ρ Kh (y.state s) x
  init_cold : ∀ x ∈ Icc 0 (cutPoint (-Kc) ((y.state s₀).P ν)),
    DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
    DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
    |(y.state s₀).rawZv ν ρ T x| ≤
      Q.Ncin.eval ((y.state s₀).a ν) * Q.Δ ν ρ (y.state s₀) * (1 + refDepth ν (y.β s₀) x) ∧
    gwNu ((y.state s₀).a ν) ν x * |deriv ((y.state s₀).rawZu ν ρ F) x| ≤
      Q.Ncgi.eval ((y.state s₀).a ν) * (y.state s₀).mu ν * (y.state s₀).P ν * Q.Δ ν ρ (y.state s₀) ∧
    gw ((y.state s₀).a ν) x * |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
      Q.Ncgi.eval ((y.state s₀).a ν) * Q.Δ ν ρ (y.state s₀)
  init_strip : ∀ x ∈ stripSet ((y.state s₀).P ν) Kout,
    DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
    DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
    |deriv ((y.state s₀).rawZu ν ρ F) x| + |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
      Q.Nsin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * Q.Δ ν ρ (y.state s₀)
  init_temp_near : ∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν))
      (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν),
    DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
    |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
      Q.Nhin.eval ((y.state s₀).a ν) * (y.state s₀).P ν * Q.δ ν ρ (y.state s₀)
  init_temp_far : ∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν) + 1 / (y.state s₀).a ν)
      (4 * (y.state s₀).Xi ρ Q.R),
    DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x ∧
    |deriv ((y.state s₀).rawZv ν ρ T) x| ≤
      Q.Nhin.eval ((y.state s₀).a ν) * Q.δ ν ρ (y.state s₀) * (1 + x) ^ (3 / 2 : ℝ)
  init_fuel : ∀ x ∈ Ioo (cutPoint Kh ((y.state s₀).P ν)) (4 * (y.state s₀).Xi ρ Q.R),
    DifferentiableAt ℝ ((y.state s₀).fullFuel ν ρ F) x ∧
    |deriv ((y.state s₀).fullFuel ν ρ F) x| ≤
      Q.Nfin.eval ((y.state s₀).a ν) * ((y.state s₀).P ν + (y.state s₀).a ν * x) *
        Q.Fbar ν ρ Kh (y.state s₀) x

/-- `∫` of a function by its derivative: if `|g'| ≤ K` on `[x, ζ]`, then `|g(x)| ≤ |g(ζ)| + K(ζ − x)`. -/
lemma value_of_grad {g : ℝ → ℝ} {x ζ K : ℝ} (hx : x ≤ ζ)
    (hd : ∀ t ∈ Icc x ζ, DifferentiableAt ℝ g t) (hK : ∀ t ∈ Icc x ζ, |deriv g t| ≤ K) :
    |g x| ≤ |g ζ| + K * (ζ - x) := by
  have h := (convex_Icc x ζ).norm_image_sub_le_of_norm_deriv_le (f := g) (C := K) hd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hK t ht) (right_mem_Icc.mpr hx)
    (left_mem_Icc.mpr hx)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x ζ, abs_of_nonneg (by linarith : 0 ≤ ζ - x)]
    at h
  have h2 := abs_sub_abs_le_abs_sub (g x) (g ζ)
  linarith

set_option maxHeartbeats 800000 in
/-- **The physical envelope of the raw field at one time** (the proof of Lemma
`filteredprepv6:rawreserve`): from the cold scalar gradient bounds, the strip values and the hot value
comparisons, `|χZ_u| + |χZ_v| ≤ (4a²n_c + 2n_v + 100C_*an_δ² + 2(C_m + 2)n_δ)PΔ(1 + x)²`. -/
theorem rawvalue_regional {a P Δ μ ν ζ bh bg Ξ Jf R lam nc nv nδ Cm Cst : ℝ}
    {χ Zu Zv E Qh : ℝ → ℝ} (ha : 50000 ≤ a) (hP : 1 ≤ P) (hexpP : Real.exp (a / 2) ≤ P)
    (hμhi : μ ≤ 2 * a ^ 2 * Real.exp (-(a / (2 * ν)))) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1)
    (hν1 : 1 / 2 ≤ ν) (hζ1 : ζ ≤ 1) (hbh : 1 ≤ bh) (hbg : bh ≤ bg)
    (hJf : 0 ≤ Jf) (hχ : IsPhysCutoff R χ) (hlam : 0 < lam) (hΞ : Ξ = R / lam)
    (hnc : 0 ≤ nc) (hnv : 0 ≤ nv) (hnδ : 0 ≤ nδ) (hCm : 0 ≤ Cm) (hCst : 0 ≤ Cst)
    (hcold : ∀ x ∈ Icc 0 ζ, DifferentiableAt ℝ Zu x ∧ DifferentiableAt ℝ Zv x ∧
      gwNu a ν x * |deriv Zu x| ≤ nc * μ * P * Δ ∧ gw a x * |deriv Zv x| ≤ nc * Δ)
    (hstrip : ∀ x ∈ Icc ζ bg, |Zu x| + |Zv x| ≤ nv * Δ)
    (hhot : ∀ x ∈ Icc bg (2 * Ξ),
      |Zu x| ≤ Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Qh x)) * √(bh / x) ∧
      0 ≤ Qh x ∧ 1 / 50 * P ^ 2 / x ^ 2 ≤ E x ∧
      -(Cm * (nδ * Δ) * √(x / bh)) ≤ Zv x ∧ Zv x ≤ nδ * Δ * (2 - √(bh / x))) :
    ∀ x, 0 ≤ x → |χ (lam * x) * Zu x| + |χ (lam * x) * Zv x| ≤
      (4 * a ^ 2 * nc + 2 * nv + 50 * Cst * a * nδ ^ 2 + 2 * (Cm + 2) * nδ) * P * Δ * (1 + x) ^ 2 := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨-, -, hχ01, -, hχ0⟩ := hχ
  have hPΔ : 0 < P * Δ := by positivity
  have hΔP : Δ ≤ P * Δ := le_mul_of_one_le_left hΔ.le hP
  have t1 : 0 ≤ 4 * a ^ 2 * nc := by positivity
  have t2 : 0 ≤ 50 * Cst * a * nδ ^ 2 := by positivity
  have t3 : 0 ≤ 2 * (Cm + 2) * nδ := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = 4 * a ^ 2 * nc + 2 * nv + 50 * Cst * a * nδ ^ 2 + 2 * (Cm + 2) * nδ :=
    ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; linarith
  rw [← hS]
  -- it is enough to bound the raw field on the support
  have red : ∀ x, 0 ≤ x → (x ≤ 2 * Ξ → |Zu x| + |Zv x| ≤ S * P * Δ * (1 + x) ^ 2) →
      |χ (lam * x) * Zu x| + |χ (lam * x) * Zv x| ≤ S * P * Δ * (1 + x) ^ 2 := by
    intro x hx h
    rcases le_total x (2 * Ξ) with h1 | h1
    · have h2 : |χ (lam * x)| ≤ 1 := by
        rw [abs_of_nonneg (hχ01 _).1]; exact (hχ01 _).2
      rw [abs_mul, abs_mul]
      have h3 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Zu x))
      have h4 := mul_le_mul_of_nonneg_right h2 (abs_nonneg (Zv x))
      linarith [h h1]
    · have h2 : χ (lam * x) = 0 := by
        refine hχ0 _ ?_
        rw [abs_of_nonneg (by positivity)]
        have h3 := mul_le_mul_of_nonneg_left h1 hlam.le
        have h4 : lam * (2 * Ξ) = 2 * R := by rw [hΞ]; field_simp
        linarith
      rw [h2, zero_mul, zero_mul, abs_zero, add_zero]
      positivity
  have hpoly : ∀ {x t : ℝ}, 0 ≤ x → t ≤ S * P * Δ → t ≤ S * P * Δ * (1 + x) ^ 2 := by
    intro x t hx ht
    refine ht.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  intro x hx
  refine red x hx fun hxΞ => ?_
  rcases le_total x ζ with h1 | h1
  · -- the cold interval
    have hx1 : ∀ t ∈ Icc x ζ, t ∈ Icc 0 ζ := fun t ht => ⟨hx.trans ht.1, ht.2⟩
    have hsq : ∀ t ∈ Icc x ζ, t ^ 2 ≤ 1 := fun t ht =>
      pow_le_one₀ (hx.trans ht.1) (ht.2.trans hζ1)
    have hst := hstrip ζ ⟨le_rfl, (hζ1.trans hbh).trans hbg⟩
    have e1 : ∀ t ∈ Icc x ζ, |deriv Zu t| ≤ 2 * a ^ 2 * nc * P * Δ := by
      intro t ht
      have h2 := (hcold t (hx1 t ht)).2.2.1
      have h3 : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν t := by
        unfold gwNu
        refine Real.exp_le_exp.mpr ?_
        have h4 := mul_le_mul_of_nonneg_left (hsq t ht) (by positivity : 0 ≤ a / (2 * ν))
        have h5 : a / ν * t ^ 2 / 2 = a / (2 * ν) * t ^ 2 := by field_simp
        have h6 : -(a / ν * t ^ 2) / 2 = -(a / ν * t ^ 2 / 2) := by ring
        rw [h6, h5]; linarith
      have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (deriv Zu t))
      have h6 : nc * μ * P * Δ ≤
          nc * (2 * a ^ 2 * Real.exp (-(a / (2 * ν)))) * P * Δ := by
        have := mul_le_mul_of_nonneg_left hμhi hnc
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hP0.le) hΔ.le
      have h7 : Real.exp (-(a / (2 * ν))) * |deriv Zu t| ≤
          Real.exp (-(a / (2 * ν))) * (2 * a ^ 2 * nc * P * Δ) := by
        refine (h5.trans (h2.trans h6)).trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h7 (Real.exp_pos _)
    have e2 : ∀ t ∈ Icc x ζ, |deriv Zv t| ≤ nc * P * Δ := by
      intro t ht
      have h2 := (hcold t (hx1 t ht)).2.2.2
      have h3 : Real.exp (-(a / 2)) ≤ gw a t := by
        unfold gw
        refine Real.exp_le_exp.mpr ?_
        have h4 := mul_le_mul_of_nonneg_left (hsq t ht) ha0.le
        linarith
      have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg (deriv Zv t))
      have h6 : |deriv Zv t| ≤ Real.exp (a / 2) * (nc * Δ) := by
        have h7 := mul_le_mul_of_nonneg_left (h5.trans h2) (Real.exp_pos (a / 2)).le
        have h8 : Real.exp (a / 2) * (Real.exp (-(a / 2)) * |deriv Zv t|) = |deriv Zv t| := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        rwa [h8] at h7
      have h7 := mul_le_mul_of_nonneg_right hexpP (by positivity : 0 ≤ nc * Δ)
      linarith
    have v1 := value_of_grad (g := Zu) h1 (fun t ht => (hcold t (hx1 t ht)).1) e1
    have v2 := value_of_grad (g := Zv) h1 (fun t ht => (hcold t (hx1 t ht)).2.1) e2
    refine hpoly hx ?_
    have hlen : ζ - x ≤ 1 := by linarith
    have w1 : 2 * a ^ 2 * nc * P * Δ * (ζ - x) ≤ 2 * a ^ 2 * nc * P * Δ :=
      mul_le_of_le_one_right (by positivity) hlen
    have w2 : nc * P * Δ * (ζ - x) ≤ nc * P * Δ := mul_le_of_le_one_right (by positivity) hlen
    have w3 : nc * P * Δ ≤ 2 * a ^ 2 * nc * P * Δ := by
      have h2 : 1 ≤ 2 * a ^ 2 := by
        have : 1 ≤ a ^ 2 := one_le_pow₀ (by linarith)
        linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ nc * P * Δ)
      linarith
    have w4 : nv * Δ ≤ nv * (P * Δ) := mul_le_mul_of_nonneg_left hΔP hnv
    have w5 : (4 * a ^ 2 * nc + 2 * nv) * (P * Δ) ≤ S * (P * Δ) :=
      mul_le_mul_of_nonneg_right (by rw [hS]; linarith) hPΔ.le
    have w6 : 0 ≤ nv * (P * Δ) := by positivity
    linarith
  rcases le_total x bg with h2 | h2
  · -- the strip
    refine hpoly hx ((hstrip x ⟨h1, h2⟩).trans ?_)
    have w4 : nv * Δ ≤ nv * (P * Δ) := mul_le_mul_of_nonneg_left hΔP hnv
    have w5 : nv * (P * Δ) ≤ S * (P * Δ) :=
      mul_le_mul_of_nonneg_right (by rw [hS]; linarith) hPΔ.le
    linarith
  · -- the hot half-line
    obtain ⟨h3, h4, h5, h6, h7⟩ := hhot x ⟨h2, hxΞ⟩
    have hx1 : 1 ≤ x := (hbh.trans hbg).trans h2
    have hx0 : 0 < x := by linarith
    have hbh0 : 0 < bh := by linarith
    have hsq1 : √(bh / x) ≤ 1 :=
      (Real.sqrt_le_sqrt ((div_le_one hx0).mpr (hbg.trans h2))).trans_eq Real.sqrt_one
    have hsq2 : √(x / bh) ≤ 1 + x := by
      rw [Real.sqrt_le_left (by linarith)]
      have h8 : x / bh ≤ x := div_le_self hx0.le hbh
      have h9 : x ≤ (1 + x) ^ 2 := by
        have : 0 ≤ x ^ 2 := sq_nonneg x
        have e : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
        linarith
      linarith
    have hδ0 : 0 ≤ nδ * Δ := by positivity
    have hE0 : 0 < E x := lt_of_lt_of_le (by positivity) h5
    -- the fuel
    have u1 : |Zu x| ≤ 50 * Cst * a * nδ ^ 2 * (P * Δ) * (1 + x) ^ 2 := by
      have k1 : P ^ (-Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
      have k2 : 1 / 50 * P ^ 2 / x ^ 2 ≤ E x * Real.exp (Qh x) :=
        h5.trans (le_mul_of_one_le_right hE0.le (Real.one_le_exp h4))
      have k3 : 0 < 1 / 50 * P ^ 2 / x ^ 2 := by positivity
      have k4 : Cst * a * (nδ * Δ) ^ 2 * P ^ (-Jf) / (E x * Real.exp (Qh x)) ≤
          Cst * a * (nδ * Δ) ^ 2 * 1 / (1 / 50 * P ^ 2 / x ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left k1 (by positivity)) k3 k2
      have k5 := mul_le_mul k4 hsq1 (Real.sqrt_nonneg _) (by positivity)
      refine (h3.trans k5).trans ?_
      have k6 : Cst * a * (nδ * Δ) ^ 2 * 1 / (1 / 50 * P ^ 2 / x ^ 2) * 1 =
          50 * Cst * a * nδ ^ 2 * (Δ * Δ / P ^ 2) * x ^ 2 := by field_simp
      rw [k6]
      have k7 : Δ * Δ / P ^ 2 ≤ P * Δ := by
        rw [div_le_iff₀ (by positivity)]
        have k8 : Δ * Δ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hΔ1 hΔ.le
        have k9 : Δ * 1 ≤ Δ * P ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hP) hΔ.le
        have e : P * Δ * P ^ 2 = Δ * P ^ 3 := by ring
        rw [e]; linarith
      have k8 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
      exact mul_le_mul (mul_le_mul_of_nonneg_left k7 (by positivity)) k8 (sq_nonneg _) (by positivity)
    -- the temperature
    have u2 : |Zv x| ≤ 2 * (Cm + 2) * nδ * (P * Δ) * (1 + x) ^ 2 := by
      have k1 : 1 + x ≤ (1 + x) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      have k2 : nδ * Δ ≤ nδ * (P * Δ) := mul_le_mul_of_nonneg_left hΔP hnδ
      have k3 : 0 ≤ (Cm + 2) * (nδ * (P * Δ)) := by positivity
      have k4 : (Cm + 2) * (nδ * (P * Δ)) * (1 + x) ≤ (Cm + 2) * (nδ * (P * Δ)) * (1 + x) ^ 2 :=
        mul_le_mul_of_nonneg_left k1 k3
      have k5 : 0 ≤ (Cm + 2) * (nδ * (P * Δ)) * (1 + x) ^ 2 := by positivity
      have k6 : Cm * (nδ * Δ) * √(x / bh) ≤ (Cm + 2) * (nδ * (P * Δ)) * (1 + x) := by
        refine mul_le_mul (mul_le_mul (by linarith) k2 hδ0 (by linarith)) hsq2
          (Real.sqrt_nonneg _) k3
      have k7 : nδ * Δ * (2 - √(bh / x)) ≤ (Cm + 2) * (nδ * (P * Δ)) * (1 + x) := by
        have k8 : nδ * Δ * (2 - √(bh / x)) ≤ nδ * Δ * 2 :=
          mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg (bh / x)]) hδ0
        have k9 : 2 * (nδ * (P * Δ)) ≤ (Cm + 2) * (nδ * (P * Δ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have k10 : (Cm + 2) * (nδ * (P * Δ)) ≤ (Cm + 2) * (nδ * (P * Δ)) * (1 + x) :=
          le_mul_of_one_le_right k3 (by linarith)
        linarith
      rw [abs_le]
      constructor <;> linarith
    have w5 : (50 * Cst * a * nδ ^ 2 + 2 * (Cm + 2) * nδ) * (P * Δ * (1 + x) ^ 2) ≤
        S * (P * Δ * (1 + x) ^ 2) :=
      mul_le_mul_of_nonneg_right (by rw [hS]; linarith) (by positivity)
    linarith

/-- One polynomial for the value envelope. -/
lemma rawvalue_poly (Nc Nv Nδ : PosPoly) {Cm Cst : ℝ} (hCm : 0 ≤ Cm) (hCst : 0 ≤ Cst) :
    ∃ N : PosPoly, ∀ a : ℝ, 1 ≤ a →
      4 * a ^ 2 * Nc.eval a + 2 * Nv.eval a + 50 * Cst * a * Nδ.eval a ^ 2 +
        2 * (Cm + 2) * Nδ.eval a ≤ N.eval a ∧ Nv.eval a ≤ N.eval a := by
  obtain ⟨p1, h1⟩ := posPoly_scale_le 4 (by norm_num) 2 Nc
  obtain ⟨p2, h2⟩ := posPoly_scale_le 2 (by norm_num) 0 Nv
  obtain ⟨p3, h3⟩ := posPoly_mul_le Nδ Nδ
  obtain ⟨p4, h4⟩ := posPoly_scale_le (50 * Cst) (by positivity) 1 p3
  obtain ⟨p5, h5⟩ := posPoly_scale_le (2 * (Cm + 2)) (by positivity) 0 Nδ
  refine ⟨((p1.add p2).add p4).add p5, fun a ha => ?_⟩
  have ha0 : 0 ≤ a := by linarith
  have g1 := h1 a ha
  have g2 := h2 a ha
  have g3 := h3 a ha
  have g4 := h4 a ha
  have g5 := h5 a ha
  rw [pow_zero, mul_one] at g2 g5
  rw [pow_one] at g4
  have g6 : 50 * Cst * a * Nδ.eval a ^ 2 ≤ 50 * Cst * a * p3.eval a := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sq]; exact g3
  have q1 := p1.eval_nonneg ha0
  have q2 := p2.eval_nonneg ha0
  have q4 := p4.eval_nonneg ha0
  have q5 := p5.eval_nonneg ha0
  have q6 := Nv.eval_nonneg ha0
  rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_add]
  constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- **The physical envelope of the cutoff raw field along the chart** (`(filteredprepv6:rawbound)`,
first part): under the conditional regional hypotheses of Theorem `rawprepv5:theorem`, at every time of
`[s₀, s₁]` the cutoff raw field `V = χ(λx)Z` is differentiable at every `x ≥ 0`,
`|V_u(x)| + |V_v(x)| ≤ N(a)PΔ(1 + x)²`, and `|V_u| + |V_v| ≤ N(a)Δ` on the strip `I_{K_out}`. -/
theorem raw_values_chart {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (Q : RawParams) (hJf : 0 ≤ Q.Jf) {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧
        ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
          βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
          ∀ s ∈ Icc s₀ s₁,
            βstar ≤ y.β s ∧ 0 < Q.Δ ν ρ (y.state s) ∧ Q.Δ ν ρ (y.state s) ≤ 1 ∧
            (∀ x, 0 ≤ x → DifferentiableAt ℝ ((y.state s).cutVu ν ρ χ F) x ∧
              DifferentiableAt ℝ ((y.state s).cutVv ν ρ χ T) x) ∧
            (∀ x, 0 ≤ x → |(y.state s).cutVu ν ρ χ F x| + |(y.state s).cutVv ν ρ χ T x| ≤
              N.eval ((y.state s).a ν) * (y.state s).P ν * Q.Δ ν ρ (y.state s) * (1 + x) ^ 2) ∧
            (∀ x ∈ stripSet ((y.state s).P ν) Kout,
              |(y.state s).cutVu ν ρ χ F x| + |(y.state s).cutVv ν ρ χ T x| ≤
                N.eval ((y.state s).a ν) * Q.Δ ν ρ (y.state s)) := by
  have hν0 : 0 < ν := by linarith
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hR := Q.hR
  have hCst := Q.hCst
  have hCm := Q.hCm
  obtain ⟨Kc₁, hKcold⟩ := coldgradv5_gradient_chart_tr hν1 hν2 hρ hp Q.hKm Q.hKmp Q.M₀ Q.Ng Q.Nval
    Q.Ncin Q.Ncgi Q.hCf
  refine ⟨max Kc₁ 21, fun Kc hKc Kh hKh Kg hKg Kout hKout => ?_⟩
  have hKc1 : Kc₁ ≤ Kc := le_trans (le_max_left _ _) hKc
  have hKc21 : (21 : ℝ) ≤ Kc := le_trans (le_max_right _ _) hKc
  have hKh86 : (86 : ℝ) ≤ Kh := by linarith
  have hKin0 : 0 < max Kc Kg := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hKcout : Kc ≤ Kout := by linarith [le_max_left Kc Kg]
  have hKgout : Kg ≤ Kout := by linarith [le_max_right Kc Kg]
  obtain ⟨Ngrad, βs, hβs1, hstrip⟩ := coldgradv5_strip_chart hν1 hν2 hρ Q.hKm Q.hKmp Q.M₀ Q.Ng
    Q.Nval Q.Nsin (Kin := max Kc Kg) (Kout := Kout) hKin0 hKout
  obtain ⟨Nc, βc, hβc1, hcold⟩ := hKcold Kc hKc1 Ngrad
  obtain ⟨Cp, βp, hCp0, hβp1, hpot⟩ := hot_potential_chart hν1 hν2 hρ Q.hKm Q.hKmp Q.M₀ Q.Ng
    (Re := 4 * Q.R) (Kh := Kh) (by positivity) (by linarith)
  obtain ⟨βk, hβk1, hcore⟩ := hotfuel_chart_core hν1 hν2 hρ Q.hKm Q.hKmp Q.M₀ Q.Ng Q.Nδ Q.Nfin
    (K₀ := Kh) (K₁ := Kg) (Rg := 2 * Q.R) (Re := 4 * Q.R) (Cst := Q.Cst) (Cp := Cp) (J := Q.Jf)
    hKh hKg (by positivity) (by linarith) hCst hJf 0
  obtain ⟨CH, βb, hβb1, hbasic⟩ := chart_basic_facts hν1 hν2 hρ Q.hKm Q.hKmp Q.M₀ Q.Ng Q.Nδ hR hKc21
    (192 * Kg)
  obtain ⟨N, hN⟩ := rawvalue_poly Nc Q.Nval Q.Nδ hCm hCst.le
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = max (max βs βc) (max (max βp βk) (max βb 5)) := ⟨_, rfl⟩
  refine ⟨N, βstar, ?_, ?_⟩
  · have : (5 : ℝ) ≤ βstar := by
      rw [hβstar]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  intro F₀ T₀ F T τmax y s₀ s₁ hβs₀ H
  have hβ5 := hβs₀
  rw [hβstar] at hβ5
  simp only [max_le_iff] at hβ5
  obtain ⟨⟨hs_s, hs_c⟩, ⟨hs_p, hs_k⟩, hs_b, hs_5⟩ := hβ5
  have hs01 := H.le
  have hctx := H.ctx
  have hH1 := H.gauge
  have hβmono := beta_mono hctx (by linarith) (fun s hs => (hH1 s hs).2.2.1)
  have hΞe : ∀ t : ℝ, 4 * Q.R / (y.state t).lam ρ = 4 * (y.state t).Xi ρ Q.R :=
    fun t => mul_div_assoc _ _ _
  have hbas := hbasic F₀ T₀ F T τmax y s₀ s₁ hs_b hctx hH1
  -- scalar facts at every time
  have hsc : ∀ t ∈ Icc s₀ s₁,
      (50000 : ℝ) ≤ (y.state t).a ν ∧ (1 : ℝ) ≤ (y.state t).P ν ∧
      Real.exp ((y.state t).a ν / 2) ≤ (y.state t).P ν ∧
      (y.state t).mu ν ≤ 2 * (y.state t).a ν ^ 2 * Real.exp (-((y.state t).a ν / (2 * ν))) ∧
      0 ≤ cutPoint (-Kc) ((y.state t).P ν) ∧ cutPoint (-Kc) ((y.state t).P ν) ≤ 1 ∧
      cutPoint Kg ((y.state t).P ν) ≤ cutPoint Kh ((y.state t).P ν) + 2 / (y.state t).a ν ∧
      cutPoint Kg ((y.state t).P ν) ≤ 2 := by
    intro t ht
    obtain ⟨Fc, -, -, -, -, -, hD, -, -⟩ := hbas t ht
    have ha50 : (50000 : ℝ) ≤ (y.state t).a ν := Fc.cf.ha
    have hP8 : (10 : ℝ) ^ 8 ≤ (y.state t).P ν := Fc.cf.hPb
    have hP1 : (1 : ℝ) ≤ (y.state t).P ν := by
      have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
      linarith
    have hlogP : Real.log ((y.state t).P ν) ≤ (y.state t).a ν := Fc.cf.hlogP
    have hP4 : (y.state t).a ν ^ 4 / 384 ≤ (y.state t).P ν :=
      Pstar_ge_pow4 (a := (y.state t).a ν) (by linarith)
    have hbigK : 768 * (Kc + 1) ≤ (y.state t).a ν := Fc.hbigK
    have hKga : 192 * Kg ≤ (y.state t).a ν := hD
    obtain ⟨-, g2, g3, -⟩ := cut_scalar_facts (Kc := Kc) (Kh := Kh) (Kg := Kg) ha50 hP4 hlogP
      (Real.log_nonneg hP1) (by linarith) hbigK (by linarith) hKg.le hKga
    have hζlo : (1 : ℝ) / 2 ≤ cutPoint (-Kc) ((y.state t).P ν) := by
      have h := Fc.cf.hζ0
      rw [← cutPoint_eq_coldZeta Kc ν (y.β t)] at h
      exact h
    have hζhi : cutPoint (-Kc) ((y.state t).P ν) < 1 := by
      have h := Fc.cf.hζ1
      rw [← cutPoint_eq_coldZeta Kc ν (y.β t)] at h
      exact h
    exact ⟨ha50, hP1, Fc.cf.hexpP, Fc.hmu_hi, by linarith, hζhi.le, g2, g3⟩
  -- the strip
  have hstripc := hstrip F₀ T₀ F T τmax y s₀ s₁ hs01 hs_s hctx hH1 H.strip H.init_strip
  have hmem : ∀ t ∈ Icc s₀ s₁, ∀ M : ℝ, Kc ≤ M → Kg ≤ M →
      ∀ x ∈ Icc (cutPoint (-Kc) ((y.state t).P ν)) (cutPoint Kg ((y.state t).P ν)),
        x ∈ stripSet ((y.state t).P ν) M := by
    intro t ht M h1 h2 x hx
    obtain ⟨-, hP1, -, -, hζ0, -, -, -⟩ := hsc t ht
    exact mem_stripSet_of_cuts (k₁ := Kc) (k₂ := Kg) hP1 (hζ0.trans hx.1) hx.1 hx.2 h1 h2
  have hζg : ∀ t ∈ Icc s₀ s₁, cutPoint (-Kc) ((y.state t).P ν) ≤ cutPoint Kg ((y.state t).P ν) := by
    intro t ht
    exact cutPoint_mono (hsc t ht).2.1 (by linarith)
  -- the cold interval
  have hcoldc := hcold F₀ T₀ F T τmax y s₀ s₁ hs01 hs_c hctx hH1 H.cap
    (fun t ht => by
      have h := H.strip t ht _ (hmem t ht Kout hKcout hKgout _ ⟨le_rfl, hζg t ht⟩)
      have h' : |(y.state t).rawZu ν ρ F (cutPoint (-Kc) ((y.state t).P ν))| +
          |(y.state t).rawZv ν ρ T (cutPoint (-Kc) ((y.state t).P ν))| ≤
            Q.Nval.eval ((y.state t).a ν) * deltaScale Q.M₀ ρ ((y.state t).a ν) (y.β t) := h
      linarith [abs_nonneg ((y.state t).rawZu ν ρ F (cutPoint (-Kc) ((y.state t).P ν)))])
    (fun t ht => hstripc t (Ioo_subset_Icc_self ht) _
      (hmem t (Ioo_subset_Icc_self ht) (max Kc Kg) (le_max_left _ _) (le_max_right _ _) _
        ⟨le_rfl, hζg t (Ioo_subset_Icc_self ht)⟩))
    H.init_cold
  -- the hot potential
  have hpotc := hpot F₀ T₀ F T τmax y s₀ s₁ hs_p hctx hH1
  have hv2 : ∀ t ∈ Icc s₀ s₁,
      ∀ x ∈ Icc (cutPoint Kh ((y.state t).P ν)) (4 * (y.state t).Xi ρ Q.R),
      (y.state t).rawZv ν ρ T x ≤ 2 := by
    intro t ht x hx
    obtain ⟨-, hΔpos, -, hδ1, -, -, -, -, -⟩ := hbas t ht
    have h := (H.hot_temp t ht x hx).2
    have hδ1' : Q.δ ν ρ (y.state t) ≤ 1 := hδ1
    have hΔpos' : 0 < Q.Δ ν ρ (y.state t) := hΔpos
    have h50 := (hsc t ht).1
    have hδ0 : 0 ≤ Q.δ ν ρ (y.state t) := mul_nonneg (Q.Nδ.eval_nonneg (by linarith)) hΔpos'.le
    have hsq : 0 ≤ √(cutPoint Kh ((y.state t).P ν) / x) := Real.sqrt_nonneg _
    linarith [mul_nonneg hδ0 hsq]
  obtain ⟨-, -, -, -, -, -, -, -, -, hrefs, -, hbar, hfacts⟩ :=
    hcore F₀ T₀ F T τmax y s₀ s₁ hs_k hctx hH1
      (fun t ht x hx => H.hot_fuel t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)
      (fun t ht x hx => (hpotc t ht x hx (hv2 t ht x ⟨hx.1, hx.2.trans_eq (hΞe t)⟩)).2.2)
      (fun x hx => H.init_fuel x ⟨hx.1, hx.2.trans_eq (hΞe s₀)⟩)
  have hs₀I : s₀ ∈ Icc s₀ s₁ := ⟨le_rfl, hs01⟩
  -- differentiability of the raw field at the initial time
  have hdiff0 : ∀ x ∈ Ico 0 (4 * (y.state s₀).Xi ρ Q.R),
      DifferentiableAt ℝ ((y.state s₀).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s₀).rawZv ν ρ T) x := by
    intro x hx
    obtain ⟨ha50, hP1, -, -, hζ0, -, hgc, -⟩ := hsc s₀ hs₀I
    obtain ⟨-, -, -, -, -, -, -, hprof, -⟩ := hbas s₀ hs₀I
    have ha0' : (0 : ℝ) < (y.state s₀).a ν := by linarith
    rcases le_total x (cutPoint (-Kc) ((y.state s₀).P ν)) with h1 | h1
    · obtain ⟨d1, d2, -⟩ := H.init_cold x ⟨hx.1, h1⟩
      exact ⟨d1, d2⟩
    rcases le_or_gt x (cutPoint Kg ((y.state s₀).P ν)) with h2 | h2
    · obtain ⟨d1, d2, -⟩ := H.init_strip x (hmem s₀ hs₀I Kout hKcout hKgout x ⟨h1, h2⟩)
      exact ⟨d1, d2⟩
    · have hbhg : cutPoint Kh ((y.state s₀).P ν) < x :=
        lt_of_le_of_lt (cutPoint_mono hP1 hKg.le) h2
      have hF := (H.init_fuel x ⟨hbhg, hx.2⟩).1
      have hf := (hprof x).1
      refine ⟨hF.sub hf, ?_⟩
      rcases lt_or_ge x (cutPoint Kh ((y.state s₀).P ν) + 3 / (y.state s₀).a ν) with h3 | h3
      · exact (H.init_temp_near x ⟨hbhg, h3⟩).1
      · refine (H.init_temp_far x ⟨?_, hx.2⟩).1
        have : 1 / (y.state s₀).a ν < 3 / (y.state s₀).a ν :=
          div_lt_div_of_pos_right (by norm_num) ha0'
        linarith
  -- a fixed time
  intro s hs
  obtain ⟨ha50, hP1, hexpP, hμhi, hζ0, hζ1, hgc, hg2⟩ := hsc s hs
  obtain ⟨Fc, hΔpos, hΔ1, hδ1, hlam0, hlam, hD, hprof, hdpos⟩ := hbas s hs
  have hΔpos' : 0 < Q.Δ ν ρ (y.state s) := hΔpos
  have hΔ1' : Q.Δ ν ρ (y.state s) ≤ 1 := hΔ1
  have ha1 : (1 : ℝ) ≤ (y.state s).a ν := by linarith
  have hP0 : 0 < (y.state s).P ν := by linarith
  have hΞdef : (y.state s).Xi ρ Q.R = Q.R / (y.state s).lam ρ := rfl
  have hΞ0 : 0 < (y.state s).Xi ρ Q.R := by rw [hΞdef]; positivity
  obtain ⟨-, -, -, hbh1, hbhg⟩ := hfacts s hs
  have hbh1' : 1 ≤ cutPoint Kh ((y.state s).P ν) := hbh1
  have hbhg' : cutPoint Kh ((y.state s).P ν) ≤ cutPoint Kg ((y.state s).P ν) := hbhg
  have hdiffs : ∀ x ∈ Ico 0 (4 * (y.state s).Xi ρ Q.R),
      DifferentiableAt ℝ ((y.state s).rawZu ν ρ F) x ∧
      DifferentiableAt ℝ ((y.state s).rawZv ν ρ T) x := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]; exact hdiff0
    · exact fun x _ => hdpos h x
  -- differentiability of the cutoff field
  have hdV : ∀ (Zf : ℝ → ℝ), (∀ x ∈ Ico 0 (4 * (y.state s).Xi ρ Q.R), DifferentiableAt ℝ Zf x) →
      ∀ x, 0 ≤ x → DifferentiableAt ℝ (fun x => χ ((y.state s).lam ρ * x) * Zf x) x := by
    intro Zf hZf x hx
    rcases lt_or_ge x (4 * (y.state s).Xi ρ Q.R) with h1 | h1
    · have hχd : Differentiable ℝ χ := hχ.1.differentiable (by norm_num)
      have h2 : DifferentiableAt ℝ (fun x => χ ((y.state s).lam ρ * x)) x :=
        (hχd _).comp x (differentiableAt_id.const_mul _)
      exact h2.mul (hZf x ⟨hx, h1⟩)
    · have h2 : (fun x => χ ((y.state s).lam ρ * x) * Zf x) =ᶠ[𝓝 x] fun _ => 0 := by
        have h3 : 2 * (y.state s).Xi ρ Q.R < x := by linarith
        filter_upwards [Ioi_mem_nhds h3] with t ht
        have ht' : 2 * (y.state s).Xi ρ Q.R < t := ht
        have h4 : χ ((y.state s).lam ρ * t) = 0 := by
          refine hχ.2.2.2.2 _ ?_
          rw [abs_of_nonneg (mul_nonneg hlam0.le (by linarith))]
          have h5 := mul_le_mul_of_nonneg_left ht'.le hlam0.le
          have h6 : (y.state s).lam ρ * (2 * (y.state s).Xi ρ Q.R) = 2 * Q.R := by
            rw [hΞdef]; field_simp
          linarith
        rw [h4, zero_mul]
      exact h2.differentiableAt_iff.mpr (differentiableAt_const _)
  refine ⟨hβs₀.trans (hβmono s hs), hΔpos', hΔ1', fun x hx =>
    ⟨hdV _ (fun t ht => (hdiffs t ht).1) x hx, hdV _ (fun t ht => (hdiffs t ht).2) x hx⟩, ?_, ?_⟩
  · -- the envelope
    have hhot : ∀ x ∈ Icc (cutPoint Kg ((y.state s).P ν)) (2 * (y.state s).Xi ρ Q.R),
        |(y.state s).rawZu ν ρ F x| ≤ Q.Cst * (y.state s).a ν *
          (Q.Nδ.eval ((y.state s).a ν) * Q.Δ ν ρ (y.state s)) ^ 2 * (y.state s).P ν ^ (-Q.Jf) /
            (profEvalE ν (y.β s) x *
              Real.exp (lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))) *
              √(cutPoint Kh ((y.state s).P ν) / x) ∧
        0 ≤ lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x) ∧
        1 / 50 * (y.state s).P ν ^ 2 / x ^ 2 ≤ profEvalE ν (y.β s) x ∧
        -(Q.Cm * (Q.Nδ.eval ((y.state s).a ν) * Q.Δ ν ρ (y.state s)) *
          √(x / cutPoint Kh ((y.state s).P ν))) ≤ (y.state s).rawZv ν ρ T x ∧
        (y.state s).rawZv ν ρ T x ≤ Q.Nδ.eval ((y.state s).a ν) * Q.Δ ν ρ (y.state s) *
          (2 - √(cutPoint Kh ((y.state s).P ν) / x)) := by
      intro x hx
      have hx0 : 0 < x := by linarith [hx.1]
      have hxh : cutPoint Kh ((y.state s).P ν) ≤ x := hbhg'.trans hx.1
      have hx4Ξ : x ≤ 4 * (y.state s).Xi ρ Q.R := by linarith [hx.2]
      have hmem4 : x ∈ Icc (cutPoint Kh ((y.state s).P ν)) (4 * (y.state s).Xi ρ Q.R) := ⟨hxh, hx4Ξ⟩
      obtain ⟨hF0, hFb⟩ := H.hot_fuel s hs x hmem4
      obtain ⟨hvlo, hvhi⟩ := H.hot_temp s hs x hmem4
      obtain ⟨hQ, -, -⟩ := hpotc s hs x ⟨hxh, hx4Ξ.trans_eq (hΞe s).symm⟩ (hv2 s hs x hmem4)
      have e3 : 2 * (y.state s).Xi ρ Q.R = 2 * Q.R * (1 / (y.state s).lam ρ) := by
        rw [hΞdef]; ring
      obtain ⟨-, hf0, hfb, -, hE⟩ := hrefs s hs x hx.1 (hx.2.trans_eq e3)
      have hfb' : refF canonK canonK' ν (y.β s) x ≤ Q.Fbar ν ρ Kh (y.state s) x :=
        hfb.trans_eq (hbar s hs x hx0)
      have hZu : (y.state s).rawZu ν ρ F x =
          (y.state s).fullFuel ν ρ F x - refF canonK canonK' ν (y.β s) x := by
        have := fullFuel_eq ν ρ F y s x
        linarith
      refine ⟨?_, hQ, hE, hvlo, hvhi⟩
      show |(y.state s).rawZu ν ρ F x| ≤ Q.Fbar ν ρ Kh (y.state s) x
      rw [hZu, abs_le]
      constructor <;> linarith
    have h1 := rawvalue_regional (a := (y.state s).a ν) (P := (y.state s).P ν)
      (Δ := Q.Δ ν ρ (y.state s)) (μ := (y.state s).mu ν) (ν := ν)
      (ζ := cutPoint (-Kc) ((y.state s).P ν)) (bh := cutPoint Kh ((y.state s).P ν))
      (bg := cutPoint Kg ((y.state s).P ν)) (Ξ := (y.state s).Xi ρ Q.R) (Jf := Q.Jf) (R := Q.R)
      (lam := (y.state s).lam ρ) (nc := Nc.eval ((y.state s).a ν))
      (nv := Q.Nval.eval ((y.state s).a ν)) (nδ := Q.Nδ.eval ((y.state s).a ν)) (Cm := Q.Cm)
      (Cst := Q.Cst) (χ := χ) (Zu := (y.state s).rawZu ν ρ F) (Zv := (y.state s).rawZv ν ρ T)
      (E := profEvalE ν (y.β s)) (Qh := fun x => lawQB ρ ((y.state s).B ρ) ((y.state s).yh ν x))
      ha50 hP1 hexpP hμhi hΔpos' hΔ1' hν1 hζ1 hbh1' hbhg' hJf hχ hlam0 hΞdef
      (Nc.eval_nonneg (by linarith)) (Q.Nval.eval_nonneg (by linarith))
      (Q.Nδ.eval_nonneg (by linarith)) hCm hCst.le
      (fun x hx => by
        have hx4 : x < 4 * (y.state s).Xi ρ Q.R := by
          have h4 : 4 ≤ (y.state s).Xi ρ Q.R := by
            rw [hΞdef, le_div_iff₀ hlam0]; linarith
          linarith [hx.2]
        obtain ⟨d1, d2⟩ := hdiffs x ⟨hx.1, hx4⟩
        obtain ⟨g1, g2⟩ := hcoldc s hs x hx
        exact ⟨d1, d2, g1, g2⟩)
      (fun x hx => H.strip s hs x (hmem s hs Kout hKcout hKgout x hx)) hhot
    intro x hx
    refine (h1 x hx).trans ?_
    have h2 := (hN ((y.state s).a ν) ha1).1
    have h3 : 0 ≤ (y.state s).P ν * Q.Δ ν ρ (y.state s) * (1 + x) ^ 2 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h2 h3
    linarith
  · -- the strip
    intro x hx
    have h1 := H.strip s hs x hx
    have h2 := (hN ((y.state s).a ν) ha1).2
    have h3 := mul_le_mul_of_nonneg_right h2 hΔpos'.le
    have h4 : |χ ((y.state s).lam ρ * x)| ≤ 1 := by
      rw [abs_of_nonneg (hχ.2.2.1 _).1]; exact (hχ.2.2.1 _).2
    show |χ ((y.state s).lam ρ * x) * (y.state s).rawZu ν ρ F x| +
      |χ ((y.state s).lam ρ * x) * (y.state s).rawZv ν ρ T x| ≤ _
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul_of_nonneg_right h4 (abs_nonneg ((y.state s).rawZu ν ρ F x))
    have h6 := mul_le_mul_of_nonneg_right h4 (abs_nonneg ((y.state s).rawZv ν ρ T x))
    linarith

/-- **Theorem `rawprepv5:theorem` along the chart, with the bundled hypotheses** `RawRegional` (see
`rawprepv5_theorem_chart`). -/
theorem rawprep_bundled {ν : ℝ} {ρ : ℕ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ)
    (hp : pExp ρ < ν⁻¹) (Q : RawParams) {H Jsp : ℝ} (hH : 6 ≤ H) (hJsp : 4 ≤ Jsp) (hJf : H ≤ Q.Jf)
    {χ : ℝ → ℝ} (hχ : IsPhysCutoff Q.R χ) :
    ∃ Kc₀ : ℝ, ∀ Kc ≥ Kc₀, ∀ Kh : ℝ, 20 * (Q.Jf + 2 * pExp ρ + 4) + 7 ≤ Kh →
      ∀ Kg : ℝ, Kh < Kg → ∀ Kout : ℝ, max Kc Kg < Kout → ∀ Kp : ℝ, Kg ≤ Kp →
      ∃ (N : PosPoly) (βstar : ℝ), 1 < βstar ∧ ∀ q : ℕ, ∃ Nq : PosPoly,
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ s₁ : ℝ),
        βstar ≤ y.β s₀ → RawRegional ν ρ Q Kc Kh Kout F₀ T₀ F T τmax y s₀ s₁ →
        ∀ s ∈ Icc s₀ s₁, ∀ (a P μ Δ : ℝ) (DVu DVv : ℝ → ℝ),
          a = (y.state s).a ν → P = (y.state s).P ν → μ = (y.state s).mu ν →
          Δ = Q.Δ ν ρ (y.state s) →
          DVu = Dyn.dilOp ((y.state s).cutVu ν ρ χ F) →
          DVv = Dyn.dilOp ((y.state s).cutVv ν ρ χ T) →
          IntegrableOn (fun x => |DVu x| * gwNu a ν x) (Ioi 0) ∧
          IntegrableOn (fun x => DVu x ^ 2 * gwNu a ν x) (Ioi 0) ∧
          IntegrableOn (fun x => (((1 + x) ^ q * (DVu x / (P * Δ))) ^ 2 +
            ((1 + x) ^ q * (DVv x / (P * Δ))) ^ 2) * gw a x) (Ioi 0) ∧
          prepFnNorm a P H Jsp Kp (fun x => DVu x / (P * Δ)) (fun x => DVv x / (P * Δ)) ≤
            N.eval a ∧
          (∀ x ∈ Icc (0 : ℝ) 3, |DVu x| + |DVv x| ≤ N.eval a * P * Δ) ∧
          xNuMass a ν DVu ≤ N.eval a * μ * P * Δ ∧
          xNuNorm a ν DVu ≤ N.eval a * √μ * P * Δ ∧
          (∀ x, 0 ≤ x → |DVu x / (P * Δ)| + |DVv x / (P * Δ)| ≤ N.eval a * (1 + x) ^ 4) ∧
          x2Norm a (fun x => (1 + x) ^ q * (DVu x / (P * Δ)))
            (fun x => (1 + x) ^ q * (DVv x / (P * Δ))) ≤ Nq.eval a / √P := by
  obtain ⟨Kc₀, h⟩ := rawprepv5_theorem_chart hν1 hν2 hρ hp Q.hKm Q.hKmp Q.M₀ Q.Ng Q.Nδ Q.Nval Q.Ncin
    Q.Ncgi Q.Nsin Q.Nhin Q.Nfin Q.hR Q.hCf Q.hCm Q.hCst hH hJsp hJf hχ
  refine ⟨Kc₀, fun Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp => ?_⟩
  obtain ⟨N, βstar, hβ1, h2⟩ := h Kc hKc Kh hKh Kg hKg Kout hKout Kp hKp
  refine ⟨N, βstar, hβ1, fun q => ?_⟩
  obtain ⟨Nq, h3⟩ := h2 q
  refine ⟨Nq, ?_⟩
  intro F₀ T₀ F T τmax y s₀ s₁ hβ H s hs a P μ Δ DVu DVv ea eP eμ eΔ eu ev
  obtain ⟨-, i2, i3, i4, i5, -, i7, i8, i9, i10, i11, -⟩ :=
    h3 F₀ T₀ F T τmax y s₀ s₁ H.le hβ H.ctx H.gauge H.cap H.strip H.hot_temp H.hot_fuel H.init_cold
      H.init_strip H.init_temp_near H.init_temp_far H.init_fuel s hs
  rw [ea, eP, eμ, eΔ, eu, ev]
  exact ⟨i2, i3, i4, i5, i7, i8, i9, i10, i11⟩

end ThermoBlowup.DynCold
