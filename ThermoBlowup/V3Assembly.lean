import ThermoBlowup.CentralEnv

/-!
# Regularity, matching and assembly of the reference family: `hotregv4:Frechet`, `zonev3:C1`,
`inputv3:all-premises`, `cutv3:overlap`, `cutv3:explicit-beta`, `cutv3:global-C1`,
`assemblev3:theorem`

* Lemma `hotregv4:Frechet`: `taylor_remainder_lipschitz` (a Lipschitz derivative gives
  `‖f(x + h) - f(x) - Df(x)h‖ ≤ L‖h‖²`), `Phi_hot_le_one` (`Φ(ε) = ∫_0^∞e^{-u-εu²/2} ≤ 1`).
* Lemma `zonev3:C1`: `backward_value_chain`, `terminal_taylor_bound` (`Ψ(Z) = Ψ'(Z) = 0`,
  `|Ψ''| ≤ M` give `|Ψ'(x)| ≤ M(Z - x)` and `|Ψ(x)| ≤ M(Z - x)²`).
* Proposition `inputv3:all-premises`: `cold_normalization` (`Le^w(βνU) = βe^wU`),
  `cold_slope_identity` (`ν√(a/ν)k(b) = aξ_zg(b)`).
* Lemma `cutv3:overlap`: `hot_riccati_root` (`ρ_r` solves `νρ² + axρ = e^w - μ`), `va_flux_equation`
  (`v_a' = axv_a + 2a`).
* Lemma `cutv3:explicit-beta`: `log_beta_derivative` (`D_β log λ_K = 1`), `explicit_beta_chain`
  (`CβPq₋ ≤ CKa/β⁴`).
* Corollary `cutv3:global-C1`: `elasticity_lipschitz` (`|βμ'| ≤ Cμ` gives
  `|log μ(β₂) - log μ(β₁)| ≤ C|log β₂ - log β₁|`), `strictMono_of_elasticity` (`βa' ≥ c > 0`).
* Theorem `assemblev3:theorem`: `P_definition` (`P = (2e^{max w}/ν)^{1/2} ⟺ e^{max w} = νP²/2`),
  `eta_coordinate`.
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `hotregv4:Frechet` -/

/-- **Lemma `hotregv4:Frechet`, the Taylor remainder.** If `f` has Fréchet derivative `f'` with
`‖f'(y) - f'(x)‖ ≤ L‖y - x‖`, then `‖f(x + h) - f(x) - f'(x)h‖ ≤ L‖h‖²`. -/
theorem taylor_remainder_lipschitz {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {x h : E} {L : ℝ}
    (hf : ∀ y, HasFDerivAt f (f' y) y) (hL : ∀ y, ‖f' y - f' x‖ ≤ L * ‖y - x‖) :
    ‖f (x + h) - f x - f' x h‖ ≤ L * ‖h‖ ^ 2 := by
  rcases eq_or_ne h 0 with h0 | h0
  · subst h0; simp
  have hL0 : 0 ≤ L := by
    have h1 := hL (x + h)
    rw [add_sub_cancel_left] at h1
    have h2 : 0 < ‖h‖ := norm_pos_iff.mpr h0
    have h3 := norm_nonneg (f' (x + h) - f' x)
    by_contra hneg
    have : L * ‖h‖ < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) h2
    linarith
  set g : E → F := fun y => f y - f' x y with hg
  have hgd : ∀ y ∈ Metric.closedBall x ‖h‖, HasFDerivWithinAt g (f' y - f' x)
      (Metric.closedBall x ‖h‖) y := by
    intro y _
    exact ((hf y).sub (f' x).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ y ∈ Metric.closedBall x ‖h‖, ‖f' y - f' x‖ ≤ L * ‖h‖ := by
    intro y hy
    calc ‖f' y - f' x‖ ≤ L * ‖y - x‖ := hL y
      _ ≤ L * ‖h‖ := mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm]) hL0
  have hmem1 : x ∈ Metric.closedBall x ‖h‖ := Metric.mem_closedBall_self (norm_nonneg h)
  have hmem2 : x + h ∈ Metric.closedBall x ‖h‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
  have key := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hgd hbound
    hmem1 hmem2
  have e : g (x + h) - g x = f (x + h) - f x - f' x h := by
    simp only [hg, map_add]; abel
  rw [e, add_sub_cancel_left] at key
  calc ‖f (x + h) - f x - f' x h‖ ≤ L * ‖h‖ * ‖h‖ := key
    _ = L * ‖h‖ ^ 2 := by ring

/-- **Lemma `hotregv4:Frechet`.** For `ε ≥ 0`: `Φ(ε) = ∫_0^∞e^{-u-εu²/2}du ≤ ∫_0^∞e^{-u} = 1`. -/
theorem Phi_hot_le_one {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u - ε * u ^ 2 / 2) ≤ 1 := by
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 (by norm_num : (0 : ℝ) < 1))
    simpa using this
  have hle : ∀ u ∈ Ioi (0 : ℝ), Real.exp (-u - ε * u ^ 2 / 2) ≤ Real.exp (-u) := by
    intro u _
    apply Real.exp_le_exp.mpr
    have : 0 ≤ ε * u ^ 2 / 2 := by positivity
    linarith
  have hint2 : IntegrableOn (fun u : ℝ => Real.exp (-u - ε * u ^ 2 / 2)) (Ioi 0) := by
    refine Integrable.mono' hint (by fun_prop : Continuous fun u : ℝ => Real.exp (-u - ε * u ^ 2 / 2)).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hle u hu
  calc ∫ u in Ioi (0 : ℝ), Real.exp (-u - ε * u ^ 2 / 2) ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) :=
        setIntegral_mono_on hint2 hint measurableSet_Ioi hle
    _ = 1 := by
        have := integral_exp_neg_Ioi_zero
        simpa using this

/-! ### Lemma `zonev3:C1` -/

/-- **Lemma `zonev3:C1`, backward values.** `|p'| ≤ S` on `[x, Z]` gives
`|p(x)| ≤ |p(Z)| + (Z - x)S`. -/
theorem backward_value_chain {p p' : ℝ → ℝ} {x Z S : ℝ} (hxZ : x ≤ Z)
    (hd : ∀ t, HasDerivAt p (p' t) t) (hS : ∀ t ∈ Icc x Z, |p' t| ≤ S) :
    |p x| ≤ |p Z| + (Z - x) * S := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := p) (f' := p')
    (s := Icc x Z) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hS t ht) (convex_Icc x Z)
    (right_mem_Icc.mpr hxZ) (left_mem_Icc.mpr hxZ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x Z,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ Z - x)] at h
  have := abs_sub_abs_le_abs_sub (p x) (p Z)
  linarith

/-- **Lemma `zonev3:C1`, the terminal value problem.** If `Ψ(Z) = Ψ'(Z) = 0` and `|Ψ''| ≤ M` on
`[x, Z]`, then `|Ψ'(x)| ≤ M(Z - x)` and `|Ψ(x)| ≤ M(Z - x)²`. -/
theorem terminal_taylor_bound {Ψ Ψ' Ψ'' : ℝ → ℝ} {x Z M : ℝ} (hxZ : x ≤ Z)
    (h1 : ∀ t, HasDerivAt Ψ (Ψ' t) t) (h2 : ∀ t, HasDerivAt Ψ' (Ψ'' t) t)
    (hZ0 : Ψ Z = 0) (hZ1 : Ψ' Z = 0) (hM : ∀ t ∈ Icc x Z, |Ψ'' t| ≤ M) :
    |Ψ' x| ≤ M * (Z - x) ∧ |Ψ x| ≤ M * (Z - x) ^ 2 := by
  have hd1 : ∀ t ∈ Icc x Z, |Ψ' t| ≤ M * (Z - x) := by
    intro t ht
    have := backward_value_chain (p := Ψ') ht.2 h2
      (fun s hs => hM s ⟨le_trans ht.1 hs.1, hs.2⟩)
    rw [hZ1, abs_zero, zero_add] at this
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM Z ⟨hxZ, le_refl Z⟩)
    have : (Z - t) * M ≤ M * (Z - x) := by nlinarith [ht.1]
    linarith
  refine ⟨hd1 x (left_mem_Icc.mpr hxZ), ?_⟩
  have := backward_value_chain (p := Ψ) hxZ h1 hd1
  rw [hZ0, abs_zero, zero_add] at this
  nlinarith

/-! ### Proposition `inputv3:all-premises` -/

/-- **Proposition `inputv3:all-premises`, the cold normalization.** With `f = βνU` and
`L = ν⁻¹`: `Le^wf = βe^wU`. -/
theorem cold_normalization {ν β U Ew : ℝ} (hν : ν ≠ 0) : ν⁻¹ * Ew * (β * ν * U) = β * Ew * U := by
  field_simp

/-- **Proposition `inputv3:all-premises`, the cold zero slope.** With `k_ξ = √(a/ν)k(b)`,
`b = ξ_z√(a/ν)` and `k = bg`: `νk_ξ = aξ_zg(b)` (`a ≥ 0`, `ν > 0`). -/
theorem cold_slope_identity {a ν ξ g : ℝ} (ha : 0 ≤ a) (hν : 0 < ν) :
    ν * (√(a / ν) * ((ξ * √(a / ν)) * g)) = a * ξ * g := by
  have h : √(a / ν) * √(a / ν) = a / ν := Real.mul_self_sqrt (by positivity)
  calc ν * (√(a / ν) * ((ξ * √(a / ν)) * g)) = ν * (√(a / ν) * √(a / ν)) * ξ * g := by ring
    _ = a * ξ * g := by rw [h]; field_simp

/-! ### Lemma `cutv3:overlap` -/

/-- **Lemma `cutv3:overlap`, the hot Riccati root.** If `D = a²x²/(4ν²) + (e^w - μ)/ν ≥ 0` and
`ρ = -ax/(2ν) + √D`, then `νρ² + axρ = e^w - μ`. -/
theorem hot_riccati_root {a x ν Ew μ : ℝ} (hν : 0 < ν)
    (hD : 0 ≤ a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (Ew - μ) / ν) :
    ν * (-(a * x) / (2 * ν) + √(a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (Ew - μ) / ν)) ^ 2 +
      a * x * (-(a * x) / (2 * ν) + √(a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (Ew - μ) / ν)) = Ew - μ := by
  set D := a ^ 2 * x ^ 2 / (4 * ν ^ 2) + (Ew - μ) / ν with hDdef
  have hs : √D ^ 2 = D := Real.sq_sqrt hD
  have e : ν * (-(a * x) / (2 * ν) + √D) ^ 2 + a * x * (-(a * x) / (2 * ν) + √D) =
      ν * √D ^ 2 - a ^ 2 * x ^ 2 / (4 * ν) := by
    field_simp; ring
  rw [e, hs, hDdef]
  field_simp
  ring

/-- **Lemma `cutv3:overlap`, the free thermal flux.** For `a > 0`,
`v_a(x) = -2ae^{ax²/2}∫_x^∞e^{-at²/2}dt` satisfies `v_a' = axv_a + 2a`. -/
theorem va_flux_equation {a x : ℝ} (ha : 0 < a) :
    HasDerivAt (fun x => -(2 * a) * (Real.exp (a / 2 * x ^ 2) *
        ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * 1))
      (a * x * (-(2 * a) * (Real.exp (a / 2 * x ^ 2) *
        ∫ t in Ioi x, Real.exp (-(a / 2) * t ^ 2) * 1)) + 2 * a) x := by
  have hint : Integrable (fun t => Real.exp (-(a / 2) * t ^ 2) * (fun _ : ℝ => (1 : ℝ)) t) := by
    simpa using integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < a / 2)
  have h := (Tq_hasDerivAt (a := a) (x := x) (g := fun _ => (1 : ℝ)) continuous_const hint).const_mul
    (-(2 * a))
  refine h.congr_deriv ?_
  ring

/-! ### Lemma `cutv3:explicit-beta` -/

/-- **Lemma `cutv3:explicit-beta`, `D_β log λ_K = 1`.** For `λ_K = βc` (`c > 0`, `β > 0`):
`∂_β log λ_K = 1/β`, so `β∂_β log λ_K = 1`. -/
theorem log_beta_derivative {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    HasDerivAt (fun β => Real.log (β * c)) (1 / β) β ∧ β * (1 / β) = 1 := by
  constructor
  · have h := ((hasDerivAt_id' β).mul_const c).log (by positivity)
    refine h.congr_deriv ?_
    field_simp
  · field_simp

/-- **Lemma `cutv3:explicit-beta`, equation `cutv3:beta-map`.** If `q₋ ≤ K/β⁶` and `P ≤ aβ`
(`β > 0`, `C ≥ 0`), then `CβPq₋ ≤ CKa/β⁴`. -/
theorem explicit_beta_chain {C β P q K a : ℝ} (hβ : 0 < β) (hC : 0 ≤ C) (hP0 : 0 ≤ P)
    (hq0 : 0 ≤ q) (hq : q ≤ K / β ^ 6) (hP : P ≤ a * β) :
    C * β * P * q ≤ C * K * a / β ^ 4 := by
  have h1 : C * β * P * q ≤ C * β * (a * β) * (K / β ^ 6) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hP (by positivity)) hq hq0
    have : 0 ≤ a * β := le_trans hP0 hP
    positivity
  have e : C * β * (a * β) * (K / β ^ 6) = C * K * a / β ^ 4 := by field_simp
  linarith

/-! ### Corollary `cutv3:global-C1` -/

/-- **Corollary `cutv3:global-C1`, `|β μ'| ≤ Cμ`.** If `μ > 0` is differentiable on `(0, ∞)` with
`|βμ'(β)| ≤ Cμ(β)`, then `|log μ(β₂) - log μ(β₁)| ≤ C|log β₂ - log β₁|`. -/
theorem elasticity_lipschitz {μ μ' : ℝ → ℝ} {C β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (hpos : ∀ β, 0 < β → 0 < μ β) (hd : ∀ β, 0 < β → HasDerivAt μ (μ' β) β)
    (hel : ∀ β, 0 < β → |β * μ' β| ≤ C * μ β) :
    |Real.log (μ β₂) - Real.log (μ β₁)| ≤ C * |Real.log β₂ - Real.log β₁| := by
  set g : ℝ → ℝ := fun s => Real.log (μ (Real.exp s)) with hg
  have hgd : ∀ s, HasDerivAt g (μ' (Real.exp s) * Real.exp s / μ (Real.exp s)) s := by
    intro s
    have h1 := (hd (Real.exp s) (Real.exp_pos s)).comp s (Real.hasDerivAt_exp s)
    have h2 := h1.log (hpos _ (Real.exp_pos s)).ne'
    exact h2
  have hgb : ∀ s, |μ' (Real.exp s) * Real.exp s / μ (Real.exp s)| ≤ C := by
    intro s
    have hp := hpos _ (Real.exp_pos s)
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm (μ' _)]
    exact hel _ (Real.exp_pos s)
  have h := lipschitz_of_deriv_bound (b₁ := Real.log β₂) (b₂ := Real.log β₁) hgd hgb
  simp only [hg, Real.exp_log hβ₁, Real.exp_log hβ₂] at h
  exact h

/-- **Corollary `cutv3:global-C1`, `βa' ≥ c > 0`.** Then `a` is strictly increasing on
`(0, ∞)`. -/
theorem strictMono_of_elasticity {A A' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hd : ∀ β, 0 < β → HasDerivAt A (A' β) β) (hel : ∀ β, 0 < β → c ≤ β * A' β) :
    StrictMonoOn A (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun β hβ => (hd β hβ).continuousAt.continuousWithinAt
  · intro β hβ
    rw [interior_Ioi] at hβ
    rw [(hd β hβ).deriv]
    have h1 := hel β hβ
    have hβ0 : (0 : ℝ) < β := hβ
    rcases le_or_gt (A' β) 0 with hneg | hpos'
    · have : β * A' β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ0.le hneg
      linarith
    · exact hpos'

/-! ### Theorem `assemblev3:theorem` -/

/-- **Theorem `assemblev3:theorem`, the reaction-zone scale.** For `ν > 0`:
`P = √(2e^{max w}/ν)` gives `e^{max w} = νP²/2`. -/
theorem P_definition {Ew ν : ℝ} (hν : 0 < ν) (hE : 0 ≤ Ew) :
    Ew = ν * (√(2 * Ew / ν)) ^ 2 / 2 := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp

/-- **Theorem `assemblev3:theorem`, the inner coordinate.** `η = c₀ + P(ξ - 1)` iff
`ξ = 1 + (η - c₀)/P` (`P ≠ 0`). -/
theorem eta_coordinate {η ξ c0 P : ℝ} (hP : P ≠ 0) : η = c0 + P * (ξ - 1) ↔ ξ = 1 + (η - c0) / P := by
  constructor
  · intro h; rw [h]; field_simp; ring
  · intro h; rw [h]; field_simp; ring

end ThermoBlowup
