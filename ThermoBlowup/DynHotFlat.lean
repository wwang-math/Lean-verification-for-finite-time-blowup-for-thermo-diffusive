/-
# Reference estimates on a fixed physical annulus (Lemma `hotflatv5:reference`)

For the constructed family and a chart state on the path, uniformly on the sampled annulus
`4R/λ ≤ x ≤ 6R/λ`:

* `(hotflatv5:depth)`    `y_h = −B + 2 log P_b − 2 log(λx) + O(1)`,
* `(hotflatv5:spatial)`  `|w₀′| + x|w₀″| ≤ C/x`, `|xw₀′ + 2| = o(1)`, `|ẇ₀| ≤ C`,
* `a_eff/a → 1`, `(𝒲_h)_s = o(a)`, `B_s/a → 2`,
* `(hotflatv5:slow)`     `δ → 0`, `|δ_s| ≤ Ceδ`, `|(b_h)_s/b_h| ≤ N(a)e`,

with `δ = N_δ(a)β^{1−p}`, `b_h = 1 + (K_h log P_b − c₀)/P_b`; all limits are uniform once the
parameter is large.  The statement is pointwise in time: it uses the gauge `(coldtrajv5:gauge)`
and the chart equations for `β`, `K` at the time `s` only.

* `hot_flat_static` — the static part for the extended profile at `x ≥ 3`;
* `clock_derivs` — the clock identities `(𝒲_h)_s = 𝒲̇e + 2h_s`, `B_s = (𝒲_h)_s + 2a_eff`;
* `hotflatv5_reference_chart` — the lemma at one time of the path;
* `hotflatv5_reference_interval` — the same on a chart interval, in the form of the statement
  `hotflatv5_reference_statement` of the dynamic statement layer, with the hypothesis that the
  parameter is large on the whole interval (the "minimum parameter along the path").
-/
import ThermoBlowup.DynColdDepth
import ThermoBlowup.HotFlatFamily

open Real Set Filter Topology
open ThermoBlowup.Dyn

namespace ThermoBlowup.DynCold

/-! ### Smallness of polynomials in `a` against negative powers of `β` -/

/-- A polynomial in `a ≤ 3 log β` times a negative power of `β` is small for large `β`. -/
lemma poly_rpow_small (C : ℝ) (k : ℕ) {κ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ a : ℝ, 0 ≤ a → a ≤ 3 * Real.log β →
      C * a ^ k * β ^ (-κ) ≤ η := by
  obtain ⟨β₀, h⟩ := Filter.eventually_atTop.mp (eventually_poly_le_rpow (C / η) k hκ)
  refine ⟨max β₀ 1, le_max_right _ _, fun β hβ a ha0 ha => ?_⟩
  have hβ1 : 1 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < β := by linarith
  have h1 := h β (le_trans (le_max_left _ _) hβ) a ha0 ha
  have hpos : 0 < β ^ κ := Real.rpow_pos_of_pos hβ0 _
  have h2 : C * a ^ k ≤ η * β ^ κ := by
    have := mul_le_mul_of_nonneg_left h1 hη.le
    have e : η * (C / η * a ^ k) = C * a ^ k := by field_simp
    linarith
  rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, div_le_iff₀ hpos]
  exact h2

/-- The product of two positive polynomials and a monomial, times a negative power of `β`, is
small for large `β`, uniformly for `1 ≤ a ≤ 3 log β`. -/
lemma posPoly_prod_small (p q : PosPoly) (m : ℕ) (c : ℝ) (hc : 0 ≤ c) {κ η : ℝ} (hκ : 0 < κ)
    (hη : 0 < η) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∀ β ≥ β₀, ∀ a : ℝ, 1 ≤ a → a ≤ 3 * Real.log β →
      p.eval a * q.eval a * (c * a ^ m) * β ^ (-κ) ≤ η := by
  obtain ⟨β₀, hβ₀, h⟩ := poly_rpow_small
    ((∑ k ∈ Finset.range (p.deg + 1), p.coeff k) *
      (∑ k ∈ Finset.range (q.deg + 1), q.coeff k) * c) (p.deg + q.deg + m) hκ hη
  refine ⟨β₀, hβ₀, fun β hβ a ha1 ha => ?_⟩
  have ha0 : 0 ≤ a := by linarith
  have hβ0 : 0 < β := by linarith
  have hp := posPoly_eval_le p ha1
  have hq := posPoly_eval_le q ha1
  have hpq : p.eval a * q.eval a ≤
      (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) * a ^ p.deg *
        ((∑ k ∈ Finset.range (q.deg + 1), q.coeff k) * a ^ q.deg) :=
    mul_le_mul hp hq (q.eval_nonneg ha0) (mul_nonneg (posPoly_sum_nonneg p) (pow_nonneg ha0 _))
  have hcm : 0 ≤ c * a ^ m := mul_nonneg hc (pow_nonneg ha0 _)
  have hr : 0 ≤ β ^ (-κ) := Real.rpow_nonneg hβ0.le _
  calc p.eval a * q.eval a * (c * a ^ m) * β ^ (-κ)
      ≤ (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) * a ^ p.deg *
          ((∑ k ∈ Finset.range (q.deg + 1), q.coeff k) * a ^ q.deg) * (c * a ^ m) *
          β ^ (-κ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpq hcm) hr
    _ = (∑ k ∈ Finset.range (p.deg + 1), p.coeff k) *
          (∑ k ∈ Finset.range (q.deg + 1), q.coeff k) * c * a ^ (p.deg + q.deg + m) *
          β ^ (-κ) := by
        rw [pow_add, pow_add]; ring
    _ ≤ η := h β hβ a ha0 ha

lemma eighty_log_le {P : ℝ} (hP : (10 : ℝ) ^ 8 ≤ P) : 80 * Real.log P ≤ P := by
  have hP0 : 0 < P := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have hs0 : 0 < √P := Real.sqrt_pos.mpr hP0
  have hs : (160 : ℝ) ≤ √P := (Real.le_sqrt' (by norm_num)).mpr (by norm_num; linarith)
  have h1 : Real.log P = 2 * Real.log (√P) := by
    rw [Real.log_sqrt hP0.le]; ring
  have h2 := Real.log_le_sub_one_of_pos hs0
  have h3 : √P * √P = P := Real.mul_self_sqrt hP0.le
  have h4 : 160 * √P ≤ √P * √P := mul_le_mul_of_nonneg_right hs hs0.le
  rw [h1]
  linarith

/-! ### The chart thresholds -/

/-- `2𝒲̇ ≤ pB` for `β ≥ max(e, 8ρK₊)` and `0 < K ≤ K₊`. -/
lemma two_calWdot_le {ρ : ℕ} (hρ : 2 ≤ ρ) {β K Kplus : ℝ} (he : Real.exp 1 ≤ β) (hK0 : 0 < K)
    (hK : K ≤ Kplus) (h8 : 8 * (ρ : ℝ) * Kplus ≤ β) :
    2 * calWdot β ≤ pExp ρ * chartB ρ β K := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hβpos : 0 < β := lt_of_lt_of_le (Real.exp_pos 1) he
  have hlog : 1 ≤ Real.log β := by
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hWd : calWdot β ≤ 4 := by
    unfold calWdot
    have : 2 / Real.log β ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hρKpos : 0 < (ρ : ℝ) * K := mul_pos hρ0 hK0
  have hρK8 : 8 * ((ρ : ℝ) * K) ≤ β := by
    have := mul_le_mul_of_nonneg_left hK hρ0.le
    linarith
  have hx8 : 8 ≤ β / ((ρ : ℝ) * K) := by
    rw [le_div_iff₀ hρKpos]; exact hρK8
  have hBge : β / ((ρ : ℝ) * K) ≤ chartB ρ β K := by
    unfold chartB
    exact Real.self_le_rpow_of_one_le (by linarith) hp1.le
  have hB8 : 8 ≤ chartB ρ β K := hx8.trans hBge
  nlinarith

/-- `7β log β ≤ B` for large `β`, uniformly for `0 < K ≤ K₊`. -/
lemma chartB_ge_seven {ρ : ℕ} (hρ : 2 ≤ ρ) {Kplus : ℝ} (hKp : 0 < Kplus) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β ≥ β₁, ∀ K : ℝ, 0 < K → K ≤ Kplus →
      7 * β * Real.log β ≤ chartB ρ β K := by
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hκ : 0 < pExp ρ - 1 := by linarith
  have hρK : 0 < ((ρ : ℝ) * Kplus) ^ pExp ρ := Real.rpow_pos_of_pos (mul_pos hρ0 hKp) _
  obtain ⟨β₁, h₁⟩ := Filter.eventually_atTop.mp
    (eventually_poly_le_rpow (7 * ((ρ : ℝ) * Kplus) ^ pExp ρ) 1 hκ)
  refine ⟨max β₁ 2, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun β hβ K hK0 hK => ?_⟩
  have hβ2 : (2 : ℝ) ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 < β := by linarith
  have hlog0 : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
  have hb := (chartB_bounds hρ hβ0 hK0 le_rfl hK).1
  have h1' := h₁ β (le_trans (le_max_left _ _) hβ) (Real.log β) hlog0 (by linarith)
  rw [pow_one] at h1'
  have hpow : β ^ pExp ρ = β * β ^ (pExp ρ - 1) := by
    have : pExp ρ = 1 + (pExp ρ - 1) := by ring
    conv_lhs => rw [this]
    rw [Real.rpow_add hβ0, Real.rpow_one]
  refine le_trans ?_ hb
  rw [le_div_iff₀ hρK, hpow]
  have := mul_le_mul_of_nonneg_left h1' hβ0.le
  linarith

/-! ### The static part -/

/-- **Lemma `hotflatv5:reference`, `(hotflatv5:depth)` and `(hotflatv5:spatial)`, for the
extended profile of the statement layer** at every `x ≥ 3`. -/
lemma hot_flat_static :
    ∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ x ≥ (3 : ℝ),
      |Dyn.profW ν β x - (2 * Real.log (Dyn.refP ν β) - 2 * Real.log x)| ≤ Real.log 50 ∧
      |Dyn.profW' ν β x| + x * |deriv (Dyn.profW' ν β) x| ≤ 6 / x ∧
      |x * Dyn.profW' ν β x + 2| ≤ 3 / refA ν β ∧
      |refSdotV ν β x| ≤ 450 ∧
      DifferentiableAt ℝ (Dyn.profW' ν β) x ∧
      DifferentiableAt ℝ (fun β' => Dyn.profW ν β' x) β := by
  obtain ⟨βH, hH⟩ := hot_flat_reference_family canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨βA, hA⟩ := asm_facts canonColdFamily
  refine ⟨max βH (max βZ βA), fun β hβ ν hν x hx => ?_⟩
  have bH : βH ≤ β := le_trans (le_max_left _ _) hβ
  have bZ : βZ ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have bA : βA ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  obtain ⟨hy, hy0⟩ := hZ β bZ ν hν
  have F := hA β bA ν hν _ hy hy0
  have hR2 : aR β (mZero canonK canonK' β ν) < 2 := F.hR2
  have hP8 : (10 : ℝ) ^ 8 ≤ Pstar (famA canonK canonK' ν β) := F.hPb
  have hP0 : 0 < Pstar (famA canonK canonK' ν β) := by
    have : (0 : ℝ) < 10 ^ 8 := by norm_num
    linarith
  have h80 := eighty_log_le hP8
  have hxge : aR β (mZero canonK canonK' β ν) +
      20 * (1 + 3) * Real.log (Pstar (famA canonK canonK' ν β)) /
        Pstar (famA canonK canonK' ν β) ≤ x := by
    have : 20 * (1 + 3) * Real.log (Pstar (famA canonK canonK' ν β)) /
        Pstar (famA canonK canonK' ν β) ≤ 1 := by
      rw [div_le_one hP0]; linarith
    linarith
  obtain ⟨h1, ⟨w'', hw'', h2⟩, h3, ⟨wd, hwd, h4⟩⟩ := hH β bH ν hν x hxge
  have hx0 : 0 < x := by linarith
  have hWx : Dyn.profW ν β x = asmW canonK canonK' β ν (mZero canonK canonK' β ν) x := by
    show asmW canonK canonK' β ν (mZero canonK canonK' β ν) |x| = _
    rw [abs_of_pos hx0]
  have hW'x : Dyn.profW' ν β x = asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x :=
    ite_eq_left hx0.le
  have hev : Dyn.profW' ν β =ᶠ[𝓝 x] asmW' canonK canonK' β ν (mZero canonK canonK' β ν) := by
    filter_upwards [lt_mem_nhds hx0] with z hz
    exact ite_eq_left (le_of_lt hz)
  have hd : deriv (Dyn.profW' ν β) x = w'' := (hw''.congr_of_eventuallyEq hev).deriv
  have e : (fun β' => Dyn.profW ν β' x) =
      fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x := by
    funext β'
    show asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) |x| = _
    rw [abs_of_pos hx0]
  refine ⟨?_, ?_, ?_, ?_, (hw''.congr_of_eventuallyEq hev).differentiableAt, ?_⟩
  · rw [hWx]; exact h1
  · rw [hW'x, hd]; exact h2
  · rw [hW'x]; exact h3
  · show |β * deriv (fun β' => Dyn.profW ν β' x) β| ≤ 450
    rw [e, hwd.deriv]; exact h4
  · rw [e]; exact hwd.differentiableAt

/-! ### The clock identities -/

/-- **The clock identities `(hotflatv5:clocks)`**: `(𝒲_h)_s = 𝒲̇e + 2h_s` and
`B_s = (𝒲_h)_s + 2a_eff`, from `B = 𝒲_h − 2 log λ` and `λ_s = −a_eff λ`. -/
lemma clock_derivs {ν : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) (y : ChartTraj) {s : ℝ}
    (hβ1 : 1 < y.β s) (hK0 : 0 < y.K s)
    (hB : 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s))
    (hdβ : HasDerivAt y.β ((y.state s).phiBeta ν ρ) s)
    (hdK : HasDerivAt y.K ((y.state s).phiK ν) s) (hdh : DifferentiableAt ℝ y.h s) :
    HasDerivAt (fun t => (y.state t).Wh)
      (calWdot (y.β s) * (y.state s).speedE ν ρ + 2 * deriv y.h s) s ∧
    HasDerivAt (fun t => (y.state t).B ρ)
      (calWdot (y.β s) * (y.state s).speedE ν ρ + 2 * deriv y.h s +
        2 * (refA ν (y.β s) + y.cVel ν s)) s := by
  have hh := hdh.hasDerivAt
  have hβ0 : 0 < y.β s := by linarith
  have hdβ' : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := hdβ
  have hW0 : HasDerivAt (fun t => calW (y.β t))
      (calWdot (y.β s) * (y.state s).speedE ν ρ) s := by
    have h := hasDerivAt_calW hdβ' hβ1
    convert h using 1
    field_simp
  have hWh : HasDerivAt (fun t => (y.state t).Wh)
      (calWdot (y.β s) * (y.state s).speedE ν ρ + 2 * deriv y.h s) s :=
    hW0.add (hh.const_mul 2)
  obtain ⟨-, hlam, -, -⟩ := chart_derivs (ν := ν) hρ y hβ1 hK0 hB hdβ hdK hh
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hne : (y.state s).lam ρ ≠ 0 := hlam0.ne'
  have hlam' : HasDerivAt (fun t => (y.state t).lam ρ)
      (-((refA ν (y.β s) + y.cVel ν s) * (y.state s).lam ρ)) s := hlam
  have hlog : HasDerivAt (fun t => Real.log ((y.state t).lam ρ))
      (-(refA ν (y.β s) + y.cVel ν s)) s := by
    have h2 := hlam'.log hne
    convert h2 using 1
    field_simp
  have hBeq : (fun t => (y.state t).B ρ) =
      fun t => (y.state t).Wh - 2 * Real.log ((y.state t).lam ρ) := by
    funext t
    show chartB ρ (y.β t) (y.K t) = calW (y.β t) + 2 * y.h t -
      2 * Real.log (Real.exp ((calW (y.β t) - chartB ρ (y.β t) (y.K t)) / 2 + y.h t))
    rw [Real.log_exp]; ring
  refine ⟨hWh, ?_⟩
  rw [hBeq]
  have := hWh.sub (hlog.const_mul 2)
  convert this using 1
  ring

/-! ### The slow quantities `δ` and `b_h` -/

/-- `|δ_s| ≤ (3 deg N_δ + p)eδ` for `δ = N_δ(a(β))β^{1−p}` along `β_s = βe`, when
`0 ≤ βa′(β) ≤ 3` and `a ≥ 1`. -/
lemma delta_deriv_bound (Nδ : PosPoly) {af βf : ℝ → ℝ} {s a' e p : ℝ} (hp1 : 1 < p)
    (hβ0 : 0 < βf s) (ha1 : 1 ≤ af (βf s)) (he0 : 0 ≤ e)
    (hdβ : HasDerivAt βf (βf s * e) s) (ha' : HasDerivAt af a' (βf s))
    (ha'0 : 0 ≤ a' * βf s) (ha'3 : a' * βf s ≤ 3) :
    DifferentiableAt ℝ (fun t => Nδ.eval (af (βf t)) * (βf t) ^ (1 - p)) s ∧
    |deriv (fun t => Nδ.eval (af (βf t)) * (βf t) ^ (1 - p)) s| ≤
      (3 * (Nδ.deg : ℝ) + p) * e * (Nδ.eval (af (βf s)) * (βf s) ^ (1 - p)) := by
  have ha0 : 0 < af (βf s) := by linarith
  have hdeg : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
  have hat : HasDerivAt (fun t => af (βf t)) (a' * (βf s * e)) s :=
    HasDerivAt.comp (h₂ := af) s ha' hdβ
  have hN : HasDerivAt (fun t => Nδ.eval (af (βf t)))
      (Nδ.derivEval (af (βf s)) * (a' * (βf s * e))) s :=
    HasDerivAt.comp (h₂ := Nδ.eval) s (Nδ.hasDerivAt_eval _) hat
  have hpow : HasDerivAt (fun t => (βf t) ^ (1 - p))
      (βf s * e * (1 - p) * (βf s) ^ (1 - p - 1)) s :=
    hdβ.rpow_const (Or.inl hβ0.ne')
  have hδd : HasDerivAt (fun t => Nδ.eval (af (βf t)) * (βf t) ^ (1 - p))
      (Nδ.derivEval (af (βf s)) * (a' * (βf s * e)) * (βf s) ^ (1 - p) +
        Nδ.eval (af (βf s)) * (βf s * e * (1 - p) * (βf s) ^ (1 - p - 1))) s :=
    hN.mul hpow
  refine ⟨hδd.differentiableAt, ?_⟩
  rw [hδd.deriv]
  have hββ : βf s * (βf s) ^ (1 - p - 1) = (βf s) ^ (1 - p) := by
    have : (1 : ℝ) - p = 1 + (1 - p - 1) := by ring
    conv_rhs => rw [this]
    rw [Real.rpow_add hβ0, Real.rpow_one]
  have hr0 : 0 ≤ (βf s) ^ (1 - p) := Real.rpow_nonneg hβ0.le _
  have hNe0 : 0 < Nδ.eval (af (βf s)) := Nδ.eval_pos ha0.le
  have hNd0 : 0 ≤ Nδ.derivEval (af (βf s)) := Nδ.derivEval_nonneg ha0.le
  have hNd : Nδ.derivEval (af (βf s)) ≤ (Nδ.deg : ℝ) * Nδ.eval (af (βf s)) := by
    have h := Nδ.derivEval_div_eval_le ha0
    rw [div_le_iff₀ hNe0] at h
    have h2 : (Nδ.deg : ℝ) / af (βf s) ≤ (Nδ.deg : ℝ) := div_le_self hdeg ha1
    exact h.trans (mul_le_mul_of_nonneg_right h2 hNe0.le)
  have eform : Nδ.derivEval (af (βf s)) * (a' * (βf s * e)) * (βf s) ^ (1 - p) +
        Nδ.eval (af (βf s)) * (βf s * e * (1 - p) * (βf s) ^ (1 - p - 1)) =
      e * (βf s) ^ (1 - p) *
        (Nδ.derivEval (af (βf s)) * (a' * βf s) + (1 - p) * Nδ.eval (af (βf s))) := by
    rw [← hββ]; ring
  rw [eform, abs_mul, abs_of_nonneg (mul_nonneg he0 hr0)]
  have hbr : |Nδ.derivEval (af (βf s)) * (a' * βf s) + (1 - p) * Nδ.eval (af (βf s))| ≤
      (3 * (Nδ.deg : ℝ) + p) * Nδ.eval (af (βf s)) := by
    rw [abs_le]
    have u1 : Nδ.derivEval (af (βf s)) * (a' * βf s) ≤
        (Nδ.deg : ℝ) * Nδ.eval (af (βf s)) * 3 :=
      mul_le_mul hNd ha'3 ha'0 (mul_nonneg hdeg hNe0.le)
    have u2 : 0 ≤ Nδ.derivEval (af (βf s)) * (a' * βf s) := mul_nonneg hNd0 ha'0
    have hpN : Nδ.eval (af (βf s)) ≤ p * Nδ.eval (af (βf s)) :=
      le_mul_of_one_le_left hNe0.le hp1.le
    have hdN : 0 ≤ (Nδ.deg : ℝ) * Nδ.eval (af (βf s)) := mul_nonneg hdeg hNe0.le
    constructor <;> linarith
  have hstep := mul_le_mul_of_nonneg_left hbr (mul_nonneg he0 hr0)
  refine hstep.trans (le_of_eq ?_)
  ring

/-- `|(b_h)_s/b_h| ≤ (6K_h + 8)e` for `b_h = 1 + (K_h log P − c₀)/P` along `β_s = βe`, when
`|βP′(β)| ≤ 3P` and `P ≥ 2`. -/
lemma cut_deriv_bound {Pf βf : ℝ → ℝ} {s P' e Kh : ℝ} (hKh : 0 < Kh) (he0 : 0 ≤ e)
    (hP2 : 2 ≤ Pf (βf s)) (hdβ : HasDerivAt βf (βf s * e) s)
    (hP' : HasDerivAt Pf P' (βf s)) (hP'b : |βf s * P'| ≤ 3 * Pf (βf s)) :
    DifferentiableAt ℝ (fun t => cutPoint Kh (Pf (βf t))) s ∧
    |deriv (fun t => cutPoint Kh (Pf (βf t))) s / cutPoint Kh (Pf (βf s))| ≤
      (6 * Kh + 8) * e := by
  have hP0 : 0 < Pf (βf s) := by linarith
  have hP1 : 1 ≤ Pf (βf s) := by linarith
  have hPt : HasDerivAt (fun t => Pf (βf t)) (P' * (βf s * e)) s :=
    HasDerivAt.comp (h₂ := Pf) s hP' hdβ
  have hlogP : HasDerivAt (fun t => Real.log (Pf (βf t)))
      (P' * (βf s * e) / Pf (βf s)) s := hPt.log hP0.ne'
  have hnum : HasDerivAt (fun t => Kh * Real.log (Pf (βf t)) - innerC0)
      (Kh * (P' * (βf s * e) / Pf (βf s))) s :=
    (hlogP.const_mul Kh).sub_const innerC0
  have hbh : HasDerivAt (fun t => cutPoint Kh (Pf (βf t)))
      ((Kh * (P' * (βf s * e) / Pf (βf s)) * Pf (βf s) -
        (Kh * Real.log (Pf (βf s)) - innerC0) * (P' * (βf s * e))) / Pf (βf s) ^ 2) s :=
    (hnum.div hPt hP0.ne').const_add 1
  refine ⟨hbh.differentiableAt, ?_⟩
  rw [hbh.deriv]
  obtain ⟨hc1, hc2⟩ := innerC0_bounds
  have hlogP0 : 0 ≤ Real.log (Pf (βf s)) := Real.log_nonneg hP1
  have hlogPle : Real.log (Pf (βf s)) ≤ Pf (βf s) - 1 := Real.log_le_sub_one_of_pos hP0
  have hKL0 : 0 ≤ Kh * Real.log (Pf (βf s)) := mul_nonneg hKh.le hlogP0
  have hKL1 : Kh * Real.log (Pf (βf s)) ≤ Kh * (Pf (βf s) - 1) :=
    mul_le_mul_of_nonneg_left hlogPle hKh.le
  have hKP : Kh * 1 ≤ Kh * Pf (βf s) := mul_le_mul_of_nonneg_left hP1 hKh.le
  -- `b_h ≥ 1/2`
  have hbh0 : (1 : ℝ) / 2 ≤ cutPoint Kh (Pf (βf s)) := by
    unfold cutPoint
    have : -(1 / 2 : ℝ) ≤ (Kh * Real.log (Pf (βf s)) - innerC0) / Pf (βf s) := by
      rw [le_div_iff₀ hP0]
      linarith
    linarith
  have hbhpos : 0 < cutPoint Kh (Pf (βf s)) := by linarith
  rw [abs_div, abs_of_pos hbhpos, div_le_iff₀ hbhpos]
  have hP2pos : (0 : ℝ) < Pf (βf s) ^ 2 := by positivity
  have enum : (Kh * (P' * (βf s * e) / Pf (βf s)) * Pf (βf s) -
        (Kh * Real.log (Pf (βf s)) - innerC0) * (P' * (βf s * e))) / Pf (βf s) ^ 2 =
      (βf s * P') * e * (Kh - Kh * Real.log (Pf (βf s)) + innerC0) / Pf (βf s) ^ 2 := by
    field_simp
    ring
  rw [enum, abs_div, abs_of_pos hP2pos, div_le_iff₀ hP2pos]
  have hfac : |Kh - Kh * Real.log (Pf (βf s)) + innerC0| ≤ (Kh + 5 / 4) * Pf (βf s) := by
    rw [abs_le]
    constructor <;> linarith
  have hprod : |βf s * P' * e * (Kh - Kh * Real.log (Pf (βf s)) + innerC0)| ≤
      3 * Pf (βf s) * e * ((Kh + 5 / 4) * Pf (βf s)) := by
    rw [abs_mul, abs_mul, abs_of_nonneg he0]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hP'b he0) hfac (abs_nonneg _)
      (mul_nonneg (by positivity) he0)
  refine hprod.trans ?_
  have hee : 0 ≤ e * Pf (βf s) ^ 2 := mul_nonneg he0 hP2pos.le
  have h1 : 3 * Kh + 15 / 4 ≤ (6 * Kh + 8) * cutPoint Kh (Pf (βf s)) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * Kh + 8)
      (by linarith : (0 : ℝ) ≤ cutPoint Kh (Pf (βf s)) - 1 / 2)
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hee
  calc 3 * Pf (βf s) * e * ((Kh + 5 / 4) * Pf (βf s))
      = (3 * Kh + 15 / 4) * (e * Pf (βf s) ^ 2) := by ring
    _ ≤ (6 * Kh + 8) * cutPoint Kh (Pf (βf s)) * (e * Pf (βf s) ^ 2) := h2
    _ = (6 * Kh + 8) * e * cutPoint Kh (Pf (βf s)) * Pf (βf s) ^ 2 := by ring

/-! ### The lemma at one time of the path -/

set_option maxHeartbeats 1600000 in
/-- **Lemma `hotflatv5:reference` for the constructed family, at one time of the path.** For
`1/2 ≤ ν < 1`, integer `ρ ≥ 2`, `0 < K₋ ≤ K₊`, polynomials `M₀, N_g, N_δ`, a physical radius
`R > 0` and a cut constant `K_h > 0` there are a constant `C`, a polynomial `N` and, for every
`ε > 0`, a threshold `β_ε` such that for every chart trajectory and every time `s` with
`β(s) ≥ β_ε` at which the gauge `(coldtrajv5:gauge)` and the chart equations for `β`, `K` hold
and `h` is differentiable:

* on `4R/λ ≤ x ≤ 6R/λ`: `|y_h − (−B + 2 log P_b − 2 log(λx))| ≤ C`, `|w₀′| + x|w₀″| ≤ C/x`,
  `|xw₀′ + 2| ≤ ε`, `|ẇ₀| ≤ C`;
* `|a_eff/a − 1| ≤ ε`, `|(𝒲_h)_s| ≤ εa`, `|B_s/a − 2| ≤ ε`;
* `δ ≤ ε`, `|δ_s| ≤ Ceδ`, `|(b_h)_s/b_h| ≤ N(a)e`;
* every derivative in these assertions is a genuine derivative (`𝒲_h`, `B`, `δ`, `b_h` are
  differentiable at `s`; `w₀′` is differentiable in `x` and `w₀` in the parameter on the
  annulus). -/
theorem hotflatv5_reference_chart {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ : PosPoly) {R Kh : ℝ} (hR : 0 < R) (hKh : 0 < Kh) :
    ∃ (Cconst : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Cconst ∧ 1 < βstar ∧
      ∀ ε : ℝ, 0 < ε → ∃ βε ≥ βstar, ∀ (y : ChartTraj) (s : ℝ),
        βε ≤ y.β s →
        Kminus / 2 ≤ y.K s → y.K s ≤ Kplus →
        0 ≤ (y.state s).speedE ν ρ →
        (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) →
        |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
          Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) →
        HasDerivAt y.β ((y.state s).phiBeta ν ρ) s →
        HasDerivAt y.K ((y.state s).phiK ν) s →
        DifferentiableAt ℝ y.h s →
        (∀ x ∈ Icc (4 * R / (y.state s).lam ρ) (6 * R / (y.state s).lam ρ),
          |(y.state s).yh ν x - (-((y.state s).B ρ) + 2 * Real.log ((y.state s).P ν) -
            2 * Real.log ((y.state s).lam ρ * x))| ≤ Cconst ∧
          |Dyn.profW' ν (y.β s) x| + x * |deriv (Dyn.profW' ν (y.β s)) x| ≤ Cconst / x ∧
          |x * Dyn.profW' ν (y.β s) x + 2| ≤ ε ∧
          |refSdotV ν (y.β s) x| ≤ Cconst) ∧
        |y.aEff ν s / refA ν (y.β s) - 1| ≤ ε ∧
        |deriv (fun t => (y.state t).Wh) s| ≤ ε * refA ν (y.β s) ∧
        |deriv (fun t => (y.state t).B ρ) s / refA ν (y.β s) - 2| ≤ ε ∧
        Nδ.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) ≤ ε ∧
        |deriv (fun t => Nδ.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) s| ≤
          Cconst * (y.state s).speedE ν ρ *
            (Nδ.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ∧
        |deriv (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) s /
            cutPoint Kh (Dyn.refP ν (y.β s))| ≤
          N.eval (refA ν (y.β s)) * (y.state s).speedE ν ρ ∧
        -- every derivative above is a genuine derivative
        (DifferentiableAt ℝ (fun t => (y.state t).Wh) s ∧
          DifferentiableAt ℝ (fun t => (y.state t).B ρ) s ∧
          DifferentiableAt ℝ (fun t => Nδ.eval (refA ν (y.β t)) * (y.β t) ^ (1 - pExp ρ)) s ∧
          DifferentiableAt ℝ (fun t => cutPoint Kh (Dyn.refP ν (y.β t))) s) ∧
        (∀ x ∈ Icc (4 * R / (y.state s).lam ρ) (6 * R / (y.state s).lam ρ),
          DifferentiableAt ℝ (Dyn.profW' ν (y.β s)) x ∧
          DifferentiableAt ℝ (fun β' => Dyn.profW ν β' x) (y.β s)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hρ0 : (0 : ℝ) < ρ := by linarith
  have hp1 : 1 < pExp ρ := one_lt_pExp (by linarith)
  have hKp : 0 < Kplus := lt_of_lt_of_le hKm hKmp
  have hdeg : (0 : ℝ) ≤ (Nδ.deg : ℝ) := Nat.cast_nonneg _
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := hot_flat_static
  obtain ⟨βB, hβB1, hBB⟩ := chartB_ge_seven hρ hKp
  obtain ⟨β5, hβ5, h5⟩ := posPoly_prod_small Ng M₀ 1 8 (by norm_num)
    (κ := pExp ρ - 1) (η := 1 / 2) (by linarith) (by norm_num)
  obtain ⟨βstar, hβstar⟩ : ∃ b : ℝ, b = max (max βC βS) (max (max βB β5)
      (max (max (Real.exp 1) (8 * (ρ : ℝ) * Kplus)) (max 5 |Real.log (4 * R / 3)|))) := ⟨_, rfl⟩
  have hsC : βC ≤ βstar := by rw [hβstar]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hsS : βS ≤ βstar := by rw [hβstar]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hsB : βB ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hs5 : β5 ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hsE : Real.exp 1 ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hs8 : 8 * (ρ : ℝ) * Kplus ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hs55 : (5 : ℝ) ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hsR : |Real.log (4 * R / 3)| ≤ βstar := by
    rw [hβstar]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  refine ⟨450 + 3 * (Nδ.deg : ℝ) + pExp ρ, PosPoly.const (6 * Kh + 8) (by positivity), βstar,
    by linarith, by linarith, fun ε hε => ?_⟩
  obtain ⟨β6, hβ6, h6⟩ := posPoly_prod_small Ng M₀ 1 8 (by norm_num)
    (κ := pExp ρ - 1) (η := ε / 2) (by linarith) (by positivity)
  obtain ⟨β7, hβ7, h7⟩ := posPoly_prod_small Ng (PosPoly.const 1 one_pos) 0 4 (by norm_num)
    (κ := pExp ρ) (η := ε / 2) (by linarith) (by positivity)
  obtain ⟨β8, hβ8, h8⟩ := posPoly_prod_small Nδ (PosPoly.const 1 one_pos) 0 1 (by norm_num)
    (κ := pExp ρ - 1) (η := ε) (by linarith) hε
  refine ⟨max βstar (max (max β6 β7) (max β8 (Real.exp (3 / ε)))), le_max_left _ _, ?_⟩
  intro y s hβ hK1 hK2 he0 he1 hbhc hdβ hdK hdh
  -- the thresholds at `β = β(s)`
  have hβs : βstar ≤ y.β s := le_trans (le_max_left _ _) hβ
  have hb6 : β6 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hb7 : β7 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hβ
  have hb8 : β8 ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hbε : Real.exp (3 / ε) ≤ y.β s :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hβ
  have hβ5' : (5 : ℝ) ≤ y.β s := hs55.trans hβs
  have hβ0 : 0 < y.β s := by linarith
  have hβ1 : 1 < y.β s := by linarith
  -- the reference facts
  have Fc := hCF (y.β s) (hsC.trans hβs) ν hνI
  have ha50 : (50000 : ℝ) ≤ refA ν (y.β s) := Fc.ha
  have ha1 : (1 : ℝ) ≤ refA ν (y.β s) := by linarith
  have ha0 : (0 : ℝ) < refA ν (y.β s) := by linarith
  have halog : refA ν (y.β s) ≤ 3 * Real.log (y.β s) := Fc.halog
  have hloga : Real.log (y.β s) ≤ refA ν (y.β s) := Fc.hloga
  have hlog6 : (10 : ℝ) ^ 6 ≤ Real.log (y.β s) := Fc.hlogβ
  have hlog1 : 1 ≤ Real.log (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 6 := by norm_num
    linarith
  have hPb8 : (10 : ℝ) ^ 8 ≤ Dyn.refP ν (y.β s) := Fc.hPb
  have hP1 : (1 : ℝ) ≤ Dyn.refP ν (y.β s) := by
    have : (1 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  have hP0 : 0 < Dyn.refP ν (y.β s) := by linarith
  have hK0 : 0 < y.K s := by linarith
  have hBW : 2 * calWdot (y.β s) ≤ pExp ρ * chartB ρ (y.β s) (y.K s) :=
    two_calWdot_le hρ (hsE.trans hβs) hK0 hK2 (hs8.trans hβs)
  have hB7 : 7 * y.β s * Real.log (y.β s) ≤ chartB ρ (y.β s) (y.K s) :=
    hBB (y.β s) (hsB.trans hβs) (y.K s) hK0 hK2
  -- the small quantities
  have hexp : (y.β s) ^ (1 - pExp ρ) = (y.β s) ^ (-(pExp ρ - 1)) := by
    congr 1; ring
  have hσ0 : 0 ≤ Ng.eval (refA ν (y.β s)) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    mul_nonneg (Ng.eval_nonneg ha0.le)
      (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
  have hσform : ∀ η : ℝ,
      Ng.eval (refA ν (y.β s)) * M₀.eval (refA ν (y.β s)) * (8 * refA ν (y.β s) ^ 1) *
        (y.β s) ^ (-(pExp ρ - 1)) ≤ η →
      Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) *
        (4 * refA ν (y.β s) + 4) ≤ η := by
    intro η h
    rw [hexp]
    have h48 : 4 * refA ν (y.β s) + 4 ≤ 8 * refA ν (y.β s) ^ 1 := by rw [pow_one]; linarith
    have hnn : 0 ≤ Ng.eval (refA ν (y.β s)) *
        (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (-(pExp ρ - 1))) :=
      mul_nonneg (Ng.eval_nonneg ha0.le)
        (mul_nonneg (M₀.eval_nonneg ha0.le) (Real.rpow_nonneg hβ0.le _))
    have := mul_le_mul_of_nonneg_left h48 hnn
    refine le_trans this (le_of_eq_of_le ?_ h)
    ring
  have hσ1 := hσform (1 / 2) (h5 (y.β s) (hs5.trans hβs) _ ha1 halog)
  have hσε := hσform (ε / 2) (h6 (y.β s) hb6 _ ha1 halog)
  have h4a : (1 : ℝ) ≤ 4 * refA ν (y.β s) + 4 := by linarith
  have hσle : ∀ η : ℝ, Ng.eval (refA ν (y.β s)) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) * (4 * refA ν (y.β s) + 4) ≤ η →
      Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) ≤ η :=
    fun η h => le_trans (le_mul_of_one_le_right hσ0 h4a) h
  have hσ1' := hσle _ hσ1
  -- sizes of `b`, `h`, `c`
  have hb_le : |(y.state s).b| ≤ Ng.eval (refA ν (y.β s)) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) := by
    linarith [abs_nonneg (y.h s), abs_nonneg (y.cVel ν s)]
  have hh_le : |y.h s| ≤ Ng.eval (refA ν (y.β s)) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.cVel ν s)]
  have hc_le : |y.cVel ν s| ≤ Ng.eval (refA ν (y.β s)) *
      (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) := by
    linarith [abs_nonneg (y.state s).b, abs_nonneg (y.h s)]
  have hh1 : |y.h s| ≤ 1 := by linarith
  obtain ⟨hhl, hhu⟩ := abs_le.mp hh1
  -- `4e ≤ ε/2`
  have he4 : 4 * (y.state s).speedE ν ρ ≤ ε / 2 := by
    have h := h7 (y.β s) hb7 _ ha1 halog
    rw [PosPoly.eval_const, pow_zero] at h
    have : 4 * (y.state s).speedE ν ρ ≤
        Ng.eval (refA ν (y.β s)) * 1 * (4 * 1) * (y.β s) ^ (-pExp ρ) := by
      have := mul_le_mul_of_nonneg_left he1 (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    exact this.trans h
  -- `δ ≤ ε`
  have hδ : Nδ.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ) ≤ ε := by
    have h := h8 (y.β s) hb8 _ ha1 halog
    rw [PosPoly.eval_const, pow_zero] at h
    rw [hexp]
    linarith
  -- the clock derivatives
  have hdh' : HasDerivAt y.h (deriv y.h s) s := hdh.hasDerivAt
  have hhs : deriv y.h s = 2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s := by
    show deriv y.h s = 2 * refA ν (y.β s) * (y.state s).b -
      (2 * refA ν (y.β s) * (y.state s).b - deriv y.h s)
    ring
  obtain ⟨hWh, hBs⟩ := clock_derivs (ν := ν) hρ y hβ1 hK0 hBW hdβ hdK hdh
  have hWd4 : calWdot (y.β s) ≤ 4 := by
    unfold calWdot
    have : 2 / Real.log (y.β s) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have hWd0 : 0 ≤ calWdot (y.β s) := (calWdot_pos hβ1).le
  have hWe : |calWdot (y.β s) * (y.state s).speedE ν ρ| ≤ 4 * (y.state s).speedE ν ρ := by
    rw [abs_of_nonneg (mul_nonneg hWd0 he0)]
    exact mul_le_mul_of_nonneg_right hWd4 he0
  have hab : |2 * refA ν (y.β s) * (y.state s).b| ≤ 2 * refA ν (y.β s) *
      (Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 * refA ν (y.β s))]
    exact mul_le_mul_of_nonneg_left hb_le (by linarith)
  -- the sampled annulus lies in `x ≥ 3`
  have hlam0 : 0 < (y.state s).lam ρ := Real.exp_pos _
  have hloglam : Real.log ((y.state s).lam ρ) =
      (calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s := Real.log_exp _
  have hx3 : ∀ x ∈ Icc (4 * R / (y.state s).lam ρ) (6 * R / (y.state s).lam ρ),
      (3 : ℝ) ≤ x := by
    intro x hx
    have hW4 : calW (y.β s) ≤ 4 * Real.log (y.β s) := by
      unfold calW
      have : Real.log (Real.log (y.β s)) ≤ Real.log (y.β s) :=
        Real.log_le_log (by linarith) (Real.log_le_self hβ0.le)
      linarith
    have hexpo : (calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s ≤
        Real.log (4 * R / 3) := by
      have h1 : -(y.β s) ≤ Real.log (4 * R / 3) := by
        have := neg_abs_le (Real.log (4 * R / 3))
        linarith [hsR.trans hβs]
      have h2 : y.β s ≤ y.β s * Real.log (y.β s) := le_mul_of_one_le_right hβ0.le hlog1
      nlinarith
    have hlamle : (y.state s).lam ρ ≤ 4 * R / 3 := by
      have h43 : (0 : ℝ) < 4 * R / 3 := by positivity
      have := Real.exp_le_exp.mpr hexpo
      rwa [Real.exp_log h43] at this
    refine le_trans ?_ hx.1
    rw [le_div_iff₀ hlam0]
    linarith
  -- the slow quantities
  have hdβ' : HasDerivAt y.β (y.β s * (y.state s).speedE ν ρ) s := hdβ
  obtain ⟨a', ha', ha'1, ha'2⟩ := Fc.hda
  have ha'' : HasDerivAt (fun b => refA ν b) a' (y.β s) := ha'
  obtain ⟨hδdiff, hδb⟩ := delta_deriv_bound Nδ (af := fun b => refA ν b) (βf := y.β) hp1 hβ0
    ha1 he0 hdβ' ha'' (by linarith) (by linarith)
  obtain ⟨P', hP', hP'b⟩ := Fc.hdP
  have hP'' : HasDerivAt (fun b => Dyn.refP ν b) P' (y.β s) := hP'
  have hP2 : (2 : ℝ) ≤ Dyn.refP ν (y.β s) := by
    have : (2 : ℝ) ≤ 10 ^ 8 := by norm_num
    linarith
  obtain ⟨hbhdiff, hbhb⟩ := cut_deriv_bound (Pf := fun b => Dyn.refP ν b) (βf := y.β) hKh he0
    hP2 hdβ' hP'' hP'b
  refine ⟨?_, ?_, ?_, ?_, hδ, ?_, ?_, ⟨hWh.differentiableAt, hBs.differentiableAt, hδdiff,
    hbhdiff⟩, fun x hx => ?_⟩
  · -- the annulus
    intro x hx
    have hx3' := hx3 x hx
    have hx0 : 0 < x := by linarith
    obtain ⟨s1, s2, s3, s4, -, -⟩ := hS (y.β s) (hsS.trans hβs) ν hνI x hx3'
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e1 : (y.state s).yh ν x - (-((y.state s).B ρ) + 2 * Real.log ((y.state s).P ν) -
          2 * Real.log ((y.state s).lam ρ * x)) =
          Dyn.profW ν (y.β s) x - (2 * Real.log (Dyn.refP ν (y.β s)) - 2 * Real.log x) := by
        rw [Real.log_mul hlam0.ne' hx0.ne', hloglam]
        show Dyn.profW ν (y.β s) x - (calW (y.β s) + 2 * y.h s) -
          (-(chartB ρ (y.β s) (y.K s)) + 2 * Real.log (Dyn.refP ν (y.β s)) -
            2 * ((calW (y.β s) - chartB ρ (y.β s) (y.K s)) / 2 + y.h s + Real.log x)) = _
        ring
      rw [e1]
      have h50 : Real.log 50 ≤ 49 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 50)
        linarith
      linarith
    · refine s2.trans ?_
      exact div_le_div_of_nonneg_right (by linarith) hx0.le
    · refine s3.trans ?_
      rw [div_le_iff₀ ha0]
      have h3ε : 3 / ε ≤ Real.log (y.β s) := by
        have := Real.log_le_log (Real.exp_pos _) hbε
        rwa [Real.log_exp] at this
      have : 3 / ε ≤ refA ν (y.β s) := h3ε.trans hloga
      rw [div_le_iff₀ hε] at this
      linarith
    · linarith
  · -- `a_eff/a → 1`
    have e1 : y.aEff ν s / refA ν (y.β s) - 1 = y.cVel ν s / refA ν (y.β s) := by
      show (refA ν (y.β s) + y.cVel ν s) / refA ν (y.β s) - 1 = _
      field_simp
      ring
    rw [e1, abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    have : |y.cVel ν s| ≤ ε / 2 := hc_le.trans (hσle _ hσε)
    nlinarith
  · -- `(𝒲_h)_s = o(a)`
    rw [hWh.deriv, hhs]
    have h1 : |calWdot (y.β s) * (y.state s).speedE ν ρ +
        2 * (2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s)| ≤
        4 * (y.state s).speedE ν ρ +
          2 * (2 * refA ν (y.β s) *
            (Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) +
            Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) := by
      have t1 := abs_add_le (calWdot (y.β s) * (y.state s).speedE ν ρ)
        (2 * (2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s))
      have t2 : |2 * (2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s)| =
          2 * |2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s| := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have t3 := abs_sub (2 * refA ν (y.β s) * (y.state s).b) (y.cVel ν s)
      linarith
    have h2 : 2 * (2 * refA ν (y.β s) *
          (Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) +
          Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ))) ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) *
          (4 * refA ν (y.β s) + 4) := by nlinarith
    have h3 : ε ≤ ε * refA ν (y.β s) := le_mul_of_one_le_right hε.le ha1
    linarith
  · -- `B_s/a → 2`
    rw [hBs.deriv, hhs]
    have e1 : (calWdot (y.β s) * (y.state s).speedE ν ρ +
        2 * (2 * refA ν (y.β s) * (y.state s).b - y.cVel ν s) +
        2 * (refA ν (y.β s) + y.cVel ν s)) / refA ν (y.β s) - 2 =
        (calWdot (y.β s) * (y.state s).speedE ν ρ +
          2 * (2 * refA ν (y.β s) * (y.state s).b)) / refA ν (y.β s) := by
      field_simp
      ring
    rw [e1, abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    have t1 := abs_add_le (calWdot (y.β s) * (y.state s).speedE ν ρ)
      (2 * (2 * refA ν (y.β s) * (y.state s).b))
    have t2 : |2 * (2 * refA ν (y.β s) * (y.state s).b)| =
        2 * |2 * refA ν (y.β s) * (y.state s).b| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 * (2 * refA ν (y.β s) *
          (Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)))) ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) *
          (4 * refA ν (y.β s) + 4) := by nlinarith
    have h3 : ε ≤ ε * refA ν (y.β s) := le_mul_of_one_le_right hε.le ha1
    linarith
  · -- `|δ_s| ≤ Ceδ`
    refine hδb.trans ?_
    have hr0 : 0 ≤ (y.β s) ^ (1 - pExp ρ) := Real.rpow_nonneg hβ0.le _
    have h450 : 0 ≤ (y.state s).speedE ν ρ *
        (Nδ.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
      mul_nonneg he0 (mul_nonneg (Nδ.eval_nonneg ha0.le) hr0)
    linarith
  · -- `|(b_h)_s/b_h| ≤ N(a)e`
    rw [PosPoly.eval_const]
    exact hbhb
  · -- differentiability of the profile on the annulus
    obtain ⟨-, -, -, -, d1, d2⟩ := hS (y.β s) (hsS.trans hβs) ν hνI x (hx3 x hx)
    exact ⟨d1, d2⟩

/-- **Lemma `hotflatv5:reference` on a chart interval**, in the form of the statement
`hotflatv5_reference_statement` of the dynamic statement layer, with the parameter large on the
whole interval (the paper: "All limits are uniform once the minimum parameter along the path
tends to infinity"). -/
theorem hotflatv5_reference_interval {ν : ℝ} {ρ : ℕ} {Kminus Kplus : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) (hKm : 0 < Kminus) (hKmp : Kminus ≤ Kplus)
    (M₀ Ng Nδ : PosPoly) {R Kh : ℝ} (hR : 0 < R) (hKh : 0 < Kh) :
    ∃ (Cconst : ℝ) (N : PosPoly) (βstar : ℝ), 0 < Cconst ∧ 1 < βstar ∧
      ∀ (ε : ℝ), 0 < ε → ∃ βε ≥ βstar,
        ∀ (y : ChartTraj) (s₀ s₁ : ℝ),
          s₀ ≤ s₁ → (∀ s ∈ Icc s₀ s₁, βε ≤ y.β s) →
          ChartGaugeH1 ν ρ Kminus Kplus M₀ Ng y s₀ s₁ →
          (∀ s ∈ Ioo s₀ s₁,
            HasDerivAt y.β ((y.state s).phiBeta ν ρ) s ∧
            HasDerivAt y.K ((y.state s).phiK ν) s ∧
            DifferentiableAt ℝ y.h s) →
          ∀ s ∈ Ioo s₀ s₁,
            let ys := y.state s
            let a := ys.a ν
            let P := ys.P ν
            let B := ys.B ρ
            let e := ys.speedE ν ρ
            let lam := ys.lam ρ
            let δ := fun t => Nδ.eval ((y.state t).a ν) * (y.β t) ^ (1 - pExp ρ)
            let bh := fun t => cutPoint Kh ((y.state t).P ν)
            (∀ x ∈ Icc (4 * R / lam) (6 * R / lam),
              |ys.yh ν x - (-B + 2 * Real.log P - 2 * Real.log (lam * x))| ≤ Cconst ∧
              |Dyn.profW' ν (y.β s) x| + x * |deriv (Dyn.profW' ν (y.β s)) x| ≤ Cconst / x ∧
              |x * Dyn.profW' ν (y.β s) x + 2| ≤ ε ∧
              |refSdotV ν (y.β s) x| ≤ Cconst) ∧
            |y.aEff ν s / a - 1| ≤ ε ∧
            |deriv (fun t => (y.state t).Wh) s| ≤ ε * a ∧
            |deriv (fun t => (y.state t).B ρ) s / a - 2| ≤ ε ∧
            δ s ≤ ε ∧
            |deriv δ s| ≤ Cconst * e * δ s ∧
            |deriv bh s / bh s| ≤ N.eval a * e := by
  obtain ⟨Cconst, N, βstar, hC, hβ1, h⟩ :=
    hotflatv5_reference_chart hν1 hν2 hρ hKm hKmp M₀ Ng Nδ hR hKh
  refine ⟨Cconst, N, βstar, hC, hβ1, fun ε hε => ?_⟩
  obtain ⟨βε, hβε, hpt⟩ := h ε hε
  refine ⟨βε, hβε, fun y s₀ s₁ _ hβ hH1 hode s hs => ?_⟩
  have hsI : s ∈ Icc s₀ s₁ := Ioo_subset_Icc_self hs
  have hH : Kminus / 2 ≤ y.K s ∧ y.K s ≤ Kplus ∧ 0 ≤ (y.state s).speedE ν ρ ∧
      (y.state s).speedE ν ρ ≤ Ng.eval (refA ν (y.β s)) * (y.β s) ^ (-pExp ρ) ∧
      |(y.state s).b| + |y.h s| + |y.cVel ν s| ≤
        Ng.eval (refA ν (y.β s)) * (M₀.eval (refA ν (y.β s)) * (y.β s) ^ (1 - pExp ρ)) :=
    hH1 s hsI
  obtain ⟨hdβ, hdK, hdh⟩ := hode s hs
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -, -⟩ :=
    hpt y s (hβ s hsI) hH.1 hH.2.1 hH.2.2.1 hH.2.2.2.1 hH.2.2.2.2 hdβ hdK hdh
  exact ⟨c1, c2, c3, c4, c5, c6, c7⟩

end ThermoBlowup.DynCold
