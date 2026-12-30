import ThermoBlowup.CentralRows

/-!
# The diagonal amplitude connection: `ampdiagv4:column`, `ampdiagv4:cold`,
`ampdiagv4:theorem`, `pinmodesv4:F0`

* Lemma `ampdiagv4:column`. Write `φ̇ = cφ + dφ_s + W` with `c = ψ_amp(φ̇)`, `d = ψ_s(φ̇)`,
  `W = Qφ̇` (`column_decomp`). Differentiating `𝓛φ = λφ` (`column_eigen_deriv`) and applying the
  weak row and `Q` gives `(λ - λ_s)d = ψ_s(𝓛̇φ)` (`column_d`) and `(λ - 𝓛)W = Q𝓛̇φ`
  (`column_W`); the denominator bound gives `|d| ≤ 2(1-ν)N/a⁴` (`column_d_bound`); the core
  normalization `φ_u(0) = 1` gives `c = -dφ_{s,u}(0) - W_u(0)` (`column_c`); the three pieces give
  `‖φ̇‖ ≤ N(a)` (`column_bound`).
* Lemma `ampdiagv4:cold`. The parameter derivative of the first eigen-equation
  (`cold_param_equation`) is `νu̇'' - axu̇' = (λ - μ + E)u̇ + g₀ + g_R`; with zero Cauchy data this
  is the Volterra equation `u̇ = 𝒱_ν[(λ - μ + E)u̇ + g₀ + g_R]` (`cold_param_volterra`), with the
  operator `𝒱_ν = coldK a (1/ν)` of `ColdRow.lean`. The kernel identity
  `𝒱_ν(e^s) = (e^s - 1)/a` (`coldK_expSq`) gives the weighted contraction
  `‖𝒱_νg‖_* ≤ a⁻¹‖g‖_*` (`coldK_weighted`); the `L²(m)` bound for the remainder is
  `coldK_L2`; absorption of the first term (`cold_weighted_absorb`) proves
  `sup m_ν|u̇| ≤ 2(G₀/a + K)`.
* Theorem `ampdiagv4:theorem`. `ψ_amp = c₀H₀ + J`: the cold pairing is bounded by `x_c Nμ`
  (`diag_cold_pairing`), the three pieces combine (`diag_connection`), and differentiating
  `ψ_amp φ_amp = 1` gives `ψ̇(φ) + ψ(φ̇) = 0` (`normalization_deriv`).
* Lemma `pinmodesv4:F0`. On the strip `f = re^{-w}` gives `ḟ = f(ṙ/r - ẇ)` (`F0_strip`); on the hot
  half-line `f ≤ P^{-H}(1+x)^{1/4}`, `|ḟ| ≤ CP(1+x)f` give `|ḟ| ≤ CP^{1-H}(1+x)^{5/4}`
  (`F0_hot_pointwise`); the three regional norms combine (`F0_norm`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `ampdiagv4:column` -/

section Column

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `ampdiagv4:column`, the decomposition** `φ̇ = cφ + dφ_s + W`, `W = Qφ̇`,
`Qx = x - ψ_amp(x)φ - ψ_s(x)φ_s`. -/
theorem column_decomp (ψ ψs : E →L[ℝ] ℝ) (φ φs x : E) :
    x = ψ x • φ + ψs x • φs + (x - ψ x • φ - ψs x • φs) := by abel

/-- **Lemma `ampdiagv4:column`, differentiating the eigen-equation.** If `𝓛(t)φ(t) = λ(t)φ(t)`
for all `t`, then `𝓛φ̇ + 𝓛̇φ = λφ̇ + λ̇φ` at `s`. -/
theorem column_eigen_deriv {L : ℝ → E →L[ℝ] E} {Ld : E →L[ℝ] E} {φ : ℝ → E} {φd : E}
    {lam : ℝ → ℝ} {lamd s : ℝ} (hL : HasDerivAt L Ld s) (hφ : HasDerivAt φ φd s)
    (hlam : HasDerivAt lam lamd s) (heig : ∀ t, L t (φ t) = lam t • φ t) :
    L s φd + Ld (φ s) = lam s • φd + lamd • φ s := by
  have h1 : HasDerivAt (fun t => L t (φ t)) (Ld (φ s) + L s φd) s := hL.clm_apply hφ
  have h2 : HasDerivAt (fun t => lam t • φ t) (lam s • φd + lamd • φ s) s := hlam.smul hφ
  have e : (fun t => L t (φ t)) = fun t => lam t • φ t := funext heig
  rw [e] at h1
  rw [add_comm]
  exact h1.unique h2

/-- **Lemma `ampdiagv4:column`, equation `ampdiagv4:decomposedderivative` for `d`.** With the
weak row `ψ_s𝓛 = λ_sψ_s`, `ψ_s(φ) = 0`: `(λ - λ_s)ψ_s(φ̇) = ψ_s(𝓛̇φ)`. -/
theorem column_d {L Ld : E →L[ℝ] E} {φ φd : E} {lam lamd lams : ℝ} (ψs : E →L[ℝ] ℝ)
    (hder : L φd + Ld φ = lam • φd + lamd • φ) (hrow : ∀ x, ψs (L x) = lams * ψs x)
    (horth : ψs φ = 0) : (lam - lams) * ψs φd = ψs (Ld φ) := by
  have h := congrArg ψs hder
  rw [map_add, map_add, map_smul, map_smul, hrow, horth, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **Lemma `ampdiagv4:column`, equation `ampdiagv4:decomposedderivative` for `W`.** If `Q`
commutes with `𝓛` and `Qφ = 0`, then `(λ - 𝓛)(Qφ̇) = Q(𝓛̇φ)`. -/
theorem column_W {L Ld Q : E →L[ℝ] E} {φ φd : E} {lam lamd : ℝ}
    (hder : L φd + Ld φ = lam • φd + lamd • φ) (hcomm : ∀ x, Q (L x) = L (Q x))
    (hQφ : Q φ = 0) : lam • Q φd - L (Q φd) = Q (Ld φ) := by
  have h := congrArg Q hder
  rw [map_add, map_add, map_smul, map_smul, hQφ, smul_zero, add_zero, hcomm] at h
  rw [← h]
  abel

/-- **Lemma `ampdiagv4:column`, `|d| ≤ N(a)`.** If `|λ - λ_s| ≥ a⁴/(2(1-ν)P)` and
`|ψ_s(𝓛̇φ)| ≤ N/P`, then `|d| ≤ 2(1-ν)N/a⁴`. -/
theorem column_d_bound {lam lams d num a ν N P : ℝ} (ha : 0 < a) (hν : ν < 1) (hP : 0 < P)
    (hd : (lam - lams) * d = num) (hden : a ^ 4 / (2 * (1 - ν) * P) ≤ |lam - lams|)
    (hnum : |num| ≤ N / P) : |d| ≤ 2 * (1 - ν) * N / a ^ 4 := by
  have h1ν : 0 < 1 - ν := by linarith
  have hD : 0 < a ^ 4 / (2 * (1 - ν) * P) := by positivity
  have hpos : 0 < |lam - lams| := lt_of_lt_of_le hD hden
  have hd' : |d| = |num| / |lam - lams| := by
    rw [← hd, abs_mul, mul_comm, mul_div_assoc, div_self hpos.ne', mul_one]
  rw [hd', div_le_div_iff₀ hpos (by positivity)]
  have hN : 0 ≤ N / P := le_trans (abs_nonneg _) hnum
  have hN0 : 0 ≤ N := by
    have := mul_nonneg hN hP.le
    rwa [div_mul_cancel₀ N hP.ne'] at this
  calc |num| * a ^ 4 ≤ N / P * a ^ 4 := mul_le_mul_of_nonneg_right hnum (by positivity)
    _ = 2 * (1 - ν) * N * (a ^ 4 / (2 * (1 - ν) * P)) := by field_simp
    _ ≤ 2 * (1 - ν) * N * |lam - lams| := mul_le_mul_of_nonneg_left hden (by positivity)

/-- **Lemma `ampdiagv4:column`, recovering `c`.** If `ev(φ(t)) = 1` for all `t` (the core
normalization `φ_u(0) = 1`), then `ev(φ̇) = 0`, and the decomposition gives
`c = -d·ev(φ_s) - ev(W)`. -/
theorem column_c {φ : ℝ → E} {φd φs W : E} {c d s : ℝ} (ev : E →L[ℝ] ℝ)
    (hφ : HasDerivAt φ φd s) (hnorm : ∀ t, ev (φ t) = 1) (hdec : φd = c • φ s + d • φs + W) :
    c = -(d * ev φs) - ev W := by
  have h1 : HasDerivAt (fun t => ev (φ t)) (ev φd) s := ev.hasFDerivAt.comp_hasDerivAt s hφ
  have e : (fun t => ev (φ t)) = fun _ => (1 : ℝ) := funext hnorm
  rw [e] at h1
  have h0 : ev φd = 0 := h1.unique (hasDerivAt_const s 1)
  rw [hdec, map_add, map_add, map_smul, map_smul, hnorm, smul_eq_mul, smul_eq_mul] at h0
  linarith

/-- **Lemma `ampdiagv4:column`, equation `ampdiagv4:columnbound`.** From
`φ̇ = cφ + dφ_s + W`, `c = -d·ev(φ_s) - ev(W)`, `|d| ≤ D`, `|ev(φ_s)| ≤ S`, `|ev(W)| ≤ T` and
`‖W‖ ≤ B`: `‖φ̇‖ ≤ (DS + T)‖φ‖ + D‖φ_s‖ + B`. -/
theorem column_bound {φ φs W φd : E} {c d evφs evW D S T B : ℝ}
    (hdec : φd = c • φ + d • φs + W) (hc : c = -(d * evφs) - evW) (hdD : |d| ≤ D)
    (hS : |evφs| ≤ S) (hT : |evW| ≤ T) (hB : ‖W‖ ≤ B) :
    ‖φd‖ ≤ (D * S + T) * ‖φ‖ + D * ‖φs‖ + B := by
  have hc' : |c| ≤ D * S + T := by
    rw [hc]
    calc |-(d * evφs) - evW| ≤ |d * evφs| + |evW| := by
          have := abs_sub (-(d * evφs)) evW
          rwa [abs_neg] at this
      _ ≤ D * S + T := by
          rw [abs_mul]
          have := mul_le_mul hdD hS (abs_nonneg _) (le_trans (abs_nonneg _) hdD)
          linarith
  rw [hdec]
  calc ‖c • φ + d • φs + W‖ ≤ ‖c • φ‖ + ‖d • φs‖ + ‖W‖ := norm_add₃_le
    _ = |c| * ‖φ‖ + |d| * ‖φs‖ + ‖W‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs]
    _ ≤ (D * S + T) * ‖φ‖ + D * ‖φs‖ + B := by
        have h1 := mul_le_mul_of_nonneg_right hc' (norm_nonneg φ)
        have h2 := mul_le_mul_of_nonneg_right hdD (norm_nonneg φs)
        linarith

/-- **Theorem `ampdiagv4:theorem`, the equivalent statement.** If `ψ(t)(φ(t)) = 1` for all `t`,
then `ψ̇(φ) + ψ(φ̇) = 0`. -/
theorem normalization_deriv {ψ : ℝ → E →L[ℝ] ℝ} {ψd : E →L[ℝ] ℝ} {φ : ℝ → E} {φd : E} {s : ℝ}
    (hψ : HasDerivAt ψ ψd s) (hφ : HasDerivAt φ φd s) (hnorm : ∀ t, ψ t (φ t) = 1) :
    ψd (φ s) + ψ s φd = 0 := by
  have h1 : HasDerivAt (fun t => ψ t (φ t)) (ψd (φ s) + ψ s φd) s := hψ.clm_apply hφ
  have e : (fun t => ψ t (φ t)) = fun _ => (1 : ℝ) := funext hnorm
  rw [e] at h1
  exact h1.unique (hasDerivAt_const s 1)

end Column

/-! ### Lemma `ampdiagv4:cold` -/

lemma expSq_at_zero (c : ℝ) : expSq c 0 = 1 := by unfold expSq; simp

/-- **Lemma `ampdiagv4:cold`, the parameter derivative of the first eigen-equation.** At a fixed
point `x`, if `νu'' - axu' + (μ - E - λ)u - (Ef)v = 0` for all parameters `t` (with `U = u(·,x)`,
`U₁ = u'(·,x)`, `U₂ = u''(·,x)`), then
`νu̇'' - axu̇' = (λ - μ + E)u̇ + g₀ + g_R` with `g₀ = ȧxu' + (λ̇ - μ̇)u` and
`g_R = Ėu + (Ef)˙v + (Ef)v̇`. -/
theorem cold_param_equation {ν x : ℝ} {a μ lam Ee Ef U U1 U2 V : ℝ → ℝ}
    {ad μd lamd Ed Efd Ud U1d U2d Vd s : ℝ}
    (ha : HasDerivAt a ad s) (hμ : HasDerivAt μ μd s) (hlam : HasDerivAt lam lamd s)
    (hE : HasDerivAt Ee Ed s) (hEf : HasDerivAt Ef Efd s) (hU : HasDerivAt U Ud s)
    (hU1 : HasDerivAt U1 U1d s) (hU2 : HasDerivAt U2 U2d s) (hV : HasDerivAt V Vd s)
    (heq : ∀ t, ν * U2 t - a t * x * U1 t + (μ t - Ee t - lam t) * U t - Ef t * V t = 0) :
    ν * U2d - a s * x * U1d = (lam s - μ s + Ee s) * Ud + (ad * x * U1 s + (lamd - μd) * U s) +
      (Ed * U s + Efd * V s + Ef s * Vd) := by
  have hd : HasDerivAt
      (fun t => ν * U2 t - a t * x * U1 t + (μ t - Ee t - lam t) * U t - Ef t * V t)
      (ν * U2d - (ad * x * U1 s + a s * x * U1d) +
        ((μd - Ed - lamd) * U s + (μ s - Ee s - lam s) * Ud) - (Efd * V s + Ef s * Vd)) s :=
    (((hU2.const_mul ν).sub ((ha.mul_const x).mul hU1)).add
      (((hμ.sub hE).sub hlam).mul hU)).sub (hEf.mul hV)
  have e : (fun t => ν * U2 t - a t * x * U1 t + (μ t - Ee t - lam t) * U t - Ef t * V t) =
      fun _ => (0 : ℝ) := funext heq
  rw [e] at hd
  have h0 := hd.unique (hasDerivAt_const s 0)
  linarith

/-- **Lemma `ampdiagv4:cold`, equation `ampdiagv4:coldVolterra`.** If `w` is `C²` with zero Cauchy
data `w(0) = w'(0) = 0` and `νw'' - axw' = θw + g` on `[0, ∞)` (`ν = L⁻¹`), then
`w = 𝒱_ν[θw + g]` there. -/
theorem cold_param_volterra {a L : ℝ} (hL : 0 < L) {w w' w'' θ g : ℝ → ℝ}
    (hw : ∀ x, HasDerivAt w (w' x) x) (hw' : ∀ x, HasDerivAt w' (w'' x) x)
    (hc : Continuous w'') (hθ : Continuous θ) (hg : Continuous g) (h0 : w 0 = 0)
    (h0' : w' 0 = 0) (hode : ∀ x, 0 ≤ x → L⁻¹ * w'' x - a * x * w' x = θ x * w x + g x)
    {ξ : ℝ} (hξ : 0 ≤ ξ) : w ξ = coldK a L (fun s => θ s * w s + g s) ξ := by
  have cw : Continuous w := continuous_iff_continuousAt.mpr fun x => (hw x).continuousAt
  have cw' : Continuous w' := continuous_iff_continuousAt.mpr fun x => (hw' x).continuousAt
  have hrep := coldK_of_ode (a := a) hL.ne' hw hw' hc h0' ξ
  have hA : Continuous fun s => L⁻¹ * w'' s - a * s * w' s := by fun_prop
  have hB : Continuous fun s => θ s * w s + g s := by fun_prop
  rw [hrep, h0, zero_add]
  exact coldK_congr hL.le hξ hA hB fun s hs => hode s hs.1

/-- **Lemma `ampdiagv4:cold`, the kernel identity** `𝒱_ν(e^s)(x) = (e^{s(x)} - 1)/a`, with
`s(x) = ax²/(2ν) = aLx²/2`. -/
theorem coldK_expSq {a L : ℝ} (ha : a ≠ 0) (ξ : ℝ) :
    coldK a L (expSq (a * L / 2)) ξ = (expSq (a * L / 2) ξ - 1) / a := by
  have hin : ∀ t, ∫ s in (0 : ℝ)..t, gw (a * L) s * expSq (a * L / 2) s = t := by
    intro t
    have e : (fun s => gw (a * L) s * expSq (a * L / 2) s) = fun _ => (1 : ℝ) := by
      funext s; rw [mul_comm]; exact expSq_mul_gw (a * L) s
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  simp only [coldK, hin]
  have hd : ∀ x, HasDerivAt (fun t => expSq (a * L / 2) t / a)
      (L * expSq (a * L / 2) x * x) x := by
    intro x
    have h := (hasDerivAt_expSq (a * L / 2) x).div_const a
    convert h using 1
    rw [eq_div_iff ha]
    ring
  have hcont : Continuous fun x => L * expSq (a * L / 2) x * x :=
    (continuous_const.mul (differentiable_expSq _).continuous).mul continuous_id
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hcont.intervalIntegrable _ _), expSq_at_zero]
  ring

/-- **Lemma `ampdiagv4:cold`, the weighted contraction** `‖𝒱_νg‖_* ≤ a⁻¹‖g‖_*`: if
`|g| ≤ Me^s` on `[0, ξ]`, then `|𝒱_νg(ξ)| ≤ M(e^{s(ξ)} - 1)/a`. -/
theorem coldK_weighted {a L ξ M : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {h : ℝ → ℝ}
    (hh : Continuous h) (hb : ∀ s ∈ Icc 0 ξ, |h s| ≤ M * expSq (a * L / 2) s) :
    |coldK a L h ξ| ≤ M * (expSq (a * L / 2) ξ - 1) / a := by
  have h1 := abs_coldK_le (a := a) hL hξ hh
  have hc : Continuous (expSq (a * L / 2)) := (differentiable_expSq _).continuous
  have h2 := coldK_mono (a := a) (Φ := fun s => |h s|)
    (Ψ := fun s => M * expSq (a * L / 2) s) hL hξ (continuous_abs.comp hh)
    (continuous_const.mul hc) hb
  rw [coldK_const_mul, coldK_expSq ha.ne'] at h2
  calc |coldK a L h ξ| ≤ coldK a L (fun s => |h s|) ξ := h1
    _ ≤ M * ((expSq (a * L / 2) ξ - 1) / a) := h2
    _ = M * (expSq (a * L / 2) ξ - 1) / a := by ring

/-- **Lemma `ampdiagv4:cold`, the weighted `L¹` bound.**
`e^{-s(ξ)}|𝒱_νg(ξ)| ≤ ξL∫_0^ξ e^{-s}|g|`. -/
theorem coldK_L1 {a L ξ : ℝ} (ha : 0 ≤ a) (hL : 0 ≤ L) (hξ : 0 ≤ ξ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    gw (a * L) ξ * |coldK a L g ξ| ≤ ξ * L * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |g s| := by
  have h := cold_forcing_bound ha hL hξ hg
  have hgw := gw_pos (a * L) ξ
  have e := expSq_mul_gw (a * L) ξ
  calc gw (a * L) ξ * |coldK a L g ξ| ≤ gw (a * L) ξ *
        (ξ * (L * expSq (a * L / 2) ξ) * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |g s|) :=
        mul_le_mul_of_nonneg_left h hgw.le
    _ = ξ * L * (expSq (a * L / 2) ξ * gw (a * L) ξ) *
        ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |g s| := by ring
    _ = ξ * L * ∫ s in (0 : ℝ)..ξ, gw (a * L) s * |g s| := by rw [e, mul_one]

/-- **Lemma `ampdiagv4:cold`, the `L²(m)` bound** by Cauchy–Schwarz:
`(∫_0^ξ e^{-s}|g|)² ≤ (∫_0^ξ g²m)(∫_0^ξ e^{-2s}/m)` for a continuous positive weight `m`. -/
theorem coldK_L2 {a L ξ : ℝ} (hξ : 0 ≤ ξ) {g m : ℝ → ℝ} (hg : Continuous g) (hm : Continuous m)
    (hm0 : ∀ x, 0 < m x) :
    (∫ s in (0 : ℝ)..ξ, gw (a * L) s * |g s|) ^ 2 ≤
      (∫ s in (0 : ℝ)..ξ, |g s| ^ 2 * m s) *
        ∫ s in (0 : ℝ)..ξ, (gw (a * L) s / m s) ^ 2 * m s := by
  have hcs := interval_cs hξ (φ := fun s => |g s|) (ψ := fun s => gw (a * L) s / m s) (w := m)
    (continuous_abs.comp hg).continuousOn
    (((continuous_gw _).div hm fun x => (hm0 x).ne').continuousOn) hm.continuousOn
    fun x _ => (hm0 x).le
  have e : (fun s => |g s| * (gw (a * L) s / m s) * m s) = fun s => gw (a * L) s * |g s| := by
    funext s
    field_simp [(hm0 s).ne']
  simp only [e] at hcs
  exact hcs

/-- **Lemma `ampdiagv4:cold`, absorption.** If `w = 𝒱_ν[θw + g₀] + r` on `[0, X]` with
`|θ| ≤ Θ ≤ a/2`, `|g₀| ≤ G₀e^s` and `e^{-s}|r| ≤ K`, then `e^{-s}|w| ≤ 2(G₀/a + K)` on `[0, X]`:
this is equation `ampdiagv4:coldbound` with `G₀ = N(a)μ`, `K = N(a)μ`. -/
theorem cold_weighted_absorb {a L X Θ G₀ K : ℝ} (ha : 0 < a) (hL : 0 ≤ L) (hX : 0 ≤ X)
    {w θ g₀ r : ℝ → ℝ} (hw : Continuous w) (hθ : Continuous θ) (hg₀ : Continuous g₀)
    (heq : ∀ ξ ∈ Icc 0 X, w ξ = coldK a L (fun s => θ s * w s + g₀ s) ξ + r ξ)
    (hθb : ∀ s ∈ Icc 0 X, |θ s| ≤ Θ) (hΘ : Θ ≤ a / 2)
    (hg₀b : ∀ s ∈ Icc 0 X, |g₀ s| ≤ G₀ * expSq (a * L / 2) s)
    (hr : ∀ ξ ∈ Icc 0 X, gw (a * L) ξ * |r ξ| ≤ K) :
    ∀ ξ ∈ Icc 0 X, gw (a * L) ξ * |w ξ| ≤ 2 * (G₀ / a + K) := by
  have hφc : ContinuousOn (fun x => gw (a * L) x * |w x|) (Icc 0 X) :=
    ((continuous_gw _).mul (continuous_abs.comp hw)).continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hX) hφc
  set M := gw (a * L) x₀ * |w x₀| with hM
  have hmax' : ∀ x ∈ Icc 0 X, gw (a * L) x * |w x| ≤ M := fun x hx => hmax hx
  have hM0 : 0 ≤ M := mul_nonneg (gw_pos _ _).le (abs_nonneg _)
  have hΘ0 : 0 ≤ Θ := le_trans (abs_nonneg _) (hθb 0 ⟨le_refl 0, hX⟩)
  have hG0 : 0 ≤ G₀ := by
    have h := hg₀b 0 ⟨le_refl 0, hX⟩
    rw [expSq_at_zero, mul_one] at h
    exact le_trans (abs_nonneg _) h
  -- `|w| ≤ Me^s` on `[0, X]`
  have hwM : ∀ s ∈ Icc 0 X, |w s| ≤ M * expSq (a * L / 2) s := by
    intro s hs
    have h1 := hmax' s hs
    have e := expSq_mul_gw (a * L) s
    calc |w s| = expSq (a * L / 2) s * gw (a * L) s * |w s| := by rw [e, one_mul]
      _ = expSq (a * L / 2) s * (gw (a * L) s * |w s|) := by ring
      _ ≤ expSq (a * L / 2) s * M := mul_le_mul_of_nonneg_left h1 (expSq_pos _ _).le
      _ = M * expSq (a * L / 2) s := by ring
  have hsrc : ∀ s ∈ Icc 0 x₀, |θ s * w s + g₀ s| ≤ (Θ * M + G₀) * expSq (a * L / 2) s := by
    intro s hs
    have hsX : s ∈ Icc 0 X := ⟨hs.1, hs.2.trans hx₀.2⟩
    calc |θ s * w s + g₀ s| ≤ |θ s| * |w s| + |g₀ s| := by
          have := abs_add_le (θ s * w s) (g₀ s)
          rwa [abs_mul] at this
      _ ≤ Θ * (M * expSq (a * L / 2) s) + G₀ * expSq (a * L / 2) s := by
          have h1 := mul_le_mul (hθb s hsX) (hwM s hsX) (abs_nonneg _) hΘ0
          linarith [hg₀b s hsX]
      _ = (Θ * M + G₀) * expSq (a * L / 2) s := by ring
  have hK := coldK_weighted ha hL hx₀.1 (by fun_prop) hsrc
  have hbound : M ≤ (Θ * M + G₀) / a + K := by
    have e1 := heq x₀ hx₀
    have e2 := expSq_mul_gw (a * L) x₀
    have hgw := gw_pos (a * L) x₀
    calc M = gw (a * L) x₀ * |coldK a L (fun s => θ s * w s + g₀ s) x₀ + r x₀| := by
          rw [hM, ← e1]
      _ ≤ gw (a * L) x₀ * |coldK a L (fun s => θ s * w s + g₀ s) x₀| +
            gw (a * L) x₀ * |r x₀| := by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hgw.le
      _ ≤ gw (a * L) x₀ * ((Θ * M + G₀) * (expSq (a * L / 2) x₀ - 1) / a) + K :=
          add_le_add (mul_le_mul_of_nonneg_left hK hgw.le) (hr x₀ hx₀)
      _ ≤ (Θ * M + G₀) / a + K := by
          have hTM : 0 ≤ Θ * M + G₀ := by positivity
          have : gw (a * L) x₀ * ((Θ * M + G₀) * (expSq (a * L / 2) x₀ - 1) / a) =
              (Θ * M + G₀) / a * (1 - gw (a * L) x₀) := by
            field_simp
            linear_combination (Θ * M + G₀) * e2
          rw [this]
          have h1 : (Θ * M + G₀) / a * (1 - gw (a * L) x₀) ≤ (Θ * M + G₀) / a := by
            have : 0 ≤ (Θ * M + G₀) / a := by positivity
            nlinarith
          linarith
  have hfinal : M ≤ 2 * (G₀ / a + K) := by
    have h1 : Θ * M / a ≤ M / 2 := by
      rw [div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have h2 : (Θ * M + G₀) / a = Θ * M / a + G₀ / a := by ring
    linarith
  exact fun ξ hξ => (hmax' ξ hξ).trans hfinal

/-! ### Theorem `ampdiagv4:theorem` -/

/-- **Theorem `ampdiagv4:theorem`, the cold pairing.** If `m_ν|u̇| ≤ Nμ` and `0 ≤ U₀ ≤ 1` on
`[0, x_c]`, then `|∫_0^{x_c} m_νU₀u̇| ≤ x_cNμ`. -/
theorem diag_cold_pairing {xc B : ℝ} (hxc : 0 ≤ xc) {m U w : ℝ → ℝ}
    (hb : ∀ x ∈ Icc 0 xc, |m x * w x| ≤ B) (hU0 : ∀ x ∈ Icc 0 xc, 0 ≤ U x)
    (hU1 : ∀ x ∈ Icc 0 xc, U x ≤ 1) :
    |∫ x in (0 : ℝ)..xc, m x * U x * w x| ≤ xc * B := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb 0 ⟨le_refl 0, hxc⟩)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := xc)
    (f := fun x => m x * U x * w x) (C := B) (by
      intro x hx
      rw [uIoc_of_le hxc] at hx
      have hx' : x ∈ Icc 0 xc := ⟨hx.1.le, hx.2⟩
      rw [Real.norm_eq_abs, show m x * U x * w x = U x * (m x * w x) by ring, abs_mul,
        abs_of_nonneg (hU0 x hx')]
      calc U x * |m x * w x| ≤ 1 * B :=
            mul_le_mul (hU1 x hx') (hb x hx') (abs_nonneg _) zero_le_one
        _ = B := one_mul B)
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hxc] at h
  linarith

/-- **Theorem `ampdiagv4:theorem`, equation `ampdiagv4:connection`.** If
`ψ(φ̇) = c₀(A + B) + J` with `|c₀| ≤ N`, `|A| ≤ Nμ` (cold), `|B| ≤ NμP` (exterior) and
`|J| ≤ NμP`, `P ≥ 1`, `μ ≥ 0`, then `|ψ(φ̇)| ≤ (2N² + N)μP`. -/
theorem diag_connection {v c₀ A B J N μ P : ℝ} (hv : v = c₀ * (A + B) + J) (hc₀ : |c₀| ≤ N)
    (hA : |A| ≤ N * μ) (hB : |B| ≤ N * μ * P) (hJ : |J| ≤ N * μ * P) (hP : 1 ≤ P) (hμ : 0 ≤ μ) :
    |v| ≤ (2 * N ^ 2 + N) * μ * P := by
  have hN : 0 ≤ N := le_trans (abs_nonneg _) hc₀
  have hμP : μ ≤ μ * P := le_mul_of_one_le_right hμ hP
  have hA' : |A| ≤ N * μ * P := by nlinarith
  have hAB : |A + B| ≤ 2 * (N * μ * P) := by linarith [abs_add_le A B]
  rw [hv]
  calc |c₀ * (A + B) + J| ≤ |c₀| * |A + B| + |J| := by
        have := abs_add_le (c₀ * (A + B)) J
        rwa [abs_mul] at this
    _ ≤ N * (2 * (N * μ * P)) + N * μ * P := by
        have := mul_le_mul hc₀ hAB (abs_nonneg _) hN
        linarith
    _ = (2 * N ^ 2 + N) * μ * P := by ring

/-! ### Lemma `pinmodesv4:F0` -/

/-- **Lemma `pinmodesv4:F0`, the strip.** If `f = re^{-w}` along the parameter, then
`ḟ = f(ṙ/r - ẇ)`. -/
theorem F0_strip {r w : ℝ → ℝ} {rd wd s : ℝ} (hr : HasDerivAt r rd s) (hw : HasDerivAt w wd s)
    (hr0 : r s ≠ 0) :
    HasDerivAt (fun t => r t * Real.exp (-w t)) (r s * Real.exp (-w s) * (rd / r s - wd)) s := by
  have h := hr.mul (hw.neg.exp)
  simp only [Pi.neg_apply] at h
  convert h using 1
  field_simp
  ring

/-- **Lemma `pinmodesv4:F0`, the hot half-line.** If `0 ≤ f ≤ P^{-H}(1+x)^{1/4}` and
`|ḟ| ≤ CP(1+x)f` (`C ≥ 0`), then `|ḟ| ≤ CP^{1-H}(1+x)^{5/4}`. -/
theorem F0_hot_pointwise {f fd P H C x : ℝ} (hP : 0 < P) (hx : 0 ≤ x) (hC : 0 ≤ C)
    (hf : f ≤ P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) (hfd : |fd| ≤ C * P * (1 + x) * f) :
    |fd| ≤ C * P ^ (1 - H) * (1 + x) ^ ((5 : ℝ) / 4) := by
  have h1x : 0 < 1 + x := by linarith
  have e1 : P ^ (1 - H) = P * P ^ (-H) := by
    rw [sub_eq_add_neg, Real.rpow_add hP, Real.rpow_one]
  have e2 : (1 + x) ^ ((5 : ℝ) / 4) = (1 + x) * (1 + x) ^ ((1 : ℝ) / 4) := by
    rw [show (5 : ℝ) / 4 = 1 + 1 / 4 by norm_num, Real.rpow_add h1x, Real.rpow_one]
  rw [e1, e2]
  have hcoef : 0 ≤ C * P * (1 + x) := by positivity
  calc |fd| ≤ C * P * (1 + x) * f := hfd
    _ ≤ C * P * (1 + x) * (P ^ (-H) * (1 + x) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left hf hcoef
    _ = C * (P * P ^ (-H)) * ((1 + x) * (1 + x) ^ ((1 : ℝ) / 4)) := by ring

/-- **Lemma `pinmodesv4:F0`, equation `pinmodesv4:F0bound`.** If `‖F₀‖² = I_c + I_s + I_h` and
`‖Ḟ₀‖² = J_c + J_s + J_h` with each regional piece `≤ (NP)²`, then `‖F₀‖ + ‖Ḟ₀‖ ≤ 4NP`. -/
theorem F0_norm {F Fd Ic Is Ih Jc Js Jh y : ℝ} (hF : 0 ≤ F) (hFd : 0 ≤ Fd) (hy : 0 ≤ y)
    (h1 : F ^ 2 = Ic + Is + Ih) (h2 : Fd ^ 2 = Jc + Js + Jh)
    (hIc : Ic ≤ y ^ 2) (hIs : Is ≤ y ^ 2) (hIh : Ih ≤ y ^ 2)
    (hJc : Jc ≤ y ^ 2) (hJs : Js ≤ y ^ 2) (hJh : Jh ≤ y ^ 2) : F + Fd ≤ 4 * y := by
  have key : ∀ z : ℝ, 0 ≤ z → z ^ 2 ≤ 3 * y ^ 2 → z ≤ 2 * y := by
    intro z hz hz2
    by_contra h
    have h' := not_le.mp h
    have := mul_lt_mul'' h' h' (by positivity) (by positivity)
    nlinarith
  have a1 := key F hF (by linarith)
  have a2 := key Fd hFd (by linarith)
  linarith

end ThermoBlowup
