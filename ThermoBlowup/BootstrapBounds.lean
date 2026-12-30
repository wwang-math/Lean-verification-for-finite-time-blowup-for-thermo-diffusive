/-
# Bounds of the bootstrap: `fimiv7:rawX`, `rc9:relfour`, `centralspacev4:pinpair`

> **Lemma `fimiv7:rawX`.** `‖R‖_{X²} ≤ N(a)PΔ` and `‖W‖_{X²} ≤ N(a)PΔ`.
> *Proof.* `R = Q(V + bF_a)`, `‖Q‖ ≤ N(a)`, `‖V‖ ≤ N(a)PΔ`, `|b| ≤ N(a)Δ`, `‖F_a‖ ≤ N(a)P`;
> `W = R - kF_a` with `|k| ≤ N(a)Δ`.

> **Corollary `rc9:relfour`.** For the four columns, `|χ_{i,u}(η)| ≤ θ_i(1+η)f_β(η)` on
> `[η₀, η_e]`, and `|χ_{i,u}| ≤ θ_if` before `η₀` (after enlarging the polynomials).
> *Proof.* Proposition `rc9:rel` with `M_u, M_v ≤ θ_i`, the second term of `Λ` bounded by the
> column scales, and `f_β(η₀) ≥ ½ϑ(η₀)`; before `η₀`, `f_β ≥ ½ϑ(η₀)` by (H2).

## What is formalized

* `raw_scale`: the norm chain of `fimiv7:rawX` in a real normed space, with the four input
  bounds as hypotheses.
* `relfour_bound`, `relfour_cold`: from the conclusion `|χ_u| ≤ 2Λ(1+η-η₀)f_β` of
  Proposition `rc9:rel` (formalized as `relative_fuel_bound`) with
  `Λ = max{M_u/f_β(η₀), M_v + T}`, `M_u, M_v ≤ θ`, `T ≤ θ'`, `f_β(η₀) ≥ ϑ₀/2`, `η₀ ≥ 0`:
  `|χ_u(η)| ≤ 2max{2θ/ϑ₀, θ + θ'}(1+η)f_β(η)` on `[η₀, η_e]`; and where `|χ_u| ≤ θ` and
  `f_β ≥ ϑ₀/2`, `|χ_u| ≤ (2θ/ϑ₀)f_β`.
* `pinpair_identity`, `pinpair_bound`, `pinpair_asymptotic` (Lemma `centralspacev4:pinpair`):
  `𝓛F_a = 2aF_a + 2μF₀` and `ψ𝓛 = λψ` give `(λ - 2a)ψ(F_a) = 2μψ(F₀)`; for `|λ| ≤ a`,
  `|ψ(F_a)| ≤ 2μ|ψ(F₀)|/a`; and with `ψ(F₀) = f₀(1 + e₁)`, `λ = 2ae₂`,
  `ψ(F_a) = -(μf₀/a)(1 + e₁)/(1 - e₂)`, which is `-(μf(0)/a)(1 + o(1))`.

> **Lemma `centralspacev4:pinpair`.** `|ψ_i(F_a)| ≤ N(a)μP` for `i ∈ {s, amp}`, and
> `ψ_amp(F_a) = -μf(0)(1 + o(1))/a`.
> *Proof.* `𝓛F_a = 2aF_a + 2μF₀` and the eigenrow give `(λ_i - 2a)ψ_i(F_a) = 2μψ_i(F₀)`, with
> `|λ_i| = o(a)`, `‖F₀‖ ≤ N(a)P`, and `ψ_amp(F₀)/f(0) → 1`.
-/
import ThermoBlowup.RowCalculus

open Real Set

namespace ThermoBlowup

/-- **Lemma `fimiv7:rawX`.** If `R = Q(V + bF)` with `‖Q‖ ≤ N_Q`, `‖V‖ ≤ N_VPΔ`, `|b| ≤ N_bΔ`,
`‖F‖ ≤ N_FP`, and `W = R - kF` with `|k| ≤ N_kΔ`, then `‖R‖ ≤ N_Q(N_V + N_bN_F)PΔ` and
`‖W‖ ≤ (N_Q(N_V + N_bN_F) + N_kN_F)PΔ`. -/
theorem raw_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : X →L[ℝ] X}
    {V F : X} {b k NQ NV Nb NF Nk P Δ : ℝ} (hNQ : ‖Q‖ ≤ NQ) (hV : ‖V‖ ≤ NV * P * Δ)
    (hb : |b| ≤ Nb * Δ) (hF : ‖F‖ ≤ NF * P) (hk : |k| ≤ Nk * Δ) :
    ‖Q (V + b • F)‖ ≤ NQ * (NV + Nb * NF) * P * Δ ∧
      ‖Q (V + b • F) - k • F‖ ≤ (NQ * (NV + Nb * NF) + Nk * NF) * P * Δ := by
  have hNb : 0 ≤ Nb * Δ := le_trans (abs_nonneg _) hb
  have hNF : 0 ≤ NF * P := le_trans (norm_nonneg _) hF
  have hNQ0 : 0 ≤ NQ := le_trans (norm_nonneg _) hNQ
  have h1 : ‖V + b • F‖ ≤ (NV + Nb * NF) * P * Δ := by
    calc ‖V + b • F‖ ≤ ‖V‖ + ‖b • F‖ := norm_add_le _ _
      _ = ‖V‖ + |b| * ‖F‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ NV * P * Δ + Nb * Δ * (NF * P) := add_le_add hV (mul_le_mul hb hF (norm_nonneg _) hNb)
      _ = (NV + Nb * NF) * P * Δ := by ring
  have h2 : ‖Q (V + b • F)‖ ≤ NQ * (NV + Nb * NF) * P * Δ := by
    calc ‖Q (V + b • F)‖ ≤ ‖Q‖ * ‖V + b • F‖ := Q.le_opNorm _
      _ ≤ NQ * ((NV + Nb * NF) * P * Δ) := mul_le_mul hNQ h1 (norm_nonneg _) hNQ0
      _ = NQ * (NV + Nb * NF) * P * Δ := by ring
  refine ⟨h2, ?_⟩
  have hNk : 0 ≤ Nk * Δ := le_trans (abs_nonneg _) hk
  calc ‖Q (V + b • F) - k • F‖ ≤ ‖Q (V + b • F)‖ + ‖k • F‖ := norm_sub_le _ _
    _ = ‖Q (V + b • F)‖ + |k| * ‖F‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ NQ * (NV + Nb * NF) * P * Δ + Nk * Δ * (NF * P) :=
        add_le_add h2 (mul_le_mul hk hF (norm_nonneg _) hNk)
    _ = (NQ * (NV + Nb * NF) + Nk * NF) * P * Δ := by ring

/-- **Corollary `rc9:relfour`, on `[η₀, η_e]`.** From the bound
`|χ_u| ≤ 2Λ(1+η-η₀)f_β` of Proposition `rc9:rel`, with `Λ = max{M_u/f_β(η₀), M_v + T}`,
`0 ≤ M_u, M_v ≤ θ`, `T ≤ θ'`, `f_β(η₀) ≥ ϑ₀/2 > 0` and `η₀ ≥ 0`:
`|χ_u(η)| ≤ 2max{2θ/ϑ₀, θ + θ'}(1+η)f_β(η)`. -/
theorem relfour_bound {η₀ η χ fβ fβ0 Mu Mv T θ θ' ϑ₀ : ℝ} (hη₀ : 0 ≤ η₀) (hη : η₀ ≤ η)
    (hfβ : 0 ≤ fβ) (hϑ₀ : 0 < ϑ₀) (hfβ0 : ϑ₀ / 2 ≤ fβ0) (hMu0 : 0 ≤ Mu) (hMu : Mu ≤ θ)
    (hMv : Mv ≤ θ) (hT : T ≤ θ')
    (hrel : |χ| ≤ 2 * max (Mu / fβ0) (Mv + T) * (1 + η - η₀) * fβ) :
    |χ| ≤ 2 * max (2 * θ / ϑ₀) (θ + θ') * (1 + η) * fβ := by
  have hfβ0pos : 0 < fβ0 := lt_of_lt_of_le (by linarith) hfβ0
  have hθ0 : 0 ≤ θ := hMu0.trans hMu
  have h1 : Mu / fβ0 ≤ 2 * θ / ϑ₀ := by
    rw [div_le_div_iff₀ hfβ0pos hϑ₀]
    have := mul_le_mul hMu hfβ0 (by linarith) hθ0
    nlinarith
  have h2 : max (Mu / fβ0) (Mv + T) ≤ max (2 * θ / ϑ₀) (θ + θ') :=
    max_le_max h1 (by linarith)
  have h3 : 0 ≤ max (Mu / fβ0) (Mv + T) := le_trans (div_nonneg hMu0 hfβ0pos.le) (le_max_left _ _)
  have h4 : 1 + η - η₀ ≤ 1 + η := by linarith
  have h5 : 0 ≤ 1 + η - η₀ := by linarith
  calc |χ| ≤ 2 * max (Mu / fβ0) (Mv + T) * (1 + η - η₀) * fβ := hrel
    _ ≤ 2 * max (2 * θ / ϑ₀) (θ + θ') * (1 + η) * fβ := by
        apply mul_le_mul_of_nonneg_right _ hfβ
        apply mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h4 h5
        exact mul_nonneg (by norm_num) (h3.trans h2)

/-- **Corollary `rc9:relfour`, before `η₀`.** If `|χ_u| ≤ θ` and `f_β ≥ ϑ₀/2 > 0` (on
`[-Z, η₀]` by (H2) and the monotonicity of `ϑ`), then `|χ_u| ≤ (2θ/ϑ₀)f_β`. -/
theorem relfour_cold {χ fβ θ ϑ₀ : ℝ} (hϑ₀ : 0 < ϑ₀) (hθ : 0 ≤ θ) (hχ : |χ| ≤ θ)
    (hfβ : ϑ₀ / 2 ≤ fβ) : |χ| ≤ 2 * θ / ϑ₀ * fβ := by
  have h1 : θ ≤ 2 * θ / ϑ₀ * fβ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hϑ₀]
    nlinarith
  linarith

/-! ### `centralspacev4:pinpair` -/

/-- **Lemma `centralspacev4:pinpair`, the identity.** If `𝓛F_a = 2aF_a + 2μF₀` and `ψ𝓛 = λψ`,
then `(λ - 2a)ψ(F_a) = 2μψ(F₀)`. -/
theorem pinpair_identity {V : Type*} [AddCommGroup V] [Module ℝ V] {L : V →ₗ[ℝ] V}
    {ψ : V →ₗ[ℝ] ℝ} {Fa F0 : V} {a μ lam : ℝ}
    (hfam : L Fa = (2 * a) • Fa + (2 * μ) • F0) (heig : ∀ v, ψ (L v) = lam * ψ v) :
    (lam - 2 * a) * ψ Fa = 2 * μ * ψ F0 := by
  have h := heig Fa
  rw [hfam, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linarith

/-- **Lemma `centralspacev4:pinpair`, the bound.** If `(λ - 2a)x = 2μy`, `a > 0`, `μ ≥ 0` and
`|λ| ≤ a` (the divisor has size at least `a`), then `|x| ≤ 2μ|y|/a`. With `|y| ≤ ‖ψ‖‖F₀‖`
this is `|ψ_i(F_a)| ≤ N(a)μP`. -/
theorem pinpair_bound {a μ lam x y : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ) (hlam : |lam| ≤ a)
    (hid : (lam - 2 * a) * x = 2 * μ * y) : |x| ≤ 2 * μ * |y| / a := by
  have hl := (abs_le.mp hlam).2
  have h1 : |lam - 2 * a| = 2 * a - lam := by
    rw [abs_of_neg (by linarith)]; ring
  have h2 : |lam - 2 * a| * |x| = 2 * μ * |y| := by
    rw [← abs_mul, hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hμ]
  rw [le_div_iff₀ ha]
  have h3 : a * |x| ≤ |lam - 2 * a| * |x| :=
    mul_le_mul_of_nonneg_right (by rw [h1]; linarith) (abs_nonneg x)
  linarith

/-- **Lemma `centralspacev4:pinpair`, the amplitude row.** If `(λ - 2a)x = 2μy`,
`y = f₀(1 + e₁)` and `λ = 2ae₂` with `a ≠ 0`, `e₂ ≠ 1`, then
`x = -(μf₀/a)(1 + e₁)/(1 - e₂)`; as `e₁, e₂ → 0` this is `ψ_amp(F_a) = -μf(0)(1 + o(1))/a`. -/
theorem pinpair_asymptotic {a μ lam x y f₀ e₁ e₂ : ℝ} (ha : a ≠ 0) (he₂ : e₂ ≠ 1)
    (hid : (lam - 2 * a) * x = 2 * μ * y) (hy : y = f₀ * (1 + e₁)) (hlam : lam = 2 * a * e₂) :
    x = -(μ * f₀ / a) * ((1 + e₁) / (1 - e₂)) := by
  have hd : lam - 2 * a ≠ 0 := by
    rw [hlam]
    intro h
    have : 2 * a * (e₂ - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h' | h'
    · exact ha (by linarith)
    · exact he₂ (by linarith)
  have hx : x = 2 * μ * y / (lam - 2 * a) := by
    rw [eq_div_iff hd]; linarith
  have h1e : 1 - e₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm he₂)
  rw [hx, hy, hlam]
  field_simp
  ring

end ThermoBlowup
