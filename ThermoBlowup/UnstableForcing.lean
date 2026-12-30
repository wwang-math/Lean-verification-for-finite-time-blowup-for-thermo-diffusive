import ThermoBlowup.BoundChains

/-!
# The unstable coordinates: `uc8:rawobs`, `uc8:exactODE`, `uc8:kappa`, `uc8:forcing`

* `rawobs_identities`, `rawobs_norm` (Lemma `uc8:rawobs`): from `k' = P(ℓR - k)` and
  `W = R - kF_a` (`ℓF_a = 1`): `ℓR = k + k'/P` and `Q_pR = R - (ℓR)F_a = W - (k'/P)F_a`; hence
  `‖Q_pR‖ + |ℓR| ≤ (1 + ‖F_a‖/P)(‖W‖ + |k| + |k'|)` for `P ≥ 1`.
* `pin_projection_deriv`, `exactODE_pin_pairings`, `exactODE_frame`, `exactODE_fast`,
  `exactODE_Hnat`, `exactODE_column_norm` (Lemma `uc8:exactODE`): the product rule for
  `𝔞ⱼ = ℓ(ΠⱼR)`; `ℓ(ΠⱼR) = cⱼψⱼ(R)`, `ℓ̇(ΠⱼR) = ψⱼ(R)ℓ̇(φⱼ)`,
  `ℓ(Π̇ⱼR) = ψⱼ(R)ℓ(Sⱼ𝓛̇φⱼ) + cⱼψⱼ(𝓛̇SⱼR)` for `Π̇ⱼ = Sⱼ𝓛̇Πⱼ + Πⱼ𝓛̇Sⱼ`;
  `𝔞ⱼ' = (λⱼ + ε + eϰⱼ)𝔞ⱼ + 𝔣ⱼ`, `ϰⱼ = [ℓ̇(φⱼ) + ℓ(Sⱼ𝓛̇φⱼ)]/cⱼ`,
  `𝔣ⱼ = cⱼψⱼ(H♮) + ecⱼψⱼ(𝓛̇SⱼR)`; `𝔷_f' = (λ_f + ε - eγ_f)𝔷_f + 𝔣_f`;
  `ψᵢ(H♮) = ψᵢ(𝒢_U) - eΣᵢ'qᵢ'ψᵢ(φ̇ᵢ')`; and `‖(𝔞ⱼ/cⱼ)Φⱼ‖ ≤ Nϖⱼa|𝔞ⱼ|`.
* `kappa_bound` (Lemma `uc8:kappa`): `|ϰⱼ| ≤ (N₁P + N₂P + N₃ + N₄)` from the bounds of the four
  pieces of `ℓ̇(φⱼ) + ℓ(Sⱼ𝓛̇φⱼ)` relative to `|cⱼ|`.
* `budget_bound`, `polylog_negpow_tendsto`, `forcing_bound` (Proposition `uc8:forcing`): a sum of
  terms bounded termwise; `N(a(β))β^{-δ} → 0` when `N(a) ≤ C(1 + a)^r` and `a ≤ C' log β`; so
  `|𝔣ⱼ| ≤ ϑ_u𝔆aΔ_♭` with `ϑ_u → 0`.

> **Lemma `uc8:rawobs`.** With `𝔎(t)g = (Q_pK_𝒜(t)g, ℓK_𝒜(t)g)`: `ℓK_𝒜g = k + k'/P` and
> `Q_pK_𝒜g = W - (k'/P)F_a`; hence the integral and pointwise bounds.

> **Lemma `uc8:exactODE`.** `𝔞ⱼ' = (λⱼ + ε + eϰⱼ)𝔞ⱼ + 𝔣ⱼ`, `𝔣ⱼ = cⱼψⱼ(H♮) + ecⱼψⱼ(𝓛̇SⱼR)`,
> `𝔷_f' = (λ_f + ε - eγ_f)𝔷_f + 𝔣_f`, … , `ψᵢ(H♮) = ψᵢ(𝒢_U) - eΣᵢ'qᵢ'ψᵢ(φ̇ᵢ')`;
> `P⁺(W, k) = Σⱼ(𝔞ⱼ/cⱼ)Φⱼ + 𝔷_fΦ_f`, `‖(𝔞ⱼ/cⱼ)Φⱼ‖ ≤ N(a)ϖⱼa|𝔞ⱼ|`.

> **Lemma `uc8:kappa`.** `|ϰⱼ| ≤ N(a)P` for `j = 1, 2`.

> **Proposition `uc8:forcing`.** `|𝔣ⱼ| ≤ ϑ_u𝔆aΔ_♭`, `|𝔣_f| ≤ ϑ_f𝔆PΔ`, with `ϑ_u, ϑ_f → 0`.
-/

namespace ThermoBlowup

open Filter Topology Asymptotics

/-! ### `uc8:rawobs` -/

section RawObs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `uc8:rawobs`, the identities.** If `k' = P(ℓR - k)` with `P ≠ 0` and `W = R - kF`,
`ℓF = 1`, then `ℓR = k + k'/P` and `R - (ℓR)F = W - (k'/P)F`. -/
theorem rawobs_identities (ℓ : E →L[ℝ] ℝ) {R W F : E} {k k' P : ℝ} (hP : P ≠ 0)
    (hk : k' = P * (ℓ R - k)) (hW : W = R - k • F) :
    ℓ R = k + k' / P ∧ R - ℓ R • F = W - (k' / P) • F := by
  have h1 : ℓ R = k + k' / P := by
    rw [hk]
    field_simp
    ring
  refine ⟨h1, ?_⟩
  rw [hW, h1]
  module

/-- **Lemma `uc8:rawobs`, the transfer of the gains.** For `P ≥ 1`,
`‖W - (k'/P)F‖ + |k + k'/P| ≤ (1 + ‖F‖/P)(‖W‖ + |k| + |k'|)`. -/
theorem rawobs_norm {W F : E} {k k' P : ℝ} (hP : 1 ≤ P) :
    ‖W - (k' / P) • F‖ + |k + k' / P| ≤ (1 + ‖F‖ / P) * (‖W‖ + |k| + |k'|) := by
  have hP0 : 0 < P := by linarith
  have h1 : ‖W - (k' / P) • F‖ ≤ ‖W‖ + |k'| * (‖F‖ / P) := by
    calc ‖W - (k' / P) • F‖ ≤ ‖W‖ + ‖(k' / P) • F‖ := norm_sub_le _ _
      _ = ‖W‖ + |k'| * (‖F‖ / P) := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hP0]
        ring
  have h2 : |k + k' / P| ≤ |k| + |k'| := by
    calc |k + k' / P| ≤ |k| + |k' / P| := abs_add_le _ _
      _ ≤ |k| + |k'| := by
        rw [abs_div, abs_of_pos hP0]
        have : |k'| / P ≤ |k'| := div_le_self (abs_nonneg _) hP
        linarith
  have hF : 0 ≤ ‖F‖ / P := div_nonneg (norm_nonneg _) hP0.le
  have h3 : |k'| * (‖F‖ / P) ≤ (‖F‖ / P) * (‖W‖ + |k| + |k'|) := by
    have := mul_le_mul_of_nonneg_left
      (show |k'| ≤ ‖W‖ + |k| + |k'| by linarith [norm_nonneg W, abs_nonneg k]) hF
    linarith
  nlinarith [norm_nonneg W, abs_nonneg k, abs_nonneg k']

end RawObs

/-! ### `uc8:exactODE` -/

section ExactODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `uc8:exactODE`, the product rule.** For families `ℓ(t)`, `Π(t)` and a trajectory
`R(t)`: `(ℓΠR)' = ℓ'(ΠR) + ℓ(Π'R) + ℓ(ΠR')`. -/
theorem pin_projection_deriv {ℓ : ℝ → E →L[ℝ] ℝ} {ℓd : E →L[ℝ] ℝ} {Pr : ℝ → E →L[ℝ] E}
    {Prd : E →L[ℝ] E} {R : ℝ → E} {Rd : E} {s : ℝ} (hℓ : HasDerivAt ℓ ℓd s)
    (hPr : HasDerivAt Pr Prd s) (hR : HasDerivAt R Rd s) :
    HasDerivAt (fun t => ℓ t (Pr t (R t))) (ℓd (Pr s (R s)) + ℓ s (Prd (R s) + Pr s Rd)) s :=
  hℓ.clm_apply (hPr.clm_apply hR)

/-- **Lemma `uc8:exactODE`, the pin pairings.** With `Πⱼx = ψⱼ(x)φⱼ`, `ℓφⱼ = cⱼ` and
`Π̇ⱼ = Sⱼ𝓛̇Πⱼ + Πⱼ𝓛̇Sⱼ`: `ℓ(ΠⱼR) = cⱼψⱼ(R)`, `ℓ̇(ΠⱼR) = ψⱼ(R)ℓ̇(φⱼ)` and
`ℓ(Π̇ⱼR) = ψⱼ(R)ℓ(Sⱼ𝓛̇φⱼ) + cⱼψⱼ(𝓛̇SⱼR)`. -/
theorem exactODE_pin_pairings (ℓ ℓd ψ : E →L[ℝ] ℝ) (S Ld : E →L[ℝ] E) {φ R : E} {c : ℝ}
    (hc : ℓ φ = c) :
    ℓ (ψ R • φ) = c * ψ R ∧ ℓd (ψ R • φ) = ψ R * ℓd φ ∧
      ℓ (S (Ld (ψ R • φ)) + ψ (Ld (S R)) • φ) = ψ R * ℓ (S (Ld φ)) + c * ψ (Ld (S R)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, hc, smul_eq_mul, mul_comm]
  · rw [map_smul, smul_eq_mul]
  · rw [map_add, map_smul, map_smul, map_smul, map_smul, hc, smul_eq_mul, smul_eq_mul]
    ring

/-- **Lemma `uc8:exactODE`, equation `uc8:aODE`.** If `𝔞ⱼ = cⱼψⱼ(R)` with `cⱼ ≠ 0` and
`𝔞ⱼ' = cⱼ((λⱼ + ε)ψⱼ(R) + ψⱼ(H♮)) + e[ψⱼ(R)ℓ̇(φⱼ) + ψⱼ(R)ℓ(Sⱼ𝓛̇φⱼ) + cⱼψⱼ(𝓛̇SⱼR)]`, then
`𝔞ⱼ' = (λⱼ + ε + eϰⱼ)𝔞ⱼ + 𝔣ⱼ` with `ϰⱼ = [ℓ̇(φⱼ) + ℓ(Sⱼ𝓛̇φⱼ)]/cⱼ` and
`𝔣ⱼ = cⱼψⱼ(H♮) + ecⱼψⱼ(𝓛̇SⱼR)`. -/
theorem exactODE_frame {lam ε e c ψR ψH ψLSR ℓdφ ℓSLφ aj aj' : ℝ} (hc : c ≠ 0)
    (haj : aj = c * ψR)
    (hderiv : aj' = c * ((lam + ε) * ψR + ψH) + e * (ψR * ℓdφ + (ψR * ℓSLφ + c * ψLSR))) :
    aj' = (lam + ε + e * ((ℓdφ + ℓSLφ) / c)) * aj + (c * ψH + e * c * ψLSR) := by
  rw [hderiv, haj]
  field_simp
  ring

/-- **Lemma `uc8:exactODE`, equation `uc8:zODE`.** If `𝔷_f' = (λ_f + ε)𝔷_f + ψ_f(H♮) + eψ̇_f(R)`
and `ψ̇_f(R) = ψ_f(𝓛̇S_fR) - γ_f𝔷_f`, then
`𝔷_f' = (λ_f + ε - eγ_f)𝔷_f + (ψ_f(H♮) + eψ_f(𝓛̇S_fR))`. -/
theorem exactODE_fast {lam ε e γ z z' ψH ψLSR ψdR : ℝ}
    (hz : z' = (lam + ε) * z + ψH + e * ψdR) (hψd : ψdR = ψLSR - γ * z) :
    z' = (lam + ε - e * γ) * z + (ψH + e * ψLSR) := by
  rw [hz, hψd]
  ring

/-- **Lemma `uc8:exactODE`, the pairing with `H♮`.** If `ψ` annihilates the central columns and
`ψQ = ψ`, then for `H♮ = 𝒢_U - eΣᵢ'φᵢ'ψ̇ᵢ'(R) - eΣᵢ'qᵢ'Qφ̇ᵢ'`:
`ψ(H♮) = ψ(𝒢_U) - eΣᵢ'qᵢ'ψ(φ̇ᵢ')`. -/
theorem exactODE_Hnat {ι : Type*} [Fintype ι] (ψ : E →L[ℝ] ℝ) (Q : E →L[ℝ] E) (G : E)
    (φs φd : ι → E) (ψdR q : ι → ℝ) (e : ℝ) (hann : ∀ i, ψ (φs i) = 0)
    (hQ : ∀ x, ψ (Q x) = ψ x) :
    ψ (G - e • ∑ i, ψdR i • φs i - e • ∑ i, q i • Q (φd i)) =
      ψ G - e * ∑ i, q i * ψ (φd i) := by
  simp only [map_sub, map_smul, map_sum, hann, hQ, smul_eq_mul, mul_zero,
    Finset.sum_const_zero, sub_zero]

/-- **Lemma `uc8:exactODE`, the column norms.** If `‖Φⱼ‖ ≤ Nϖa|cⱼ|` (`uc8:rj`) and `cⱼ ≠ 0`, then
`‖(𝔞ⱼ/cⱼ)Φⱼ‖ ≤ Nϖa|𝔞ⱼ|`. -/
theorem exactODE_column_norm {Φ : E} {aj c Nϖa : ℝ} (hc : c ≠ 0) (hΦ : ‖Φ‖ ≤ Nϖa * |c|) :
    ‖(aj / c) • Φ‖ ≤ Nϖa * |aj| := by
  rw [norm_smul, Real.norm_eq_abs, abs_div]
  have hc0 : 0 < |c| := abs_pos.mpr hc
  calc |aj| / |c| * ‖Φ‖ ≤ |aj| / |c| * (Nϖa * |c|) :=
        mul_le_mul_of_nonneg_left hΦ (div_nonneg (abs_nonneg _) hc0.le)
    _ = Nϖa * |aj| := by field_simp

end ExactODE

/-! ### `uc8:kappa` -/

/-- **Lemma `uc8:kappa`.** If `ϰ = (ℓ̇φ + ℓ(S𝓛̇φ))/c` with `ℓ(S𝓛̇φ) = A + B + C` (drift, burning and
`μ̇` parts), `|ℓ̇φ| ≤ N₁P|c|`, `|A| ≤ N₂P|c|`, `|B| ≤ N₃|c|`, `|C| ≤ N₄|c|` and `c ≠ 0`, then
`|ϰ| ≤ N₁P + N₂P + N₃ + N₄`. -/
theorem kappa_bound {κ ℓdφ A B C c N₁ N₂ N₃ N₄ P : ℝ} (hc : c ≠ 0)
    (hκ : κ = (ℓdφ + (A + B + C)) / c) (h1 : |ℓdφ| ≤ N₁ * P * |c|) (h2 : |A| ≤ N₂ * P * |c|)
    (h3 : |B| ≤ N₃ * |c|) (h4 : |C| ≤ N₄ * |c|) :
    |κ| ≤ N₁ * P + N₂ * P + N₃ + N₄ := by
  have hc0 : 0 < |c| := abs_pos.mpr hc
  rw [hκ, abs_div, div_le_iff₀ hc0]
  calc |ℓdφ + (A + B + C)| ≤ |ℓdφ| + |A| + |B| + |C| := by
        have e1 := abs_add_le ℓdφ (A + B + C)
        have e2 := abs_add_le (A + B) C
        have e3 := abs_add_le A B
        linarith
    _ ≤ N₁ * P * |c| + N₂ * P * |c| + N₃ * |c| + N₄ * |c| := by linarith
    _ = (N₁ * P + N₂ * P + N₃ + N₄) * |c| := by ring

/-! ### `uc8:forcing` -/

/-- **A forcing budget.** A sum of terms bounded termwise is bounded by the sum of the bounds. -/
theorem budget_bound {ι : Type*} (S : Finset ι) (t b : ι → ℝ) (h : ∀ i ∈ S, |t i| ≤ b i) :
    |∑ i ∈ S, t i| ≤ ∑ i ∈ S, b i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

/-- **Polynomial losses against powers of `β`.** If `0 ≤ g(β) ≤ C(log β)^r` eventually and
`δ > 0`, then `g(β)β^{-δ} → 0` as `β → ∞`. With `a ≤ C' log β` this covers `N(a(β))β^{-δ}` for
polynomials `N`. -/
theorem polylog_negpow_tendsto {g : ℝ → ℝ} {C r δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ᶠ β in atTop, 0 ≤ g β ∧ g β ≤ C * Real.log β ^ r) :
    Tendsto (fun β => g β * β ^ (-δ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β => Real.log β ^ r / β ^ δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop r hδ).tendsto_div_nhds_zero
  have h2 : Tendsto (fun β => C * (Real.log β ^ r / β ^ δ)) atTop (𝓝 0) := by
    simpa using h1.const_mul C
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [hg, eventually_gt_atTop 0] with β hβ hβ0
    exact mul_nonneg hβ.1 (Real.rpow_nonneg hβ0.le _)
  · filter_upwards [hg, eventually_gt_atTop 0] with β hβ hβ0
    rw [Real.rpow_neg hβ0.le, ← div_eq_mul_inv, mul_div_assoc']
    exact div_le_div_of_nonneg_right hβ.2 (Real.rpow_nonneg hβ0.le _)

/-- **Proposition `uc8:forcing`.** If `𝔣 = Σᵢtᵢ` with `|tᵢ| ≤ bᵢ` and `Σᵢbᵢ ≤ ϑ𝔆aΔ_♭`, then
`|𝔣| ≤ ϑ𝔆aΔ_♭`; and if `ϑ(β) ≤ g(β)β^{-δ}` with `g` as in `polylog_negpow_tendsto`, then
`ϑ → 0`. -/
theorem forcing_bound {ι : Type*} (S : Finset ι) (t b : ι → ℝ) {θ CaΔ : ℝ}
    (h : ∀ i ∈ S, |t i| ≤ b i) (hsum : ∑ i ∈ S, b i ≤ θ * CaΔ) :
    |∑ i ∈ S, t i| ≤ θ * CaΔ :=
  (budget_bound S t b h).trans hsum

/-- **Proposition `uc8:forcing`, `ϑ_u → 0`.** If `0 ≤ ϑ(β) ≤ g(β)β^{-δ}` with `g ≤ C(log β)^r`,
then `ϑ(β) → 0`. -/
theorem forcing_theta_tendsto {θ g : ℝ → ℝ} {C r δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ᶠ β in atTop, 0 ≤ g β ∧ g β ≤ C * Real.log β ^ r)
    (hθ : ∀ᶠ β in atTop, 0 ≤ θ β ∧ θ β ≤ g β * β ^ (-δ)) :
    Tendsto θ atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (polylog_negpow_tendsto hδ hg)
  · filter_upwards [hθ] with β hβ using hβ.1
  · filter_upwards [hθ] with β hβ using hβ.2

end ThermoBlowup
