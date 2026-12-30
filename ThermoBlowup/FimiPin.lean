import ThermoBlowup.CutResidual

/-!
# The pin derivative, kernel identification and Laplace transforms: `fimiv7:pinderivative`,
`fimiv7:identification`, `fimiv7:P32`, `uc8:laplace`

* Lemma `fimiv7:pinderivative`: `pin_quotient_deriv`
  (`(Pℓ U)˙ = ṖℓU + P[İ_UI_F - I_Uİ_F]/I_F²` for `ℓU = I_U/I_F`), `pin_quotient_bound`.
* Lemma `fimiv7:identification`: `frozen_fourier_solution` (the frozen system in Fourier
  variables: `R = (z - 𝒜)⁻¹g`, `k = PℓR/(z + P)`, `W = R - kF` solve `(z - B)(W, k) = (g, 0)`).
* Lemma `fimiv7:P32`: `P32_chain` (`√P·NP/P^{3/2} + NP/P^{3/2} + T ≤ 2N + T`).
* Lemma `uc8:laplace`: `hermite_relative_coeff` (`√(n(n-1)) ≤ n`, the relative bound of the shift),
  `laplace_exponential` (`∫_0^∞e^{-zt}e^{λt}dt = 1/(z - λ)` for `z > λ`),
  `laplace_exponential_neg` (`∫_{-∞}^0e^{-zt}(-e^{λt})dt = 1/(z - λ)` for `z < λ`).
-/

open Real Set MeasureTheory

namespace ThermoBlowup

/-! ### Lemma `fimiv7:pinderivative` -/

/-- **Lemma `fimiv7:pinderivative`, the quotient rule.** For `ℓU = I_U/I_F` with `I_F ≠ 0`:
`(P·I_U/I_F)˙ = ṖI_U/I_F + P(İ_UI_F - I_Uİ_F)/I_F²`. -/
theorem pin_quotient_deriv {P IU IF : ℝ → ℝ} {Pd IUd IFd s : ℝ} (hP : HasDerivAt P Pd s)
    (hU : HasDerivAt IU IUd s) (hF : HasDerivAt IF IFd s) (hF0 : IF s ≠ 0) :
    HasDerivAt (fun t => P t * (IU t / IF t))
      (Pd * (IU s / IF s) + P s * ((IUd * IF s - IU s * IFd) / IF s ^ 2)) s :=
  hP.mul (hU.div hF hF0)

/-- **Lemma `fimiv7:pinderivative`, equation `fimiv7:pindot`.** If `|I_F| ≥ d/2 > 0`,
`|Ṗ| ≤ CP`, `|I_U|, |İ_U| ≤ (C/P)S`, `|İ_F| ≤ C + NP^θ`, `|I_F| ≤ D`, then
`|ṖI_U/I_F| + P(|İ_U||I_F| + |I_U||İ_F|)/I_F² ≤ (2C²/d + 2CD/d·… )S` — stated here as the
three-term bound `≤ C²S·(2/d) + CS·D·(4/d²) + CS(C + NP^θ)(4/d²)`. -/
theorem pin_quotient_bound {Pd P IU IUd IF IFd C S d D N Pθ : ℝ} (hP : 0 < P) (hd : 0 < d)
    (hC : 0 ≤ C) (hS : 0 ≤ S) (hIF : d / 2 ≤ |IF|) (hIFD : |IF| ≤ D) (hPd : |Pd| ≤ C * P)
    (hIU : |IU| ≤ C / P * S) (hIUd : |IUd| ≤ C / P * S) (hIFd : |IFd| ≤ C + N * Pθ) :
    |Pd * (IU / IF)| + P * ((|IUd| * |IF| + |IU| * |IFd|) / IF ^ 2) ≤
      C ^ 2 * S * (2 / d) + C * S * D * (4 / d ^ 2) + C * S * (C + N * Pθ) * (4 / d ^ 2) := by
  have hIF0 : 0 < |IF| := lt_of_lt_of_le (by positivity) hIF
  have hsq : d ^ 2 / 4 ≤ IF ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hIF 2
    rw [sq_abs] at this
    linarith [show (d / 2) ^ 2 = d ^ 2 / 4 by ring]
  have hIF2 : 0 < IF ^ 2 := by have := abs_pos.mp hIF0; positivity
  have hCN : 0 ≤ C + N * Pθ := le_trans (abs_nonneg _) hIFd
  have hD : 0 ≤ D := le_trans (abs_nonneg _) hIFD
  have t1 : |Pd * (IU / IF)| ≤ C ^ 2 * S * (2 / d) := by
    rw [abs_mul, abs_div]
    have h1 : |IU| / |IF| ≤ C / P * S / (d / 2) :=
      div_le_div₀ (by positivity) hIU (by positivity) hIF
    calc |Pd| * (|IU| / |IF|) ≤ C * P * (C / P * S / (d / 2)) :=
          mul_le_mul hPd h1 (by positivity) (by positivity)
      _ = C ^ 2 * S * (2 / d) := by field_simp
  have t2 : P * ((|IUd| * |IF| + |IU| * |IFd|) / IF ^ 2) ≤
      C * S * D * (4 / d ^ 2) + C * S * (C + N * Pθ) * (4 / d ^ 2) := by
    have hnum : |IUd| * |IF| + |IU| * |IFd| ≤ C / P * S * D + C / P * S * (C + N * Pθ) := by
      have a1 := mul_le_mul hIUd hIFD (abs_nonneg _) (by positivity)
      have a2 := mul_le_mul hIU hIFd (abs_nonneg _) (by positivity)
      linarith
    have hq : (|IUd| * |IF| + |IU| * |IFd|) / IF ^ 2 ≤
        (C / P * S * D + C / P * S * (C + N * Pθ)) / (d ^ 2 / 4) :=
      div_le_div₀ (by positivity) hnum (by positivity) hsq
    calc P * ((|IUd| * |IF| + |IU| * |IFd|) / IF ^ 2)
        ≤ P * ((C / P * S * D + C / P * S * (C + N * Pθ)) / (d ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_left hq hP.le
      _ = C * S * D * (4 / d ^ 2) + C * S * (C + N * Pθ) * (4 / d ^ 2) := by
          field_simp
  linarith

/-! ### Lemma `fimiv7:identification` -/

section Identification

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Lemma `fimiv7:identification`, the frozen system in Fourier variables.** If
`𝒜R = zR - g`, `ℓF = 1`, `k = PℓR/(z + P)` (`z + P ≠ 0`) and `W = R - kF`, then
`zW - [𝒜(W + kF) - (Pℓ W)F] = g` and `zk - PℓW = 0`, i.e. `(z - B)(W, k) = (g, 0)` for the
augmented operator `B(W, k) = (𝒜(W + kF) - (PℓW)F, PℓW)`. -/
theorem frozen_fourier_solution (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) {R g F W : V} {z P k : ℝ}
    (hzP : z + P ≠ 0) (hA : A R = z • R - g) (hℓF : ℓ F = 1) (hk : k = P * ℓ R / (z + P))
    (hW : W = R - k • F) :
    z • W - (A (W + k • F) - (P * ℓ W) • F) = g ∧ z * k - P * ℓ W = 0 := by
  have hℓW : ℓ W = ℓ R - k := by rw [hW, map_sub, map_smul, hℓF, smul_eq_mul, mul_one]
  have hkey : P * ℓ W = z * k := by
    rw [hℓW, hk]; field_simp; ring
  have hWR : W + k • F = R := by rw [hW]; abel
  refine ⟨?_, by linarith⟩
  rw [hWR, hA, hkey, hW, smul_sub, smul_smul]
  abel

end Identification

/-! ### Lemma `fimiv7:P32` -/

/-- **Lemma `fimiv7:P32`, equation `fimiv7:P32profiles` for `F₀`.** If `‖f‖ ≤ NP`,
`sup_{[0,3]}f ≤ NP` and the tail term is `T`, then the prepared norm of `F₀/P^{3/2}` is
`√P·NP/P^{3/2} + NP/P^{3/2} + T ≤ 2N + T` for `P ≥ 1`. -/
theorem P32_chain {fX fsup T N P sP : ℝ} (hP : 1 ≤ P) (hsP : sP ^ 2 = P) (hsP0 : 0 < sP)
    (hN : 0 ≤ N) (h1 : fX ≤ N * P) (h2 : fsup ≤ N * P) :
    sP * (fX / (P * sP)) + fsup / (P * sP) + T ≤ 2 * N + T := by
  have hP0 : 0 < P := by linarith
  have hsP1 : 1 ≤ sP := by nlinarith
  have e1 : sP * (fX / (P * sP)) = fX / P := by field_simp
  have b1 : fX / P ≤ N := by rw [div_le_iff₀ hP0]; linarith
  have b2 : fsup / (P * sP) ≤ N := by
    rw [div_le_iff₀ (by positivity)]
    have : N * P ≤ N * (P * sP) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hP0.le hsP1) hN
    linarith
  rw [e1]
  linarith

/-! ### Lemma `uc8:laplace` -/

/-- **Lemma `uc8:laplace`, the Hermite shift.** `√(n(n-1)) ≤ n` for `n ≥ 1`: the shift `aS` is
`𝒜₁`-bounded with relative bound `1`, so `(1 - ν)aS` has relative bound `1 - ν < 1`. -/
theorem hermite_relative_coeff {n : ℝ} (hn : 1 ≤ n) : √(n * (n - 1)) ≤ n := by
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **Lemma `uc8:laplace`, the stable part.** For `z > λ`,
`∫_0^∞e^{-zt}e^{λt}dt = 1/(z - λ)`. -/
theorem laplace_exponential {z lam : ℝ} (h : lam < z) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-z * t) * Real.exp (lam * t) = 1 / (z - lam) := by
  have e : (fun t : ℝ => Real.exp (-z * t) * Real.exp (lam * t)) =
      fun t => Real.exp ((lam - z) * t) := by
    funext t; rw [← Real.exp_add]; ring_nf
  rw [e, integral_exp_mul_Ioi (by linarith) 0, mul_zero, Real.exp_zero, ← neg_sub z lam,
    neg_div_neg_eq]

/-- **Lemma `uc8:laplace`, the unstable part.** For `z < λ`,
`∫_{-∞}^0e^{-zt}(-e^{λt})dt = -1/(λ - z) = 1/(z - λ)`. -/
theorem laplace_exponential_neg {z lam : ℝ} (h : z < lam) :
    ∫ t in Iic (0 : ℝ), Real.exp (-z * t) * -Real.exp (lam * t) = 1 / (z - lam) := by
  have e : (fun t : ℝ => Real.exp (-z * t) * -Real.exp (lam * t)) =
      fun t => -Real.exp ((lam - z) * t) := by
    funext t; rw [mul_neg, ← Real.exp_add]; ring_nf
  rw [e, integral_neg, integral_exp_mul_Iic (by linarith) 0, mul_zero, Real.exp_zero,
    ← neg_sub z lam, div_neg, neg_neg]

end ThermoBlowup
