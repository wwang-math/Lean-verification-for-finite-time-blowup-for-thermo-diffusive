import ThermoBlowup.TubeChains

/-!
# Physical row derivatives of the central modes: `centralgraphv4:rows`,
`ampdiagv4:weaknumerator`, `pinmodesv4:b`

* `row_projection_deriv`, `row_formula`, `gaussian_density_deriv` (Corollary
  `centralgraphv4:rows`): differentiating `ψᵢΠᵢ = ψᵢ` gives `ψ̇ᵢ(I - Πᵢ) = ψᵢΠ̇ᵢ`; with
  `ψ̇ᵢ(φᵢ) = -γᵢ` this is `ψ̇ᵢ = ψᵢΠ̇ᵢ - γᵢψᵢ`; and the Gaussian density of a physical row moves
  as `ṗ - ½ȧx²p`.
* `eigenvalue_deriv`, `weaknumerator_bound` (Lemma `ampdiagv4:weaknumerator`): differentiating
  `𝓛φ = λφ` and pairing with a row `ψ𝓛 = λψ`, `ψφ = 1`, gives `λ̇ = ψ(𝓛̇φ)` (the column
  derivative cancels); with `𝓛̇ = ȧD + μ̇M + C_r𝓑̇` the three pieces give
  `|ψ_s(𝓛̇φᵢ)| ≤ (C + Cμ + 1)N/P`.
* `bmode_deriv`, `bmode_bound` (Corollary `pinmodesv4:b`): `bᵢ = 2μψᵢ(F₀)/(λᵢ - 2a)` has
  `ḃᵢ = [2μ̇ψᵢ(F₀) + 2μ(ψ̇ᵢ(F₀) + ψᵢ(Ḟ₀))]/(λᵢ - 2a) - 2μψᵢ(F₀)(λ̇ᵢ - 2ȧ)/(λᵢ - 2a)²`, and each term
  is `≤ N(a)μP` when `|λᵢ - 2a| ≥ a`.

> **Corollary `centralgraphv4:rows`.** `‖ψ̇ᵢ(I - Πᵢ)‖ ≤ N(a)`, `ψ̇ᵢ = ψᵢΠ̇ᵢ - γᵢψᵢ` with
> `γᵢ = ψᵢ(φ̇ᵢ)`; the physical density derivative is `ṗᵢ - ½ȧx²pᵢ`.

> **Lemma `ampdiagv4:weaknumerator`.** `|ψ_s(𝓛̇φᵢ)| ≤ N(a)/P`; in particular `|λ̇_s| ≤ N(a)/P`.

> **Corollary `pinmodesv4:b`.** `|bᵢ| + |ḃᵢ| ≤ N(a)μP` for `bᵢ = ψᵢ(F_a)`.
-/

namespace ThermoBlowup

section Rows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary `centralgraphv4:rows`, `ψ̇(I - Π) = ψΠ̇`.** If `ψ(t)(Π(t)x) = ψ(t)x` for all `t`
and `x`, then `ψ̇(x - Πx) = ψ(Π̇x)` at `s`. -/
theorem row_projection_deriv {ψ : ℝ → E →L[ℝ] ℝ} {ψd : E →L[ℝ] ℝ} {Pr : ℝ → E →L[ℝ] E}
    {Prd : E →L[ℝ] E} {s : ℝ} (hψ : HasDerivAt ψ ψd s) (hPr : HasDerivAt Pr Prd s)
    (hid : ∀ t x, ψ t (Pr t x) = ψ t x) (x : E) :
    ψd (x - Pr s x) = ψ s (Prd x) := by
  have h1 : HasDerivAt (fun t => ψ t (Pr t x)) (ψd (Pr s x) + ψ s (Prd x)) s := by
    have h := hψ.clm_apply (hPr.clm_apply (hasDerivAt_const s x))
    simpa using h
  have h2 : HasDerivAt (fun t => ψ t x) (ψd x) s := by
    have h := hψ.clm_apply (hasDerivAt_const s x)
    simpa using h
  have e : (fun t => ψ t (Pr t x)) = fun t => ψ t x := funext fun t => hid t x
  rw [e] at h1
  have := h1.unique h2
  rw [map_sub]
  linarith

/-- **Corollary `centralgraphv4:rows`, equation `centralgraphv4:rowformula`.** With
`Πx = ψ(x)φ`, `ψ̇(x - Πx) = ψ(Π̇x)` and `ψ̇(φ) = -γ`: `ψ̇(x) = ψ(Π̇x) - γψ(x)`. -/
theorem row_formula (ψ ψd : E →L[ℝ] ℝ) (Prd : E →L[ℝ] E) {φ : E} {γ : ℝ}
    (hoff : ∀ x, ψd (x - ψ x • φ) = ψ (Prd x)) (hγ : ψd φ = -γ) (x : E) :
    ψd x = ψ (Prd x) - γ * ψ x := by
  have h := hoff x
  rw [map_sub, map_smul, hγ, smul_eq_mul] at h
  linarith

/-- **Corollary `centralgraphv4:rows`, the Gaussian correction.** For `m = e^{-ax²/2}` and a
density `p`, `(p·m)˙ = (ṗ - ½ȧx²p)m`. -/
theorem gaussian_density_deriv {a p : ℝ → ℝ} {ad pd x s : ℝ} (ha : HasDerivAt a ad s)
    (hp : HasDerivAt p pd s) :
    HasDerivAt (fun t => p t * Real.exp (-(a t * x ^ 2) / 2))
      ((pd - 1 / 2 * ad * x ^ 2 * p s) * Real.exp (-(a s * x ^ 2) / 2)) s := by
  have hm : HasDerivAt (fun t => Real.exp (-(a t * x ^ 2) / 2))
      (Real.exp (-(a s * x ^ 2) / 2) * (-(ad * x ^ 2) / 2)) s :=
    ((ha.mul_const (x ^ 2)).neg.div_const 2).exp
  convert hp.mul hm using 1
  ring

/-- **Lemma `ampdiagv4:weaknumerator`, `λ̇ = ψ(𝓛̇φ)`.** If `𝓛(t)φ(t) = λ(t)φ(t)` for all `t`,
`ψ𝓛(s) = λ(s)ψ` and `ψφ(s) = 1`, then `λ̇ = ψ(𝓛̇φ)`: the column derivative cancels. -/
theorem eigenvalue_deriv {L : ℝ → E →L[ℝ] E} {Ld : E →L[ℝ] E} {φ : ℝ → E} {φd : E}
    {lam : ℝ → ℝ} {lamd s : ℝ} (ψ : E →L[ℝ] ℝ) (hL : HasDerivAt L Ld s)
    (hφ : HasDerivAt φ φd s) (hlam : HasDerivAt lam lamd s)
    (heig : ∀ t, L t (φ t) = lam t • φ t) (hrow : ∀ x, ψ (L s x) = lam s * ψ x)
    (hnorm : ψ (φ s) = 1) : lamd = ψ (Ld (φ s)) := by
  have h1 : HasDerivAt (fun t => L t (φ t)) (Ld (φ s) + L s φd) s := hL.clm_apply hφ
  have h2 : HasDerivAt (fun t => lam t • φ t) (lam s • φd + lamd • φ s) s := hlam.smul hφ
  have e : (fun t => L t (φ t)) = fun t => lam t • φ t := funext heig
  rw [e] at h1
  have h3 := h1.unique h2
  have h4 := congrArg ψ h3
  rw [map_add, map_add, map_smul, map_smul, hrow, hnorm, smul_eq_mul, smul_eq_mul] at h4
  linarith

end Rows

/-- **Lemma `ampdiagv4:weaknumerator`, the bound.** If
`ψ(𝓛̇φ) = ȧψ(Dφ) + μ̇ψ(Mφ) + ψ(C_r𝓑̇φ)` with `|ȧ| ≤ C`, `|μ̇| ≤ Cμ`, `|ψ(Dφ)| ≤ N/P`,
`|ψ(Mφ)| ≤ N/P` and `|ψ(C_r𝓑̇φ)| ≤ N/P`, then `|ψ(𝓛̇φ)| ≤ (C + Cμ + 1)N/P`. -/
theorem weaknumerator_bound {v ad μd D M B C μ N P : ℝ}
    (hv : v = ad * D + μd * M + B) (had : |ad| ≤ C) (hμd : |μd| ≤ C * μ)
    (hD : |D| ≤ N / P) (hM : |M| ≤ N / P) (hB : |B| ≤ N / P) :
    |v| ≤ (C + C * μ + 1) * (N / P) := by
  have hNP : 0 ≤ N / P := le_trans (abs_nonneg _) hD
  rw [hv]
  calc |ad * D + μd * M + B| ≤ |ad| * |D| + |μd| * |M| + |B| := by
        have e1 := abs_add_le (ad * D + μd * M) B
        have e2 := abs_add_le (ad * D) (μd * M)
        rw [abs_mul, abs_mul] at e2
        linarith
    _ ≤ C * (N / P) + C * μ * (N / P) + N / P := by
        have h1 := mul_le_mul had hD (abs_nonneg _) (le_trans (abs_nonneg _) had)
        have h2 := mul_le_mul hμd hM (abs_nonneg _) (le_trans (abs_nonneg _) hμd)
        linarith
    _ = (C + C * μ + 1) * (N / P) := by ring

/-- **Corollary `pinmodesv4:b`, the derivative.** For differentiable `μ`, `ψᵢ(F₀)` (with
derivative `ψ̇ᵢ(F₀) + ψᵢ(Ḟ₀)`), `λᵢ` and `a`, with `λᵢ - 2a ≠ 0`:
`d/ds[2μψᵢ(F₀)/(λᵢ - 2a)] = [2μ̇ψᵢ(F₀) + 2μ(ψ̇ᵢ(F₀) + ψᵢ(Ḟ₀))]/(λᵢ - 2a)
  - 2μψᵢ(F₀)(λ̇ᵢ - 2ȧ)/(λᵢ - 2a)²`. -/
theorem bmode_deriv {μ q lam a : ℝ → ℝ} {μd qd lamd ad s : ℝ} (hμ : HasDerivAt μ μd s)
    (hq : HasDerivAt q qd s) (hlam : HasDerivAt lam lamd s) (ha : HasDerivAt a ad s)
    (hden : lam s - 2 * a s ≠ 0) :
    HasDerivAt (fun t => 2 * μ t * q t / (lam t - 2 * a t))
      ((2 * μd * q s + 2 * μ s * qd) / (lam s - 2 * a s) -
        2 * μ s * q s * (lamd - 2 * ad) / (lam s - 2 * a s) ^ 2) s := by
  have hnum : HasDerivAt (fun t => 2 * μ t * q t) (2 * μd * q s + 2 * μ s * qd) s := by
    convert (hμ.const_mul 2).mul hq using 1
  have hd : HasDerivAt (fun t => lam t - 2 * a t) (lamd - 2 * ad) s := hlam.sub (ha.const_mul 2)
  convert hnum.div hd hden using 1
  field_simp

/-- **Corollary `pinmodesv4:b`, the bound.** If `|λ - 2a| ≥ a > 0`, `|q| ≤ NP`, `|q̇| ≤ NP`,
`|μ̇| ≤ Cμ` (`μ ≥ 0`) and `|λ̇ - 2ȧ| ≤ Ca`, then each term of `ḃ` is at most a multiple of `μP/a`
and `|ḃ| ≤ 2(C + 1 + C)NμP/a`. -/
theorem bmode_bound {μ q qd μd lam a lamd2 N P C : ℝ} (ha : 0 < a) (hμ : 0 ≤ μ)
    (hden : a ≤ |lam - 2 * a|) (hq : |q| ≤ N * P) (hqd : |qd| ≤ N * P) (hμd : |μd| ≤ C * μ)
    (hlamd : |lamd2| ≤ C * a) :
    |(2 * μd * q + 2 * μ * qd) / (lam - 2 * a) - 2 * μ * q * lamd2 / (lam - 2 * a) ^ 2| ≤
      2 * (2 * C + 1) * N * μ * P / a := by
  have hd0 : 0 < |lam - 2 * a| := lt_of_lt_of_le ha hden
  have hNP : 0 ≤ N * P := le_trans (abs_nonneg _) hq
  have hC : 0 ≤ C * μ := le_trans (abs_nonneg _) hμd
  have hCa : 0 ≤ C * a := le_trans (abs_nonneg _) hlamd
  have hC0 : 0 ≤ C := by
    by_contra h
    have : C * a < 0 := mul_neg_of_neg_of_pos (not_le.mp h) ha
    linarith
  have t1 : |(2 * μd * q + 2 * μ * qd) / (lam - 2 * a)| ≤ 2 * (C + 1) * N * μ * P / a := by
    rw [abs_div, div_le_div_iff₀ hd0 ha]
    have e1 : |2 * μd * q + 2 * μ * qd| ≤ 2 * (C + 1) * N * μ * P := by
      calc |2 * μd * q + 2 * μ * qd| ≤ 2 * |μd| * |q| + 2 * μ * |qd| := by
            have := abs_add_le (2 * μd * q) (2 * μ * qd)
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hμ] at this
            linarith
        _ ≤ 2 * (C * μ) * (N * P) + 2 * μ * (N * P) := by
            have h1 := mul_le_mul hμd hq (abs_nonneg _) hC
            have h2 := mul_le_mul_of_nonneg_left hqd hμ
            nlinarith
        _ = 2 * (C + 1) * N * μ * P := by ring
    have e2 : 0 ≤ 2 * (C + 1) * N * μ * P := by nlinarith
    calc |2 * μd * q + 2 * μ * qd| * a ≤ 2 * (C + 1) * N * μ * P * a :=
          mul_le_mul_of_nonneg_right e1 ha.le
      _ ≤ 2 * (C + 1) * N * μ * P * |lam - 2 * a| := mul_le_mul_of_nonneg_left hden e2
  have t2 : |2 * μ * q * lamd2 / (lam - 2 * a) ^ 2| ≤ 2 * C * N * μ * P / a := by
    rw [abs_div, abs_pow, div_le_div_iff₀ (by positivity) ha]
    have e1 : |2 * μ * q * lamd2| ≤ 2 * μ * (N * P) * (C * a) := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg hμ]
      have h1 := mul_le_mul hq hlamd (abs_nonneg _) hNP
      nlinarith
    have hsq : a ^ 2 ≤ |lam - 2 * a| ^ 2 := pow_le_pow_left₀ ha.le hden 2
    calc |2 * μ * q * lamd2| * a ≤ 2 * μ * (N * P) * (C * a) * a :=
          mul_le_mul_of_nonneg_right e1 ha.le
      _ = 2 * C * N * μ * P * a ^ 2 := by ring
      _ ≤ 2 * C * N * μ * P * |lam - 2 * a| ^ 2 := by
          have h0 : 0 ≤ 2 * C * N * μ * P := by
            have := mul_nonneg (mul_nonneg hC0 hNP) hμ
            nlinarith
          exact mul_le_mul_of_nonneg_left hsq h0
  calc |(2 * μd * q + 2 * μ * qd) / (lam - 2 * a) - 2 * μ * q * lamd2 / (lam - 2 * a) ^ 2|
      ≤ |(2 * μd * q + 2 * μ * qd) / (lam - 2 * a)| +
          |2 * μ * q * lamd2 / (lam - 2 * a) ^ 2| := abs_sub _ _
    _ ≤ 2 * (C + 1) * N * μ * P / a + 2 * C * N * μ * P / a := add_le_add t1 t2
    _ = 2 * (2 * C + 1) * N * μ * P / a := by ring

end ThermoBlowup
