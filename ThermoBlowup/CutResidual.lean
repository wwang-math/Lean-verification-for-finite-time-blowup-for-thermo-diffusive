import ThermoBlowup.FilteredPrep

/-!
# The localized equation and trajectory sources: `cutresv6:identity`, `cutresv6:small`,
`trajsourcev6:theorem`, `trajsourcev6:difference`

* Lemma `cutresv6:identity`: `cutoff_transport` (`∂_sχ_s + a_effxχ_s' = 0` for
  `χ_s(x) = χ(λ(s)x)`, `λ_s = -a_effλ`), `cutoff_commutator`
  (`χZ'' = (χZ)'' - χ''Z - 2χ'Z'`), `Fa_coefficient` (`c + b_s - 2ab - εb = b(2h_s - ε)`).
* Theorem `cutresv6:small`: `interpolated_temperature`
  (`Θ + (y_h + χv)/q = (1 - χ)T_ref + χT`), `annulus_smallness`
  (`e^{CB - caΞ²} ≤ P^{-H}` once `caΞ² ≥ CB + H log P`).
* Theorem `trajsourcev6:theorem`: `amplitude_transfer` (the nearby amplitude ratio is bounded).
* Corollary `trajsourcev6:difference`: `difference_sum_chain`.
-/

open Real Set

namespace ThermoBlowup

/-! ### Lemma `cutresv6:identity` -/

/-- **Lemma `cutresv6:identity`, the cutoff transport.** For `χ_s(x) = χ(λ(s)x)` with
`λ_s = -a_effλ`: `∂_sχ_s + a_effx∂_xχ_s = 0`. -/
theorem cutoff_transport {χ χ' lam : ℝ → ℝ} {lamd aeff x s : ℝ}
    (hχ : ∀ y, HasDerivAt χ (χ' y) y) (hlam : HasDerivAt lam lamd s)
    (hlamd : lamd = -(aeff * lam s)) :
    HasDerivAt (fun s => χ (lam s * x)) (χ' (lam s * x) * (lamd * x)) s ∧
      χ' (lam s * x) * (lamd * x) + aeff * x * (lam s * χ' (lam s * x)) = 0 := by
  constructor
  · exact (hχ (lam s * x)).comp s (hlam.mul_const x)
  · rw [hlamd]; ring

/-- **Lemma `cutresv6:identity`, the diffusion commutator.** `χZ'' = (χZ)'' - χ''Z - 2χ'Z'`, where
`(χZ)'' = χ''Z + 2χ'Z' + χZ''`. -/
theorem cutoff_commutator (χ χ' χ'' Z Z' Z'' : ℝ) :
    χ * Z'' = (χ'' * Z + 2 * χ' * Z' + χ * Z'') - χ'' * Z - 2 * χ' * Z' := by ring

/-- **Lemma `cutresv6:identity`, the coefficient of `F_a`.** If `c = 2ab - h_s` and
`b_s = (1 + 2b)h_s`, then `c + b_s - 2ab - εb = b(2h_s - ε)`. -/
theorem Fa_coefficient {c a b hs bs ε : ℝ} (hc : c = 2 * a * b - hs) (hb : bs = (1 + 2 * b) * hs) :
    c + bs - 2 * a * b - ε * b = b * (2 * hs - ε) := by
  rw [hc, hb]; ring

/-! ### Theorem `cutresv6:small` -/

/-- **Theorem `cutresv6:small`, the interpolated temperature.** With `T = Θ + (y_h + v)/q` and
`T_ref = Θ + y_h/q`: `Θ + (y_h + χv)/q = (1 - χ)T_ref + χT`; so for `0 ≤ χ ≤ 1` it lies between
`T_ref` and `T`. -/
theorem interpolated_temperature {Θ yh v q χ : ℝ} (hq : q ≠ 0) :
    Θ + (yh + χ * v) / q = (1 - χ) * (Θ + yh / q) + χ * (Θ + (yh + v) / q) := by
  field_simp
  ring

/-- **Theorem `cutresv6:small`, equation `cutresv6:smallbound`.** If `caΞ² ≥ CB + H log P`
(`P > 0`), then `e^{CB - caΞ²} ≤ P^{-H}`. -/
theorem annulus_smallness {C B c a Ξ H P : ℝ} (hP : 0 < P)
    (h : C * B + H * Real.log P ≤ c * a * Ξ ^ 2) :
    Real.exp (C * B - c * a * Ξ ^ 2) ≤ P ^ (-H) := by
  rw [Real.rpow_def_of_pos hP]
  apply Real.exp_le_exp.mpr
  linarith

/-! ### Theorem `trajsourcev6:theorem` -/

/-- **Theorem `trajsourcev6:theorem`, the nearby amplitude transfer.** If `|a_t - a_s| ≤ 1`
and `|(log𝒜)'| ≤ C_A`, then `𝒜(a_t) ≤ e^{C_A}𝒜(a_s)`. -/
theorem amplitude_transfer {A A' : ℝ → ℝ} {CA at_ as_ : ℝ} (hpos : ∀ z, 0 < A z)
    (hd : ∀ z, HasDerivAt A (A' z) z) (hb : ∀ z, |A' z / A z| ≤ CA) (hCA : 0 ≤ CA)
    (hnear : |at_ - as_| ≤ 1) : A at_ ≤ Real.exp CA * A as_ := by
  have h := amplitude_ratio (x := as_) (y := at_) hpos hd hb
  have h2 : Real.exp (CA * |at_ - as_|) ≤ Real.exp CA := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hnear hCA
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right h2 (hpos as_).le)

/-! ### Corollary `trajsourcev6:difference` -/

/-- **Corollary `trajsourcev6:difference`, equation `trajsourcev6:differenceY`.** The three
contributions `NΔP^{-p}·G`, `NμΔP^{1-p}·G'` and the reaction term `NΔP^{-p}·G''` add to
`≤ NΔ(G + G'')P^{-p} + NμΔP^{1-p}G'`. -/
theorem difference_sum_chain {t1 t2 t3 N Δ μ Pp Pp1 G G' G'' : ℝ}
    (h1 : t1 ≤ N * Δ * Pp * G) (h2 : t2 ≤ N * μ * Δ * Pp1 * G') (h3 : t3 ≤ N * Δ * Pp * G'') :
    t1 + t2 + t3 ≤ N * Δ * (G + G'') * Pp + N * μ * Δ * Pp1 * G' := by
  nlinarith

end ThermoBlowup
