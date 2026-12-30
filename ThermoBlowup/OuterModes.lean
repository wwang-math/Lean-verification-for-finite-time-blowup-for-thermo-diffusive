import ThermoBlowup.AmpFamily

/-!
# The outer modes: `outerrowsv4:C1`, `outerrowsv4:static`, `outerrowsv4:derivative`,
`outerdiagv4:inverse`, `outerdiagv4:moments`, `outerdiagv4:theorem`, `outerdiagv4:fullrows`

* Lemma `outerrowsv4:C1`: `gauss_barrier_identity`
  (`-dg'' + axg' = [(3/4 - 9d/16)a²x² - 3da/4]g` for `g = e^{3ax²/8}`), `exists_le_interval_integral`
  (a point of `[n, n+1]` where a continuous function is at most its integral), and
  `endpoint_ratio_tendsto` (`e^{ax²/4}/e^{3ax²/8} → 0`).
* Lemma `outerrowsv4:static`: `rank_one_norm` (`‖Πx‖ = |ℓx|‖Φ‖`), `rank_one_row_bound`; the
  own-pole bound is `reduced_max` (`FrozenEvolution.lean`).
* Theorem `outerrowsv4:derivative`: `outer_row_complement` (`ℓ̇(I - Π) = -ℓ𝓛̇𝓡`),
  `outer_graph_chain`.
* Lemma `outerdiagv4:inverse`: `outer_inverse_chain`.
* Lemma `outerdiagv4:moments`: `two_exp_supersolution` (the coefficient of the two-exponential
  barrier), `sobolev_sup_chain`.
* Theorem `outerdiagv4:theorem`: `outer_W_identity` (`W = -𝓡𝓛̇Φ`), `outer_gamma`
  (`γ = ṅ/n + (ȧ/4n²)‖xΦ‖² - ⟨Φ, W⟩/n²`), `outer_column_bound`.
* Corollary `outerdiagv4:fullrows`: `outer_row_decomp` (`ℓ̇ = ℓ̇(I - Π) - γℓ`),
  `rank_one_proj_deriv` (`Π̇ = Φ̇ℓ + Φℓ̇`).
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `outerrowsv4:C1` -/

/-- **Lemma `outerrowsv4:C1`, the Gaussian barrier.** For `g = e^{3ax²/8}`,
`-dg'' + axg' = [(3/4 - 9d/16)a²x² - 3da/4]g`. -/
theorem gauss_barrier_identity (d a x : ℝ) :
    odeOp d (fun x => a * x) (fun _ => 0) (expSq (3 * a / 8)) x =
      ((3 / 4 - 9 * d / 16) * a ^ 2 * x ^ 2 - 3 * d * a / 4) * expSq (3 * a / 8) x := by
  rw [odeOp_expSq]
  ring

/-- **Lemma `outerrowsv4:C1`, the endpoint sequence.** A continuous function on `[α, α + 1]` is at
some point at most its integral over that interval. -/
theorem exists_le_interval_integral {α : ℝ} {F : ℝ → ℝ} (hF : Continuous F) :
    ∃ x ∈ Icc α (α + 1), F x ≤ ∫ t in α..α + 1, F t := by
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : α ≤ α + 1)) hF.continuousOn
  refine ⟨x₀, hx₀, ?_⟩
  have h := intervalIntegral.integral_mono_on (by linarith : α ≤ α + 1)
    (intervalIntegrable_const (μ := volume) (c := F x₀)) (hF.intervalIntegrable _ _)
    fun t ht => hmin ht
  rw [intervalIntegral.integral_const, smul_eq_mul, show α + 1 - α = 1 by ring, one_mul] at h
  exact h

/-- **Lemma `outerrowsv4:C1`, the endpoint ratio.** `e^{ax²/4}/e^{3ax²/8} = e^{-ax²/8} → 0` as
`x → ∞`, for `a > 0`. -/
theorem endpoint_ratio_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => expSq (a / 4) x / expSq (3 * a / 8) x) atTop (𝓝 0) := by
  have e : (fun x : ℝ => expSq (a / 4) x / expSq (3 * a / 8) x) =
      fun x => Real.exp (-(a / 8) * x ^ 2) := by
    funext x
    unfold expSq
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [e]
  have h1 : Tendsto (fun x : ℝ => -(a / 8) * x ^ 2) atTop atBot := by
    have := (tendsto_pow_atTop (two_ne_zero (α := ℕ))).const_mul_atTop (by positivity : 0 < a / 8)
    exact tendsto_neg_atTop_atBot.comp this |>.congr fun t => by simp [neg_mul]
  exact Real.tendsto_exp_atBot.comp h1

/-! ### Lemma `outerrowsv4:static` -/

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Lemma `outerrowsv4:static`, a rank-one projection.** If `Πx = ℓ(x)Φ`, then
`‖Πx‖ = |ℓx|‖Φ‖`. -/
theorem rank_one_norm {Pr : E → E} {ℓ : E → ℝ} {Φ : E} (hPr : ∀ x, Pr x = ℓ x • Φ) (x : E) :
    ‖Pr x‖ = |ℓ x| * ‖Φ‖ := by
  rw [hPr, norm_smul, Real.norm_eq_abs]

/-- **Lemma `outerrowsv4:static`, rows from projections.** If `Πx = ℓ(x)Φ`, `Φ ≠ 0` and
`‖Π(Cy)‖ ≤ B‖y‖`, then `|ℓ(Cy)| ≤ (B/‖Φ‖)‖y‖`; this is `‖ℓ_jC_r‖ = ‖Π_jC_r‖/‖Φ_j‖`. -/
theorem rank_one_row_bound {Pr : E → E} {ℓ : E → ℝ} {Φ : E} {C : E → E} {B : ℝ}
    (hPr : ∀ x, Pr x = ℓ x • Φ) (hΦ : Φ ≠ 0) (hB : ∀ y, ‖Pr (C y)‖ ≤ B * ‖y‖) (y : E) :
    |ℓ (C y)| ≤ B / ‖Φ‖ * ‖y‖ := by
  have hn : 0 < ‖Φ‖ := norm_pos_iff.mpr hΦ
  have h := hB y
  rw [rank_one_norm hPr] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hn]
  linarith

end RankOne

/-! ### Theorem `outerrowsv4:derivative` -/

section OuterRow

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Theorem `outerrowsv4:derivative`, the complementary row derivative.** If the differentiated
left eigen-equation `ℓ̇(𝓛y) - λℓ̇(y) = λ̇ℓ(y) - ℓ(𝓛̇y)` holds, `(𝓛 - λ)𝓡x = x - Πx` and
`ℓ(𝓡x) = 0`, then `ℓ̇(x - Πx) = -ℓ(𝓛̇𝓡x)`. -/
theorem outer_row_complement {L Ld R Pr : E →ₗ[ℝ] E} {ℓ ℓd : E →ₗ[ℝ] ℝ} {lam lamd : ℝ}
    (hder : ∀ y, ℓd (L y) - lam * ℓd y = lamd * ℓ y - ℓ (Ld y))
    (hR : ∀ x, L (R x) - lam • R x = x - Pr x) (hℓR : ∀ x, ℓ (R x) = 0) (x : E) :
    ℓd (x - Pr x) = -ℓ (Ld (R x)) := by
  have h := hder (R x)
  rw [hℓR, mul_zero, zero_sub] at h
  rw [← hR x, map_sub, map_smul, smul_eq_mul]
  exact h

end OuterRow

/-- **Theorem `outerrowsv4:derivative`, the graph bound.** If
`‖D^*ℓ‖ ≤ C‖ℓ‖ + (C/a)((|λ| + μ)‖ℓ‖ + KP‖C_r^*ℓ‖)` with `‖ℓ‖ ≤ N√P`, `|λ| ≤ Ca`, `μ ≤ a`,
`‖C_r^*ℓ‖ ≤ N`, `a ≥ 1`, `√P ≤ P`, then `‖D^*ℓ‖ ≤ (C + C(C + 1))N P + CKNP`. -/
theorem outer_graph_chain {Dl l lam μ a C K P N sP Cl : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hDl : Dl ≤ C * l + C / a * ((|lam| + μ) * l + K * P * Cl)) (hl : l ≤ N * sP)
    (hl0 : 0 ≤ l) (hlam : |lam| ≤ C * a) (hμa : μ ≤ a) (hCl : Cl ≤ N) (hsP : sP ≤ P) :
    Dl ≤ (C + C * (C + 1)) * N * P + C * K * N * P := by
  have ha0 : 0 < a := by linarith
  have h1 : (|lam| + μ) * l ≤ (C + 1) * a * (N * P) := by
    have : |lam| + μ ≤ (C + 1) * a := by nlinarith
    have hlP : l ≤ N * P := le_trans hl (mul_le_mul_of_nonneg_left hsP hN)
    exact mul_le_mul this hlP hl0 (by positivity)
  have h2 : K * P * Cl ≤ K * P * N := mul_le_mul_of_nonneg_left hCl (by positivity)
  have h3 : C / a * ((|lam| + μ) * l + K * P * Cl) ≤ C / a * ((C + 1) * a * (N * P) + K * P * N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : C / a * ((C + 1) * a * (N * P) + K * P * N) ≤ C * (C + 1) * N * P + C * K * N * P := by
    rw [mul_add]
    have e : C / a * ((C + 1) * a * (N * P)) = C * (C + 1) * N * P := by field_simp
    rw [e]
    have : C / a * (K * P * N) ≤ C * K * N * P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0]
      have hCKNP : 0 ≤ C * (K * P * N) := by positivity
      nlinarith
    linarith
  have h5 : C * l ≤ C * N * P := by
    have hlP : l ≤ N * P := le_trans hl (mul_le_mul_of_nonneg_left hsP hN)
    nlinarith
  nlinarith

/-! ### Lemma `outerdiagv4:inverse` -/

/-- **Lemma `outerdiagv4:inverse`, the adjoint graph chain.** If
`‖D^*𝓡^*‖ ≤ C‖𝓡‖ + (C/a)((|λ| + μ)‖𝓡‖ + ‖I - Π‖ + KP‖𝓡C_r‖)` with all four norms `≤ N` and
`|λ| ≤ Ca`, `μ ≤ a`, `a ≥ 1`, then `‖D^*𝓡^*‖ ≤ C N + C(C + 2)N + CKNP`. -/
theorem outer_inverse_chain {DR R lam μ a C K P N IP RC : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C)
    (hK : 0 ≤ K) (hP : 0 ≤ P) (hN : 0 ≤ N)
    (hDR : DR ≤ C * R + C / a * ((|lam| + μ) * R + IP + K * P * RC)) (hR : R ≤ N) (hR0 : 0 ≤ R)
    (hlam : |lam| ≤ C * a) (hμa : μ ≤ a) (hIP : IP ≤ N) (hRC : RC ≤ N) :
    DR ≤ C * N + C * (C + 2) * N + C * K * N * P := by
  have ha0 : 0 < a := by linarith
  have h1 : (|lam| + μ) * R ≤ (C + 1) * a * N := by
    have : |lam| + μ ≤ (C + 1) * a := by nlinarith
    exact mul_le_mul this hR hR0 (by positivity)
  have h2 : IP ≤ a * N := by nlinarith
  have h3 : K * P * RC ≤ K * P * N := mul_le_mul_of_nonneg_left hRC (by positivity)
  have h4 : C / a * ((|lam| + μ) * R + IP + K * P * RC) ≤
      C / a * ((C + 1) * a * N + a * N + K * P * N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h5 : C / a * ((C + 1) * a * N + a * N + K * P * N) ≤ C * (C + 2) * N + C * K * N * P := by
    have e : C / a * ((C + 1) * a * N + a * N + K * P * N) =
        C * (C + 2) * N + C * K * N * P / a := by field_simp; ring
    rw [e]
    have : C * K * N * P / a ≤ C * K * N * P := div_le_self (by positivity) ha
    linarith
  have h6 : C * R ≤ C * N := mul_le_mul_of_nonneg_left hR hC
  linarith

/-! ### Lemma `outerdiagv4:moments` -/

/-- **Lemma `outerdiagv4:moments`, the two-exponential barrier.** For `w = e^{∓γP(x - s)}`,
`(-ν∂² + ax∂ + E + λ - μ)w = (-νγ²P² ∓ axγP + E + λ - μ)w`; if `E ≥ cP²`, `λ ≥ μ`,
`νγ²P² ≤ cP²/4` and `|axγP| ≤ cP²/4`, the coefficient is at least `cP²/2` for either sign
`|σ| ≤ 1`. -/
theorem two_exp_supersolution {ν γ P a x E lam μ c σ : ℝ} (hE : c * P ^ 2 ≤ E) (hlam : μ ≤ lam)
    (h1 : ν * γ ^ 2 * P ^ 2 ≤ c * P ^ 2 / 4) (h2 : |a * x * γ * P| ≤ c * P ^ 2 / 4)
    (hσ : |σ| ≤ 1) :
    c * P ^ 2 / 2 ≤ -ν * γ ^ 2 * P ^ 2 + σ * (a * x * γ * P) + E + lam - μ := by
  have h4 : |σ * (a * x * γ * P)| ≤ c * P ^ 2 / 4 := by
    rw [abs_mul]
    calc |σ| * |a * x * γ * P| ≤ 1 * (c * P ^ 2 / 4) :=
          mul_le_mul hσ h2 (abs_nonneg _) zero_le_one
      _ = c * P ^ 2 / 4 := one_mul _
  have h3 : -(c * P ^ 2 / 4) ≤ σ * (a * x * γ * P) := by
    linarith [neg_abs_le (σ * (a * x * γ * P))]
  linarith

/-- **Lemma `outerdiagv4:moments`, the compact preliminary bound.** If
`sup|√m Φ| ≤ C√P n` (Sobolev, from `‖(√mΦ)'‖ ≤ CPn`) and `m^{-1/2} ≤ K` on `[0, 3]`, then
`sup_{[0,3]}|Φ| ≤ CK√P n`. -/
theorem sobolev_sup_chain {u sm C K sP n : ℝ} (hsm : 0 < sm) (hsu : |sm * u| ≤ C * sP * n)
    (hK : sm⁻¹ ≤ K) : |u| ≤ C * K * sP * n := by
  have e : |u| = sm⁻¹ * |sm * u| := by
    rw [abs_mul, abs_of_pos hsm]; field_simp
  rw [e]
  calc sm⁻¹ * |sm * u| ≤ K * (C * sP * n) :=
        mul_le_mul hK hsu (abs_nonneg _) (le_trans (inv_pos.mpr hsm).le hK)
    _ = C * K * sP * n := by ring

/-! ### Theorem `outerdiagv4:theorem` -/

section OuterDiag

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Theorem `outerdiagv4:theorem`, `W_j = -𝓡_j𝓛̇Φ_j`.** If `(𝓛 - λ)Φ̇ = λ̇Φ - 𝓛̇Φ` (the
differentiated eigen-equation), `𝓡(𝓛 - λ)y = y - Πy` and `𝓡Φ = 0`, then
`Φ̇ - ΠΦ̇ = -𝓡𝓛̇Φ`. -/
theorem outer_W_identity {L Ld R Pr : E →ₗ[ℝ] E} {Φ Φd : E} {lam lamd : ℝ}
    (hder : L Φd - lam • Φd = lamd • Φ - Ld Φ) (hR : ∀ y, R (L y - lam • y) = y - Pr y)
    (hRΦ : R Φ = 0) : Φd - Pr Φd = -R (Ld Φ) := by
  rw [← hR Φd, hder, map_sub, map_smul, hRΦ, smul_zero, zero_sub]

end OuterDiag

/-- **Theorem `outerdiagv4:theorem`, the diagonal connection.** If `Φ̇ = W + γΦ`, `‖Φ‖ = n > 0`
and the moving Gaussian norm gives `⟨Φ, Φ̇⟩ = nṅ + (ȧ/4)‖xΦ‖²`, then
`γ = ṅ/n + (ȧ/(4n²))‖xΦ‖² - ⟨Φ, W⟩/n²`. -/
theorem outer_gamma {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Φ Φd W : F}
    {γ n nd ad M : ℝ} (hn : 0 < n) (hdec : Φd = W + γ • Φ) (hnorm : ‖Φ‖ = n)
    (hder : inner ℝ Φ Φd = n * nd + ad / 4 * M) :
    γ = nd / n + ad / (4 * n ^ 2) * M - inner ℝ Φ W / n ^ 2 := by
  rw [hdec, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm] at hder
  field_simp
  linarith

/-- **Theorem `outerdiagv4:theorem`, equations `outerdiagv4:framecolumns`,
`outerdiagv4:fastcolumn`.** If `‖W‖ ≤ Bn`, `|ṅ/n| ≤ N`, `|ȧ|‖xΦ‖²/(4n²) ≤ N`, then
`|γ| ≤ 2N + B` and `‖Φ̇‖ ≤ (2N + 2B)n`. -/
theorem outer_column_bound {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Φ Φd W : F} {γ n nd ad M N B : ℝ} (hn : 0 < n) (hdec : Φd = W + γ • Φ) (hnorm : ‖Φ‖ = n)
    (hγ : γ = nd / n + ad / (4 * n ^ 2) * M - inner ℝ Φ W / n ^ 2) (hW : ‖W‖ ≤ B * n)
    (h1 : |nd / n| ≤ N) (h2 : |ad / (4 * n ^ 2) * M| ≤ N) :
    |γ| ≤ 2 * N + B ∧ ‖Φd‖ ≤ (2 * N + 2 * B) * n := by
  have h3 : |inner ℝ Φ W / n ^ 2| ≤ B := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n ^ 2), div_le_iff₀ (by positivity)]
    calc |inner ℝ Φ W| ≤ ‖Φ‖ * ‖W‖ := abs_real_inner_le_norm Φ W
      _ ≤ n * (B * n) := by rw [hnorm]; exact mul_le_mul_of_nonneg_left hW hn.le
      _ = B * n ^ 2 := by ring
  have hg : |γ| ≤ 2 * N + B := by
    rw [hγ]
    have a1 := abs_sub (nd / n + ad / (4 * n ^ 2) * M) (inner ℝ Φ W / n ^ 2)
    have a2 := abs_add_le (nd / n) (ad / (4 * n ^ 2) * M)
    linarith
  refine ⟨hg, ?_⟩
  rw [hdec]
  have hB : 0 ≤ B * n := le_trans (norm_nonneg _) hW
  calc ‖W + γ • Φ‖ ≤ ‖W‖ + ‖γ • Φ‖ := norm_add_le _ _
    _ = ‖W‖ + |γ| * n := by rw [norm_smul, hnorm, Real.norm_eq_abs]
    _ ≤ B * n + (2 * N + B) * n := add_le_add hW (mul_le_mul_of_nonneg_right hg hn.le)
    _ = (2 * N + 2 * B) * n := by ring

/-! ### Corollary `outerdiagv4:fullrows` -/

section FullRows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Corollary `outerdiagv4:fullrows`, the row decomposition.** If `ℓ(t)Φ(t) = 1` and
`Πx = ℓ(x)Φ` at `s`, then `ℓ̇x = ℓ̇(x - Πx) - γℓ(x)` with `γ = ℓΦ̇`. -/
theorem outer_row_decomp {ℓ : ℝ → E →L[ℝ] ℝ} {ℓd : E →L[ℝ] ℝ} {Φ : ℝ → E} {Φd : E} {s : ℝ}
    (hℓ : HasDerivAt ℓ ℓd s) (hΦ : HasDerivAt Φ Φd s) (hnorm : ∀ t, ℓ t (Φ t) = 1) (x : E) :
    ℓd x = ℓd (x - ℓ s x • Φ s) - ℓ s Φd * ℓ s x := by
  have h := normalization_deriv hℓ hΦ hnorm
  rw [map_sub, map_smul, smul_eq_mul]
  have : ℓd (Φ s) = -(ℓ s Φd) := by linarith
  rw [this]
  ring

/-- **Corollary `outerdiagv4:fullrows`, `Π̇ = Φ̇ℓ + Φℓ̇`** for the rank-one projections
`Π(t)x = ℓ(t)(x)Φ(t)`. -/
theorem rank_one_proj_deriv {ℓ : ℝ → E →L[ℝ] ℝ} {ℓd : E →L[ℝ] ℝ} {Φ : ℝ → E} {Φd : E} {s : ℝ}
    (hℓ : HasDerivAt ℓ ℓd s) (hΦ : HasDerivAt Φ Φd s) (x : E) :
    HasDerivAt (fun t => ℓ t x • Φ t) (ℓ s x • Φd + ℓd x • Φ s) s := by
  have h1 : HasDerivAt (fun t => ℓ t x) (ℓd x) s := by
    have := hℓ.clm_apply (hasDerivAt_const s x)
    simpa using this
  exact h1.smul hΦ

end FullRows

end ThermoBlowup
