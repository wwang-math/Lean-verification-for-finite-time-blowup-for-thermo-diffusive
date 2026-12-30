import ThermoBlowup.OuterModes

/-!
# The dilation kernel: `driftkernelv4:multiplier`, `driftkernelv4:theorem`,
`driftkernelv4:commutator`

* Lemma `driftkernelv4:multiplier`: `resolvent_hasDerivAt_complex` (`∂_zR = -R²` in a complete
  normed `ℂ`-algebra), `resolvent_pow_hasDerivAt` (`∂_z(R^j) = -jR^{j+1}`),
  `multiplier_hasDerivAt` (`∂_z(R^jF) = -(j+1)R^{j+1}F` for `F = R·D`, which gives
  `∂^jF_D = (-1)^jj!R^jF_D`), `graph_low_chain`, `graph_high_chain`.
* Theorem `driftkernelv4:theorem`: `geometric_band_sum`.
* Corollary `driftkernelv4:commutator`: `commutator_bound` and its weighted form
  `commutator_bound_weighted`: for a Lipschitz coefficient `b₀` and a kernel with
  `∫|τ|‖K(τ)‖ ≤ M`, `‖∫(b₀(t) - b₀(s))K(t - s)h(s)ds‖ ≤ εHM`.
-/

open Real Set MeasureTheory Filter Topology

namespace ThermoBlowup

/-! ### Lemma `driftkernelv4:multiplier` -/

section Resolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [HasSummableGeomSeries A]

/-- **Lemma `driftkernelv4:multiplier`, the resolvent derivative.** If `z·1 - 𝓛 = u` is a unit,
then `R(w) = (w·1 - 𝓛)⁻¹` has `∂_zR(z) = -R(z)²`. -/
theorem resolvent_hasDerivAt_complex {L : A} {z : ℂ} (u : Aˣ) (hu : z • (1 : A) - L = u) :
    HasDerivAt (fun w : ℂ => Ring.inverse (w • (1 : A) - L)) (-(↑u⁻¹ * ↑u⁻¹)) z := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℂ) u
  rw [← hu] at h
  have hA : HasDerivAt (fun w : ℂ => w • (1 : A) - L) 1 z := by
    have := ((hasDerivAt_id z).smul_const (1 : A)).sub_const L
    simpa using this
  have h2 := h.comp_hasDerivAt z hA
  have e : (-((ContinuousLinearMap.mulLeftRight ℂ A) ↑u⁻¹) ↑u⁻¹) (1 : A) = -(↑u⁻¹ * ↑u⁻¹) := by
    simp
  rw [e] at h2
  exact h2

omit [HasSummableGeomSeries A] in
/-- **Lemma `driftkernelv4:multiplier`, powers of the resolvent.** If `∂R = -R²` at `z`, then
`∂(R^j) = -jR^{j+1}`. -/
theorem resolvent_pow_hasDerivAt {R : ℂ → A} {z : ℂ} (hR : HasDerivAt R (-(R z * R z)) z) :
    ∀ j : ℕ, HasDerivAt (fun w => R w ^ j) (-((j : ℂ) • R z ^ (j + 1))) z := by
  intro j
  induction j with
  | zero => simpa using hasDerivAt_const z (1 : A)
  | succ j ih =>
    have h := ih.mul hR
    have e : (fun w => R w ^ (j + 1)) = (fun w => R w ^ j) * R := by
      funext w; simp [pow_succ]
    rw [e]
    convert h using 1
    simp only [pow_succ, neg_mul, mul_neg, smul_mul_assoc, Nat.cast_succ, add_smul, one_smul]
    noncomm_ring

omit [HasSummableGeomSeries A] in
/-- **Lemma `driftkernelv4:multiplier`, the derivatives of `F_D = R·D`.** If `∂R = -R²` at `z`,
then `∂(R^jF) = -(j+1)R^{j+1}F` with `F = R·D`; inductively
`∂^jF_D = (-1)^jj!R^jF_D`. -/
theorem multiplier_hasDerivAt {R : ℂ → A} {D : A} {z : ℂ} (hR : HasDerivAt R (-(R z * R z)) z)
    (j : ℕ) :
    HasDerivAt (fun w => R w ^ j * (R w * D)) (-(((j : ℂ) + 1) • (R z ^ (j + 1) * (R z * D)))) z := by
  have h1 := resolvent_pow_hasDerivAt hR j
  have h2 : HasDerivAt (fun w => R w * D) (-(R z * R z) * D) z := hR.mul_const D
  have h := h1.mul h2
  convert h using 1
  simp only [pow_succ, neg_mul, mul_neg, smul_mul_assoc, add_smul, one_smul]
  noncomm_ring

end Resolvent

/-- **Lemma `driftkernelv4:multiplier`, equation `driftkernelv4:low`.** With
`‖D^*R_Q^*‖ ≤ (N/a){‖Q‖ + (a + |z|)‖R_Q‖ + P‖R_QC_r‖}`, `‖Q‖ ≤ N`, `a + |z| ≤ 2R`,
`‖R_Q‖ ≤ NR^{-3/4}`, `‖R_QC_r‖ ≤ NR^{-1/2}`, `R ≥ a ≥ 1`, `R^{1/4} ≤ CP^{1/2}`, `P ≥ 1`:
the multiplier is `≤ (N/a)(N + 2NCP^{1/2} + NP)`. -/
theorem graph_low_chain {F N a Q z R RQ RC P C r14 r12 sP : ℝ} (ha : 1 ≤ a)
    (hF : F ≤ N / a * (Q + (a + z) * RQ + P * RC)) (hQ : Q ≤ N) (hz : a + z ≤ 2 * R)
    (hR : 0 < R) (hRQ : RQ ≤ N / R * r14) (hRC : RC ≤ N / r12) (hr12 : 1 ≤ r12)
    (h14 : R / R * r14 ≤ C * sP) (hP : 0 ≤ P) (hN : 0 ≤ N) (hRQ0 : 0 ≤ RQ) :
    F ≤ N / a * (N + 2 * N * (C * sP) + P * N) := by
  have ha0 : 0 < a := by linarith
  have h1 : (a + z) * RQ ≤ 2 * R * (N / R * r14) := mul_le_mul hz hRQ hRQ0 (by positivity)
  have h2 : 2 * R * (N / R * r14) = 2 * N * (R / R * r14) := by ring
  have h3 : 2 * N * (R / R * r14) ≤ 2 * N * (C * sP) := mul_le_mul_of_nonneg_left h14 (by positivity)
  have h4 : P * RC ≤ P * N := by
    have : RC ≤ N := le_trans hRC (div_le_self hN hr12)
    exact mul_le_mul_of_nonneg_left this hP
  have h5 : Q + (a + z) * RQ + P * RC ≤ N + 2 * N * (C * sP) + P * N := by linarith
  exact le_trans hF (mul_le_mul_of_nonneg_left h5 (by positivity))

/-- **Lemma `driftkernelv4:multiplier`, equation `driftkernelv4:high`.** With `‖R_Q‖ ≤ N/R`,
`‖R_QC_r‖ ≤ NP/R`, `a + |z| ≤ 2R`, `P² ≤ R`: the multiplier is `≤ (N/a)(N + 2N + N)`. -/
theorem graph_high_chain {F N a Q z R RQ RC P : ℝ} (ha : 1 ≤ a)
    (hF : F ≤ N / a * (Q + (a + z) * RQ + P * RC)) (hQ : Q ≤ N) (hz : a + z ≤ 2 * R)
    (hR : 0 < R) (hRQ : RQ ≤ N / R) (hRC : RC ≤ N * P / R) (hPR : P ^ 2 ≤ R) (hP : 0 ≤ P)
    (hN : 0 ≤ N) (hRQ0 : 0 ≤ RQ) :
    F ≤ N / a * (N + 2 * N + N) := by
  have ha0 : 0 < a := by linarith
  have h1 : (a + z) * RQ ≤ 2 * R * (N / R) := mul_le_mul hz hRQ hRQ0 (by positivity)
  have h2 : 2 * R * (N / R) = 2 * N := by field_simp
  have h3 : P * RC ≤ N := by
    have : P * RC ≤ P * (N * P / R) := mul_le_mul_of_nonneg_left hRC hP
    have h4 : P * (N * P / R) = N * (P ^ 2 / R) := by ring
    have h5 : P ^ 2 / R ≤ 1 := (div_le_one hR).mpr hPR
    have h6 : N * (P ^ 2 / R) ≤ N := by
      have := mul_le_mul_of_nonneg_left h5 hN
      linarith
    linarith
  have h6 : Q + (a + z) * RQ + P * RC ≤ N + 2 * N + N := by linarith
  exact le_trans hF (mul_le_mul_of_nonneg_left h6 (by positivity))

/-! ### Theorem `driftkernelv4:theorem` -/

/-- **Theorem `driftkernelv4:theorem`, the dyadic sums.** For `0 ≤ r < 1`,
`∑_{j<n} r^j ≤ 1/(1 - r)`; with `r = 2^{-s}` this bounds the band moments
`∑_j R_j^{-s}` by `a^{-s}/(1 - 2^{-s})`. -/
theorem geometric_band_sum {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  rw [geom_sum_eq (ne_of_lt hr), le_div_iff₀ h1r]
  have hrn : 0 ≤ r ^ n := pow_nonneg hr0 n
  rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
  nlinarith

/-! ### Corollary `driftkernelv4:commutator` -/

section Commutator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Corollary `driftkernelv4:commutator`.** If `|b₀(t) - b₀(s)| ≤ ε|t - s|`, `‖h‖ ≤ H` and
`∫|τ|‖K(τ)‖dτ ≤ M` (the first positive time moment of the dilation kernel), then
`‖∫(b₀(t) - b₀(s))K(t - s)h(s)ds‖ ≤ εHM`. -/
theorem commutator_bound {K : ℝ → X →L[ℝ] X} {h : ℝ → X} {b₀ : ℝ → ℝ} {ε H M t : ℝ}
    (hb : ∀ s, |b₀ t - b₀ s| ≤ ε * |t - s|) (hε : 0 ≤ ε) (hh : ∀ s, ‖h s‖ ≤ H) (hH : 0 ≤ H)
    (hK : Integrable (fun τ => |τ| * ‖K τ‖)) (hM : ∫ τ, |τ| * ‖K τ‖ ≤ M) :
    ‖∫ s, (b₀ t - b₀ s) • K (t - s) (h s)‖ ≤ ε * H * M := by
  have hg : Integrable (fun s => ε * H * (|t - s| * ‖K (t - s)‖)) :=
    (hK.comp_sub_left t).const_mul (ε * H)
  have hbound : ∀ s, ‖(b₀ t - b₀ s) • K (t - s) (h s)‖ ≤ ε * H * (|t - s| * ‖K (t - s)‖) := by
    intro s
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖K (t - s) (h s)‖ ≤ ‖K (t - s)‖ * H :=
      le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_left (hh s) (norm_nonneg _))
    calc |b₀ t - b₀ s| * ‖K (t - s) (h s)‖ ≤ ε * |t - s| * (‖K (t - s)‖ * H) :=
          mul_le_mul (hb s) h1 (norm_nonneg _) (by positivity)
      _ = ε * H * (|t - s| * ‖K (t - s)‖) := by ring
  have h2 := norm_integral_le_of_norm_le hg (Eventually.of_forall hbound)
  rw [integral_const_mul] at h2
  have h3 : ∫ s, |t - s| * ‖K (t - s)‖ = ∫ τ, |τ| * ‖K τ‖ :=
    integral_sub_left_eq_self (fun τ => |τ| * ‖K τ‖) volume t
  rw [h3] at h2
  calc ‖∫ s, (b₀ t - b₀ s) • K (t - s) (h s)‖ ≤ ε * H * ∫ τ, |τ| * ‖K τ‖ := h2
    _ ≤ ε * H * M := mul_le_mul_of_nonneg_left hM (by positivity)

/-- **Corollary `driftkernelv4:commutator`, with an exponential time weight.** If moreover
`w(t) ≤ e^{ca|t - s|}w(s)` (`w > 0`), `‖w(s)h(s)‖ ≤ H` and `∫|τ|e^{ca|τ|}‖K(τ)‖ ≤ M`, then
`w(t)‖∫(b₀(t) - b₀(s))K(t - s)h(s)ds‖ ≤ εHM`. -/
theorem commutator_bound_weighted {K : ℝ → X →L[ℝ] X} {h : ℝ → X} {b₀ w : ℝ → ℝ}
    {ε H M t ca : ℝ} (hb : ∀ s, |b₀ t - b₀ s| ≤ ε * |t - s|) (hε : 0 ≤ ε)
    (hw : ∀ s, 0 < w s) (hwt : ∀ s, w t ≤ Real.exp (ca * |t - s|) * w s)
    (hh : ∀ s, w s * ‖h s‖ ≤ H) (hH : 0 ≤ H)
    (hK : Integrable (fun τ => |τ| * Real.exp (ca * |τ|) * ‖K τ‖))
    (hM : ∫ τ, |τ| * Real.exp (ca * |τ|) * ‖K τ‖ ≤ M) :
    w t * ‖∫ s, (b₀ t - b₀ s) • K (t - s) (h s)‖ ≤ ε * H * M := by
  have hg : Integrable (fun s => ε * H * (|t - s| * Real.exp (ca * |t - s|) * ‖K (t - s)‖)) :=
    (hK.comp_sub_left t).const_mul (ε * H)
  have hbound : ∀ s, ‖w t • ((b₀ t - b₀ s) • K (t - s) (h s))‖ ≤
      ε * H * (|t - s| * Real.exp (ca * |t - s|) * ‖K (t - s)‖) := by
    intro s
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hw t)]
    have h1 : ‖K (t - s) (h s)‖ ≤ ‖K (t - s)‖ * ‖h s‖ := ContinuousLinearMap.le_opNorm _ _
    have h2 : w t * ‖h s‖ ≤ Real.exp (ca * |t - s|) * H := by
      calc w t * ‖h s‖ ≤ Real.exp (ca * |t - s|) * w s * ‖h s‖ :=
            mul_le_mul_of_nonneg_right (hwt s) (norm_nonneg _)
        _ = Real.exp (ca * |t - s|) * (w s * ‖h s‖) := by ring
        _ ≤ Real.exp (ca * |t - s|) * H := mul_le_mul_of_nonneg_left (hh s) (Real.exp_pos _).le
    calc w t * (|b₀ t - b₀ s| * ‖K (t - s) (h s)‖)
        ≤ w t * (ε * |t - s| * (‖K (t - s)‖ * ‖h s‖)) := by
          apply mul_le_mul_of_nonneg_left _ (hw t).le
          exact mul_le_mul (hb s) h1 (norm_nonneg _) (by positivity)
      _ = ε * |t - s| * ‖K (t - s)‖ * (w t * ‖h s‖) := by ring
      _ ≤ ε * |t - s| * ‖K (t - s)‖ * (Real.exp (ca * |t - s|) * H) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ε * H * (|t - s| * Real.exp (ca * |t - s|) * ‖K (t - s)‖) := by ring
  have h2 := norm_integral_le_of_norm_le hg (Eventually.of_forall hbound)
  rw [integral_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hw t), integral_const_mul] at h2
  have h3 : ∫ s, |t - s| * Real.exp (ca * |t - s|) * ‖K (t - s)‖ =
      ∫ τ, |τ| * Real.exp (ca * |τ|) * ‖K τ‖ :=
    integral_sub_left_eq_self (fun τ => |τ| * Real.exp (ca * |τ|) * ‖K τ‖) volume t
  rw [h3] at h2
  calc w t * ‖∫ s, (b₀ t - b₀ s) • K (t - s) (h s)‖ ≤
      ε * H * ∫ τ, |τ| * Real.exp (ca * |τ|) * ‖K τ‖ := h2
    _ ≤ ε * H * M := mul_le_mul_of_nonneg_left hM (by positivity)

end Commutator

end ThermoBlowup
