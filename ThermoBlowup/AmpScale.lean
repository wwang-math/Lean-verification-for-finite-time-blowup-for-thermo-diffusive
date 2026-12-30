/-
# Theorem `ampv4:theorem`: the sharp amplitude scale `|λ_amp| ≤ N(a)μ`

For the constructed family at fixed `ν ∈ [1/2, 1)`, the amplitude eigenvalue `λ_amp` of
Theorem `pocketv4:two` satisfies `|λ_amp| ≤ KA(a + 1)²¹μ` (equation `ampv4:scale`), and
`V = Π_ampG` is a genuine eigenvector with `‖V‖ ≥ βν/(8(a + 1))`.

The proof is the one of the paper:

* the reconstruction `V = G - γλ_s⁻¹Π_sF₀ - γ𝒯F₀` (`amp_reconstruction_contour`) and the projected
  family equation `λ_ampV = γΠ_ampF₀` (`amp_eigen_projected`), for the canonical compact resolvent
  of `𝓛` (`coupled_resolvent`); the Riesz projections and the reduced inverse depend only on the
  values of the resolvent on their circles, so the resolvent families of Theorem `pocketv4:two`,
  Lemma `centralprojv4:projections` and the fixed-low ordinary resolvent bound may be mixed
  (`rieszP_congr_res`, `redInv_congr_res`, `coupledLin_profile_congr`);
* `‖G - V‖ ≤ |γ|(‖Π_s‖/|λ_s| + ‖𝒯‖)‖F₀‖ ≤ βN(a)μP`, with `|λ_s| ≥ a⁴/(2(1 - ν)P_s)` from the
  weak-root asymptotic, `‖Π_s‖, ‖Π_amp‖ ≤ K(a + 1)¹⁸`, `‖𝒯‖ ≤ K(a + 1)¹⁶/a`, `|γ| ≤ 6μ` and
  `‖F₀‖ ≤ C(1 + a)P ≤ 4Cβ(a + 1)²` (`P ≤ β(a + 4)`);
* `μP ≤ 48a²e^{-κa}`, `κ = 1/(2ν) - 1/2 > 0` (here `ν < 1` is used), so `‖G - V‖ ≤ ‖G‖/2` from
  `‖G‖ ≥ (βν/2)√(e^{-1/2}/√a) ≥ βν/(4(a + 1))` (`ampv4_family_G_lower`);
* `|λ_amp|‖V‖ ≤ |γ|‖Π_amp‖‖F₀‖` then gives the scale, without division by `γ` or `λ_amp`.

The normalization `φ_amp,u(0) = 1` (via the core trace estimate `ampv4:coretrace`) and the upper
bound `‖G‖ ≤ βN(a)` are not part of this file.
-/
import ThermoBlowup.AmpGCore
import ThermoBlowup.PocketTwoFamily
import ThermoBlowup.FLFamily
import ThermoBlowup.F0Family

open MeasureTheory Set Filter Topology Complex Metric

namespace ThermoBlowup

section Mixing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {T : D →ₗ[ℂ] E} {U : Set ℂ}

/-- Contour integrals of two resolvent families of the same operator agree on circles in their
common set. -/
lemma cInt_congr_res {R R' : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R) (H' : IsResolventOn T U R')
    (φ : ℂ → ℂ) {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ U) :
    cInt R φ c r = cInt R' φ c r :=
  circleIntegral.integral_congr hr fun z hz => by
    show φ z • R z = φ z • R' z
    rw [H.eq_of_isResolventOn H' (hS hz)]

/-- The Riesz projection does not depend on the choice of the resolvent family. -/
lemma rieszP_congr_res {R R' : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R)
    (H' : IsResolventOn T U R') {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (hS : sphere c r ⊆ U) :
    rieszP R c r = rieszP R' c r := by
  unfold rieszP; rw [cInt_congr_res H H' _ hr hS]

/-- The reduced inverse does not depend on the choice of the resolvent family. -/
lemma redInv_congr_res {R R' : ℂ → E →L[ℂ] E} (H : IsResolventOn T U R)
    (H' : IsResolventOn T U R') {r : ℝ} (hr : 0 ≤ r) (hS : sphere 0 r ⊆ U) :
    redInv R r = redInv R' r := by
  unfold redInv; rw [cInt_congr_res H H' _ hr hS]

variable {R : ℂ → E →L[ℂ] E}

/-- **Theorem `ampv4:theorem`, the abstract estimates**: in the configuration of
`amp_reconstruction_contour` (with the amplitude circle centred at `0`), if `𝓛G = γF₀` and
`Π_amp` has rank one about `λ_amp`, then `V = Π_ampG` satisfies
`‖G - V‖ ≤ ‖γ‖(‖Π_s‖/‖λ_s‖ + ‖𝒯‖)‖F₀‖`, `‖λ_amp‖‖V‖ ≤ ‖γ‖‖Π_amp‖‖F₀‖`, and `V ∈ D` with
`𝓛V = λ_ampV`. -/
theorem amp_scale_abstract (H : IsResolventOn T U R) (hU : IsOpen U)
    (hRd : DifferentiableOn ℂ R U) (hcpt : ∀ z, IsCompactOperator (R z)) {r rs ra : ℝ}
    {cs : ℂ} (hr : 0 < r) (hrs : 0 < rs) (hra : 0 < ra) (hS : sphere 0 r ⊆ U)
    (hSs : sphere cs rs ⊆ U) (hSa : sphere (0 : ℂ) ra ⊆ U)
    (hins : closedBall cs rs ⊆ ball (0 : ℂ) r)
    (hina : closedBall (0 : ℂ) ra ⊆ ball (0 : ℂ) r) (hsep : rs + ra < dist cs 0)
    (hloc : ∀ (u : D) (lam : ℂ), (u : E) ≠ 0 → T u = lam • (u : E) → dist lam 0 < r →
      dist lam cs < rs ∨ dist lam 0 < ra)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R cs rs : E →ₗ[ℂ] E)) = 1) {ls : ℂ}
    (hls : ls ≠ 0)
    (honly : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ cs < rs → μ = ls)
    (hranka : Module.finrank ℂ (LinearMap.range (rieszP R 0 ra : E →ₗ[ℂ] E)) = 1) {la : ℂ}
    (honlya : ∀ (u : D) (μ : ℂ), (u : E) ≠ 0 → T u = μ • (u : E) → dist μ 0 < ra → μ = la)
    {G : D} {F0 : E} {γ : ℂ} (hLG : T G = γ • F0) :
    ‖(G : E) - rieszP R 0 ra G‖ ≤ ‖γ‖ * (‖rieszP R cs rs‖ / ‖ls‖ + ‖redInv R r‖) * ‖F0‖ ∧
      ‖la‖ * ‖rieszP R 0 ra G‖ ≤ ‖γ‖ * ‖rieszP R 0 ra‖ * ‖F0‖ ∧
      ∃ h : rieszP R 0 ra G ∈ D, T ⟨rieszP R 0 ra G, h⟩ = la • rieszP R 0 ra G := by
  have hrec := amp_reconstruction_contour H hU hRd hcpt hr hrs hra hS hSs hSa hins hina hsep
    hloc hrank hls honly hLG
  have hproj := amp_eigen_projected H hU hRd hcpt hra hSa hranka honlya hLG
  refine ⟨?_, ?_, ?_⟩
  · have e : (G : E) - rieszP R 0 ra G =
        (γ / ls) • rieszP R cs rs F0 + γ • redInv R r F0 := by
      rw [hrec]; abel
    rw [e]
    calc ‖(γ / ls) • rieszP R cs rs F0 + γ • redInv R r F0‖
        ≤ ‖(γ / ls) • rieszP R cs rs F0‖ + ‖γ • redInv R r F0‖ := norm_add_le _ _
      _ ≤ ‖γ / ls‖ * (‖rieszP R cs rs‖ * ‖F0‖) + ‖γ‖ * (‖redInv R r‖ * ‖F0‖) := by
          rw [norm_smul, norm_smul]
          exact add_le_add
            (mul_le_mul_of_nonneg_left ((rieszP R cs rs).le_opNorm F0) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ((redInv R r).le_opNorm F0) (norm_nonneg _))
      _ = ‖γ‖ * (‖rieszP R cs rs‖ / ‖ls‖ + ‖redInv R r‖) * ‖F0‖ := by
          rw [norm_div]; ring
  · have h := congrArg norm hproj
    rw [norm_smul, norm_smul] at h
    rw [h]
    calc ‖γ‖ * ‖rieszP R 0 ra F0‖ ≤ ‖γ‖ * (‖rieszP R 0 ra‖ * ‖F0‖) :=
          mul_le_mul_of_nonneg_left ((rieszP R 0 ra).le_opNorm F0) (norm_nonneg _)
      _ = ‖γ‖ * ‖rieszP R 0 ra‖ * ‖F0‖ := by ring
  · obtain ⟨-, -, -, -, hcomm, -, -⟩ := riesz_package H hU hRd hcpt hra hSa
    obtain ⟨h, e⟩ := hcomm G
    exact ⟨h, by rw [e]; exact rieszP_T_rank_one H hU hRd hcpt hra hSa hranka honlya G⟩

end Mixing

/-! ### Elementary estimates -/

/-- `aⁿe^{-κa} ≤ δ` for all large `a`. -/
lemma pow_mul_exp_neg_le {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ) (n : ℕ) :
    ∃ A : ℝ, ∀ a ≥ A, a ^ n * Real.exp (-(κ * a)) ≤ δ := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hκ)
  have hδ' : 0 < δ * κ ^ n := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.mp ((tendsto_order.1 h).2 _ hδ')
  refine ⟨A, fun a ha => ?_⟩
  have h1 : (κ * a) ^ n * Real.exp (-(κ * a)) < δ * κ ^ n := hA a ha
  rw [mul_pow] at h1
  have hκn : 0 < κ ^ n := by positivity
  have h2 : κ ^ n * (a ^ n * Real.exp (-(κ * a))) ≤ κ ^ n * δ := by
    rw [← mul_assoc, mul_comm (κ ^ n) δ]; exact h1.le
  exact le_of_mul_le_mul_left h2 hκn

/-- **The smallness of `μP`** (fixed `ν < 1`): for all large `a`, `μP(a + 1)²¹K ≤ 1` whenever
`P ≤ 4√a e^{a/2}` and `μ ≤ 12a√a e^{-a/(2ν)}`. -/
lemma amp_small {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {K : ℝ} (hK : 0 ≤ K) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ a ≥ A, ∀ P μ : ℝ, 0 ≤ P → P ≤ 4 * Real.sqrt a * Real.exp (a / 2) →
      0 ≤ μ → μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) →
      μ * P * (a + 1) ^ 21 * K ≤ 1 := by
  have hν0 : 0 < ν := by linarith
  set κ := 1 / (2 * ν) - 1 / 2 with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hδ : (0 : ℝ) < 1 / (48 * 2 ^ 21 * (K + 1)) := by positivity
  obtain ⟨A₀, hA₀⟩ := pow_mul_exp_neg_le hκ0 hδ 23
  refine ⟨max 1 A₀, le_max_left _ _, fun a ha P μ hP0 hPu hμ0 hμ => ?_⟩
  have ha1 : 1 ≤ a := le_trans (le_max_left _ _) ha
  have haA : A₀ ≤ a := le_trans (le_max_right _ _) ha
  have ha0 : 0 < a := by linarith
  have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha0.le
  have hμP : μ * P ≤ 48 * a ^ 2 * Real.exp (-(κ * a)) := by
    calc μ * P ≤ (12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν)))) *
          (4 * Real.sqrt a * Real.exp (a / 2)) := mul_le_mul hμ hPu hP0 (by positivity)
      _ = 48 * a * (Real.sqrt a * Real.sqrt a) * (Real.exp (-(a / (2 * ν))) *
          Real.exp (a / 2)) := by ring
      _ = 48 * a ^ 2 * Real.exp (-(κ * a)) := by
          rw [hsq, ← Real.exp_add, hκ]; congr 1 <;> ring
  have h21 : (a + 1) ^ 21 ≤ 2 ^ 21 * a ^ 21 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) 21
  have hE := hA₀ a haA
  have h1 : μ * P * (a + 1) ^ 21 ≤ 48 * 2 ^ 21 * (a ^ 23 * Real.exp (-(κ * a))) := by
    calc μ * P * (a + 1) ^ 21 ≤ (48 * a ^ 2 * Real.exp (-(κ * a))) * (2 ^ 21 * a ^ 21) :=
          mul_le_mul hμP h21 (by positivity) (by positivity)
      _ = 48 * 2 ^ 21 * (a ^ 23 * Real.exp (-(κ * a))) := by ring
  have h2 : μ * P * (a + 1) ^ 21 ≤ 1 / (K + 1) := by
    calc μ * P * (a + 1) ^ 21 ≤ 48 * 2 ^ 21 * (1 / (48 * 2 ^ 21 * (K + 1))) :=
          h1.trans (mul_le_mul_of_nonneg_left hE (by positivity))
      _ = 1 / (K + 1) := by field_simp
  calc μ * P * (a + 1) ^ 21 * K ≤ 1 / (K + 1) * K := mul_le_mul_of_nonneg_right h2 hK
    _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; linarith

/-- `√(e^{-1/2}/√a) ≥ 1/(2(a + 1))` for `a > 0`. -/
lemma core_sqrt_ge {a : ℝ} (ha : 0 < a) :
    1 / (2 * (a + 1)) ≤ Real.sqrt (1 / Real.sqrt a * Real.exp (-(1 / 2))) := by
  apply Real.le_sqrt_of_sq_le
  have hsa : Real.sqrt a ≤ a + 1 := by
    calc Real.sqrt a ≤ Real.sqrt ((a + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = a + 1 := Real.sqrt_sq (by linarith)
  have he : 1 / 4 ≤ Real.exp (-(1 / 2)) := by
    have h1 : Real.exp (1 / 2) ≤ 4 := by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
      linarith
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) h1
  have hs0 : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have h1 : 1 / (a + 1) ≤ 1 / Real.sqrt a := one_div_le_one_div_of_le hs0 hsa
  have h2 : 1 / (a + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h3 : 0 ≤ 1 / (a + 1) := by positivity
  calc (1 / (2 * (a + 1))) ^ 2 = 1 / 4 * (1 / (a + 1)) * (1 / (a + 1)) := by
        field_simp; ring
    _ ≤ 1 / 4 * (1 / (a + 1)) * 1 := by
        apply mul_le_mul_of_nonneg_left h2; positivity
    _ = 1 / (a + 1) * (1 / 4) := by ring
    _ ≤ 1 / Real.sqrt a * Real.exp (-(1 / 2)) := mul_le_mul h1 he (by norm_num) (by positivity)

set_option maxHeartbeats 2000000 in
/-- **Theorem `ampv4:theorem`, the arithmetic**: the estimates of the reconstruction, the weak
root, the projections, the reduced inverse, `F₀`, `γ` and the core lower bound for `‖G‖`, with
`μP(a + 1)²¹ · 384C(4Kc/3 + 32K_F) ≤ 1`, give `‖V‖ ≥ βν/(8(a + 1))` and
`|λ_amp| ≤ 384CKc(a + 1)²¹μ`. -/
lemma amp_scale_arith {a β ν μ P Ps ls la γ nG nV nGV nF ps pa t Kc KF C : ℝ}
    (ha : 1 ≤ a) (hβ : 0 < β) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ : 0 < μ)
    (hP1 : 1 ≤ P) (hPβ : P ≤ β * (a + 4)) (hPs0 : 0 < Ps) (hPs : Ps ≤ 2 * P)
    (hls : |ls * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2)
    (hγ : |γ| ≤ 6 * μ) (hKc : 0 ≤ Kc) (hKF : 0 ≤ KF) (hC : 0 ≤ C)
    (hnG : β * ν / 2 * Real.sqrt (1 / Real.sqrt a * Real.exp (-(1 / 2))) ≤ nG)
    (hnGV : nGV ≤ |γ| * (ps / |ls| + t) * nF)
    (hla : |la| * nV ≤ |γ| * pa * nF)
    (hnV : nG - nGV ≤ nV)
    (hps0 : 0 ≤ ps) (hps : ps ≤ 1 / 4 * (Kc * (a + 1) ^ 18) / (1 - 1 / 4))
    (hpa0 : 0 ≤ pa) (hpa : pa ≤ Kc * (a + 1) ^ 18)
    (ht0 : 0 ≤ t) (ht : t ≤ KF * (a + 1) ^ 16 / (1 / 32 * a))
    (hnF0 : 0 ≤ nF) (hnF : nF ≤ C * (1 + a) * P)
    (hsmall : μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF)) ≤ 1) :
    β * ν / (8 * (a + 1)) ≤ nV ∧ |la| ≤ 384 * C * Kc * (a + 1) ^ 21 * μ ∧
      nGV ≤ 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) ∧
      nF ≤ 4 * C * β * (a + 1) ^ 2 := by
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hP0 : 0 < P := by linarith
  have hν0 : 0 < ν := by linarith
  have hμ0 : 0 ≤ μ := hμ.le
  -- `1/|λ_s| ≤ 2P`
  have h1ν : 0 < 1 - ν := by linarith
  have hk0 : 0 < (1 - ν) * Ps / a ^ 4 := by positivity
  have hlsk : ls * ((1 - ν) * Ps / a ^ 4) ≤ -(1 / 2) := by
    have := (abs_le.mp hls).2; linarith
  have hls0 : ls < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.mp h) hk0.le; linarith
  have habs : |ls| = -ls := abs_of_neg hls0
  have ha4 : 1 ≤ a ^ 4 := one_le_pow₀ ha
  have hkle : (1 - ν) * Ps / a ^ 4 ≤ P := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 - ν) * Ps ≤ 1 / 2 * (2 * P) :=
      mul_le_mul (by linarith) hPs hPs0.le (by norm_num)
    calc (1 - ν) * Ps ≤ P := by linarith
      _ ≤ P * a ^ 4 := le_mul_of_one_le_right hP0.le ha4
  have hinv : 1 / |ls| ≤ 2 * P := by
    rw [habs, div_le_iff₀ (by linarith)]
    have h1 : 1 / 2 ≤ -ls * ((1 - ν) * Ps / a ^ 4) := by linarith
    have h2 : -ls * ((1 - ν) * Ps / a ^ 4) ≤ -ls * P :=
      mul_le_mul_of_nonneg_left hkle (by linarith)
    linarith
  -- `‖Π_s‖/|λ_s| + ‖𝒯‖ ≤ (4Kc/3 + 32K_F)(a + 1)¹⁸P`
  have hpow : (a + 1) ^ 16 ≤ (a + 1) ^ 18 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hps' : ps / |ls| ≤ 2 / 3 * Kc * (a + 1) ^ 18 * P := by
    have e : 1 / 4 * (Kc * (a + 1) ^ 18) / (1 - 1 / 4) = Kc * (a + 1) ^ 18 / 3 := by ring
    rw [e] at hps
    calc ps / |ls| = ps * (1 / |ls|) := by ring
      _ ≤ (Kc * (a + 1) ^ 18 / 3) * (2 * P) :=
          mul_le_mul hps hinv (by positivity) (by positivity)
      _ = 2 / 3 * Kc * (a + 1) ^ 18 * P := by ring
  have ht' : t ≤ 32 * KF * (a + 1) ^ 18 * P := by
    have e : KF * (a + 1) ^ 16 / (1 / 32 * a) = 32 * KF * (a + 1) ^ 16 / a := by
      field_simp
    rw [e] at ht
    have h1 : 32 * KF * (a + 1) ^ 16 / a ≤ 32 * KF * (a + 1) ^ 16 :=
      div_le_self (by positivity) ha
    have h2 : 32 * KF * (a + 1) ^ 16 ≤ 32 * KF * (a + 1) ^ 18 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    have h3 : 32 * KF * (a + 1) ^ 18 ≤ 32 * KF * (a + 1) ^ 18 * P :=
      le_mul_of_one_le_right (by positivity) hP1
    linarith
  have hsum : ps / |ls| + t ≤ (4 / 3 * Kc + 32 * KF) * (a + 1) ^ 18 * P := by
    have h0 : 0 ≤ Kc * (a + 1) ^ 18 * P := by positivity
    have e : (4 / 3 * Kc + 32 * KF) * (a + 1) ^ 18 * P = 2 / 3 * Kc * (a + 1) ^ 18 * P +
        32 * KF * (a + 1) ^ 18 * P + 2 / 3 * (Kc * (a + 1) ^ 18 * P) := by ring
    rw [e]; linarith
  have hsum0 : 0 ≤ ps / |ls| + t := add_nonneg (div_nonneg hps0 (abs_nonneg _)) ht0
  -- `‖F₀‖ ≤ 4Cβ(a + 1)²`
  have hnF' : nF ≤ 4 * C * β * (a + 1) ^ 2 := by
    calc nF ≤ C * (1 + a) * P := hnF
      _ ≤ C * (1 + a) * (β * (a + 4)) := mul_le_mul_of_nonneg_left hPβ (by positivity)
      _ ≤ C * (1 + a) * β * (4 * (a + 1)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * C * β * (a + 1) ^ 2 := by ring
  -- `‖G - V‖ ≤ 24CK₂βμP(a + 1)²⁰`
  have hK₂ : 0 ≤ 4 / 3 * Kc + 32 * KF := by positivity
  have hnGV' : nGV ≤ 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) := by
    calc nGV ≤ |γ| * (ps / |ls| + t) * nF := hnGV
      _ ≤ (6 * μ) * ((4 / 3 * Kc + 32 * KF) * (a + 1) ^ 18 * P) * (4 * C * β * (a + 1) ^ 2) :=
          mul_le_mul (mul_le_mul hγ hsum hsum0 (by positivity)) hnF' hnF0 (by positivity)
      _ = 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) := by ring
  -- `‖G‖ ≥ βν/(4(a + 1))`
  have hnG' : β * ν / (4 * (a + 1)) ≤ nG := by
    calc β * ν / (4 * (a + 1)) = β * ν / 2 * (1 / (2 * (a + 1))) := by
          field_simp; ring
      _ ≤ β * ν / 2 * Real.sqrt (1 / Real.sqrt a * Real.exp (-(1 / 2))) :=
          mul_le_mul_of_nonneg_left (core_sqrt_ge ha0) (by positivity)
      _ ≤ nG := hnG
  -- `‖G - V‖ ≤ βν/(8(a + 1))`
  have hsm : 24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 20) ≤ ν / (8 * (a + 1)) := by
    rw [le_div_iff₀ (by positivity)]
    have e : 24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 20) * (8 * (a + 1)) =
        μ * P * (a + 1) ^ 21 * (384 * C * (4 / 3 * Kc + 32 * KF)) / 2 := by ring
    rw [e]; linarith
  have hGV2 : nGV ≤ β * ν / (8 * (a + 1)) := by
    calc nGV ≤ 24 * C * (4 / 3 * Kc + 32 * KF) * β * (μ * P * (a + 1) ^ 20) := hnGV'
      _ = β * (24 * C * (4 / 3 * Kc + 32 * KF) * (μ * P * (a + 1) ^ 20)) := by ring
      _ ≤ β * (ν / (8 * (a + 1))) := mul_le_mul_of_nonneg_left hsm hβ.le
      _ = β * ν / (8 * (a + 1)) := by ring
  have hV : β * ν / (8 * (a + 1)) ≤ nV := by
    have e : β * ν / (4 * (a + 1)) - β * ν / (8 * (a + 1)) = β * ν / (8 * (a + 1)) := by
      field_simp; ring
    linarith
  refine ⟨hV, ?_, hnGV', hnF'⟩
  have hm : 0 < β * ν / (8 * (a + 1)) := by positivity
  have h1 : |la| * (β * ν / (8 * (a + 1))) ≤ |la| * nV :=
    mul_le_mul_of_nonneg_left hV (abs_nonneg _)
  have h2 : |γ| * pa * nF ≤ 6 * μ * (Kc * (a + 1) ^ 18) * (4 * C * β * (a + 1) ^ 2) :=
    mul_le_mul (mul_le_mul hγ hpa hpa0 (by positivity)) hnF' hnF0 (by positivity)
  have h3 : 6 * μ * (Kc * (a + 1) ^ 18) * (4 * C * β * (a + 1) ^ 2) ≤
      384 * C * Kc * (a + 1) ^ 21 * μ * (β * ν / (8 * (a + 1))) := by
    have e : 384 * C * Kc * (a + 1) ^ 21 * μ * (β * ν / (8 * (a + 1))) =
        48 * (C * Kc * (a + 1) ^ 20 * μ * β) * ν := by
      field_simp; ring
    rw [e]
    have e2 : 6 * μ * (Kc * (a + 1) ^ 18) * (4 * C * β * (a + 1) ^ 2) =
        24 * (C * Kc * (a + 1) ^ 20 * μ * β) := by ring
    rw [e2]
    have : 0 ≤ C * Kc * (a + 1) ^ 20 * μ * β := by positivity
    calc 24 * (C * Kc * (a + 1) ^ 20 * μ * β) = 48 * (C * Kc * (a + 1) ^ 20 * μ * β) * (1 / 2) := by
          ring
      _ ≤ 48 * (C * Kc * (a + 1) ^ 20 * μ * β) * ν :=
          mul_le_mul_of_nonneg_left hν1 (by positivity)
  exact le_of_mul_le_mul_right (by linarith) hm

/-- `‖g‖ - ‖g - v‖ ≤ ‖v‖`. -/
lemma norm_ge_sub {X : Type*} [SeminormedAddCommGroup X] (g v : X) : ‖g‖ - ‖g - v‖ ≤ ‖v‖ := by
  have := norm_sub_norm_le g v; linarith

/-! ### The coupled operator: mixing resolvent families -/

section Glue

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- The coupled operator, as a linear map, depends on the profile only through `E`, `Ef` and
`μ`. -/
lemma coupledLin_profile_congr (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    {P₁ P₂ : CoupledProfile} (hE : P₁.E = P₂.E) (hF : P₁.F = P₂.F) (hμ : P₁.μ = P₂.μ) :
    coupledLin ha hν1 hν2 P₁.Vm P₁.Bm (P₁.Cm hν) (P₁.Rm hν) =
      coupledLin ha hν1 hν2 P₂.Vm P₂.Bm (P₂.Cm hν) (P₂.Rm hν) :=
  LinearMap.ext fun w => coupledOp_profile_congr ha hν1 hν2 hν hE hF hμ w

/-- The norm of a classical Neumann function in `𝓗` is its Gaussian `L²` norm. -/
lemma toH_norm_eq (hb : 0 < a) {φ φ₁ φ₂ : ℝ → ℝ} (h : ClassicalNeumann φ φ₁ φ₂) :
    ‖h.toH hb‖ = Real.sqrt (∫ x in Ioi 0, φ x ^ 2 * gw a x) := by
  unfold ClassicalNeumann.toH
  rw [norm_toLp_eq_sqrt, integral_ouMeasure_real a (fun x => ‖((φ x : ℝ) : ℂ)‖ ^ 2)]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, ouW, gw]
  rw [mul_comm, neg_div]

/-- **Theorem `ampv4:theorem` for the coupled operator with mixed resolvent families**: let
`R₁, R₂, R₃` be resolvent families of `𝓛` (from Theorem `pocketv4:two`, Lemma
`centralprojv4:projections` and the fixed-low bound). If the circles `|z| = r`,
`|z - z₀| = r_s`, `|z| = r_a` are eigenvalue-free and nested as in
`amp_reconstruction_contour`, the eigenvalues in `|z| < r` are `λ_s` (inside the weak circle,
rank one) and `λ_amp` (inside the amplitude circle, rank one), and `𝓛G = γF₀`, then there is an
eigenvector `V` (`𝓛V = λ_ampV`, namely `V = Π_ampG`) with
`‖G - V‖ ≤ |γ|(‖Π_s‖/|λ_s| + ‖𝒯‖)‖F₀‖` and `|λ_amp|‖V‖ ≤ |γ|‖Π_amp‖‖F₀‖`, the projections taken
for `R₂` and the reduced inverse for `R₃`. -/
theorem amp_scale_glue (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (hν : 0 < ν)
    (P : CoupledProfile) {R₁ R₂ R₃ : ℂ → ((𝓗 × 𝓗) →L[ℂ] (𝓗 × 𝓗))}
    (HR₁ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₁)
    (HR₂ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₂)
    (HR₃ : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R₃)
    {z₀ : ℂ} {r rs ra : ℝ} (hr : 0 < r) (hrs : 0 < rs) (hra : 0 < ra)
    (hS : sphere (0 : ℂ) r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hSs : sphere z₀ rs ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hSa : sphere (0 : ℂ) ra ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hins : closedBall z₀ rs ⊆ ball (0 : ℂ) r)
    (hina : closedBall (0 : ℂ) ra ⊆ ball (0 : ℂ) r) (hsep : rs + ra < ‖z₀‖)
    {lamS lamA : ℝ} (hlamS : lamS ≠ 0) (hdS : dist (lamS : ℂ) z₀ < rs) (hlA : |lamA| < ra)
    (hclust : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      ‖μ‖ < r → μ = lamS ∨ μ = lamA)
    (hranks : Module.finrank ℂ (LinearMap.range (rieszP R₁ z₀ rs :
      (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1)
    (honlys : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      dist μ z₀ < rs → μ = lamS)
    (hranka : Module.finrank ℂ (LinearMap.range (rieszP R₁ 0 ra :
      (𝓗 × 𝓗) →ₗ[ℂ] (𝓗 × 𝓗))) = 1)
    (honlya : ∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ), (w : 𝓗 × 𝓗) ≠ 0 →
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) w = μ • (w : 𝓗 × 𝓗) →
      ‖μ‖ < ra → μ = lamA)
    {G : (ouDomain ha).prod (ouDomain ha)} {F0 : 𝓗 × 𝓗} {γ : ℝ}
    (hLG : coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) G = (γ : ℂ) • F0) :
    ∃ V : (ouDomain ha).prod (ouDomain ha),
      coupledOp ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) V = (lamA : ℂ) • (V : 𝓗 × 𝓗) ∧
      ‖(G : 𝓗 × 𝓗) - (V : 𝓗 × 𝓗)‖ ≤
        |γ| * (‖rieszP R₂ z₀ rs‖ / |lamS| + ‖redInv R₃ r‖) * ‖F0‖ ∧
      |lamA| * ‖(V : 𝓗 × 𝓗)‖ ≤ |γ| * ‖rieszP R₂ 0 ra‖ * ‖F0‖ ∧
      (V : 𝓗 × 𝓗) = rieszP R₁ 0 ra (G : 𝓗 × 𝓗) := by
  obtain ⟨R₀, H₀, hR₀d, hU₀, hcpt₀⟩ :=
    coupled_resolvent ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)
  have hR10 := rieszP_congr_res HR₁ H₀ hra.le hSa
  rw [rieszP_congr_res HR₁ H₀ hrs.le hSs] at hranks
  rw [rieszP_congr_res HR₁ H₀ hra.le hSa] at hranka
  rw [rieszP_congr_res HR₂ H₀ hrs.le hSs, rieszP_congr_res HR₂ H₀ hra.le hSa,
    redInv_congr_res HR₃ H₀ hr.le hS]
  have hloc : ∀ (u : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ), (u : 𝓗 × 𝓗) ≠ 0 →
      coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν) u = lam • (u : 𝓗 × 𝓗) →
      dist lam 0 < r → dist lam z₀ < rs ∨ dist lam 0 < ra := by
    intro u lam hu0 hu hd
    rw [dist_zero_right] at hd
    rcases hclust u lam hu0 hu hd with h | h
    · left; rw [h]; exact hdS
    · right; rw [h, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]; exact hlA
  have hsep' : rs + ra < dist z₀ 0 := by rwa [dist_zero_right]
  have hls : ((lamS : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlamS
  obtain ⟨h1, h2, hV, hVe⟩ := amp_scale_abstract H₀ hU₀ hR₀d hcpt₀ hr hrs hra hS hSs hSa hins
    hina hsep' hloc hranks hls honlys hranka (la := (lamA : ℂ))
    (fun u μ hu0 hu hd => honlya u μ hu0 hu (by rwa [dist_zero_right] at hd)) hLG
  refine ⟨⟨_, hV⟩, hVe, ?_, ?_, ?_⟩
  · simpa [Complex.norm_real, Real.norm_eq_abs] using h1
  · simpa [Complex.norm_real, Real.norm_eq_abs] using h2
  · rw [hR10]

end Glue

/-! ### The constructed family -/

section Family

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 16000000 in
/-- **Theorem `ampv4:theorem`, equation `ampv4:scale`, for the constructed family**: for fixed
`ν ∈ [1/2, 1)` and all large `β`, the amplitude eigenvalue `λ_amp` of Theorem `pocketv4:two`
(the only eigenvalue of `𝓛` in `|z| < 2aN₀/ℰ_a`) satisfies `|λ_amp| ≤ KA(a + 1)²¹μ`, and
`V = Π_ampG` is an eigenvector, `𝓛V = λ_ampV`, with `‖V‖ ≥ βν/(8(a + 1))`. -/
theorem ampv4_scale_family (hF : ColdFamily K K') {ν N₀ : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hN₀ : pocketN0 ≤ N₀) :
    ∃ KA : ℝ, 0 ≤ KA ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ),
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        (∀ (w : (ouDomain ha).prod (ouDomain ha)) (μ : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = μ • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖μ‖ < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) →
          μ = lamA) ∧
        (∃ V : (ouDomain ha).prod (ouDomain ha),
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) V = (lamA : ℂ) • (V : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
          β * ν / (8 * ((mZero K K' β ν).2.2.2.1 + 1)) ≤ ‖(V : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖) ∧
        |lamA| ≤ KA * ((mZero K K' β ν).2.2.2.1 + 1) ^ 21 * P.μ := by
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hN₀0 : 0 ≤ N₀ := by linarith [four_le_pocketN0]
  have hρ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hμ₀ : (0 : ℝ) < (1 - ν) / 400 := by
    have : 0 < 1 - ν := by linarith
    positivity
  obtain ⟨β₁, hpk⟩ := pocketv4_two_family hF hν1 hν2 hN₀ hρ0 le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨Kc, hKc, β₂, hcp⟩ :=
    centralprojv4_family hF hν1 hν2 hN₀ (r := 1 / 4) (by norm_num) le_rfl
  obtain ⟨KF, hKF, β₃, hfl⟩ := fixedlow_resolvent_family hF hν1 hν2 hμ₀ le_rfl hρ0 le_rfl
  obtain ⟨β₄, hGl⟩ := ampv4_family_G_lower hF hν1 hν2
  obtain ⟨C, hC, β₅, hF0⟩ := F0_family hF
  obtain ⟨β₆, hcore⟩ := core_facts hF
  obtain ⟨βZ, hZ⟩ := mZero_spec hF
  obtain ⟨βA, hAf⟩ := asm_facts hF
  obtain ⟨A₇, -, hgeo⟩ := pocket_cluster_geometry hν1 hν2 hN₀0 hρ0
  obtain ⟨β₈, hscale⟩ := scale_error_eventually (δ := 1) one_pos
  have hK : 0 ≤ 384 * C * (4 / 3 * Kc + 32 * KF) := by positivity
  obtain ⟨A₉, -, hsmall⟩ := amp_small hν1 hν2 hK
  refine ⟨384 * C * Kc, by positivity, max (max (max β₁ β₂) (max β₃ β₄))
    (max (max β₅ β₆) (max (max βZ βA) (max β₈ (Real.exp (max A₇ A₉))))), fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβ₁, hβ₂⟩, hβ₃, hβ₄⟩, ⟨hβ₅, hβ₆⟩, ⟨hβZ, hβA⟩, hβ₈, hβe⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (Real.exp_pos _) hβe
  -- the scale `a`
  obtain ⟨ha400, hlog, -, -, -, hPu, -, hμu, -⟩ := hcore β hβ₆ ν hνI
  have hAa : max A₇ A₉ ≤ (mZero K K' β ν).2.2.2.1 := by
    have h1 : max A₇ A₉ ≤ Real.log β := by
      rw [← Real.log_exp (max A₇ A₉)]; exact Real.log_le_log (Real.exp_pos _) hβe
    exact h1.trans hlog
  have hA₇ : A₇ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_left _ _) hAa
  have hA₉ : A₉ ≤ (mZero K K' β ν).2.2.2.1 := le_trans (le_max_right _ _) hAa
  obtain ⟨hg1, hg2, hg3⟩ := hgeo _ hA₇
  -- `P_* ≤ β(a + 4)` and `P_* ≥ 1`
  obtain ⟨hy, hy0⟩ := hZ β hβZ ν hνI
  have FA := hAf β hβA ν hνI _ hy hy0
  have hPβ : Pstar (mZero K K' β ν).2.2.2.1 ≤ β * ((mZero K K' β ν).2.2.2.1 + 4) := by
    have := (abs_le.mp FA.hPβ).2; linarith
  have hP1 : 1 ≤ Pstar (mZero K K' β ν).2.2.2.1 := by linarith [FA.hPb]
  -- the pocket data, the projection bounds and the fixed-low bound
  obtain ⟨ha, P, R₁, Ps, lamS, lamA, hPE, hPμ, hPF, hPs0, hratio, HR₁, -, hlamS0, hlamS, hSs,
    hranks, hdS, honlys, -, hlamA, -, hSa, hranka, honlya, -, -, -, hclust⟩ := hpk β hβ₁
  obtain ⟨ha₂, P₂, Γ₂, Φ₂, R₂, Ps₂, hPs₂, hP₂E, hP₂μ, hP₂F, -, -, HR₂, -, -, -, -, hPis, hPia⟩ :=
    hcp β hβ₂
  obtain ⟨ha₃, P₃, Γ₃, Φ₃, R₃, -, hP₃E, hP₃μ, -, hP₃F, -, -, HR₃, -, -, hS₃, hR₃b⟩ := hfl β hβ₃
  have hL₂ := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P₂) (P₂ := P)
    (by rw [hP₂E, hPE]) (funext fun x => by rw [hP₂F x, hPF x]) (by rw [hP₂μ, hPμ])
  have hL₃ := coupledLin_profile_congr ha hν1 hν2.le hν0 (P₁ := P₃) (P₂ := P)
    (by rw [hP₃E, hPE]) (funext fun x => by rw [hP₃F x, hPF x]) (by rw [hP₃μ, hPμ])
  rw [hL₂] at HR₂
  rw [hL₃] at HR₃ hS₃
  -- the circles
  have hr : 0 < 1 / 32 * (mZero K K' β ν).2.2.2.1 := by positivity
  have hra : 0 < 2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) :=
    lt_of_le_of_lt (abs_nonneg _) hlamA
  have hz0 : 0 < ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by linarith
  have hrs : 0 < 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by positivity
  have hins : closedBall (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
      (1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖) ⊆
      ball (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1) := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have := norm_sub_norm_le z (pocketZ0 (mZero K K' β ν).2.2.2.1 ν)
    linarith
  have hina : closedBall (0 : ℂ) (2 * (mZero K K' β ν).2.2.2.1 * N₀ /
      kumG ((mZero K K' β ν).2.2.2.1 / 2)) ⊆ ball (0 : ℂ) (1 / 32 * (mZero K K' β ν).2.2.2.1) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right]
    linarith
  have hsep : 1 / 4 * ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ +
      2 * (mZero K K' β ν).2.2.2.1 * N₀ / kumG ((mZero K K' β ν).2.2.2.1 / 2) <
      ‖pocketZ0 (mZero K K' β ν).2.2.2.1 ν‖ := by linarith
  -- the family column `G`
  obtain ⟨haG, hSG, -, hM0, hγ, hcol⟩ := hGl β hβ₄
  obtain ⟨hfd, hwd, G, -, hLG, hlow⟩ := hcol P hPE hPF hPμ
  obtain ⟨V, hVe, hGV, hlaV, -⟩ := amp_scale_glue ha hν1 hν2.le hν0 P HR₁ HR₂ HR₃ hr hrs hra hS₃
    hSs hSa hins hina hsep hlamS0.ne hdS hlamA hclust hranks honlys hranka honlya hLG
  -- the norm of `F₀`
  obtain ⟨-, -, hF0b⟩ := hF0 β hβ₅ ν hνI
  have hnF1 : ‖hSG.cnF.toH haG‖ = Real.sqrt (∫ x in Ioi 0,
      asmF K K' β ν (mZero K K' β ν) x ^ 2 * gw (mZero K K' β ν).2.2.2.1 x) :=
    toH_norm_eq haG hSG.cnF
  have hnF : ‖((hSG.cnF.toH haG, 0) : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
      Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
      C * (1 + (mZero K K' β ν).2.2.2.1) * Pstar (mZero K K' β ν).2.2.2.1 := by
    refine (norm_prod_le_iff.mpr ⟨le_rfl, by rw [norm_zero]; exact norm_nonneg _⟩).trans ?_
    refine (le_of_eq hnF1).trans ?_
    have := Real.sqrt_nonneg (∫ x in Ioi 0, (β * deriv (fun β => asmF K K' β ν (mZero K K' β ν) x)
      β) ^ 2 * gw (mZero K K' β ν).2.2.2.1 x)
    linarith
  -- `P_s ≤ 2P_*`
  have hPs : Ps ≤ 2 * Pstar (mZero K K' β ν).2.2.2.1 := by
    have h1 := (abs_le.mp (hratio.trans (hscale β hβ₈))).2
    have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := by linarith
    rw [sub_le_iff_le_add, div_le_iff₀ hP0] at h1
    linarith
  -- the arithmetic
  have hsm := hsmall _ hA₉ (Pstar (mZero K K' β ν).2.2.2.1) (famMu K K' ν β) (by linarith) hPu
    hM0.le hμu
  have ht := redInv_norm_le hr hR₃b
  obtain ⟨hVlow, hlam, -⟩ := amp_scale_arith (le_trans (by norm_num) ha400 : (1 : ℝ) ≤ (mZero K K' β ν).2.2.2.1)
    hβ0 hν1 hν2 hM0 hP1 hPβ hPs0 hPs hlamS hγ hKc hKF hC hlow hGV hlaV (norm_ge_sub _ _) (norm_nonneg _) hPis
    (norm_nonneg _) hPia (norm_nonneg _) ht (norm_nonneg _) hnF hsm
  refine ⟨ha, P, lamA, hPE, hPμ, hPF, honlya, ⟨V, hVe, hVlow⟩, ?_⟩
  rw [hPμ]
  exact hlam

end Family

end ThermoBlowup
