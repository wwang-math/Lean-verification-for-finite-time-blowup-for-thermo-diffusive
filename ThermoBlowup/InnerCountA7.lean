/-
# Track I, Part A7: Theorem `innercountv4:theorem` (One Positive Simple Inner Eigenvalue)

Formalizes Theorem `innercountv4:theorem` (paper lines 5024–5035):
> There exists `ε_* > 0` such that, for each fixed `1 < L < 1 + ε_*`, the only eigenvalue of
> `𝓛_L` in `{Re Ω ≥ 0}` is a positive algebraically simple eigenvalue `Ω₁(L)`. It satisfies
> `√Ω₁(L) = (√L - 1) / 4 + O((L - 1)²)`.

Structure:
1. Local Schur complement `f_schur k s = schurS eL (1 - S_ext k s)` on a polydisc around `(0, 1)`,
   exact Taylor data (`f(0,1) = 0`, `∂_k f(0,1) = 3`, `∂_s f(0,1) = -3/4`), 2D Cauchy remainder,
   Rouché existence + derivative-near uniqueness + conjugation reality + asymptotic
   `k₁(L) = (√L - 1)/4 + O((L - 1)²)`.
2. Algebraic simplicity of `Ω₁(L) = k₁(L)²` via `SchurResidue.rieszP_rank_one_of_schur`:
   rank-1 idempotent Riesz projection `Π = rieszP (innerRes L) Ω₁ ρ`, 1D geometric eigenspace,
   and absence of Jordan chains of length 2.
3. Global exclusion of eigenvalues in `{Re Ω ≥ 0}`:
   - `|Ω| ≥ 2` excluded for `L ≥ 1, Re Ω ≥ 0` via `reaction_bound` (`InnerCountScalar.lean`),
   - `L = 1, Ω ∈ slitPlane` excluded via `scalar_form_nonneg` (`InnerCountScalar.lean`) + `C¹_c` cutoffs,
   - compact annulus `K = {0 ≤ Re Ω, r₁² ≤ |Ω| ≤ 2}` excluded for `L ∈ [1, 1 + ε₂]` by compactness,
   - `Ω = 0` excluded for `L ≥ 1` via `fund_wronskian` + `zero_energy_not_L2` (`InnerCountScalar.lean`).
4. Headline theorem **`innercountv4_theorem`**.
-/
import ThermoBlowup.InnerCountA6
import ThermoBlowup.InnerCountScalar
import ThermoBlowup.RootCount
import ThermoBlowup.SchurResidue

open scoped ComplexOrder ComplexConjugate InnerProductSpace Real
open Complex (slitPlane)
open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup.InnerCount

/-! ### Section 1: Local Schur Complement, Taylor Data, and Rouché Root Count -/

/-- The Schur scalar `f_schur(k, s) = schurS eL (1 - S_ext k s)` near `(0, 1)`. -/
noncomputable def f_schur (k s : ℂ) : ℂ :=
  schurS eL ((1 : L2R →L[ℂ] L2R) - S_ext k s)

lemma S_ext_zero_one : S_ext 0 1 = thresholdOp := by
  rw [S_ext_zero_k (Metric.mem_ball_self deltaS_pos)]
  simp

lemma eL_vL_sq : ⟪eL, vL⟫_ℂ * ⟪vL, eL⟫_ℂ = 3 := by
  have hv : ⟪vL, eL⟫_ℂ = (Real.sqrt 3 : ℂ) := by
    rw [inner_ofReal_ae vL_ae eL_ae inner_vVec_eVec.1, inner_vVec_eVec.2]
  have hev : ⟪eL, vL⟫_ℂ = (Real.sqrt 3 : ℂ) := by
    rw [← inner_conj_symm, hv, Complex.conj_ofReal]
  rw [hev, hv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Uniform polydisc `ball 0 r₀ ×ˢ ball 1 r₀ ⊆ ball 0 deltaS ×ˢ ball 1 deltaS` on which the
complementary Schur block `schurB eL (1 - S_ext k s)` is uniformly invertible and `f_schur` is
uniformly bounded. -/
theorem exists_schur_polydisc :
    ∃ r₀ MB Mf : ℝ, 0 < r₀ ∧ r₀ ≤ deltaS ∧ 0 < MB ∧ 0 < Mf ∧
      ∀ k ∈ Metric.ball (0 : ℂ) r₀, ∀ s ∈ Metric.ball (1 : ℂ) r₀,
        IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s)) ∧
        ‖Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))‖ ≤ MB ∧
        ‖f_schur k s‖ ≤ Mf := by
  set B₀ : L2R →L[ℂ] L2R := schurB eL ((1 : L2R →L[ℂ] L2R) - thresholdOp)
  have hB₀ : IsUnit B₀ := threshold_B0_isUnit
  set M₀ : ℝ := ‖Ring.inverse B₀‖ + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hM₀_ge : ‖Ring.inverse B₀‖ ≤ M₀ := by unfold M₀; linarith
  have hcont_S : ContinuousAt (fun q : ℂ × ℂ => S_ext q.1 q.2) (0, 1) :=
    (S_ext_differentiableOn.differentiableAt
      ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds
        ⟨Metric.mem_ball_self deltaS_pos, Metric.mem_ball_self deltaS_pos⟩)).continuousAt
  have hnear := Metric.continuousAt_iff.mp hcont_S (1 / (8 * M₀)) (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := hnear
  set r₀ := min deltaS δ
  have hr₀_pos : 0 < r₀ := lt_min deltaS_pos hδ_pos
  have hr₀_le : r₀ ≤ deltaS := min_le_left _ _
  set MB := 2 * M₀
  set Mf := 1 + 2 * MB
  refine ⟨r₀, MB, Mf, hr₀_pos, hr₀_le, by positivity, by positivity, fun k hk s hs => ?_⟩
  have hdist : dist (k, s) ((0 : ℂ), (1 : ℂ)) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le (Metric.mem_ball.mp hk) (min_le_right _ _))
      (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))
  have hG_lt : ‖S_ext k s - thresholdOp‖ < 1 / (8 * M₀) := by
    have h1 := hδ hdist
    rwa [S_ext_zero_one, dist_eq_norm] at h1
  set G : L2R →L[ℂ] L2R := S_ext k s - thresholdOp
  have hQ_norm : ‖(1 : L2R →L[ℂ] L2R) - projE eL‖ ≤ 2 := norm_one_sub_projE_le eL_inner_self
  set X : L2R →L[ℂ] L2R := (1 - projE eL) * G * (1 - projE eL)
  have hB_eq : schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s) = B₀ - X := by
    have halg : ∀ Q S S0 P : L2R →L[ℂ] L2R,
        Q * (1 - S) * Q + P =
          (Q * (1 - S0) * Q + P) - Q * (S - S0) * Q := fun Q S S0 P => by
      rw [show (1 : L2R →L[ℂ] L2R) - S = (1 - S0) - (S - S0) by abel, mul_sub, sub_mul,
        add_sub_right_comm]
    exact halg (1 - projE eL) (S_ext k s) thresholdOp (projE eL)
  have hX_norm : ‖X‖ ≤ 4 * ‖G‖ := by
    unfold X
    calc ‖(1 - projE eL) * G * (1 - projE eL)‖ ≤
          ‖(1 : L2R →L[ℂ] L2R) - projE eL‖ * ‖G‖ * ‖(1 : L2R →L[ℂ] L2R) - projE eL‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * ‖G‖ * 2 := by gcongr
      _ = 4 * ‖G‖ := by ring
  have hMX : M₀ * ‖X‖ ≤ 1 / 2 := by
    have h1 : 4 * ‖G‖ ≤ 1 / (2 * M₀) := by
      have : 4 * (1 / (8 * M₀)) = 1 / (2 * M₀) := by field_simp; ring
      linarith
    calc M₀ * ‖X‖ ≤ M₀ * (4 * ‖G‖) := mul_le_mul_of_nonneg_left hX_norm hM₀_pos.le
      _ ≤ M₀ * (1 / (2 * M₀)) := mul_le_mul_of_nonneg_left h1 hM₀_pos.le
      _ = 1 / 2 := by field_simp
  obtain ⟨hU, hinv_bd⟩ := neumann_inverse_bound hB₀ hM₀_ge hMX
  rw [← hB_eq] at hU hinv_bd
  refine ⟨hU, hinv_bd, ?_⟩
  have hG1 : ‖G‖ ≤ 1 := by
    have h8 : 1 ≤ 8 * M₀ := by unfold M₀; linarith [norm_nonneg (Ring.inverse B₀)]
    have : 1 / (8 * M₀) ≤ 1 := div_le_one_of_le₀ h8 (by positivity)
    linarith
  have hf_eq : f_schur k s = -⟪eL, G eL⟫_ℂ -
      ⟪eL, G (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s)) ((1 - projE eL) (G eL)))⟫_ℂ := by
    have hT : (1 : L2R →L[ℂ] L2R) - S_ext k s = 1 - thresholdOp - G := by unfold G; abel
    unfold f_schur schurS
    rw [hT]
    exact schur_scalar_eq eL_inner_self thresholdOp_eL inner_eL_thresholdOp _
  have he_norm : ‖eL‖ = 1 := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) eL
    rw [eL_inner_self] at h
    have h2 : (‖eL‖ : ℂ) ^ 2 = 1 := h.symm
    have h3 : ‖eL‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg eL]
  have h1 : ‖-⟪eL, G eL⟫_ℂ‖ ≤ 1 := by
    rw [norm_neg]
    calc ‖⟪eL, G eL⟫_ℂ‖ ≤ ‖eL‖ * ‖G eL‖ := norm_inner_le_norm _ _
      _ ≤ ‖eL‖ * (‖G‖ * ‖eL‖) := mul_le_mul_of_nonneg_left (G.le_opNorm eL) (norm_nonneg _)
      _ = ‖G‖ := by rw [he_norm]; ring
      _ ≤ 1 := hG1
  have h2 : ‖⟪eL, G (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))
      ((1 - projE eL) (G eL)))⟫_ℂ‖ ≤ 2 * MB := by
    have hrem := schur_remainder_le eL_inner_self G (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s)))
    calc ‖⟪eL, G (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))
            ((1 - projE eL) (G eL)))⟫_ℂ‖ ≤
          ‖G‖ * ‖Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))‖ * 2 * ‖G‖ := hrem
      _ ≤ 1 * MB * 2 * 1 := by gcongr
      _ = 2 * MB := by ring
  rw [hf_eq]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

/-- Separate holomorphy of `f_schur` on any polydisc where `schurB` is invertible. -/
lemma f_schur_differentiableOn_k {r₀ : ℝ} (hr₀ : r₀ ≤ deltaS)
    {s : ℂ} (hs : s ∈ Metric.ball (1 : ℂ) deltaS)
    (hB : ∀ k ∈ Metric.ball (0 : ℂ) r₀, IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))) :
    DifferentiableOn ℂ (fun k => f_schur k s) (Metric.ball (0 : ℂ) r₀) := by
  have hSk : DifferentiableOn ℂ (fun k => S_ext k s) (Metric.ball (0 : ℂ) r₀) := fun k hk => by
    have hkS : k ∈ Metric.ball (0 : ℂ) deltaS := Metric.ball_subset_ball hr₀ hk
    have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ => S_ext q.1 q.2) (k, s) :=
      S_ext_differentiableOn.differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hkS, hs⟩)
    have hpair : DifferentiableAt ℂ (fun k' : ℂ => (k', s)) k :=
      differentiableAt_fun_id.prodMk (differentiableAt_const s)
    exact (DifferentiableAt.comp (g := fun q : ℂ × ℂ => S_ext q.1 q.2) k hd hpair).differentiableWithinAt
  exact (schur_data_differentiableOn (e := eL) hSk hB).1

lemma f_schur_differentiableOn_s {r₀ : ℝ} (hr₀ : r₀ ≤ deltaS)
    {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) deltaS)
    (hB : ∀ s ∈ Metric.ball (1 : ℂ) r₀, IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))) :
    DifferentiableOn ℂ (fun s => f_schur k s) (Metric.ball (1 : ℂ) r₀) := by
  have hSs : DifferentiableOn ℂ (fun s => S_ext k s) (Metric.ball (1 : ℂ) r₀) := fun s hs => by
    have hsS : s ∈ Metric.ball (1 : ℂ) deltaS := Metric.ball_subset_ball hr₀ hs
    have hd : DifferentiableAt ℂ (fun q : ℂ × ℂ => S_ext q.1 q.2) (k, s) :=
      S_ext_differentiableOn.differentiableAt
        ((Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds ⟨hk, hsS⟩)
    have hpair : DifferentiableAt ℂ (fun s' : ℂ => (k, s')) s :=
      (differentiableAt_const k).prodMk differentiableAt_fun_id
    exact (DifferentiableAt.comp (g := fun q : ℂ × ℂ => S_ext q.1 q.2) s hd hpair).differentiableWithinAt
  exact (schur_data_differentiableOn (e := eL) hSs hB).1

/-- Conjugation symmetry of `f_schur` for real `s`. -/
lemma f_schur_conj {r₀ : ℝ} (hr₀ : r₀ ≤ deltaS)
    {k : ℂ} (hk : k ∈ Metric.ball (0 : ℂ) r₀) {s : ℝ} (hs : (s : ℂ) ∈ Metric.ball (1 : ℂ) r₀)
    (hB : IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k (s : ℂ))))
    (hBc : IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext (conj k) (s : ℂ)))) :
    f_schur (conj k) (s : ℂ) = conj (f_schur k (s : ℂ)) := by
  have hkS : k ∈ Metric.ball (0 : ℂ) deltaS := Metric.ball_subset_ball hr₀ hk
  have hsS : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS := Metric.ball_subset_ball hr₀ hs
  set T : L2R →L[ℂ] L2R := (1 : L2R →L[ℂ] L2R) - S_ext k (s : ℂ)
  set Tc : L2R →L[ℂ] L2R := (1 : L2R →L[ℂ] L2R) - S_ext (conj k) (s : ℂ)
  have hT_conj : ∀ f : L2R, Tc (conjL2 f) = conjL2 (T f) := fun f => by
    unfold Tc T
    simp only [sub_apply, one_apply_eq_self, S_ext_conjL2 hkS hsS f]
    have hsub : ∀ a b : L2R, conjL2 (a - b) = conjL2 a - conjL2 b := fun a b => by
      rw [sub_eq_add_neg, sub_eq_add_neg, conjL2_add, ← neg_one_smul ℂ b, conjL2_smul, map_neg,
        map_one, neg_one_smul]
    exact (hsub f (S_ext k (s : ℂ) f)).symm
  have hP_conj : ∀ f : L2R, projE eL (conjL2 f) = conjL2 (projE eL f) := fun f => by
    rw [projE_apply, projE_apply, conjL2_smul, conjL2_eL, ← conjL2_eL, conjL2_inner, conjL2_eL]
  have hQ_conj : ∀ f : L2R, ((1 : L2R →L[ℂ] L2R) - projE eL) (conjL2 f) =
      conjL2 (((1 : L2R →L[ℂ] L2R) - projE eL) f) := fun f => by
    simp only [sub_apply, one_apply_eq_self, hP_conj]
    have hsub : ∀ a b : L2R, conjL2 (a - b) = conjL2 a - conjL2 b := fun a b => by
      rw [sub_eq_add_neg, sub_eq_add_neg, conjL2_add, ← neg_one_smul ℂ b, conjL2_smul, map_neg,
        map_one, neg_one_smul]
    exact (hsub f (projE eL f)).symm
  have hB_conj : ∀ f : L2R, schurB eL Tc (conjL2 f) = conjL2 (schurB eL T f) := fun f => by
    unfold schurB
    simp only [add_apply, mul_apply_eq_comp, hQ_conj, hT_conj, hP_conj, conjL2_add]
  have hBi_conj : ∀ f : L2R, Ring.inverse (schurB eL Tc) (conjL2 f) =
      conjL2 (Ring.inverse (schurB eL T) f) := fun f => by
    set g := Ring.inverse (schurB eL T) f
    have hBg : schurB eL T g = f := by
      have hm := congrArg (fun A : L2R →L[ℂ] L2R => A f)
        (Ring.mul_inverse_cancel (schurB eL T) hB)
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using hm
    have h1 : schurB eL Tc (conjL2 g) = conjL2 f := by rw [hB_conj, hBg]
    have h2 := congrArg (fun v : L2R => (Ring.inverse (schurB eL Tc)) v) h1
    have h3 : Ring.inverse (schurB eL Tc) (schurB eL Tc (conjL2 g)) = conjL2 g := by
      have hm := congrArg (fun A : L2R →L[ℂ] L2R => A (conjL2 g))
        (Ring.inverse_mul_cancel (schurB eL Tc) hBc)
      simpa only [mul_apply_eq_comp, one_apply_eq_self] using hm
    rw [h3] at h2
    exact h2.symm
  unfold f_schur schurS
  change ⟪eL, Tc eL⟫_ℂ - ⟪eL, Tc (Ring.inverse (schurB eL Tc) ((1 - projE eL) (Tc eL)))⟫_ℂ =
    conj (⟪eL, T eL⟫_ℂ - ⟪eL, T (Ring.inverse (schurB eL T) ((1 - projE eL) (T eL)))⟫_ℂ)
  have ht1 : ⟪eL, Tc eL⟫_ℂ = conj ⟪eL, T eL⟫_ℂ := by
    rw [← conjL2_inner, conjL2_eL, ← hT_conj, conjL2_eL]
  have ht2 : ⟪eL, Tc (Ring.inverse (schurB eL Tc) ((1 - projE eL) (Tc eL)))⟫_ℂ =
      conj ⟪eL, T (Ring.inverse (schurB eL T) ((1 - projE eL) (T eL)))⟫_ℂ := by
    rw [← conjL2_inner, conjL2_eL, ← hT_conj, ← hBi_conj, ← hQ_conj, ← hT_conj, conjL2_eL]
  rw [map_sub, ht1, ht2]

/-- Exact Taylor data of `f_schur` at `(0, 1)`:
`f_schur 0 1 = 0`, `∂_k f_schur(0, 1) = 3`, `∂_s f_schur(0, 1) = -3/4`. -/
theorem f_schur_taylor_at_center {r₀ MB Mf : ℝ} (hr₀ : 0 < r₀) (hr₀_le : r₀ ≤ deltaS)
    (hMB : 0 < MB)
    (hpoly : ∀ k ∈ Metric.ball (0 : ℂ) r₀, ∀ s ∈ Metric.ball (1 : ℂ) r₀,
      IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s)) ∧
      ‖Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))‖ ≤ MB ∧
      ‖f_schur k s‖ ≤ Mf) :
    f_schur 0 1 = 0 ∧
      HasDerivAt (fun k => f_schur k 1) 3 0 ∧
      HasDerivAt (fun s => f_schur 0 s) (-(3 / 4 : ℂ)) 1 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r₀ := Metric.mem_ball_self hr₀
  have h1 : (1 : ℂ) ∈ Metric.ball (1 : ℂ) r₀ := Metric.mem_ball_self hr₀
  -- Helper formula via `schur_scalar_eq`
  have hform : ∀ k s : ℂ, f_schur k s =
      -⟪eL, (S_ext k s - thresholdOp) eL⟫_ℂ -
      ⟪eL, (S_ext k s - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k s))
        ((1 - projE eL) ((S_ext k s - thresholdOp) eL)))⟫_ℂ := fun k s => by
    have hT : (1 : L2R →L[ℂ] L2R) - S_ext k s = 1 - thresholdOp - (S_ext k s - thresholdOp) := by abel
    unfold f_schur schurS
    rw [hT]
    exact schur_scalar_eq eL_inner_self thresholdOp_eL inner_eL_thresholdOp _
  refine ⟨?_, ?_, ?_⟩
  · -- Value at `(0, 1)`
    rw [hform 0 1, S_ext_zero_one, sub_self]; simp
  · -- Partial derivative in `k` at `(0, 1)`
    set L_k : L2R →L[ℂ] L2R := -((innerSL ℂ vL).smulRight vL)
    have hG_d : HasDerivAt (fun k => S_ext k 1 - thresholdOp) L_k 0 := by
      simpa using hasDerivAt_S_ext_zero.sub_const thresholdOp
    have hlin_d : HasDerivAt (fun k => -⟪eL, (S_ext k 1 - thresholdOp) eL⟫_ℂ) 3 0 := by
      have h_eval : HasDerivAt (fun k => (S_ext k 1 - thresholdOp) eL) (L_k eL) 0 :=
        (ContinuousLinearMap.apply ℂ L2R eL).hasFDerivAt.comp_hasDerivAt 0 hG_d
      have h_inn : HasDerivAt (fun k => ⟪eL, (S_ext k 1 - thresholdOp) eL⟫_ℂ) (⟪eL, L_k eL⟫_ℂ) 0 :=
        (innerSL ℂ eL).hasFDerivAt.comp_hasDerivAt 0 h_eval
      refine h_inn.fun_neg.congr_deriv ?_
      unfold L_k
      simp only [neg_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        inner_neg_right, inner_smul_right, neg_neg]
      rw [mul_comm, eL_vL_sq]
    have hquad_d : HasDerivAt (fun k =>
        ⟪eL, (S_ext k 1 - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k 1))
          ((1 - projE eL) ((S_ext k 1 - thresholdOp) eL)))⟫_ℂ) 0 0 := by
      have ho := hasDerivAt_iff_isLittleO.mp hG_d
      have hball_o := (Asymptotics.isLittleO_iff.mp ho (by norm_num : (0 : ℝ) < 1))
      rw [Metric.eventually_nhds_iff] at hball_o
      obtain ⟨δ, hδ_pos, hδ⟩ := hball_o
      refine hasDerivAt_of_quadratic_remainder (r := min r₀ δ) (C := 2 * MB * (‖L_k‖ + 1) ^ 2)
        (lt_min hr₀ hδ_pos) (by positivity) fun h hh => ?_
      have hk_r0 : h ∈ Metric.ball (0 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hh (min_le_left _ _)
      have hk_δ : dist h 0 < δ := by
        rw [dist_zero_right]; exact lt_of_lt_of_le hh (min_le_right _ _)
      have hG_bd : ‖S_ext h 1 - thresholdOp‖ ≤ (‖L_k‖ + 1) * ‖h‖ := by
        have h1' := hδ hk_δ
        rw [S_ext_zero_one, sub_self, sub_zero, sub_zero, one_mul] at h1'
        have htri : ‖S_ext h 1 - thresholdOp‖ ≤
            ‖(S_ext h 1 - thresholdOp) - h • L_k‖ + ‖h • L_k‖ := by
          calc ‖S_ext h 1 - thresholdOp‖ = ‖((S_ext h 1 - thresholdOp) - h • L_k) + h • L_k‖ := by
                congr 1; abel
            _ ≤ _ := norm_add_le _ _
        rw [norm_smul] at htri
        linarith
      simp only [zero_add, S_ext_zero_one, sub_self, zero_apply,
        map_zero, inner_zero_right, sub_zero, smul_zero]
      have hBi_bd := (hpoly h hk_r0 1 h1).2.1
      have hrem := schur_remainder_le eL_inner_self (S_ext h 1 - thresholdOp)
        (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext h 1)))
      calc ‖⟪eL, (S_ext h 1 - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext h 1))
              ((1 - projE eL) ((S_ext h 1 - thresholdOp) eL)))⟫_ℂ‖ ≤
            ‖S_ext h 1 - thresholdOp‖ * ‖Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext h 1))‖ *
              2 * ‖S_ext h 1 - thresholdOp‖ := hrem
        _ ≤ ((‖L_k‖ + 1) * ‖h‖) * MB * 2 * ((‖L_k‖ + 1) * ‖h‖) := by gcongr
        _ = (2 * MB * (‖L_k‖ + 1) ^ 2) * ‖h‖ ^ 2 := by ring
    have heq : (fun k => f_schur k 1) = fun k => -⟪eL, (S_ext k 1 - thresholdOp) eL⟫_ℂ -
        ⟪eL, (S_ext k 1 - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k 1))
          ((1 - projE eL) ((S_ext k 1 - thresholdOp) eL)))⟫_ℂ := funext fun k => hform k 1
    rw [heq]
    simpa using hlin_d.fun_sub hquad_d
  · -- Partial derivative in `s` at `(0, 1)`
    set R₁ : L2R →L[ℂ] L2R := (innerSL ℂ vL).smulRight uL
    have hG_eq : ∀ s ∈ Metric.ball (1 : ℂ) r₀, S_ext 0 s - thresholdOp = ((s - 1) / 2) • R₁ := fun s hs => by
      rw [S_ext_zero_k (Metric.ball_subset_ball hr₀_le hs), add_sub_cancel_left]
    have hlin_d : HasDerivAt (fun s => -⟪eL, (S_ext 0 s - thresholdOp) eL⟫_ℂ) (-(3 / 4 : ℂ)) 1 := by
      have hloc : (fun s => -⟪eL, (S_ext 0 s - thresholdOp) eL⟫_ℂ) =ᶠ[𝓝 (1 : ℂ)]
          fun s => -(3 / 4 : ℂ) * (s - 1) := by
        refine Filter.Eventually.mono (Metric.ball_mem_nhds (1 : ℂ) hr₀) fun s hs => ?_
        dsimp only
        rw [hG_eq s hs]
        simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          inner_smul_right, R₁]
        have h32 : ⟪eL, uL⟫_ℂ * ⟪vL, eL⟫_ℂ = 3 / 2 := eL_uL_vL
        linear_combination -((s - 1) / 2) * h32
      have hd : HasDerivAt (fun s : ℂ => -(3 / 4 : ℂ) * (s - 1)) (-(3 / 4 : ℂ)) 1 := by
        simpa using ((hasDerivAt_id' (1 : ℂ)).sub_const 1).const_mul (-(3 / 4 : ℂ))
      exact hd.congr_of_eventuallyEq hloc
    have hquad_d : HasDerivAt (fun s =>
        ⟪eL, (S_ext 0 s - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext 0 s))
          ((1 - projE eL) ((S_ext 0 s - thresholdOp) eL)))⟫_ℂ) 0 1 := by
      refine hasDerivAt_of_quadratic_remainder (r := r₀) (C := 2 * MB * (‖R₁‖ / 2) ^ 2)
        hr₀ (by positivity) fun h hh => ?_
      have hs_r0 : 1 + h ∈ Metric.ball (1 : ℂ) r₀ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh
      have hG_bd : ‖S_ext 0 (1 + h) - thresholdOp‖ ≤ (‖R₁‖ / 2) * ‖h‖ := by
        rw [hG_eq (1 + h) hs_r0, add_sub_cancel_left, norm_smul, norm_div, Complex.norm_ofNat]
        ring_nf; rfl
      simp only [S_ext_zero_one, sub_self, zero_apply,
        map_zero, inner_zero_right, sub_zero, smul_zero]
      have hBi_bd := (hpoly 0 h0 (1 + h) hs_r0).2.1
      have hrem := schur_remainder_le eL_inner_self (S_ext 0 (1 + h) - thresholdOp)
        (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext 0 (1 + h))))
      calc ‖⟪eL, (S_ext 0 (1 + h) - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext 0 (1 + h)))
              ((1 - projE eL) ((S_ext 0 (1 + h) - thresholdOp) eL)))⟫_ℂ‖ ≤
            ‖S_ext 0 (1 + h) - thresholdOp‖ *
              ‖Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext 0 (1 + h)))‖ *
              2 * ‖S_ext 0 (1 + h) - thresholdOp‖ := hrem
        _ ≤ ((‖R₁‖ / 2) * ‖h‖) * MB * 2 * ((‖R₁‖ / 2) * ‖h‖) := by gcongr
        _ = (2 * MB * (‖R₁‖ / 2) ^ 2) * ‖h‖ ^ 2 := by ring
    have heq : (fun s => f_schur 0 s) = fun s => -⟪eL, (S_ext 0 s - thresholdOp) eL⟫_ℂ -
        ⟪eL, (S_ext 0 s - thresholdOp) (Ring.inverse (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext 0 s))
          ((1 - projE eL) ((S_ext 0 s - thresholdOp) eL)))⟫_ℂ := funext fun s => hform 0 s
    rw [heq]
    simpa using hlin_d.fun_sub hquad_d

/-- **Local Rouché count**: there exist `r₁ > 0` (`r₁ ≤ deltaS`), `ε₁ > 0`, and `C_asy > 0` such
that for every `L` with `1 < L < 1 + ε₁`:
1. `schurB eL (1 - S_ext k (√L))` is invertible on `ball 0 (2 * r₁)` (with `2 * r₁ ≤ deltaS`),
2. There is a UNIQUE zero `k₁ ∈ ball 0 r₁` of `f_schur · (√L)`,
3. That zero is real and positive (`k₁ = (k₁_r : ℂ)` with `0 < k₁_r < r₁`), simple
   (`deriv (fun z => f_schur z (√L)) (k₁_r : ℂ) ≠ 0`), and satisfies
   `|k₁_r - (√L - 1) / 4| ≤ C_asy * (L - 1) ^ 2`. -/
theorem exists_local_simple_root :
    ∃ r₁ ε₁ C_asy : ℝ, 0 < r₁ ∧ 2 * r₁ ≤ deltaS ∧ 0 < ε₁ ∧ 0 < C_asy ∧
      ∀ L : ℝ, 1 < L → L < 1 + ε₁ →
        (Real.sqrt L : ℂ) ∈ Metric.ball (1 : ℂ) deltaS ∧
        (∀ k ∈ Metric.ball (0 : ℂ) (2 * r₁),
          IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k (Real.sqrt L : ℂ)))) ∧
        ∃ k₁ : ℝ, 0 < k₁ ∧ k₁ < r₁ ∧
          f_schur (k₁ : ℂ) (Real.sqrt L : ℂ) = 0 ∧
          deriv (fun z => f_schur z (Real.sqrt L : ℂ)) (k₁ : ℂ) ≠ 0 ∧
          (∀ z ∈ Metric.ball (0 : ℂ) r₁, f_schur z (Real.sqrt L : ℂ) = 0 → z = (k₁ : ℂ)) ∧
          |k₁ - (Real.sqrt L - 1) / 4| ≤ C_asy * (L - 1) ^ 2 := by
  obtain ⟨r₀, MB, Mf, hr₀, hr₀_le, hMB, hMf, hpoly⟩ := exists_schur_polydisc
  obtain ⟨hf0, hfk, hfs⟩ := f_schur_taylor_at_center hr₀ hr₀_le hMB hpoly
  have hFk : ∀ s ∈ Metric.ball (1 : ℂ) r₀, DifferentiableOn ℂ (fun k => f_schur k s) (Metric.ball (0 : ℂ) r₀) :=
    fun s hs => f_schur_differentiableOn_k hr₀_le (Metric.ball_subset_ball hr₀_le hs)
      fun k hk => (hpoly k hk s hs).1
  have hFs : ∀ k ∈ Metric.ball (0 : ℂ) r₀, DifferentiableOn ℂ (fun s => f_schur k s) (Metric.ball (1 : ℂ) r₀) :=
    fun k hk => f_schur_differentiableOn_s hr₀_le (Metric.ball_subset_ball hr₀_le hk)
      fun s hs => (hpoly k hk s hs).1
  set M2 : ℝ := 20 * Mf / r₀ ^ 2
  have hM2_pos : 0 < M2 := by positivity
  -- 2D quadratic Taylor remainder on `ball 0 (r₀/4) ×ˢ ball 1 (r₀/4)`
  have hrem2d : ∀ k : ℂ, ‖k‖ < r₀ / 4 → ∀ s : ℂ, ‖s - 1‖ < r₀ / 4 →
      ‖f_schur k s - (3 * k - (3 / 4 : ℂ) * (s - 1))‖ ≤ M2 * (max ‖k‖ ‖s - 1‖) ^ 2 := fun k hk s hs => by
    have h := cauchy_quad_remainder_2d (F := f_schur) (k₀ := 0) (s₀ := 1) hr₀ hMf.le
      hFk hFs (fun k' hk' s' hs' => (hpoly k' hk' s' hs').2.2) (h := (k, s - 1))
      (by rw [Prod.norm_def]; exact max_lt hk hs)
    rw [zero_add, add_sub_cancel, hf0, hfk.deriv, hfs.deriv, sub_zero, Prod.norm_def] at h
    convert h using 2
    ring
  set r₁ : ℝ := min (r₀ / 16) (1 / (64 * (M2 + 1)))
  have hr₁_pos : 0 < r₁ := lt_min (by positivity) (by positivity)
  have hr₁_r0 : r₁ ≤ r₀ / 16 := min_le_left _ _
  have hr₁_M2 : M2 * r₁ ≤ 1 / 64 := by
    have h1 : r₁ ≤ 1 / (64 * (M2 + 1)) := min_le_right _ _
    have h2 : (M2 + 1) * r₁ ≤ 1 / 64 := by
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ M2 + 1)
      have heq : (M2 + 1) * (1 / (64 * (M2 + 1))) = 1 / 64 := by field_simp
      linarith
    nlinarith
  have h2r₁_le : 2 * r₁ ≤ deltaS := by linarith
  set ε₁ : ℝ := min (r₁ / 4) (3 / (8 * (M2 + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  refine ⟨r₁, ε₁, M2 / 3, hr₁_pos, h2r₁_le, hε₁_pos, by positivity, fun L hL1 hL2 => ?_⟩
  set s : ℝ := Real.sqrt L
  have hs_gt1 : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hL1
  have hs_sub_le : s - 1 ≤ L - 1 := by
    have hsq : (s - 1) * (s + 1) = L - 1 := by
      have : s ^ 2 = L := Real.sq_sqrt (by linarith)
      nlinarith
    nlinarith
  have hs_sub_lt : s - 1 < ε₁ := lt_of_le_of_lt hs_sub_le (by linarith)
  have hs_norm : ‖(s : ℂ) - 1‖ = s - 1 := by
    rw [show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hs_r1 : ‖(s : ℂ) - 1‖ < r₁ / 4 := by
    rw [hs_norm]; exact lt_of_lt_of_le hs_sub_lt (min_le_left _ _)
  have hs_r0 : (s : ℂ) ∈ Metric.ball (1 : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hs_deltaS : (s : ℂ) ∈ Metric.ball (1 : ℂ) deltaS := Metric.ball_subset_ball hr₀_le hs_r0
  have hB_2r1 : ∀ k ∈ Metric.ball (0 : ℂ) (2 * r₁),
      IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k (s : ℂ))) := fun k hk =>
    (hpoly k (Metric.ball_subset_ball (by linarith) hk) (s : ℂ) hs_r0).1
  refine ⟨hs_deltaS, hB_2r1, ?_⟩
  -- Derivative near `3` on `ball 0 r₁`
  let fL : ℂ → ℂ := fun z => f_schur z (s : ℂ)
  let gL : ℂ → ℂ := fun z => 3 * z - (3 / 4 : ℂ) * ((s : ℂ) - 1)
  have hfL_d : DifferentiableOn ℂ fL (Metric.ball (0 : ℂ) r₀) := hFk (s : ℂ) hs_r0
  have hgL_d : DifferentiableOn ℂ gL (Metric.ball (0 : ℂ) r₀) := by fun_prop
  have hdiff_2r1 : ∀ z ∈ Metric.ball (0 : ℂ) (2 * r₁), ‖fL z - gL z‖ ≤ 4 * M2 * r₁ ^ 2 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h1 := hrem2d z (by linarith) (s : ℂ) (by linarith)
    have hmax : max ‖z‖ ‖(s : ℂ) - 1‖ ≤ 2 * r₁ := max_le hz.le (by linarith)
    calc ‖fL z - gL z‖ ≤ M2 * (max ‖z‖ ‖(s : ℂ) - 1‖) ^ 2 := h1
      _ ≤ M2 * (2 * r₁) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax 2) hM2_pos.le
      _ = 4 * M2 * r₁ ^ 2 := by ring
  have hderiv_near : ∀ z ∈ Metric.ball (0 : ℂ) r₁, ‖deriv fL z - 3‖ ≤ 1 / 16 := fun z hz => by
    have h1 := cauchy_deriv_le (f := fun w => fL w - gL w) (z₀ := 0) (r := 2 * r₁)
      (M := 4 * M2 * r₁ ^ 2) (by positivity)
      ((hfL_d.sub hgL_d).mono (Metric.ball_subset_ball (by linarith)))
      hdiff_2r1 (by rwa [show (2 * r₁) / 2 = r₁ by ring])
    have hdg : deriv gL z = 3 := by
      have hd : HasDerivAt gL 3 z :=
        (((hasDerivAt_id' z).const_mul (3 : ℂ)).sub_const ((3 / 4 : ℂ) * ((s : ℂ) - 1))).congr_deriv (by ring)
      exact hd.deriv
    have hsub_d : deriv (fun w => fL w - gL w) z = deriv fL z - 3 := by
      rw [deriv_fun_sub (hfL_d.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz)))
        (hgL_d.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hz))), hdg]
    rw [hsub_d] at h1
    calc ‖deriv fL z - 3‖ ≤ 2 * (4 * M2 * r₁ ^ 2) / (2 * r₁) := h1
      _ = 4 * (M2 * r₁) := by field_simp
      _ ≤ 4 * (1 / 64) := by linarith
      _ = 1 / 16 := by norm_num
  -- Rouché on `sphere 0 r₁`: `‖fL z - gL z‖ < ‖gL z‖`
  have hrouche_ineq : ∀ z ∈ Metric.sphere (0 : ℂ) r₁, ‖fL z - gL z‖ < ‖gL z‖ := fun z hz => by
    have hzn : ‖z‖ = r₁ := by rwa [Metric.mem_sphere, dist_zero_right] at hz
    have h1 : ‖fL z - gL z‖ ≤ M2 * r₁ ^ 2 := by
      have h := hrem2d z (by linarith) (s : ℂ) (by linarith)
      rw [hzn, max_eq_left (by linarith)] at h
      exact h
    have hg_low : 2 * r₁ ≤ ‖gL z‖ := by
      have htri : ‖(3 : ℂ) * z‖ ≤ ‖gL z‖ + ‖(3 / 4 : ℂ) * ((s : ℂ) - 1)‖ := by
        calc ‖(3 : ℂ) * z‖ = ‖gL z + (3 / 4 : ℂ) * ((s : ℂ) - 1)‖ := by unfold gL; congr 1; ring
          _ ≤ _ := norm_add_le _ _
      rw [norm_mul, Complex.norm_ofNat, hzn, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat] at htri
      linarith
    have hsmall : M2 * r₁ ^ 2 ≤ (1 / 64) * r₁ := by nlinarith
    linarith
  -- Existence of a root `k₁_c ∈ ball 0 r₁` by `rouche_logDeriv` + `integral_logDeriv_eq_zero`
  have hex : ∃ z₀ ∈ Metric.ball (0 : ℂ) r₁, fL z₀ = 0 := by
    by_contra hno
    push Not at hno
    have hclosed_sub : Metric.closedBall (0 : ℂ) r₁ ⊆ Metric.ball (0 : ℂ) r₀ :=
      Metric.closedBall_subset_ball (by linarith)
    have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) r₁, fL z ≠ 0 := fun z hz => by
      rcases (Metric.mem_closedBall.mp hz).lt_or_eq with hlt | heq
      · exact hno z (Metric.mem_ball.mpr hlt)
      · intro h0
        have := hrouche_ineq z (Metric.mem_sphere.mpr heq)
        rw [h0, zero_sub, norm_neg] at this
        exact lt_irrefl _ this
    have hrou := rouche_logDeriv hr₁_pos Metric.isOpen_ball
      (Metric.sphere_subset_closedBall.trans hclosed_sub) hfL_d hgL_d hrouche_ineq
    rw [integral_logDeriv_eq_zero hr₁_pos.le Metric.isOpen_ball hclosed_sub hfL_d hne] at hrou
    set p : ℂ := ((s : ℂ) - 1) / 4
    have hp_in : p ∈ Metric.ball (0 : ℂ) r₁ := by
      rw [Metric.mem_ball, dist_zero_right, show p = ((s : ℂ) - 1) / 4 from rfl,
        norm_div, Complex.norm_ofNat]; linarith
    have hg_log : EqOn (fun z => deriv gL z / gL z) (fun z => (z - p)⁻¹) (Metric.sphere (0 : ℂ) r₁) :=
      fun z hz => by
        have hdg : deriv gL z = 3 := by
          have hd : HasDerivAt gL 3 z :=
            (((hasDerivAt_id' z).const_mul (3 : ℂ)).sub_const ((3 / 4 : ℂ) * ((s : ℂ) - 1))).congr_deriv (by ring)
          exact hd.deriv
        have hzp : z - p ≠ 0 := by
          intro h0; rw [sub_eq_zero] at h0; rw [h0] at hz
          exact (ne_of_lt (Metric.mem_ball.mp hp_in)) (Metric.mem_sphere.mp hz)
        have hg_fac : gL z = 3 * (z - p) := by unfold gL p; ring
        dsimp only
        rw [hdg, hg_fac]
        field_simp [hzp]
    rw [circleIntegral.integral_congr hr₁_pos.le hg_log,
      circleIntegral.integral_sub_inv_of_mem_ball hp_in] at hrou
    exact two_pi_I_ne hrou.symm
  obtain ⟨z₀, hz₀_in, hz₀_zero⟩ := hex
  -- Uniqueness on `ball 0 r₁` by `eq_of_deriv_near`
  have huniq : ∀ z ∈ Metric.ball (0 : ℂ) r₁, fL z = 0 → z = z₀ := fun z hz hfz =>
    eq_of_deriv_near (convex_ball (0 : ℂ) r₁)
      (fun w hw => hfL_d.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw)))
      (A := 3) (δ := 1 / 16) (by rw [Complex.norm_ofNat]; norm_num) hderiv_near hz hz₀_in (hfz.trans hz₀_zero.symm)
  -- Reality by conjugation symmetry + uniqueness
  have hz₀_conj : conj z₀ = z₀ := by
    have hmem_c : conj z₀ ∈ Metric.ball (0 : ℂ) r₁ := by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_conj, ← dist_zero_right, ← Metric.mem_ball]
    have hf_c : fL (conj z₀) = 0 := by
      change f_schur (conj z₀) (s : ℂ) = 0
      rw [f_schur_conj hr₀_le (Metric.ball_subset_ball (by linarith) hz₀_in) hs_r0
        (hpoly z₀ (Metric.ball_subset_ball (by linarith) hz₀_in) (s : ℂ) hs_r0).1
        (hpoly (conj z₀) (Metric.ball_subset_ball (by linarith) hmem_c) (s : ℂ) hs_r0).1,
        show f_schur z₀ (s : ℂ) = 0 from hz₀_zero, map_zero]
    exact huniq (conj z₀) hmem_c hf_c
  have hz₀_im : z₀.im = 0 := by
    have := congrArg Complex.im hz₀_conj
    simp only [Complex.conj_im] at this; linarith
  set k₁ : ℝ := z₀.re
  have hz₀_eq : z₀ = (k₁ : ℂ) := Complex.ext rfl (by simpa using hz₀_im)
  -- Quantitative bound `|k₁ - (s - 1)/4| ≤ (M2 / 3) * (s - 1)^2` and positivity `0 < k₁`
  have hz₀_norm : ‖z₀‖ < r₁ := by rwa [Metric.mem_ball, dist_zero_right] at hz₀_in
  have hrem_z0 : ‖3 * z₀ - (3 / 4 : ℂ) * ((s : ℂ) - 1)‖ ≤ M2 * (max ‖z₀‖ (s - 1)) ^ 2 := by
    have h := hrem2d z₀ (by linarith) (s : ℂ) (by linarith)
    rw [show f_schur z₀ (s : ℂ) = 0 from hz₀_zero, zero_sub, norm_neg, hs_norm] at h
    exact h
  have hz₀_le_s : ‖z₀‖ ≤ s - 1 := by
    by_contra hlt
    push Not at hlt
    have hmax : max ‖z₀‖ (s - 1) = ‖z₀‖ := max_eq_left hlt.le
    rw [hmax] at hrem_z0
    have htri : 3 * ‖z₀‖ ≤ ‖3 * z₀ - (3 / 4 : ℂ) * ((s : ℂ) - 1)‖ + (3 / 4) * (s - 1) := by
      have h1 : ‖(3 : ℂ) * z₀‖ ≤ ‖3 * z₀ - (3 / 4 : ℂ) * ((s : ℂ) - 1)‖ + ‖(3 / 4 : ℂ) * ((s : ℂ) - 1)‖ := by
        calc ‖(3 : ℂ) * z₀‖ = ‖(3 * z₀ - (3 / 4 : ℂ) * ((s : ℂ) - 1)) + (3 / 4 : ℂ) * ((s : ℂ) - 1)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add_le _ _
      rw [norm_mul, Complex.norm_ofNat, norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
        hs_norm] at h1
      exact h1
    have hM2z : M2 * ‖z₀‖ ^ 2 ≤ (1 / 64) * ‖z₀‖ := by nlinarith [norm_nonneg z₀]
    linarith
  have hasy_s : |k₁ - (s - 1) / 4| ≤ (M2 / 3) * (s - 1) ^ 2 := by
    have hmax : max ‖z₀‖ (s - 1) = s - 1 := max_eq_right hz₀_le_s
    rw [hmax, hz₀_eq] at hrem_z0
    have hrew : (3 : ℂ) * (k₁ : ℂ) - (3 / 4 : ℂ) * ((s : ℂ) - 1) =
        ((3 * (k₁ - (s - 1) / 4) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at hrem_z0
    linarith
  have hasy_L : |k₁ - (s - 1) / 4| ≤ (M2 / 3) * (L - 1) ^ 2 := by
    have hsq : (s - 1) ^ 2 ≤ (L - 1) ^ 2 := pow_le_pow_left₀ (by linarith) hs_sub_le 2
    exact hasy_s.trans (mul_le_mul_of_nonneg_left hsq (by positivity))
  have hk₁_pos : 0 < k₁ := by
    have hsmall : (M2 / 3) * (s - 1) ≤ 1 / 8 := by
      have h1 : s - 1 ≤ 3 / (8 * (M2 + 1)) := le_of_lt (lt_of_lt_of_le hs_sub_lt (min_le_right _ _))
      have h2 : (M2 + 1) * (s - 1) ≤ 3 / 8 := by
        have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ M2 + 1)
        have heq : (M2 + 1) * (3 / (8 * (M2 + 1))) = 3 / 8 := by field_simp
        linarith
      nlinarith
    have h2 : |k₁ - (s - 1) / 4| ≤ (s - 1) / 8 := by
      have : (M2 / 3) * (s - 1) ^ 2 = ((M2 / 3) * (s - 1)) * (s - 1) := by ring
      rw [this] at hasy_s
      nlinarith
    have := (abs_le.mp h2).1
    linarith
  have hk₁_lt : k₁ < r₁ := by
    rw [hz₀_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk₁_pos] at hz₀_norm
    exact hz₀_norm
  have hderiv_ne : deriv fL (k₁ : ℂ) ≠ 0 := by
    intro h0
    have h1 := hderiv_near (k₁ : ℂ) (by rwa [← hz₀_eq])
    rw [h0, zero_sub, norm_neg, Complex.norm_ofNat] at h1
    norm_num at h1
  refine ⟨k₁, hk₁_pos, hk₁_lt, by rwa [← hz₀_eq], hderiv_ne, fun z hz hfz => ?_, hasy_L⟩
  rw [← hz₀_eq]; exact huniq z hz hfz

/-! ### Section 2: Algebraic Simplicity of `Ω₁(L) = k₁(L)²` via Rank-1 Riesz Projection -/

/-- **Algebraic simplicity at `Ω₁ = k₁²`**: given a simple root `k₁ ∈ (0, r₁)` of `f_schur · (√L)`
that is unique in `ball 0 r₁`, the Riesz projection `Π = rieszP (innerRes L) Ω₁ ρ` about `Ω₁`
is an idempotent rank-1 projection commuting with `𝓛_L`, the geometric eigenspace is 1D, and
there is no Jordan chain of length 2. -/
theorem algebraic_simplicity_at_root {r₁ L k₁ : ℝ} (hL : 0 < L) (h2r₁ : 2 * r₁ ≤ deltaS)
    (hs : (Real.sqrt L : ℂ) ∈ Metric.ball (1 : ℂ) deltaS)
    (hB : ∀ k ∈ Metric.ball (0 : ℂ) (2 * r₁),
      IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k (Real.sqrt L : ℂ))))
    (hk₁_pos : 0 < k₁) (hk₁_lt : k₁ < r₁)
    (hf0 : f_schur (k₁ : ℂ) (Real.sqrt L : ℂ) = 0)
    (hf' : deriv (fun z => f_schur z (Real.sqrt L : ℂ)) (k₁ : ℂ) ≠ 0)
    (huniq : ∀ z ∈ Metric.ball (0 : ℂ) r₁, f_schur z (Real.sqrt L : ℂ) = 0 → z = (k₁ : ℂ)) :
    let Ω₁ : ℝ := k₁ ^ 2
    IsInnerEigenvalue L (Ω₁ : ℂ) ∧
    (∃ ρ : ℝ, 0 < ρ ∧
      Metric.closedBall (Ω₁ : ℂ) ρ ⊆ slitPlane ∧
      Metric.closedBall (Ω₁ : ℂ) ρ \ {(Ω₁ : ℂ)} ⊆ slitPlane ∩ nonEig (innerLin L) ∧
      rieszP (innerRes L) (Ω₁ : ℂ) ρ * rieszP (innerRes L) (Ω₁ : ℂ) ρ =
        rieszP (innerRes L) (Ω₁ : ℂ) ρ ∧
      Module.finrank ℂ (LinearMap.range (rieszP (innerRes L) (Ω₁ : ℂ) ρ :
        (L2R × L2R) →ₗ[ℂ] (L2R × L2R))) = 1 ∧
      (∀ u : H2Domain.prod H2Domain, ∃ h : rieszP (innerRes L) (Ω₁ : ℂ) ρ u ∈ H2Domain.prod H2Domain,
        innerLin L ⟨rieszP (innerRes L) (Ω₁ : ℂ) ρ u, h⟩ = rieszP (innerRes L) (Ω₁ : ℂ) ρ (innerLin L u))) ∧
    (∃ u₀ : H2Domain.prod H2Domain, (u₀ : L2R × L2R) ≠ 0 ∧
      innerLin L u₀ = (Ω₁ : ℂ) • (u₀ : L2R × L2R) ∧
      (∀ u : H2Domain.prod H2Domain, innerLin L u = (Ω₁ : ℂ) • (u : L2R × L2R) →
        ∃ c : ℂ, u = c • u₀) ∧
      (∀ w u : H2Domain.prod H2Domain, innerLin L u = (Ω₁ : ℂ) • (u : L2R × L2R) →
        innerLin L w - (Ω₁ : ℂ) • (w : L2R × L2R) = (u : L2R × L2R) →
        innerLin L w = (Ω₁ : ℂ) • (w : L2R × L2R))) := by
  intro Ω₁
  have hΩ₁_pos : 0 < Ω₁ := sq_pos_of_pos hk₁_pos
  have hΩ₁_slit : (Ω₁ : ℂ) ∈ slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by exact_mod_cast hΩ₁_pos))
  have hΩ₁_sq : (Ω₁ : ℂ) = (k₁ : ℂ) ^ 2 := by unfold Ω₁; push_cast; rfl
  have hk₁_re : 0 < ((k₁ : ℂ)).re := by simpa using hk₁_pos
  have hk₁_ball : (k₁ : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk₁_pos]
    exact hk₁_lt
  have hk₁_deltaS : (k₁ : ℂ) ∈ Metric.ball (0 : ℂ) deltaS :=
    Metric.ball_subset_ball (by linarith) hk₁_ball
  -- Step 1: `Ω₁` is an eigenvalue of `𝓛_L`
  have heig : IsInnerEigenvalue L (Ω₁ : ℂ) := by
    rw [hΩ₁_sq, isInnerEigenvalue_iff_not_isUnit_S_raw hL hk₁_re, ← S_ext_eq_S_raw hk₁_deltaS hk₁_re hL hs]
    rw [schur_isUnit_iff eL_inner_self (hB (k₁ : ℂ) (Metric.ball_subset_ball (by linarith) hk₁_ball))]
    exact not_not.mpr hf0
  -- Step 2: Choose open disc `V = ball Ω₁ (2 * ρ) ⊆ slitPlane` mapped by `slitSqrt` into `ball 0 r₁`
  have hsqrt_cont : ContinuousAt slitSqrt (Ω₁ : ℂ) :=
    continuousOn_slitSqrt.continuousAt (Complex.isOpen_slitPlane.mem_nhds hΩ₁_slit)
  have hsqrt_at : slitSqrt (Ω₁ : ℂ) = (k₁ : ℂ) := by rw [hΩ₁_sq, slitSqrt_sq_cancel hk₁_re]
  have hmem_pre : slitSqrt ⁻¹' Metric.ball (0 : ℂ) r₁ ∈ 𝓝 (Ω₁ : ℂ) :=
    hsqrt_cont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rwa [hsqrt_at]))
  have hinter : slitPlane ∩ slitSqrt ⁻¹' Metric.ball (0 : ℂ) r₁ ∈ 𝓝 (Ω₁ : ℂ) :=
    Filter.inter_mem (Complex.isOpen_slitPlane.mem_nhds hΩ₁_slit) hmem_pre
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hinter
  set ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ_pos
  set V : Set ℂ := Metric.ball (Ω₁ : ℂ) δ
  have hV_open : IsOpen V := Metric.isOpen_ball
  have hcV : Metric.closedBall (Ω₁ : ℂ) ρ ⊆ V := Metric.closedBall_subset_ball (by unfold ρ; linarith)
  have hV_slit : V ⊆ slitPlane := fun z hz => (hδ_sub hz).1
  have hV_sqrt : ∀ z ∈ V, slitSqrt z ∈ Metric.ball (0 : ℂ) r₁ := fun z hz => (hδ_sub hz).2
  have hS_agree : ∀ z ∈ V, S_raw_Omega z L = S_ext (slitSqrt z) (Real.sqrt L : ℂ) := fun z hz => by
    have hz_s : z ∈ slitPlane := hV_slit hz
    have hsq := slitSqrt_sq hz_s
    have hre := slitSqrt_re_pos hz_s
    have hball : slitSqrt z ∈ Metric.ball (0 : ℂ) deltaS :=
      Metric.ball_subset_ball (by linarith) (hV_sqrt z hz)
    have hraw := S_ext_eq_S_raw hball hre hL hs
    unfold S_raw at hraw
    rw [hsq] at hraw
    exact hraw.symm
  have hB_V : ∀ z ∈ V, IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L)) := fun z hz => by
    rw [hS_agree z hz]
    exact hB (slitSqrt z) (Metric.ball_subset_ball (by linarith) (hV_sqrt z hz))
  have hs_V_eq : ∀ z ∈ V, schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L) =
      f_schur (slitSqrt z) (Real.sqrt L : ℂ) := fun z hz => by
    rw [hS_agree z hz]; rfl
  have hs0 : schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega (Ω₁ : ℂ) L) = 0 := by
    rw [hs_V_eq (Ω₁ : ℂ) (Metric.mem_ball_self hδ_pos), hsqrt_at]; exact hf0
  have hsne : ∀ z ∈ Metric.closedBall (Ω₁ : ℂ) ρ, z ≠ (Ω₁ : ℂ) →
      schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L) ≠ 0 := fun z hz hne h0 => by
    have hzV : z ∈ V := hcV hz
    rw [hs_V_eq z hzV] at h0
    have hsq_eq : slitSqrt z = (k₁ : ℂ) := huniq (slitSqrt z) (hV_sqrt z hzV) h0
    have hz_eq : z = (Ω₁ : ℂ) := by
      rw [← slitSqrt_sq (hV_slit hzV), hsq_eq, ← hΩ₁_sq]
    exact hne hz_eq
  have hs' : deriv (fun z => schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L)) (Ω₁ : ℂ) ≠ 0 := by
    have hfk_d : DifferentiableAt ℂ (fun k => f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ) :=
      (f_schur_differentiableOn_k (r₀ := 2 * r₁) h2r₁ hs hB).differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hk₁_ball))
    have hcomp : HasDerivAt (fun z => f_schur (slitSqrt z) (Real.sqrt L : ℂ))
        (deriv (fun k => f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ) * (1 / (2 * (k₁ : ℂ)))) (Ω₁ : ℂ) := by
      have h1 : HasDerivAt (fun k => f_schur k (Real.sqrt L : ℂ))
          (deriv (fun k => f_schur k (Real.sqrt L : ℂ)) (k₁ : ℂ)) (slitSqrt (Ω₁ : ℂ)) := by
        rw [hsqrt_at]; exact hfk_d.hasDerivAt
      have h2 : HasDerivAt slitSqrt (1 / (2 * (k₁ : ℂ))) (Ω₁ : ℂ) := by
        have := hasDerivAt_slitSqrt hΩ₁_slit; rwa [hsqrt_at] at this
      exact h1.comp (Ω₁ : ℂ) h2
    have hloc : (fun z => schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L)) =ᶠ[𝓝 (Ω₁ : ℂ)]
        fun z => f_schur (slitSqrt z) (Real.sqrt L : ℂ) :=
      Filter.Eventually.mono (hV_open.mem_nhds (Metric.mem_ball_self hδ_pos)) hs_V_eq
    rw [(hcomp.congr_of_eventuallyEq hloc).deriv]
    refine mul_ne_zero hf' ?_
    have hk1ne : (k₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk₁_pos.ne'
    exact one_div_ne_zero (mul_ne_zero two_ne_zero hk1ne)
  -- Step 3: Punctured closed ball lies in `U = slitPlane ∩ nonEig (innerLin L)`
  set U : Set ℂ := slitPlane ∩ nonEig (innerLin L)
  have hpunct : Metric.closedBall (Ω₁ : ℂ) ρ \ {(Ω₁ : ℂ)} ⊆ U := fun z hz => by
    have hzV : z ∈ V := hcV hz.1
    have hsz : schurS eL ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L) ≠ 0 := hsne z hz.1 hz.2
    have hUnit : IsUnit ((1 : L2R →L[ℂ] L2R) - S_raw_Omega z L) :=
      (schur_isUnit_iff eL_inner_self (hB_V z hzV)).mpr hsz
    exact (mem_slitPlane_inter_nonEig_iff hL).mpr ⟨hV_slit hzV, hUnit⟩
  have hSU : Metric.sphere (Ω₁ : ℂ) ρ ⊆ U := fun z hz => hpunct ⟨Metric.sphere_subset_closedBall hz, by
    intro h0; rw [Set.mem_singleton_iff] at h0; rw [h0, Metric.mem_sphere, dist_self] at hz; linarith⟩
  have hRes := innerRes_isResolventOn hL
  have hU_open : IsOpen U := isOpen_slitPlane_inter_nonEig hL
  have hRd : DifferentiableOn ℂ (innerRes L) U := innerRes_differentiableOn hL
  have hRc : ContinuousOn (innerRes L) (Metric.sphere (Ω₁ : ℂ) ρ) := hRd.continuousOn.mono hSU
  -- Step 4: Apply `rieszP_rank_one_of_schur`!
  have hrank := rieszP_rank_one_of_schur hRes hRc hSU eL_inner_self
    (S := fun z => S_raw_Omega z L) (𝓐 := innerResD L) (𝔅 := innerResA L) (ℭ := innerResB L)
    hV_open hcV ((S_raw_Omega_differentiableOn hL).mono hV_slit)
    ((innerResD_differentiableOn hL).mono hV_slit)
    ((innerResA_differentiableOn hL).mono hV_slit)
    ((innerResB_differentiableOn hL).mono hV_slit)
    hB_V (Metric.mem_ball_self hρ_pos) hs0 hs' hsne (fun _ _ => rfl)
  obtain ⟨u₀, hu₀_ne, hu₀_eig⟩ := heig
  have hfin1 : Module.finrank ℂ (LinearMap.range (rieszP (innerRes L) (Ω₁ : ℂ) ρ :
      (L2R × L2R) →ₗ[ℂ] (L2R × L2R))) = 1 :=
    hrank.2 ⟨u₀, hu₀_ne, hu₀_eig⟩
  have hidem : rieszP (innerRes L) (Ω₁ : ℂ) ρ * rieszP (innerRes L) (Ω₁ : ℂ) ρ =
      rieszP (innerRes L) (Ω₁ : ℂ) ρ :=
    rieszP_idem hRes hU_open hRd hρ_pos hSU
  have hcomm : ∀ u : H2Domain.prod H2Domain,
      ∃ h : rieszP (innerRes L) (Ω₁ : ℂ) ρ u ∈ H2Domain.prod H2Domain,
        innerLin L ⟨rieszP (innerRes L) (Ω₁ : ℂ) ρ u, h⟩ =
          rieszP (innerRes L) (Ω₁ : ℂ) ρ (innerLin L u) := fun u =>
    rieszP_T_comm hRes hρ_pos.le hSU hRc u
  -- Step 5: Deduce `range P_riesz = ℂ • u₀`, 1D geometric eigenspace, and no Jordan chain of length 2
  set P_riesz := rieszP (innerRes L) (Ω₁ : ℂ) ρ
  have hPu₀ : P_riesz (u₀ : L2R × L2R) = (u₀ : L2R × L2R) :=
    rieszP_eigen_in hRes hρ_pos.le hSU hRc u₀ hu₀_eig (by simpa using hρ_pos)
  have hrange_eq : LinearMap.range (P_riesz : (L2R × L2R) →ₗ[ℂ] (L2R × L2R)) =
      Submodule.span ℂ {(u₀ : L2R × L2R)} := by
    have hle : Submodule.span ℂ {(u₀ : L2R × L2R)} ≤ LinearMap.range (P_riesz : (L2R × L2R) →ₗ[ℂ] (L2R × L2R)) := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨(u₀ : L2R × L2R), hPu₀⟩
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ {(u₀ : L2R × L2R)}) = 1 :=
      finrank_span_singleton hu₀_ne
    have : FiniteDimensional ℂ (LinearMap.range (P_riesz : (L2R × L2R) →ₗ[ℂ] (L2R × L2R))) :=
      Module.finite_of_finrank_pos (by omega)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_span, hfin1])).symm
  refine ⟨⟨u₀, hu₀_ne, hu₀_eig⟩, ⟨ρ, hρ_pos, hcV.trans hV_slit, hpunct, hidem, hfin1, hcomm⟩,
    ⟨u₀, hu₀_ne, hu₀_eig, ?_, ?_⟩⟩
  · -- 1D geometric eigenspace
    intro u hu
    have hPu : P_riesz (u : L2R × L2R) = (u : L2R × L2R) :=
      rieszP_eigen_in hRes hρ_pos.le hSU hRc u hu (by simpa using hρ_pos)
    have hmem : (u : L2R × L2R) ∈ Submodule.span ℂ {(u₀ : L2R × L2R)} := by
      rw [← hrange_eq]; exact ⟨(u : L2R × L2R), hPu⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, Subtype.ext hc.symm⟩
  · -- No Jordan chain of length 2
    intro w u hu hwu
    have hPu : P_riesz (u : L2R × L2R) = (u : L2R × L2R) :=
      rieszP_eigen_in hRes hρ_pos.le hSU hRc u hu (by simpa using hρ_pos)
    obtain ⟨hmem_w, hcomm_w⟩ := hcomm w
    have hPw_span : P_riesz (w : L2R × L2R) ∈ Submodule.span ℂ {(u₀ : L2R × L2R)} := by
      rw [← hrange_eq]; exact ⟨(w : L2R × L2R), rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hPw_span
    have hsub_eq : (⟨P_riesz (w : L2R × L2R), hmem_w⟩ : H2Domain.prod H2Domain) = c • u₀ :=
      Subtype.ext hc.symm
    have hP_eq : P_riesz (innerLin L w - (Ω₁ : ℂ) • (w : L2R × L2R)) = 0 := by
      rw [map_sub, map_smul, ← hcomm_w, hsub_eq, map_smul, hu₀_eig, smul_comm c (Ω₁ : ℂ), ← hc,
        sub_self]
    rw [hwu, hPu] at hP_eq
    rw [hP_eq] at hwu
    exact sub_eq_zero.mp hwu

/-! ### Section 3: Global Exclusion of Eigenvalues in `{Re Ω ≥ 0}` -/

/-! #### 3a. A priori bound `‖Ω‖ < 2` for `L ≥ 1`, `Re Ω ≥ 0` -/

/-- For `L ≥ 1`, any eigenvalue `Ω` of `𝓛_L` with `Re Ω ≥ 0` satisfies `‖Ω‖ < 2` (paper lines
5088–5097). -/
theorem eigenvalue_norm_lt_two {L : ℝ} (hL : 1 ≤ L) {Ω : ℂ} (hre : 0 ≤ Ω.re)
    (heig : IsInnerEigenvalue L Ω) : ‖Ω‖ < 2 := by
  rcases heig with ⟨⟨⟨φ, ψ⟩, ⟨hφ, hψ⟩⟩, hne, heq⟩
  have hL0 : 0 < L := by linarith
  have h1 : ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ) = Ω • φ :=
    congrArg Prod.fst heq
  have h2 : d2Op ⟨ψ, hψ⟩ + qMult φ + vMult ψ = Ω • ψ :=
    congrArg Prod.snd heq
  set R2 : L2R := qMult φ + vMult ψ with hR2
  set R1 : L2R := (-((L⁻¹ : ℝ) : ℂ)) • R2 with hR1
  have h1' : Ω • φ = ((L⁻¹ : ℝ) : ℂ) • d2Op ⟨φ, hφ⟩ + R1 := by
    rw [← h1, hR1, hR2, smul_sub, smul_sub, neg_smul, smul_add]
    abel
  have h2' : Ω • ψ = d2Op ⟨ψ, hψ⟩ + R2 := by
    rw [← h2, hR2]
    abel
  -- Pair with `(φ, ψ)` and apply `inner_self_d2Op`
  have hip1 : ⟪φ, Ω • φ⟫_ℂ = ((L⁻¹ : ℝ) : ℂ) * (-((‖h2DerivLp ⟨φ, hφ⟩‖ ^ 2 : ℝ) : ℂ)) + ⟪φ, R1⟫_ℂ := by
    rw [h1', inner_add_right, inner_smul_right,
      show ⟪φ, d2Op ⟨φ, hφ⟩⟫_ℂ = -((‖h2DerivLp ⟨φ, hφ⟩‖ ^ 2 : ℝ) : ℂ) from inner_self_d2Op ⟨φ, hφ⟩]
  have hip2 : ⟪ψ, Ω • ψ⟫_ℂ = -((‖h2DerivLp ⟨ψ, hψ⟩‖ ^ 2 : ℝ) : ℂ) + ⟪ψ, R2⟫_ℂ := by
    rw [h2', inner_add_right,
      show ⟪ψ, d2Op ⟨ψ, hψ⟩⟫_ℂ = -((‖h2DerivLp ⟨ψ, hψ⟩‖ ^ 2 : ℝ) : ℂ) from inner_self_d2Op ⟨ψ, hψ⟩]
  set N : ℝ := ‖φ‖ ^ 2 + ‖ψ‖ ^ 2
  set D : ℝ := L⁻¹ * ‖h2DerivLp ⟨φ, hφ⟩‖ ^ 2 + ‖h2DerivLp ⟨ψ, hψ⟩‖ ^ 2
  have hD_nn : 0 ≤ D := by positivity
  have hne' : (φ, ψ) ≠ (0, 0) := hne
  have hN_pos : 0 < N := by
    by_contra hle
    push Not at hle
    have hφ0 : ‖φ‖ = 0 := by nlinarith [sq_nonneg ‖φ‖, sq_nonneg ‖ψ‖]
    have hψ0 : ‖ψ‖ = 0 := by nlinarith [sq_nonneg ‖φ‖, sq_nonneg ‖ψ‖]
    exact hne' (Prod.ext (norm_eq_zero.mp hφ0) (norm_eq_zero.mp hψ0))
  have hsum : Ω * (N : ℂ) = -(D : ℂ) + (⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ) := by
    have hL1 : ⟪φ, Ω • φ⟫_ℂ = Ω * ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hL2 : ⟪ψ, Ω • ψ⟫_ℂ = Ω * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hadd := congrArg₂ (· + ·) (hL1.symm.trans hip1) (hL2.symm.trans hip2)
    simp only [N, D]
    push_cast at hadd ⊢
    linear_combination hadd
  -- Pointwise reaction bound on `R1` and `R2`
  set CR2 : ℝ := (1 + L⁻¹ ^ 2) * (1 / 4 + 1 / (4 * Real.exp 1 ^ 2))
  have hCR2_lt : CR2 < 1 := (reaction_bound hL 0 0 0).2
  have hCR2_nn : 0 ≤ CR2 := by positivity
  have hR_ae : ∀ᵐ x ∂volume, ‖(R1 : ℝ → ℂ) x‖ ^ 2 + ‖(R2 : ℝ → ℂ) x‖ ^ 2 ≤
      CR2 * (‖(φ : ℝ → ℂ) x‖ ^ 2 + ‖(ψ : ℝ → ℂ) x‖ ^ 2) := by
    filter_upwards [Lp.coeFn_smul (-((L⁻¹ : ℝ) : ℂ)) R2,
      Lp.coeFn_add (qMult φ) (vMult ψ), qMult_ae φ, vMult_ae ψ] with x hsm hadd hq hv
    have hR2x : (R2 : ℝ → ℂ) x = (innerQ x : ℂ) * (φ : ℝ → ℂ) x + (thV x : ℂ) * (ψ : ℝ → ℂ) x := by
      rw [hR2, hadd, Pi.add_apply, hq, hv]
    have hR1x : (R1 : ℝ → ℂ) x = -((L⁻¹ : ℝ) : ℂ) * (R2 : ℝ → ℂ) x := by
      rw [hR1, hsm, Pi.smul_apply, smul_eq_mul]
    have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hre_R2 : ((R2 : ℝ → ℂ) x).re = innerQ x * ((φ : ℝ → ℂ) x).re + thV x * ((ψ : ℝ → ℂ) x).re := by
      rw [hR2x]; simp
    have him_R2 : ((R2 : ℝ → ℂ) x).im = innerQ x * ((φ : ℝ → ℂ) x).im + thV x * ((ψ : ℝ → ℂ) x).im := by
      rw [hR2x]; simp
    have hre_R1 : ((R1 : ℝ → ℂ) x).re = -(innerQ x * ((φ : ℝ → ℂ) x).re + thV x * ((ψ : ℝ → ℂ) x).re) / L := by
      rw [hR1x, Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, sub_zero, hre_R2, div_eq_inv_mul]; ring
    have him_R1 : ((R1 : ℝ → ℂ) x).im = -(innerQ x * ((φ : ℝ → ℂ) x).im + thV x * ((ψ : ℝ → ℂ) x).im) / L := by
      rw [hR1x, Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
        neg_zero, zero_mul, add_zero, him_R2, div_eq_inv_mul]; ring
    have hbre := (reaction_bound hL x ((φ : ℝ → ℂ) x).re ((ψ : ℝ → ℂ) x).re).1
    have hbim := (reaction_bound hL x ((φ : ℝ → ℂ) x).im ((ψ : ℝ → ℂ) x).im).1
    rw [hnorm_sq, hnorm_sq, hnorm_sq, hnorm_sq, hre_R1, him_R1, hre_R2, him_R2]
    dsimp only [CR2]
    linarith
  have hR_norm_sq : ‖R1‖ ^ 2 + ‖R2‖ ^ 2 ≤ CR2 * N := by
    have hiR1 : Integrable (fun x => ‖(R1 : ℝ → ℂ) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable R1)).mp (Lp.memLp R1)
    have hiR2 : Integrable (fun x => ‖(R2 : ℝ → ℂ) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable R2)).mp (Lp.memLp R2)
    have hiφ : Integrable (fun x => ‖(φ : ℝ → ℂ) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable φ)).mp (Lp.memLp φ)
    have hiψ : Integrable (fun x => ‖(ψ : ℝ → ℂ) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp (Lp.memLp ψ)
    have hiL : Integrable (fun x => ‖(R1 : ℝ → ℂ) x‖ ^ 2 + ‖(R2 : ℝ → ℂ) x‖ ^ 2) volume :=
      hiR1.add hiR2
    have hiR : Integrable (fun x => CR2 * (‖(φ : ℝ → ℂ) x‖ ^ 2 + ‖(ψ : ℝ → ℂ) x‖ ^ 2)) volume :=
      (hiφ.add hiψ).const_mul CR2
    have hle := integral_mono_ae hiL hiR hR_ae
    rw [integral_add hiR1 hiR2, MeasureTheory.integral_const_mul, integral_add hiφ hiψ] at hle
    rw [l2_norm_sq_eq_integral R1, l2_norm_sq_eq_integral R2]
    dsimp only [N]
    rw [l2_norm_sq_eq_integral φ, l2_norm_sq_eq_integral ψ]
    exact hle
  -- Cauchy–Schwarz on `⟪φ, R1⟫ + ⟪ψ, R2⟫`
  have hinner_lt : ‖⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ‖ < N := by
    have htri : ‖⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ‖ ≤ ‖φ‖ * ‖R1‖ + ‖ψ‖ * ‖R2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm φ R1) (norm_inner_le_norm ψ R2))
    have hcs_sq : (‖φ‖ * ‖R1‖ + ‖ψ‖ * ‖R2‖) ^ 2 ≤ N * (‖R1‖ ^ 2 + ‖R2‖ ^ 2) := by
      dsimp only [N]
      nlinarith [sq_nonneg (‖φ‖ * ‖R2‖ - ‖ψ‖ * ‖R1‖)]
    have hlt_sq : (‖φ‖ * ‖R1‖ + ‖ψ‖ * ‖R2‖) ^ 2 < N ^ 2 := by
      have h1 : N * (‖R1‖ ^ 2 + ‖R2‖ ^ 2) ≤ N * (CR2 * N) :=
        mul_le_mul_of_nonneg_left hR_norm_sq hN_pos.le
      have h2 : CR2 * N < N := by nlinarith
      have h3 : N * (CR2 * N) < N * N := mul_lt_mul_of_pos_left h2 hN_pos
      nlinarith
    have hsum_lt : ‖φ‖ * ‖R1‖ + ‖ψ‖ * ‖R2‖ < N := by
      nlinarith [norm_nonneg φ, norm_nonneg R1, norm_nonneg ψ, norm_nonneg R2]
    linarith
  -- Deduce `Ω.re < 1` and `|Ω.im| < 1`, hence `‖Ω‖ < 2`
  have hre_eq : Ω.re * N = -D + (⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ).re := by
    have := congrArg Complex.re hsum
    simpa [Complex.mul_re] using this
  have him_eq : Ω.im * N = (⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ).im := by
    have := congrArg Complex.im hsum
    simpa [Complex.mul_im] using this
  have hre_lt : Ω.re < 1 := by
    have h1 : (⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ).re ≤ ‖⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ‖ :=
      (le_abs_self _).trans (Complex.abs_re_le_norm _)
    nlinarith only [hre_eq, hD_nn, hN_pos, hinner_lt, h1]
  have him_lt : |Ω.im| < 1 := by
    have h1 : |(⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ).im| ≤ ‖⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ‖ :=
      Complex.abs_im_le_norm _
    have h2 : |Ω.im| * N = |(⟪φ, R1⟫_ℂ + ⟪ψ, R2⟫_ℂ).im| := by
      rw [← him_eq, abs_mul, abs_of_pos hN_pos]
    nlinarith only [h2, hN_pos, hinner_lt, h1]
  have hsq : ‖Ω‖ ^ 2 < 2 ^ 2 := by
    have hnorm : ‖Ω‖ ^ 2 = Ω.re ^ 2 + Ω.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have him_sq : Ω.im ^ 2 < 1 := by
      rw [← sq_abs]; nlinarith only [him_lt, abs_nonneg Ω.im]
    nlinarith only [hnorm, hre, hre_lt, him_sq]
  nlinarith only [hsq, norm_nonneg Ω]

/-! #### 3b. Exclusion on `Complex.slitPlane` at `L = 1` via `scalar_form_nonneg` and `C¹_c` cutoffs -/

/-- Explicit `C¹` Hermite step function: `1` on `(-∞, 1]`, cubic Hermite on `[1, 2]`, `0` on `[2, ∞)`. -/
noncomputable def bump01 (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0

/-- Derivative of `bump01`. -/
noncomputable def bump01' (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t ≤ 2 then 6 * (2 - t) * (1 - t) else 0

lemma bump01_bounds (t : ℝ) : 0 ≤ bump01 t ∧ bump01 t ≤ 1 := by
  unfold bump01
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · constructor
    · have : 0 ≤ 2 * t - 1 := by linarith
      positivity
    · have : 1 - (2 - t) ^ 2 * (2 * t - 1) = (t - 1) ^ 2 * (5 - 2 * t) := by ring
      have h5 : 0 ≤ 5 - 2 * t := by linarith
      nlinarith [sq_nonneg (t - 1)]
  · exact ⟨le_rfl, zero_le_one⟩

lemma bump01'_abs_le (t : ℝ) : |bump01' t| ≤ 2 := by
  unfold bump01'
  split_ifs with h1 h2
  · norm_num
  · rw [abs_le]
    have h4 : 4 * (2 - t) * (t - 1) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 3)]
    have hnn : 0 ≤ (2 - t) * (t - 1) := mul_nonneg (by linarith) (by linarith)
    constructor <;> nlinarith
  · norm_num

lemma continuous_bump01' : Continuous bump01' := by
  unfold bump01'
  refine Continuous.if_le continuous_const
    (Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      fun t ht => by rw [ht]; ring)
    continuous_id continuous_const fun t ht => ?_
  rw [ht]
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  simp [h12]

lemma hasDerivAt_bump01 (t : ℝ) : HasDerivAt bump01 (bump01' t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hev : bump01 =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [gt_mem_nhds ht1] with s hs
      simp [bump01, hs.le]
    have h0 : bump01' t = 0 := by simp [bump01', ht1.le]
    rw [h0]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · -- At `t = 1`: `|bump01 s - 1| ≤ 3 * |s - 1|^2` for `|s - 1| < 1`
    have h0 : bump01' 1 = 0 := by simp [bump01']
    rw [h0, hasDerivAt_iff_isLittleO]
    refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (lt_min one_pos (show (0 : ℝ) < c / 3 by positivity))]
      with s hs
    have hdist : |s - 1| < min 1 (c / 3) := by simpa [Real.dist_eq] using hs
    have h1 : |s - 1| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
    have hc3 : |s - 1| < c / 3 := lt_of_lt_of_le hdist (min_le_right _ _)
    have hb1 : bump01 1 = 1 := by simp [bump01]
    rw [hb1, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hs1 : s ≤ 1
    · have hbs : bump01 s = 1 := by simp [bump01, hs1]
      rw [hbs, sub_self, abs_zero]
      exact mul_nonneg hc.le (abs_nonneg _)
    · push Not at hs1
      have hs2 : s ≤ 2 := by linarith [(abs_lt.mp h1).2]
      have hbs : bump01 s = (2 - s) ^ 2 * (2 * s - 1) := by
        unfold bump01; simp only [not_le.mpr hs1, hs2, ↓reduceIte]
      rw [hbs]
      have hfac : (2 - s) ^ 2 * (2 * s - 1) - 1 = -((s - 1) ^ 2 * (5 - 2 * s)) := by ring
      rw [hfac, abs_neg, abs_mul, abs_pow, abs_of_nonneg (by linarith : 0 ≤ 5 - 2 * s)]
      have h5 : 5 - 2 * s ≤ 3 := by linarith
      calc |s - 1| ^ 2 * (5 - 2 * s) ≤ |s - 1| ^ 2 * 3 :=
            mul_le_mul_of_nonneg_left h5 (sq_nonneg _)
        _ = (3 * |s - 1|) * |s - 1| := by ring
        _ ≤ c * |s - 1| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have hev : bump01 =ᶠ[𝓝 t] fun s => (2 - s) ^ 2 * (2 * s - 1) := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        unfold bump01
        simp only [not_le.mpr hs.1, hs.2.le, ↓reduceIte]
      have hd : HasDerivAt (fun s : ℝ => (2 - s) ^ 2 * (2 * s - 1)) (6 * (2 - t) * (1 - t)) t := by
        have hA : HasDerivAt (fun s : ℝ => (2 - s) ^ 2) (2 * (2 - t) ^ 1 * (-1)) t :=
          (((hasDerivAt_const t (2 : ℝ)).fun_sub (hasDerivAt_id' t)).pow 2).congr_deriv (by ring)
        have hB : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t :=
          (((hasDerivAt_id' t).const_mul 2).sub_const 1).congr_deriv (by ring)
        exact (hA.fun_mul hB).congr_deriv (by ring)
      have hb' : bump01' t = 6 * (2 - t) * (1 - t) := by
        unfold bump01'; simp only [not_le.mpr ht1, ht2.le, ↓reduceIte]
      rw [hb']
      exact hd.congr_of_eventuallyEq hev
    · -- At `t = 2`: `|bump01 s| ≤ 3 * |s - 2|^2` for `|s - 2| < 1`
      have h0 : bump01' 2 = 0 := by
        unfold bump01'
        simp only [show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl, ↓reduceIte]
        ring
      rw [h0, hasDerivAt_iff_isLittleO]
      refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
      filter_upwards [Metric.ball_mem_nhds (2 : ℝ) (lt_min one_pos (show (0 : ℝ) < c / 3 by positivity))]
        with s hs
      have hdist : |s - 2| < min 1 (c / 3) := by simpa [Real.dist_eq] using hs
      have h1 : |s - 2| < 1 := lt_of_lt_of_le hdist (min_le_left _ _)
      have hc3 : |s - 2| < c / 3 := lt_of_lt_of_le hdist (min_le_right _ _)
      have hb2 : bump01 2 = 0 := by
        unfold bump01
        simp only [show ¬((2 : ℝ) ≤ 1) by norm_num, le_rfl, ↓reduceIte]
        ring
      rw [hb2, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hs2 : 2 ≤ s
      · rcases eq_or_lt_of_le hs2 with rfl | hgt
        · rw [hb2, abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)
        · have hbs : bump01 s = 0 := by
            unfold bump01; simp only [show ¬(s ≤ 1) by linarith, not_le.mpr hgt, ↓reduceIte]
          rw [hbs, abs_zero]; exact mul_nonneg hc.le (abs_nonneg _)
      · push Not at hs2
        have hs1 : 1 < s := by linarith [(abs_lt.mp h1).1]
        have hbs : bump01 s = (2 - s) ^ 2 * (2 * s - 1) := by
          unfold bump01; simp only [not_le.mpr hs1, hs2.le, ↓reduceIte]
        rw [hbs, abs_mul, show (2 - s) ^ 2 = (s - 2) ^ 2 by ring, abs_pow,
          abs_of_nonneg (by linarith : 0 ≤ 2 * s - 1)]
        have h3 : 2 * s - 1 ≤ 3 := by linarith
        calc |s - 2| ^ 2 * (2 * s - 1) ≤ |s - 2| ^ 2 * 3 :=
              mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
          _ = (3 * |s - 2|) * |s - 2| := by ring
          _ ≤ c * |s - 2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    · have hev : bump01 =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [lt_mem_nhds ht2] with s hs
        unfold bump01
        simp only [show ¬(s ≤ 1) by linarith, not_le.mpr hs, ↓reduceIte]
      have h0 : bump01' t = 0 := by
        unfold bump01'; simp only [show ¬(t ≤ 1) by linarith, not_le.mpr ht2, ↓reduceIte]
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Smooth (`C¹`) compactly supported symmetric cutoff `χ_R(x) = bump01 (|x| / R)`. -/
noncomputable def cutoffC1 (R x : ℝ) : ℝ := bump01 (|x| / R)

/-- Derivative of `cutoffC1 R`. -/
noncomputable def cutoffC1' (R x : ℝ) : ℝ :=
  if 0 ≤ x then bump01' (x / R) / R else -(bump01' (-x / R) / R)

lemma cutoffC1_bounds (R x : ℝ) : 0 ≤ cutoffC1 R x ∧ cutoffC1 R x ≤ 1 :=
  bump01_bounds _

lemma cutoffC1'_abs_le {R : ℝ} (hR : 0 < R) (x : ℝ) : |cutoffC1' R x| ≤ 2 / R := by
  unfold cutoffC1'
  split_ifs
  · rw [abs_div, abs_of_pos hR]; exact div_le_div_of_nonneg_right (bump01'_abs_le _) hR.le
  · rw [abs_neg, abs_div, abs_of_pos hR]; exact div_le_div_of_nonneg_right (bump01'_abs_le _) hR.le

lemma continuous_cutoffC1' (R : ℝ) : Continuous (cutoffC1' R) := by
  unfold cutoffC1'
  refine Continuous.if_le
    ((continuous_bump01'.comp (continuous_id.div_const R)).div_const R)
    (((continuous_bump01'.comp (continuous_id.neg.div_const R)).div_const R).neg)
    continuous_const continuous_id fun x hx => ?_
  have hx0 : x = 0 := hx.symm
  rw [hx0, zero_div, neg_zero, zero_div]
  have hb0 : bump01' 0 = 0 := by unfold bump01'; norm_num
  rw [hb0, zero_div, neg_zero]

lemma hasDerivAt_cutoffC1 {R : ℝ} (hR : 0 < R) (x : ℝ) :
    HasDerivAt (cutoffC1 R) (cutoffC1' R x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hev : cutoffC1 R =ᶠ[𝓝 x] fun y => bump01 (-y / R) := by
      filter_upwards [gt_mem_nhds hx] with y hy
      simp [cutoffC1, abs_of_neg hy]
    have h1 : HasDerivAt (fun y : ℝ => -y / R) (-(1 / R)) x :=
      ((hasDerivAt_id' x).neg.div_const R).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y => bump01 (-y / R)) (-(bump01' (-x / R) / R)) x := by
      have hc := (hasDerivAt_bump01 (-x / R)).comp x h1
      exact hc.congr_deriv (by ring)
    have hc' : cutoffC1' R x = -(bump01' (-x / R) / R) := by
      unfold cutoffC1'; simp only [not_le.mpr hx, ↓reduceIte]
    rw [hc']
    exact h2.congr_of_eventuallyEq hev
  · have hev : cutoffC1 R =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hR) hR] with y hy
      unfold cutoffC1 bump01
      have habs : |y| / R ≤ 1 := by
        rw [div_le_one hR, abs_le]; exact ⟨hy.1.le, hy.2.le⟩
      simp only [habs, ↓reduceIte]
    have hc' : cutoffC1' R 0 = 0 := by
      unfold cutoffC1' bump01'; simp
    rw [hc']
    exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hev
  · have hev : cutoffC1 R =ᶠ[𝓝 x] fun y => bump01 (y / R) := by
      filter_upwards [lt_mem_nhds hx] with y hy
      simp [cutoffC1, abs_of_pos hy]
    have h1 : HasDerivAt (fun y : ℝ => y / R) (1 / R) x := (hasDerivAt_id' x).div_const R
    have h2 : HasDerivAt (fun y => bump01 (y / R)) (bump01' (x / R) / R) x := by
      have hc := (hasDerivAt_bump01 (x / R)).comp x h1
      exact hc.congr_deriv (by ring)
    have hc' : cutoffC1' R x = bump01' (x / R) / R := by
      unfold cutoffC1'; simp only [hx.le, ↓reduceIte]
    rw [hc']
    exact h2.congr_of_eventuallyEq hev

lemma hasCompactSupport_cutoffC1 {R : ℝ} (hR : 0 < R) : HasCompactSupport (cutoffC1 R) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -2 * R) (b := 2 * R))
    fun x hx => ?_
  by_contra hnot
  have hgt : 2 * R < |x| := by
    rw [Set.mem_Icc] at hnot
    push Not at hnot
    rcases le_or_gt (-2 * R) x with h1 | h1
    · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
    · rw [abs_of_neg (by linarith)]; linarith
  have h2 : 2 < |x| / R := (lt_div_iff₀ hR).mpr hgt
  have h0 : cutoffC1 R x = 0 := by
    unfold cutoffC1 bump01
    simp only [show ¬(|x| / R ≤ 1) by linarith, not_le.mpr h2, ↓reduceIte]
  exact hx h0

lemma abs_innerQ_mul_one_sub_theta_le (x : ℝ) : |innerQ x * (1 - innerTheta x)| ≤ 1 := by
  have heq : innerQ x * (1 - innerTheta x) = innerQ x - thV x := by unfold thV; ring
  rw [heq]
  have hq0 := innerQ_pos' x
  have hq1 := innerQ_le_half x
  have hV0 := thV_pos x
  have hV1 : thV x ≤ 1 / 2 := by
    have h1 := thV_le x
    have he : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : 1 / (2 * Real.exp 1) ≤ 1 / 2 :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Nonnegativity of the quadratic form `∫ (|ψ'|² + q(1-ϑ)|ψ|²)` on real `C¹` functions with
`f, f' ∈ L²(ℝ)`, proved from `scalar_form_nonneg` via `cutoffC1`. -/
lemma scalar_form_nonneg_real_L2 {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf'c : Continuous f')
    (hf2 : Integrable (fun x => f x ^ 2) volume)
    (hf'2 : Integrable (fun x => f' x ^ 2) volume) :
    0 ≤ ∫ x, (f' x ^ 2 + innerQ x * (1 - innerTheta x) * f x ^ 2) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  set q1 : ℝ → ℝ := fun x => innerQ x * (1 - innerTheta x)
  have hq1c : Continuous q1 := continuous_innerQ.mul (continuous_const.sub continuous_innerTheta)
  let F : ℕ → ℝ → ℝ := fun n x =>
    (cutoffC1' ((n : ℝ) + 1) x * f x + cutoffC1 ((n : ℝ) + 1) x * f' x) ^ 2 +
      q1 x * (cutoffC1 ((n : ℝ) + 1) x * f x) ^ 2
  have hF_nonneg : ∀ n : ℕ, 0 ≤ ∫ x, F n x := fun n => by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hprod_d : ∀ x, HasDerivAt (fun y => cutoffC1 ((n : ℝ) + 1) y * f y)
        (cutoffC1' ((n : ℝ) + 1) x * f x + cutoffC1 ((n : ℝ) + 1) x * f' x) x := fun x =>
      (hasDerivAt_cutoffC1 hR x).mul (hf x)
    have hprod_c : Continuous (fun x => cutoffC1' ((n : ℝ) + 1) x * f x +
        cutoffC1 ((n : ℝ) + 1) x * f' x) := by
      have hc1 : Continuous (cutoffC1 ((n : ℝ) + 1)) :=
        continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cutoffC1 hR x).continuousAt
      exact ((continuous_cutoffC1' _).mul hfc).add (hc1.mul hf'c)
    have hprod_supp : HasCompactSupport (fun x => cutoffC1 ((n : ℝ) + 1) x * f x) :=
      (hasCompactSupport_cutoffC1 hR).mul_right
    exact scalar_form_nonneg hprod_d hprod_c hprod_supp
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n => by
    have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hc1 : Continuous (cutoffC1 ((n : ℝ) + 1)) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_cutoffC1 hR x).continuousAt
    exact (((((continuous_cutoffC1' _).mul hfc).add (hc1.mul hf'c)).pow 2).add
      (hq1c.mul ((hc1.mul hfc).pow 2))).aestronglyMeasurable
  set bound : ℝ → ℝ := fun x => 9 * f x ^ 2 + 2 * f' x ^ 2
  have hbound_int : Integrable bound volume := (hf2.const_mul 9).add (hf'2.const_mul 2)
  have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := fun n =>
    Eventually.of_forall fun x => by
      have hR : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hR0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have hc := cutoffC1_bounds ((n : ℝ) + 1) x
      have hc' : |cutoffC1' ((n : ℝ) + 1) x| ≤ 2 := by
        calc |cutoffC1' ((n : ℝ) + 1) x| ≤ 2 / ((n : ℝ) + 1) := cutoffC1'_abs_le hR0 x
          _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hR
          _ = 2 := div_one 2
      have hc'_sq : cutoffC1' ((n : ℝ) + 1) x ^ 2 ≤ 4 := by
        rw [← sq_abs]; nlinarith [abs_nonneg (cutoffC1' ((n : ℝ) + 1) x)]
      have hc_sq : cutoffC1 ((n : ℝ) + 1) x ^ 2 ≤ 1 := by nlinarith
      have hq1 : |q1 x| ≤ 1 := abs_innerQ_mul_one_sub_theta_le x
      rw [Real.norm_eq_abs]
      calc |F n x|
          ≤ |(cutoffC1' ((n : ℝ) + 1) x * f x + cutoffC1 ((n : ℝ) + 1) x * f' x) ^ 2| +
            |q1 x * (cutoffC1 ((n : ℝ) + 1) x * f x) ^ 2| := abs_add_le _ _
        _ = (cutoffC1' ((n : ℝ) + 1) x * f x + cutoffC1 ((n : ℝ) + 1) x * f' x) ^ 2 +
            |q1 x| * (cutoffC1 ((n : ℝ) + 1) x ^ 2 * f x ^ 2) := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul,
              abs_of_nonneg (sq_nonneg (cutoffC1 ((n : ℝ) + 1) x * f x)), mul_pow]
        _ ≤ (2 * (cutoffC1' ((n : ℝ) + 1) x ^ 2 * f x ^ 2) +
              2 * (cutoffC1 ((n : ℝ) + 1) x ^ 2 * f' x ^ 2)) +
            1 * (1 * f x ^ 2) := by
            have h1 : (cutoffC1' ((n : ℝ) + 1) x * f x + cutoffC1 ((n : ℝ) + 1) x * f' x) ^ 2 ≤
                2 * (cutoffC1' ((n : ℝ) + 1) x ^ 2 * f x ^ 2) +
                2 * (cutoffC1 ((n : ℝ) + 1) x ^ 2 * f' x ^ 2) := by
              nlinarith [sq_nonneg (cutoffC1' ((n : ℝ) + 1) x * f x - cutoffC1 ((n : ℝ) + 1) x * f' x)]
            have h2 : |q1 x| * (cutoffC1 ((n : ℝ) + 1) x ^ 2 * f x ^ 2) ≤ 1 * (1 * f x ^ 2) :=
              mul_le_mul hq1 (mul_le_mul_of_nonneg_right hc_sq (sq_nonneg _))
                (by positivity) zero_le_one
            linarith
        _ ≤ (2 * (4 * f x ^ 2) + 2 * (1 * f' x ^ 2)) + 1 * (1 * f x ^ 2) := by
            have h3 := mul_le_mul_of_nonneg_right hc'_sq (sq_nonneg (f x))
            have h4 := mul_le_mul_of_nonneg_right hc_sq (sq_nonneg (f' x))
            linarith
        _ = bound x := by dsimp only [bound]; ring
  have hF_lim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => F n x) atTop
      (𝓝 (f' x ^ 2 + q1 x * f x ^ 2)) :=
    Eventually.of_forall fun x => by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |x|
      filter_upwards [eventually_ge_atTop N] with n hn
      have hgt : |x| < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      have hR0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv : |x| / ((n : ℝ) + 1) ≤ 1 := (div_le_one hR0).mpr hgt.le
      have hc1 : cutoffC1 ((n : ℝ) + 1) x = 1 := by
        unfold cutoffC1 bump01; simp only [hdiv, ↓reduceIte]
      have hc1' : cutoffC1' ((n : ℝ) + 1) x = 0 := by
        unfold cutoffC1'
        split_ifs with hx
        · have hx1 : x / ((n : ℝ) + 1) ≤ 1 := by
            rwa [abs_of_nonneg hx] at hdiv
          unfold bump01'; simp only [hx1, ↓reduceIte, zero_div]
        · push Not at hx
          have hx1 : -x / ((n : ℝ) + 1) ≤ 1 := by
            rwa [abs_of_neg hx] at hdiv
          unfold bump01'; simp only [hx1, ↓reduceIte, zero_div, neg_zero]
      simp only [F, hc1, hc1', zero_mul, one_mul, zero_add]
  have htend := tendsto_integral_of_dominated_convergence bound hF_meas hbound_int hF_bound hF_lim
  exact ge_of_tendsto htend (Eventually.of_forall hF_nonneg)

/-- Nonnegativity of `-∂² + q(1-ϑ)` on `H²(ℝ)`:
`0 ≤ ∫ (|u'|² + q(1-ϑ)|u|²)`. -/
theorem scalar_form_nonneg_H2 (u : H2Domain) :
    0 ≤ ∫ x, (‖h2Deriv u x‖ ^ 2 + innerQ x * (1 - innerTheta x) * ‖h2Rep u x‖ ^ 2) := by
  have hu := h2Rep_spec u
  have hu2 : Integrable (fun x => ‖h2Rep u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (h2Rep_memLp u).aestronglyMeasurable).mp (h2Rep_memLp u)
  have hu'2 : Integrable (fun x => ‖h2Deriv u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hu.2.1.aestronglyMeasurable).mp hu.2.1
  have hre_d : ∀ x, HasDerivAt (fun y => (h2Rep u y).re) ((h2Deriv u x).re) x := fun x =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hu.2.2.2.1 x)
  have him_d : ∀ x, HasDerivAt (fun y => (h2Rep u y).im) ((h2Deriv u x).im) x := fun x =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hu.2.2.2.1 x)
  have hre_c : Continuous (fun x => (h2Deriv u x).re) := Complex.continuous_re.comp (h2Deriv_continuous u)
  have him_c : Continuous (fun x => (h2Deriv u x).im) := Complex.continuous_im.comp (h2Deriv_continuous u)
  have hre2 : Integrable (fun x => (h2Rep u x).re ^ 2) volume :=
    hu2.mono' ((Complex.continuous_re.comp (h2Rep_continuous u)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have him2 : Integrable (fun x => (h2Rep u x).im ^ 2) volume :=
    hu2.mono' ((Complex.continuous_im.comp (h2Rep_continuous u)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
  have hre'2 : Integrable (fun x => (h2Deriv u x).re ^ 2) volume :=
    hu'2.mono' (hre_c.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2)
  have him'2 : Integrable (fun x => (h2Deriv u x).im ^ 2) volume :=
    hu'2.mono' (him_c.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2)
  have hnn_re := scalar_form_nonneg_real_L2 hre_d hre_c hre2 hre'2
  have hnn_im := scalar_form_nonneg_real_L2 him_d him_c him2 him'2
  have hq1c : Continuous (fun x => innerQ x * (1 - innerTheta x)) :=
    continuous_innerQ.mul (continuous_const.sub continuous_innerTheta)
  have hI_re : Integrable (fun x => (h2Deriv u x).re ^ 2 + innerQ x * (1 - innerTheta x) * (h2Rep u x).re ^ 2) volume := by
    refine hre'2.add (hre2.mono' (hq1c.mul ((Complex.continuous_re.comp (h2Rep_continuous u)).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h2Rep u x).re)]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_innerQ_mul_one_sub_theta_le x)
  have hI_im : Integrable (fun x => (h2Deriv u x).im ^ 2 + innerQ x * (1 - innerTheta x) * (h2Rep u x).im ^ 2) volume := by
    refine him'2.add (him2.mono' (hq1c.mul ((Complex.continuous_im.comp (h2Rep_continuous u)).pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (h2Rep u x).im)]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_innerQ_mul_one_sub_theta_le x)
  have hadd := integral_add hI_re hI_im
  have heq : (fun x => ((h2Deriv u x).re ^ 2 + innerQ x * (1 - innerTheta x) * (h2Rep u x).re ^ 2) +
        ((h2Deriv u x).im ^ 2 + innerQ x * (1 - innerTheta x) * (h2Rep u x).im ^ 2)) =
      fun x => ‖h2Deriv u x‖ ^ 2 + innerQ x * (1 - innerTheta x) * ‖h2Rep u x‖ ^ 2 := by
    funext x
    have h1 : ‖h2Deriv u x‖ ^ 2 = (h2Deriv u x).re ^ 2 + (h2Deriv u x).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have h2 : ‖h2Rep u x‖ ^ 2 = (h2Rep u x).re ^ 2 + (h2Rep u x).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, h2]; ring
  rw [heq] at hadd
  linarith

/-- At `L = 1`, `𝓛₁` has no eigenvalue in `Complex.slitPlane = ℂ \ (-∞, 0]` (paper lines 5071–5086). -/
theorem no_eigenvalue_L1_slitPlane {Ω : ℂ} (hΩ : Ω ∈ slitPlane) : ¬ IsInnerEigenvalue 1 Ω := by
  rintro ⟨⟨⟨φ, ψ⟩, ⟨hφ, hψ⟩⟩, hne, heq⟩
  have h1 : d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ = Ω • φ := by
    have h := congrArg Prod.fst heq
    change (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ) = Ω • φ at h
    simpa using h
  have h2 : d2Op ⟨ψ, hψ⟩ + qMult φ + vMult ψ = Ω • ψ := congrArg Prod.snd heq
  -- Add the two equations: `(Ω - ∂²)(φ + ψ) = 0`, so `φ + ψ = 0` via `GRes Ω`
  have hφψ_mem : φ + ψ ∈ H2Domain := H2Domain.add_mem hφ hψ
  have hsum : Ω • (φ + ψ) - d2Op ⟨φ + ψ, hφψ_mem⟩ = 0 := by
    have hd : d2Op ⟨φ + ψ, hφψ_mem⟩ = d2Op ⟨φ, hφ⟩ + d2Op ⟨ψ, hψ⟩ := by
      change d2Op (⟨φ, hφ⟩ + ⟨ψ, hψ⟩ : H2Domain) = _
      rw [map_add]
    rw [hd, smul_add]
    linear_combination (norm := module) (-1 : ℂ) • h1 + (-1 : ℂ) • h2
  have hφψ0 : φ + ψ = 0 := by
    have hl := GRes_isResolventOn.left Ω hΩ ⟨φ + ψ, hφψ_mem⟩
    rw [hsum, map_zero] at hl
    exact hl.symm
  have hφ_eq : φ = -ψ := eq_neg_of_add_eq_zero_left hφψ0
  have hne' : (φ, ψ) ≠ (0, 0) := hne
  have hψ_ne : ψ ≠ 0 := fun h0 => hne' (Prod.ext (by rw [hφ_eq, h0, neg_zero]) h0)
  have hψ_sq_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ_ne)
  -- Substitute `φ = -ψ` into the `ψ` equation and pair with `ψ`
  set uψ : H2Domain := ⟨ψ, hψ⟩
  have hψ_eq : Ω • ψ = d2Op uψ - qMult ψ + vMult ψ := by
    rw [← h2, hφ_eq, map_neg]; abel
  have hip : ⟪ψ, Ω • ψ⟫_ℂ = ⟪ψ, d2Op uψ⟫_ℂ - ⟪ψ, qMult ψ⟫_ℂ + ⟪ψ, vMult ψ⟫_ℂ := by
    rw [hψ_eq, inner_add_right, inner_sub_right]
  have hLHS : ⟪ψ, Ω • ψ⟫_ℂ = Ω * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have hd2_eq : ⟪ψ, d2Op uψ⟫_ℂ = -((∫ x, ‖h2Deriv uψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ψ = (uψ : L2R) from rfl, inner_self_d2Op uψ, l2_norm_sq_eq_integral (h2DerivLp uψ)]
    congr 2
    refine integral_congr_ae ?_
    filter_upwards [h2DerivLp_ae uψ] with x hx
    rw [hx]
  have hqv_eq : -⟪ψ, qMult ψ⟫_ℂ + ⟪ψ, vMult ψ⟫_ℂ =
      -((∫ x, innerQ x * (1 - innerTheta x) * ‖h2Rep uψ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [show -⟪ψ, qMult ψ⟫_ℂ + ⟪ψ, vMult ψ⟫_ℂ = -(⟪ψ, qMult ψ⟫_ℂ - ⟪ψ, vMult ψ⟫_ℂ) by ring,
      ← inner_sub_right, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(h2Rep_spec uψ).1, Lp.coeFn_sub (qMult ψ) (vMult ψ), qMult_ae ψ, vMult_ae ψ]
      with x hu hsub hq hv
    rw [hsub, Pi.sub_apply, hq, hv, hu, RCLike.inner_apply]
    have hconj : (starRingEnd ℂ) (h2Rep uψ x) * h2Rep uψ x = ((‖h2Rep uψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']; norm_cast
    have hqV : innerQ x * (1 - innerTheta x) = innerQ x - thV x := by unfold thV; ring
    rw [hqV]
    push_cast
    calc ((innerQ x : ℂ) * h2Rep uψ x - (thV x : ℂ) * h2Rep uψ x) * (starRingEnd ℂ) (h2Rep uψ x)
        = ((innerQ x : ℂ) - (thV x : ℂ)) * ((starRingEnd ℂ) (h2Rep uψ x) * h2Rep uψ x) := by ring
      _ = ((innerQ x : ℂ) - (thV x : ℂ)) * ((‖h2Rep uψ x‖ ^ 2 : ℝ) : ℂ) := by rw [hconj]
      _ = ((innerQ x : ℂ) - (thV x : ℂ)) * ((‖h2Rep uψ x‖ : ℂ) ^ 2) := by push_cast; rfl
  have hi1 : Integrable (fun x => ‖h2Deriv uψ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (h2Rep_spec uψ).2.1.aestronglyMeasurable).mp (h2Rep_spec uψ).2.1
  have hi2 : Integrable (fun x => innerQ x * (1 - innerTheta x) * ‖h2Rep uψ x‖ ^ 2) volume := by
    have hu2 : Integrable (fun x => ‖h2Rep uψ x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (h2Rep_memLp uψ).aestronglyMeasurable).mp (h2Rep_memLp uψ)
    have hq1c : Continuous (fun x => innerQ x * (1 - innerTheta x)) :=
      continuous_innerQ.mul (continuous_const.sub continuous_innerTheta)
    refine hu2.mono' (hq1c.mul ((h2Rep_continuous uψ).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h2Rep uψ x‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) (abs_innerQ_mul_one_sub_theta_le x)
  set E : ℝ := ∫ x, (‖h2Deriv uψ x‖ ^ 2 + innerQ x * (1 - innerTheta x) * ‖h2Rep uψ x‖ ^ 2)
  have hE_nn : 0 ≤ E := scalar_form_nonneg_H2 uψ
  have hΩE : Ω * ((‖ψ‖ ^ 2 : ℝ) : ℂ) = -(E : ℂ) := by
    have h1 : Ω * ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
        -((∫ x, ‖h2Deriv uψ x‖ ^ 2 : ℝ) : ℂ) +
        -((∫ x, innerQ x * (1 - innerTheta x) * ‖h2Rep uψ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hLHS, hip, hd2_eq]; linear_combination hqv_eq
    rw [h1, ← neg_add, ← Complex.ofReal_add, ← integral_add hi1 hi2]
  have hre_le : Ω.re ≤ 0 := by
    have h := congrArg Complex.re hΩE
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.neg_re] at h
    nlinarith
  have him_eq : Ω.im = 0 := by
    have h := congrArg Complex.im hΩE
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.neg_im, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hψ_sq_pos.ne'
  rw [Complex.mem_slitPlane_iff] at hΩ
  rcases hΩ with hpos | hne_im
  · linarith
  · exact hne_im him_eq

lemma isUnit_S_raw_Omega_L1 {Ω : ℂ} (hΩ : Ω ∈ slitPlane) :
    IsUnit ((1 : L2R →L[ℂ] L2R) - S_raw_Omega Ω 1) := by
  by_contra hnu
  exact no_eigenvalue_L1_slitPlane hΩ
    ((isInnerEigenvalue_iff_not_isUnit_S_raw_Omega one_pos hΩ).mpr hnu)

/-! #### 3c. Compact-annulus exclusion for `L` near `1` -/

/-- For any `r₁ > 0`, there exists `ε₂ > 0` such that `𝓛_L` has no eigenvalue in the compact
half-annulus `{Re Ω ≥ 0, r₁² ≤ |Ω| ≤ 2}` for all `L ∈ [1, 1 + ε₂]` (paper lines 5098–5107). -/
theorem exists_annulus_exclusion {r₁ : ℝ} (hr₁ : 0 < r₁) :
    ∃ ε₂ > 0, ∀ L ∈ Icc (1 : ℝ) (1 + ε₂), ∀ Ω : ℂ,
      0 ≤ Ω.re → r₁ ^ 2 ≤ ‖Ω‖ → ‖Ω‖ ≤ 2 → ¬ IsInnerEigenvalue L Ω := by
  set K : Set ℂ := {Ω : ℂ | 0 ≤ Ω.re ∧ r₁ ^ 2 ≤ ‖Ω‖ ∧ ‖Ω‖ ≤ 2}
  have hK_slit : ∀ Ω ∈ K, Ω ∈ slitPlane := fun Ω hΩ => by
    rw [Complex.mem_slitPlane_iff]
    by_cases hre : 0 < Ω.re
    · exact Or.inl hre
    · right
      intro him
      have hre0 : Ω.re = 0 := le_antisymm (not_lt.mp hre) hΩ.1
      have hΩ0 : Ω = 0 := Complex.ext hre0 him
      have := hΩ.2.1
      rw [hΩ0, norm_zero] at this
      nlinarith [sq_pos_of_pos hr₁]
  have hK_closed : IsClosed K := by
    have hK_eq : K = {Ω : ℂ | 0 ≤ Ω.re} ∩ ({Ω : ℂ | r₁ ^ 2 ≤ ‖Ω‖} ∩ {Ω : ℂ | ‖Ω‖ ≤ 2}) := rfl
    rw [hK_eq]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hK_sub : K ⊆ Metric.closedBall (0 : ℂ) 2 := fun Ω hΩ => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hΩ.2.2
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hK_closed hK_sub
  set W : Set (ℂ × ℝ) := (slitPlane ×ˢ Ioi 0) ∩
    (fun p : ℂ × ℝ => (1 : L2R →L[ℂ] L2R) - S_raw_Omega p.1 p.2) ⁻¹' {T | IsUnit T}
  have hW_open : IsOpen W :=
    (continuousOn_const.sub S_raw_Omega_continuousOn).isOpen_inter_preimage
      (Complex.isOpen_slitPlane.prod isOpen_Ioi) isOpen_isUnit_clm
  have hW_mem : ∀ Ω ∈ K, (Ω, (1 : ℝ)) ∈ W := fun Ω hΩ =>
    ⟨⟨hK_slit Ω hΩ, Set.mem_Ioi.mpr one_pos⟩, isUnit_S_raw_Omega_L1 (hK_slit Ω hΩ)⟩
  -- For each `Ω ∈ K`, choose `δ(Ω) > 0` with `ball (Ω, 1) (δ Ω) ⊆ W`
  have hδ_ex : ∀ Ω : ℂ, ∃ δ : ℝ, 0 < δ ∧ (Ω ∈ K → Metric.ball (Ω, (1 : ℝ)) δ ⊆ W) := fun Ω => by
    by_cases hΩ : Ω ∈ K
    · obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hW_open (Ω, (1 : ℝ)) (hW_mem Ω hΩ)
      exact ⟨δ, hδ, fun _ => hsub⟩
    · exact ⟨1, one_pos, fun h => absurd h hΩ⟩
  choose δ hδ_pos hδ_sub using hδ_ex
  -- Finite subcover of the compact set `K` by `ball Ω (δ Ω)`
  obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := hK_compact.elim_finite_subcover_image
    (c := fun Ω => Metric.ball Ω (δ Ω)) (fun _ _ => Metric.isOpen_ball)
    (fun Ω hΩ => Set.mem_biUnion hΩ (Metric.mem_ball_self (hδ_pos Ω)))
  set sf : Finset ℂ := hs_fin.toFinset
  by_cases hse : sf.Nonempty
  · set ε₂ : ℝ := (sf.inf' hse δ) / 2
    have hε₂_pos : 0 < ε₂ := by
      have : 0 < sf.inf' hse δ := (Finset.lt_inf'_iff hse).mpr fun Ω _ => hδ_pos Ω
      positivity
    refine ⟨ε₂, hε₂_pos, fun L hL Ω hre hlow hhigh => ?_⟩
    have hΩK : Ω ∈ K := ⟨hre, hlow, hhigh⟩
    obtain ⟨Ω₀, hΩ₀s, hΩ_ball⟩ := Set.mem_iUnion₂.mp (hs_cov hΩK)
    have hΩ₀K : Ω₀ ∈ K := hs_sub hΩ₀s
    have hΩ₀sf : Ω₀ ∈ sf := hs_fin.mem_toFinset.mpr hΩ₀s
    have hε₂_lt : ε₂ < δ Ω₀ := by
      have hle : sf.inf' hse δ ≤ δ Ω₀ := Finset.inf'_le δ hΩ₀sf
      have hpos := hδ_pos Ω₀
      dsimp only [ε₂]; linarith
    have hpair : (Ω, L) ∈ Metric.ball (Ω₀, (1 : ℝ)) (δ Ω₀) := by
      rw [Metric.mem_ball, Prod.dist_eq]
      refine max_lt (Metric.mem_ball.mp hΩ_ball) ?_
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hL.1])]
      linarith [hL.2]
    have hU : IsUnit ((1 : L2R →L[ℂ] L2R) - S_raw_Omega Ω L) := (hδ_sub Ω₀ hΩ₀K hpair).2
    have hL_pos : 0 < L := by linarith [hL.1]
    exact fun heig => (isInnerEigenvalue_iff_not_isUnit_S_raw_Omega hL_pos (hK_slit Ω hΩK)).mp heig hU
  · -- If `K` is empty (e.g. `r₁² > 2`), any `ε₂ = 1` works vacuously
    refine ⟨1, one_pos, fun _ _ Ω hre hlow hhigh => ?_⟩
    have hΩK : Ω ∈ K := ⟨hre, hlow, hhigh⟩
    obtain ⟨Ω₀, hΩ₀s, _⟩ := Set.mem_iUnion₂.mp (hs_cov hΩK)
    exact absurd ⟨Ω₀, hs_fin.mem_toFinset.mpr hΩ₀s⟩ hse

/-! #### 3d. Exclusion of `Ω = 0` for all `L > 0` via Wronskian and `zero_energy_not_L2` -/

/-- Any real `C²` solution of `f'' = q(1-ϑ) f` that is square-integrable on `(-∞, 0]` vanishes
identically (using `fundY1`, `fundY2`, `fund_wronskian`, and `zero_energy_not_L2`). -/
lemma real_zero_ode_eq_zero {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (innerQ x * (1 - innerTheta x) * f x) x)
    (hint : IntegrableOn (fun x => f x ^ 2) (Iic 0)) :
    ∀ x, f x = 0 := by
  let W1 : ℝ → ℝ := fun x => f x * fundY1' x - f' x * fundY1 x
  let W2 : ℝ → ℝ := fun x => f x * fundY2' x - f' x * fundY2 x
  have hW1_d : ∀ x, HasDerivAt W1 0 x := fun x =>
    (((hf x).mul (hasDerivAt_fundY1' x)).sub ((hf' x).mul (hasDerivAt_fundY1 x))).congr_deriv (by ring)
  have hW2_d : ∀ x, HasDerivAt W2 0 x := fun x =>
    (((hf x).mul (hasDerivAt_fundY2' x)).sub ((hf' x).mul (hasDerivAt_fundY2 x))).congr_deriv (by ring)
  have hW1_const : ∀ x, W1 x = W1 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hW1_d y).differentiableAt) (fun y => (hW1_d y).deriv) x 0
  have hW2_const : ∀ x, W2 x = W2 0 := fun x =>
    is_const_of_deriv_eq_zero (fun y => (hW2_d y).differentiableAt) (fun y => (hW2_d y).deriv) x 0
  have hf_comb : ∀ x, f x = (-W2 0) * absD x + (W1 0) * (absD x * fundI x) := fun x => by
    have h1 := hW1_const x
    have h2 := hW2_const x
    have hw := fund_wronskian x
    have hy1 : fundY1 x = -absD x := rfl
    have hy2 : fundY2 x = -absD x * fundI x := by unfold fundY2; rw [hy1]
    have hlin : W2 x * fundY1 x - W1 x * fundY2 x = f x := by
      dsimp only [W1, W2]
      calc (f x * fundY2' x - f' x * fundY2 x) * fundY1 x -
            (f x * fundY1' x - f' x * fundY1 x) * fundY2 x
          = f x * (fundY1 x * fundY2' x - fundY1' x * fundY2 x) := by ring
        _ = f x * 1 := by rw [hw]
        _ = f x := mul_one _
    rw [← hlin, h1, h2, hy1, hy2]
    ring
  have hint' : IntegrableOn (fun x => ((-W2 0) * absD x + (W1 0) * (absD x * fundI x)) ^ 2) (Iic 0) :=
    hint.congr_fun (fun x _ => by dsimp only; rw [hf_comb x]) measurableSet_Iic
  obtain ⟨hα, hβ⟩ := zero_energy_not_L2 hint'
  intro x
  rw [hf_comb x, hα, hβ]; ring

/-- For every `L > 0`, `Ω = 0` is not an eigenvalue of `𝓛_L` (paper lines 5109–5116). -/
theorem no_eigenvalue_zero {L : ℝ} (hL : 0 < L) : ¬ IsInnerEigenvalue L 0 := by
  rintro ⟨⟨⟨φ, ψ⟩, ⟨hφ, hψ⟩⟩, hne, heq⟩
  have h1 : d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ = 0 := by
    have hfst := congrArg Prod.fst heq
    change ((L⁻¹ : ℝ) : ℂ) • (d2Op ⟨φ, hφ⟩ - qMult φ - vMult ψ) = (0 : ℂ) • φ at hfst
    rw [zero_smul] at hfst
    have hLne : ((L⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hL.ne')
    exact (smul_eq_zero.mp hfst).resolve_left hLne
  have h2 : d2Op ⟨ψ, hψ⟩ + qMult φ + vMult ψ = 0 := by
    have hsnd := congrArg Prod.snd heq
    change d2Op ⟨ψ, hψ⟩ + qMult φ + vMult ψ = (0 : ℂ) • ψ at hsnd
    rwa [zero_smul] at hsnd
  -- Step 1: `(φ + ψ)'' = 0` in `H²(ℝ)` forces `φ + ψ = 0`
  set hu : H2Domain := ⟨φ + ψ, H2Domain.add_mem hφ hψ⟩
  have hd_hu : d2Op hu = 0 := by
    have hd : d2Op hu = d2Op ⟨φ, hφ⟩ + d2Op ⟨ψ, hψ⟩ := by
      change d2Op (⟨φ, hφ⟩ + ⟨ψ, hψ⟩ : H2Domain) = _
      rw [map_add]
    rw [hd]
    linear_combination (norm := module) h1 + h2
  have hd2_zero : h2Deriv2 hu =ᵐ[volume] 0 := by
    have h0 : (d2Op hu : ℝ → ℂ) =ᵐ[volume] (0 : ℝ → ℂ) := by
      rw [hd_hu]; exact Lp.coeFn_zero ℂ 2 volume
    exact (d2Op_ae hu).symm.trans h0
  have hderiv_const : ∀ x, h2Deriv hu x = h2Deriv hu 0 := fun x => by
    have hsub := (h2Rep_spec hu).2.2.2.2 0 x
    have hint0 : ∫ t in (0 : ℝ)..x, h2Deriv2 hu t = 0 := by
      have : ∫ t in (0 : ℝ)..x, h2Deriv2 hu t = ∫ t in (0 : ℝ)..x, (0 : ℂ) :=
        intervalIntegral.integral_congr_ae (by
          filter_upwards [hd2_zero] with t ht _
          exact ht)
      rw [this, intervalIntegral.integral_zero]
    rw [hint0] at hsub
    exact sub_eq_zero.mp hsub
  have hderiv_zero : ∀ x, h2Deriv hu x = 0 := by
    have h0 : h2Deriv hu 0 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hderiv_const x).symm)
        (h2Deriv_tendsto_zero hu).1
    intro x; rw [hderiv_const x, h0]
  have hrep_const : ∀ x, h2Rep hu x = h2Rep hu 0 := fun x =>
    is_const_of_deriv_eq_zero
      (fun y => ((h2Rep_spec hu).2.2.2.1 y).differentiableAt)
      (fun y => by rw [((h2Rep_spec hu).2.2.2.1 y).deriv, hderiv_zero y]) x 0
  have hrep_zero : ∀ x, h2Rep hu x = 0 := by
    have h0 : h2Rep hu 0 = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun x => (hrep_const x).symm)
        (h2Rep_tendsto_zero hu).1
    intro x; rw [hrep_const x, h0]
  have hφψ0 : φ + ψ = 0 := by
    apply Lp.ext
    filter_upwards [(h2Rep_spec hu).1, Lp.coeFn_zero ℂ 2 volume] with x hx hz
    rw [hx, hrep_zero x, hz, Pi.zero_apply]
  have hφ_eq : φ = -ψ := eq_neg_of_add_eq_zero_left hφψ0
  -- Step 2: `ψ'' = q(1-ϑ) ψ`, so `h2Rep uψ` is classically `C²` and solves the zero-energy ODE
  set uψ : H2Domain := ⟨ψ, hψ⟩
  have hψ_d2 : d2Op uψ = qMult ψ - vMult ψ := by
    rw [hφ_eq, map_neg] at h2
    linear_combination (norm := module) h2
  let g : ℝ → ℂ := fun x => ((innerQ x * (1 - innerTheta x) : ℝ) : ℂ) * h2Rep uψ x
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp
      (continuous_innerQ.mul (continuous_const.sub continuous_innerTheta))).mul (h2Rep_continuous uψ)
  have hd2_ae_g : h2Deriv2 uψ =ᵐ[volume] g := by
    filter_upwards [(d2Op_ae uψ).symm,
      show (d2Op uψ : ℝ → ℂ) =ᵐ[volume] ((qMult ψ - vMult ψ : L2R) : ℝ → ℂ) by rw [hψ_d2],
      Lp.coeFn_sub (qMult ψ) (vMult ψ), qMult_ae ψ, vMult_ae ψ, (h2Rep_spec uψ).1]
      with x h1' h2' h3' hq hv hrep
    rw [h1', h2', h3', Pi.sub_apply, hq, hv, hrep]
    dsimp only [g]
    have hqV : innerQ x * (1 - innerTheta x) = innerQ x - thV x := by unfold thV; ring
    rw [hqV]; push_cast; ring
  have hderiv_int : ∀ x, h2Deriv uψ x = h2Deriv uψ 0 + ∫ t in (0 : ℝ)..x, g t := fun x => by
    have hsub := (h2Rep_spec uψ).2.2.2.2 0 x
    have hint_eq : ∫ t in (0 : ℝ)..x, h2Deriv2 uψ t = ∫ t in (0 : ℝ)..x, g t :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards [hd2_ae_g] with t ht _
        exact ht)
    rw [hint_eq] at hsub
    linear_combination hsub
  have hderiv_hd : ∀ x, HasDerivAt (h2Deriv uψ) (g x) x := fun x => by
    have hI := (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (h2Deriv uψ 0)
    exact hI.congr_of_eventuallyEq (Eventually.of_forall hderiv_int)
  -- Step 3: Apply `real_zero_ode_eq_zero` to both real and imaginary parts of `h2Rep uψ`
  have hu2 : Integrable (fun x => ‖h2Rep uψ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (h2Rep_memLp uψ).aestronglyMeasurable).mp (h2Rep_memLp uψ)
  have hre_zero : ∀ x, (h2Rep uψ x).re = 0 := by
    refine real_zero_ode_eq_zero (f' := fun x => (h2Deriv uψ x).re)
      (fun x => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((h2Rep_spec uψ).2.2.2.1 x))
      (fun x => by
        have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hderiv_hd x)
        refine h.congr_deriv ?_
        change (g x).re = _
        simp [g])
      (hu2.integrableOn.mono'
        ((Complex.continuous_re.comp (h2Rep_continuous uψ)).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2))
  have him_zero : ∀ x, (h2Rep uψ x).im = 0 := by
    refine real_zero_ode_eq_zero (f' := fun x => (h2Deriv uψ x).im)
      (fun x => Complex.imCLM.hasFDerivAt.comp_hasDerivAt x ((h2Rep_spec uψ).2.2.2.1 x))
      (fun x => by
        have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hderiv_hd x)
        refine h.congr_deriv ?_
        change (g x).im = _
        simp [g])
      (hu2.integrableOn.mono'
        ((Complex.continuous_im.comp (h2Rep_continuous uψ)).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2))
  have hψ0 : ψ = 0 := by
    apply Lp.ext
    filter_upwards [(h2Rep_spec uψ).1, Lp.coeFn_zero ℂ 2 volume] with x hx hz
    rw [hx, hz, Pi.zero_apply]
    exact Complex.ext (hre_zero x) (him_zero x)
  have hne' : (φ, ψ) ≠ (0, 0) := hne
  exact hne' (Prod.ext (by rw [hφ_eq, hψ0, neg_zero]) hψ0)

/-! ### Section 4: Headline Theorem `innercountv4:theorem` -/

/-- **Theorem `innercountv4:theorem`** (paper lines 5024–5035):
There exist `ε_* > 0` and a uniform constant `C > 0` such that, for each fixed `1 < L < 1 + ε_*`,
there is a positive real eigenvalue `Ω₁(L) > 0` of `𝓛_L` which:
1. is the **unique** eigenvalue of `𝓛_L` in `{Re Ω ≥ 0}`:
   `∀ Ω : ℂ, 0 ≤ Ω.re → (IsInnerEigenvalue L Ω ↔ Ω = (Ω₁ : ℂ))`;
2. is **algebraically simple** — both via the Riesz projection (`∃ ρ > 0`, `Π = rieszP (innerRes L) Ω₁ ρ`
   is idempotent, rank 1, and commutes with `𝓛_L`) AND explicitly (1D geometric eigenspace and no
   Jordan chain of length 2);
3. satisfies the uniform asymptotic `|√Ω₁(L) - (√L - 1) / 4| ≤ C * (L - 1)²`. -/
theorem innercountv4_theorem :
    ∃ ε_star C : ℝ, 0 < ε_star ∧ 0 < C ∧
      ∀ L : ℝ, 1 < L → L < 1 + ε_star →
        ∃ Ω₁ : ℝ, 0 < Ω₁ ∧
          (∀ Ω : ℂ, 0 ≤ Ω.re → (IsInnerEigenvalue L Ω ↔ Ω = (Ω₁ : ℂ))) ∧
          (∃ ρ : ℝ, 0 < ρ ∧
            Metric.closedBall (Ω₁ : ℂ) ρ ⊆ slitPlane ∧
            Metric.closedBall (Ω₁ : ℂ) ρ \ {(Ω₁ : ℂ)} ⊆ slitPlane ∩ nonEig (innerLin L) ∧
            rieszP (innerRes L) (Ω₁ : ℂ) ρ * rieszP (innerRes L) (Ω₁ : ℂ) ρ =
              rieszP (innerRes L) (Ω₁ : ℂ) ρ ∧
            Module.finrank ℂ (LinearMap.range (rieszP (innerRes L) (Ω₁ : ℂ) ρ :
              (L2R × L2R) →ₗ[ℂ] (L2R × L2R))) = 1 ∧
            (∀ u : H2Domain.prod H2Domain,
              ∃ h : rieszP (innerRes L) (Ω₁ : ℂ) ρ u ∈ H2Domain.prod H2Domain,
                innerLin L ⟨rieszP (innerRes L) (Ω₁ : ℂ) ρ u, h⟩ =
                  rieszP (innerRes L) (Ω₁ : ℂ) ρ (innerLin L u))) ∧
          (∃ u₀ : H2Domain.prod H2Domain, (u₀ : L2R × L2R) ≠ 0 ∧
            innerLin L u₀ = (Ω₁ : ℂ) • (u₀ : L2R × L2R) ∧
            (∀ u : H2Domain.prod H2Domain, innerLin L u = (Ω₁ : ℂ) • (u : L2R × L2R) →
              ∃ c : ℂ, u = c • u₀) ∧
            (∀ w u : H2Domain.prod H2Domain, innerLin L u = (Ω₁ : ℂ) • (u : L2R × L2R) →
              innerLin L w - (Ω₁ : ℂ) • (w : L2R × L2R) = (u : L2R × L2R) →
              innerLin L w = (Ω₁ : ℂ) • (w : L2R × L2R))) ∧
          |Real.sqrt Ω₁ - (Real.sqrt L - 1) / 4| ≤ C * (L - 1) ^ 2 := by
  obtain ⟨r₁, ε₁, C_asy, hr₁, h2r₁, hε₁, hC_asy, hlocal⟩ := exists_local_simple_root
  obtain ⟨ε₂, hε₂, hannulus⟩ := exists_annulus_exclusion hr₁
  refine ⟨min ε₁ ε₂, C_asy, lt_min hε₁ hε₂, hC_asy, fun L hL1 hL2 => ?_⟩
  have hL_pos : 0 < L := by linarith
  have hL_eps1 : L < 1 + ε₁ := lt_of_lt_of_le hL2 (add_le_add_right (min_le_left _ _) 1)
  have hL_eps2 : L ∈ Icc (1 : ℝ) (1 + ε₂) :=
    ⟨hL1.le, (lt_of_lt_of_le hL2 (add_le_add_right (min_le_right _ _) 1)).le⟩
  obtain ⟨hs_ball, hB, k₁, hk₁_pos, hk₁_lt, hf0, hf', huniq, hasy⟩ := hlocal L hL1 hL_eps1
  obtain ⟨heig1, hriesz, hjordan⟩ :=
    algebraic_simplicity_at_root hL_pos h2r₁ hs_ball hB hk₁_pos hk₁_lt hf0 hf' huniq
  refine ⟨k₁ ^ 2, sq_pos_of_pos hk₁_pos, ?_, hriesz, hjordan, ?_⟩
  · -- Uniqueness in `{Re Ω ≥ 0}`
    intro Ω hre
    constructor
    · intro heig
      have hΩ_ne : Ω ≠ 0 := fun h0 => no_eigenvalue_zero hL_pos (h0 ▸ heig)
      have hΩ_lt2 : ‖Ω‖ < 2 := eigenvalue_norm_lt_two hL1.le hre heig
      have hΩ_lt_r1 : ‖Ω‖ < r₁ ^ 2 := by
        by_contra hge
        push Not at hge
        exact hannulus L hL_eps2 Ω hre hge hΩ_lt2.le heig
      have hΩ_slit : Ω ∈ slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases hre_pos : 0 < Ω.re
        · exact Or.inl hre_pos
        · right
          intro him
          exact hΩ_ne (Complex.ext (le_antisymm (not_lt.mp hre_pos) hre) him)
      set k : ℂ := slitSqrt Ω
      have hk_sq : k ^ 2 = Ω := slitSqrt_sq hΩ_slit
      have hk_re : 0 < k.re := slitSqrt_re_pos hΩ_slit
      have hk_ball : k ∈ Metric.ball (0 : ℂ) r₁ := by
        rw [Metric.mem_ball, dist_zero_right]
        have hksq_norm : ‖k‖ ^ 2 < r₁ ^ 2 := by
          rw [← norm_pow, hk_sq]; exact hΩ_lt_r1
        nlinarith [norm_nonneg k]
      have hnu_raw : ¬ IsUnit ((1 : L2R →L[ℂ] L2R) - S_raw k L) :=
        (isInnerEigenvalue_iff_not_isUnit_S_raw hL_pos hk_re).mp (hk_sq.symm ▸ heig)
      have hS_eq : S_ext k (Real.sqrt L : ℂ) = S_raw k L :=
        S_ext_eq_S_raw (Metric.ball_subset_ball (by linarith) hk_ball) hk_re hL_pos hs_ball
      have hnu_ext : ¬ IsUnit ((1 : L2R →L[ℂ] L2R) - S_ext k (Real.sqrt L : ℂ)) := by
        rwa [hS_eq]
      have hBk : IsUnit (schurB eL ((1 : L2R →L[ℂ] L2R) - S_ext k (Real.sqrt L : ℂ))) :=
        hB k (Metric.ball_subset_ball (by linarith) hk_ball)
      have hfk0 : f_schur k (Real.sqrt L : ℂ) = 0 := by
        by_contra hne0
        exact hnu_ext ((schur_isUnit_iff eL_inner_self hBk).mpr hne0)
      have hk_eq : k = (k₁ : ℂ) := huniq k hk_ball hfk0
      rw [← hk_sq, hk_eq]
      push_cast; rfl
    · rintro rfl
      exact heig1
  · -- Uniform asymptotic `|√(k₁²) - (√L - 1)/4| ≤ C_asy * (L - 1)²`
    rwa [Real.sqrt_sq hk₁_pos.le]

end ThermoBlowup.InnerCount
