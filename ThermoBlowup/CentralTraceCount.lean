/-
# The central count without `det₂`: the index argument and `n_𝓛 = 2`

Along the circle, `I - S = F_mod(I - W)⁻¹·…`; precisely, with `J = (I - S)⁻¹`,
`𝓔 = S - S₀ - c u⟨v, ·⟩` and `W = -J𝓔` (`‖W‖ < 1`), the model `F = I - S₀ - c u⟨v, ·⟩`
factors as `F = (I - S)(I - W)`, and

`btr(JS') = -btr((I - W)⁻¹W') - c'/c`.

The first term integrates to zero (vanishing index of a small perturbation of the identity), the
second to the winding of `c`, which is zero on the central circle. With the trace formula
`rank P_𝓛 - rank P_D = (2πi)⁻¹∮ btr₂(R_𝓛 - R_D) = -(2πi)⁻¹∮ btr(JS')` this gives
`n_𝓛 = n_T + n_A = 2` (Theorem `centralv4:two`).
-/
import ThermoBlowup.CentralTraceHS

open Complex Metric Set Filter Topology MeasureTheory
open scoped InnerProductSpace Real

namespace ThermoBlowup

open BasisTrace

/-- **The algebra of the index factorization.** -/
lemma index_alg {A : Type*} [Ring A] (S S₀ J E W W' Q Q' S' X F Fi : A)
    (hJ1 : (1 - S) * J = 1) (hJ2 : J * (1 - S) = 1) (hE : E = S - S₀ - Q)
    (hF : F = 1 - S₀ - Q) (hW : W = -(J * E)) (hW' : W' = -(J * S' * J * E + J * (S' - Q')))
    (hX : X * (1 - W) = 1) (hFi : F * Fi = 1) :
    X * W' = -(Fi * (S' * J * F)) + Fi * Q' := by
  have hFE : F = (1 - S) + E := by rw [hF, hE]; noncomm_ring
  have hWJ : 1 - W = J * F := by
    rw [hW, hFE, mul_add, hJ2, sub_neg_eq_add]
  have hXe : X = Fi * (1 - S) := by
    calc X = X * ((1 - W) * (Fi * (1 - S))) := by
            rw [hWJ, show J * F * (Fi * (1 - S)) = J * (F * Fi) * (1 - S) by noncomm_ring, hFi,
              mul_one, hJ2, mul_one]
      _ = (X * (1 - W)) * (Fi * (1 - S)) := by noncomm_ring
      _ = Fi * (1 - S) := by rw [hX, one_mul]
  have hJE : J * E + 1 = J * F := by rw [hFE, mul_add, hJ2, add_comm]
  rw [hXe, hW']
  calc Fi * (1 - S) * -(J * S' * J * E + J * (S' - Q'))
      = -(Fi * (((1 - S) * J) * S' * (J * E + 1))) + Fi * (((1 - S) * J) * Q') := by
        noncomm_ring
    _ = -(Fi * (S' * J * F)) + Fi * Q' := by rw [hJ1, hJE]; noncomm_ring

lemma model_factor {A : Type*} [Ring A] (S S₀ J E W Q F : A) (hJ1 : (1 - S) * J = 1)
    (hE : E = S - S₀ - Q) (hF : F = 1 - S₀ - Q) (hW : W = -(J * E)) :
    F = (1 - S) * (1 - W) := by
  rw [hW, sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hJ1, one_mul, hE, hF]
  noncomm_ring

/-- **The index argument on a circle, any center and winding**: if
`‖(I - S)⁻¹‖·‖S - S₀ - c u⟨v, ·⟩‖ < 1` on the circle `C(z₀, r)`, `e` is a two-sided threshold
vector of `S₀` with `⟨e, u⟩ ≠ 0`, `S'` is trace-class-continuous on the circle and `c` has no zero
there, then `∮ btr((I - S)⁻¹S') = -∮ c'/c`: the perturbation `W = -(I - S)⁻¹(S - S₀ - c u⟨v, ·⟩)`
has index zero and the model contributes the winding of `c`. -/
theorem index_factor_general {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {S S' : ℂ → H →L[ℂ] H} {c c' : ℂ → ℂ}
    (S₀ : H →L[ℂ] H) {e u v : H} {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {V₀ : Set ℂ} (hV₀ : IsOpen V₀)
    (hSV : sphere z₀ r ⊆ V₀) (hS : ∀ z ∈ V₀, HasDerivAt S (S' z) z)
    (hc : ∀ z ∈ V₀, HasDerivAt c (c' z) z) (hc'c : ContinuousOn c' V₀)
    (hunit : ∀ z ∈ V₀, IsUnit (1 - S z))
    (hS'tc : TCContinuousOn b S' (sphere z₀ r))
    (he : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (heu : ⟪e, u⟫_ℂ ≠ 0)
    (hc0 : ∀ z ∈ sphere z₀ r, c z ≠ 0)
    (hsmall : ∀ z ∈ sphere z₀ r,
      ‖Ring.inverse (1 - S z)‖ * ‖S z - S₀ - c z • InnerProductSpace.rankOne ℂ u v‖ < 1)
    :
    (∮ z in C(z₀, r), btr b (Ring.inverse (1 - S z) * S' z)) = -∮ z in C(z₀, r), c' z / c z := by
  set R1 : H →L[ℂ] H := InnerProductSpace.rankOne ℂ u v with hR1
  set J : ℂ → H →L[ℂ] H := fun z => Ring.inverse (1 - S z) with hJdef
  set E : ℂ → H →L[ℂ] H := fun z => S z - S₀ - c z • R1 with hEdef
  set W : ℂ → H →L[ℂ] H := fun z => -(J z * E z) with hWdef
  set W' : ℂ → H →L[ℂ] H := fun z => -(J z * S' z * J z * E z + J z * (S' z - c' z • R1))
    with hW'def
  -- continuity and derivatives
  have hSc : ∀ z ∈ V₀, ContinuousAt S z := fun z hz => (hS z hz).continuousAt
  have hcc : ∀ z ∈ V₀, ContinuousAt c z := fun z hz => (hc z hz).continuousAt
  have hJd : ∀ z ∈ V₀, HasDerivAt J (J z * S' z * J z) z := by
    intro z hz
    obtain ⟨u0, hu0⟩ := hunit z hz
    have h1 : HasDerivAt (fun w => 1 - S w) (0 - S' z) z :=
      (hasDerivAt_const z (1 : H →L[ℂ] H)).sub (hS z hz)
    have h2 := hasFDerivAt_ringInverse (𝕜 := ℂ) u0
    rw [hu0] at h2
    have h3 := h2.comp_hasDerivAt z h1
    have hinv : Ring.inverse (1 - S z) = ((u0⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
      rw [← hu0, Ring.inverse_unit]
    refine h3.congr_deriv ?_
    simp only [hJdef, hinv, ContinuousLinearMap.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
      zero_sub, mul_neg, neg_mul, neg_neg]
  have hJc : ∀ z ∈ V₀, ContinuousAt J z := fun z hz => (hJd z hz).continuousAt
  have hEd : ∀ z ∈ V₀, HasDerivAt E (S' z - c' z • R1) z := fun z hz =>
    ((hS z hz).sub_const S₀).sub ((hc z hz).smul_const R1)
  have hWd : ∀ z ∈ V₀, HasDerivAt W (W' z) z := fun z hz =>
    ((hJd z hz).mul (hEd z hz)).neg
  have hWc : ContinuousOn W V₀ := fun z hz => (hWd z hz).continuousAt.continuousWithinAt
  -- the open set where `‖W‖ < 1`
  set V := V₀ ∩ W ⁻¹' ball (0 : H →L[ℂ] H) 1 with hVdef
  have hVo : IsOpen V := hWc.isOpen_inter_preimage hV₀ isOpen_ball
  have hWsmallS : ∀ z ∈ sphere z₀ r, ‖W z‖ < 1 := by
    intro z hz
    calc ‖W z‖ = ‖J z * E z‖ := norm_neg _
      _ ≤ ‖J z‖ * ‖E z‖ := norm_mul_le _ _
      _ < 1 := hsmall z hz
  have hSV' : sphere z₀ r ⊆ V := fun z hz =>
    ⟨hSV hz, by rw [mem_preimage, mem_ball_zero_iff]; exact hWsmallS z hz⟩
  have hWsmall : ∀ z ∈ V, ‖W z‖ < 1 := fun z hz => by
    have := hz.2; rwa [mem_preimage, mem_ball_zero_iff] at this
  -- trace-class continuity of `W'`
  have hJcS : ContinuousOn J (sphere z₀ r) := fun z hz =>
    (hJc z (hSV hz)).continuousWithinAt
  have hEcS : ContinuousOn E (sphere z₀ r) := fun z hz =>
    (hEd z (hSV hz)).continuousAt.continuousWithinAt
  have hc'cS : ContinuousOn c' (sphere z₀ r) := hc'c.mono hSV
  have hR1tc : TCContinuousOn b (fun _ : ℂ => R1) (sphere z₀ r) :=
    tcContinuousOn_rankOne b continuousOn_const continuousOn_const
  have hX1 : TCContinuousOn b (fun z => J z * S' z * J z * E z) (sphere z₀ r) :=
    ((hS'tc.mul_left b hJcS).mul_right b hJcS).mul_right b hEcS
  have hQ : TCContinuousOn b (fun z => S' z - c' z • R1) (sphere z₀ r) := by
    have h := hS'tc.add b (hR1tc.smul b (k := fun z => -c' z) hc'cS.neg)
    exact h.congr_ct b fun z _ => by rw [neg_smul, ← sub_eq_add_neg]
  have hX2 : TCContinuousOn b (fun z => J z * (S' z - c' z • R1)) (sphere z₀ r) :=
    hQ.mul_left b hJcS
  have hW'tc : TCContinuousOn b W' (sphere z₀ r) := by
    have h := (hX1.add b hX2).smul b (k := fun _ => (-1 : ℂ)) continuousOn_const
    exact h.congr_ct b fun z _ => by rw [hW'def, neg_one_smul]
  -- the vanishing index
  have hvan := index_small_vanish b hr hVo hSV' (fun z hz => hWd z hz.1) hWsmall hW'tc
  -- the pointwise identity on the circle
  have hpt : ∀ z ∈ sphere z₀ r, btr b (J z * S' z) =
      -btr b (Ring.inverse (1 - W z) * W' z) - c' z / c z := by
    intro z hz
    have hzV₀ := hSV hz
    obtain ⟨uS, huS⟩ := hunit z hzV₀
    have hJ1 : (1 - S z) * J z = 1 := Ring.mul_inverse_cancel _ (hunit z hzV₀)
    have hJ2 : J z * (1 - S z) = 1 := Ring.inverse_mul_cancel _ (hunit z hzV₀)
    have hWu : IsUnit (1 - W z) := by
      have := (Units.oneSub (W z) (hWsmallS z hz)).isUnit
      rwa [Units.val_oneSub] at this
    set F : H →L[ℂ] H := 1 - S₀ - c z • R1 with hFdef
    have hFfac : F = (1 - S z) * (1 - W z) :=
      model_factor (S z) S₀ (J z) (E z) (W z) (c z • R1) F hJ1 rfl rfl rfl
    have hFu : IsUnit F := by rw [hFfac]; exact (hunit z hzV₀).mul hWu
    have hFi : F * Ring.inverse F = 1 := Ring.mul_inverse_cancel _ hFu
    have hX : Ring.inverse (1 - W z) * (1 - W z) = 1 := Ring.inverse_mul_cancel _ hWu
    have halg := index_alg (S z) S₀ (J z) (E z) (W z) (W' z) (c z • R1) (c' z • R1) (S' z)
      (Ring.inverse (1 - W z)) F (Ring.inverse F) hJ1 hJ2 rfl rfl rfl rfl hX hFi
    have hS'z : IsTC b (S' z) := hS'tc.isTC b hz
    have hT1 : IsTC b (Ring.inverse F * (S' z * J z * F)) :=
      ((hS'z.mul_right b (J z)).mul_right b F).mul_left b _ |> fun h => by
        simpa only [mul_assoc] using h
    have hT2 : IsTC b (Ring.inverse F * (c' z • R1)) :=
      ((isTC_rankOne b u v).smul b (c' z)).mul_left b _
    have hneg : IsTC b (-(Ring.inverse F * (S' z * J z * F))) := by
      have := hT1.smul b (-1)
      rwa [neg_one_smul] at this
    rw [halg, btr_add b hneg hT2, btr_neg_ct]
    have h1 : btr b (Ring.inverse F * (S' z * J z * F)) = btr b (J z * S' z) := by
      rw [btr_mul_comm_of_isTC b (by simpa only [mul_assoc] using
          (hS'z.mul_right b (J z)).mul_right b F) (Ring.inverse F),
        show S' z * J z * F * Ring.inverse F = S' z * J z * (F * Ring.inverse F) by
          rw [mul_assoc], hFi, mul_one]
      exact (btr_mul_comm_of_isTC b hS'z (J z)).symm
    have h2 : btr b (Ring.inverse F * (c' z • R1)) = c' z * -(c z)⁻¹ := by
      rw [mul_smul_comm, btr_smul, hR1, ContinuousLinearMap.mul_def,
        InnerProductSpace.comp_rankOne, btr_rankOne]
      congr 1
      exact model_inverse_inner S₀ he heu (hc0 z hz) (by rw [← hFdef]; exact hFu)
    rw [h1, h2]
    field_simp
    ring
  -- integrate
  have hcont1 : ContinuousOn (fun z => btr b (Ring.inverse (1 - W z) * W' z))
      (sphere z₀ r) := by
    have hXc : ContinuousOn (fun z => Ring.inverse (1 - W z)) (sphere z₀ r) := by
      intro z hz
      have hWu : IsUnit (1 - W z) := by
        have := (Units.oneSub (W z) (hWsmallS z hz)).isUnit
        rwa [Units.val_oneSub] at this
      have h1 : ContinuousAt (fun w => 1 - W w) z :=
        continuousAt_const.sub ((hWd z (hSV hz)).continuousAt)
      have h2 := NormedRing.inverse_continuousAt hWu.unit
      rw [hWu.unit_spec] at h2
      exact (ContinuousAt.comp (f := fun w => 1 - W w) (x := z) h2 h1).continuousWithinAt
    exact (hW'tc.mul_left b hXc).continuousOn_btr b
  have hcont2 : ContinuousOn (fun z => c' z / c z) (sphere z₀ r) :=
    hc'cS.div (fun z hz => (hcc z (hSV hz)).continuousWithinAt) hc0
  have hi1 : CircleIntegrable (fun z => -btr b (Ring.inverse (1 - W z) * W' z)) z₀ r :=
    (hcont1.neg).circleIntegrable hr.le
  have hi2 : CircleIntegrable (fun z => c' z / c z) z₀ r := hcont2.circleIntegrable hr.le
  have hneg : (∮ z in C(z₀, r), -btr b (Ring.inverse (1 - W z) * W' z)) =
      -∮ z in C(z₀, r), btr b (Ring.inverse (1 - W z) * W' z) := by
    simp [circleIntegral, intervalIntegral.integral_neg]
  rw [circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_sub hi1 hi2, hneg, hvan]
  simp

/-- **The index argument on a circle** (abstract form): if `‖(I - S)⁻¹‖·‖S - S₀ - c u⟨v, ·⟩‖ < 1`
on the circle, `e` is a two-sided threshold vector of `S₀` with `⟨e, u⟩ ≠ 0`, `S'` is
trace-class-continuous on the circle, `c` has no zero there and `∮ c'/c = 0`, then
`∮ btr((I - S)⁻¹S') = 0`. -/
theorem index_factor_abstract {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {S S' : ℂ → H →L[ℂ] H} {c c' : ℂ → ℂ}
    (S₀ : H →L[ℂ] H) {e u v : H} {r : ℝ} (hr : 0 < r) {V₀ : Set ℂ} (hV₀ : IsOpen V₀)
    (hSV : sphere (0 : ℂ) r ⊆ V₀) (hS : ∀ z ∈ V₀, HasDerivAt S (S' z) z)
    (hc : ∀ z ∈ V₀, HasDerivAt c (c' z) z) (hc'c : ContinuousOn c' V₀)
    (hunit : ∀ z ∈ V₀, IsUnit (1 - S z))
    (hS'tc : TCContinuousOn b S' (sphere (0 : ℂ) r))
    (he : ∀ y, ⟪e, S₀ y⟫_ℂ = ⟪e, y⟫_ℂ) (heu : ⟪e, u⟫_ℂ ≠ 0)
    (hc0 : ∀ z ∈ sphere (0 : ℂ) r, c z ≠ 0)
    (hsmall : ∀ z ∈ sphere (0 : ℂ) r,
      ‖Ring.inverse (1 - S z)‖ * ‖S z - S₀ - c z • InnerProductSpace.rankOne ℂ u v‖ < 1)
    (hwind : (∮ z in C(0, r), c' z / c z) = 0) :
    (∮ z in C(0, r), btr b (Ring.inverse (1 - S z) * S' z)) = 0 := by
  rw [index_factor_general b S₀ hr hV₀ hSV hS hc hc'c hunit hS'tc he heu hc0 hsmall, hwind, neg_zero]

/-! ### The count for the central data -/

lemma rankOne_eq_smulRight {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) : InnerProductSpace.rankOne ℂ x y = (innerSL ℂ y).smulRight x := by
  ext w; simp

variable {a ν : ℝ}

local notation "𝓗" => Lp ℂ 2 (ouMeasure a)

/-- **The threshold data transported to `𝓗`**: `e = U⁻¹e_L` is a two-sided fixed vector of
`S₀ = U⁻¹S_LU` with `⟨e, U⁻¹u_L⟩ ≠ 0`. -/
lemma threshold_transport (U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :
    (∀ y : 𝓗, ⟪U.symm eL, conjU U thresholdOp y⟫_ℂ = ⟪U.symm eL, y⟫_ℂ) ∧
      ⟪U.symm eL, U.symm uL⟫_ℂ ≠ 0 := by
  refine ⟨fun y => ?_, ?_⟩
  · rw [conjU_apply, LinearIsometryEquiv.inner_map_map, inner_eL_thresholdOp,
      ← LinearIsometryEquiv.inner_map_map U.symm, LinearIsometryEquiv.symm_apply_apply]
  · rw [LinearIsometryEquiv.inner_map_map]
    intro h
    have := eL_uL_vL
    rw [h, zero_mul] at this
    norm_num at this

/-- The reduction error on `𝓗`: `‖S - S₀ - c u⟨v, ·⟩‖ = ‖U S U⁻¹ - S_L - c u_L⟨v_L, ·⟩‖`. -/
lemma reduction_transport (U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) (S : 𝓗 →L[ℂ] 𝓗) (c : ℂ) :
    ‖S - conjU U thresholdOp - c • InnerProductSpace.rankOne ℂ (U.symm uL) (U.symm vL)‖ ≤
      ‖conjU U.symm S - thresholdOp - c • (innerSL ℂ vL).smulRight uL‖ := by
  have e : S - conjU U thresholdOp - c • InnerProductSpace.rankOne ℂ (U.symm uL) (U.symm vL) =
      conjU U (conjU U.symm S - thresholdOp - c • (innerSL ℂ vL).smulRight uL) := by
    rw [conjU_sub, conjU_sub, conjU_smul, conjU_symm_conjU, rankOne_eq_smulRight,
      rankOne_symm]
  rw [e]
  exact norm_conjU_le U _

/-- **Trace-class continuity of the two diagonal blocks and of `S'`** (abstract form): with
`Γ`, `Φ` Hilbert–Schmidt-continuous and `J` continuous on a set, the families
`ΦBΓCΦ + ΦBA₁J√rΓCΦ`, `A₁J√rΓ` (`A₁ = Γ(1 - mΦ)√r`) and `S'` are trace-class-continuous. -/
theorem tc_blocks_abstract {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (b : HilbertBasis ι ℂ H) {Γ Φ J : ℂ → H →L[ℂ] H} {s0 : Set ℂ}
    (hΓ : HSContinuousOn b Γ s0) (hΦ : HSContinuousOn b Φ s0) (hJ : ContinuousOn J s0)
    (sr m β γ : H →L[ℂ] H) :
    TCContinuousOn b (fun z => Φ z * β * Γ z * γ * Φ z +
        Φ z * β * (Γ z * ((1 - m * Φ z) * sr)) * J z * sr * Γ z * γ * Φ z) s0 ∧
      TCContinuousOn b (fun z => Γ z * ((1 - m * Φ z) * sr) * J z * sr * Γ z) s0 ∧
      TCContinuousOn b (fun z => -(sr * (Γ z * Γ z) * (1 - m * Φ z) * sr) +
        sr * Γ z * m * (Φ z * Φ z) * sr) s0 := by
  have hΓc := hΓ.continuousOn b
  have hΦc := hΦ.continuousOn b
  have hcF : ContinuousOn (fun z => (1 - m * Φ z) * sr) s0 :=
    (continuousOn_const.sub (continuousOn_const.mul hΦc)).mul continuousOn_const
  have hA : HSContinuousOn b (fun z => Γ z * ((1 - m * Φ z) * sr)) s0 := hΓ.mul_right b hcF
  have hJs : ContinuousOn (fun z => J z * sr) s0 := hJ.mul continuousOn_const
  have hJsG : HSContinuousOn b (fun z => J z * sr * Γ z) s0 := hΓ.mul_left b hJs
  have hγΦ : ContinuousOn (fun z => γ * Φ z) s0 := continuousOn_const.mul hΦc
  have hβ' : ContinuousOn (fun _ : ℂ => β) s0 := continuousOn_const
  have t1 : HSContinuousOn b (fun z => β * Γ z * (γ * Φ z)) s0 :=
    (hΓ.mul_left b hβ').mul_right b hγΦ
  have hrest : ContinuousOn (fun z => J z * sr * Γ z * (γ * Φ z)) s0 :=
    (hJs.mul hΓc).mul hγΦ
  have t2 : HSContinuousOn b (fun z => β * (Γ z * ((1 - m * Φ z) * sr)) *
      (J z * sr * Γ z * (γ * Φ z))) s0 := (hA.mul_left b hβ').mul_right b hrest
  have hY : HSContinuousOn b (fun z => β * Γ z * γ * Φ z +
      β * (Γ z * ((1 - m * Φ z) * sr)) * J z * sr * Γ z * γ * Φ z) s0 :=
    (t1.add b t2).congr_ct b fun z _ => by simp only [mul_assoc]
  refine ⟨(TCContinuousOn.of_mul b hΦ hY).congr_ct b fun z _ => ?_,
    (TCContinuousOn.of_mul b hA hJsG).congr_ct b fun z _ => ?_, ?_⟩
  · simp only [mul_add, mul_assoc]
  · simp only [mul_assoc]
  · have hsr : ContinuousOn (fun _ : ℂ => sr) s0 := continuousOn_const
    have u1 := TCContinuousOn.of_mul b (hΓ.mul_left b hsr) hA
    have u2 := TCContinuousOn.of_mul b
      (((hΓ.mul_left b hsr).mul_right b (continuousOn_const (c := m))).mul_right b hΦc)
      (hΦ.mul_right b hsr)
    refine ((u1.smul b (k := fun _ => (-1 : ℂ)) continuousOn_const).add b u2).congr_ct b
      fun z _ => ?_
    simp only [neg_one_smul, mul_assoc]

/-- The range of a product map of finite-rank maps is finite-dimensional. -/
lemma finiteDimensional_range_prodMap {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {P : E₁ →L[ℂ] E₁} {Q : E₂ →L[ℂ] E₂}
    (hP : FiniteDimensional ℂ (LinearMap.range (P : E₁ →ₗ[ℂ] E₁)))
    (hQ : FiniteDimensional ℂ (LinearMap.range (Q : E₂ →ₗ[ℂ] E₂))) :
    FiniteDimensional ℂ (LinearMap.range ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) :
      E₁ × E₂ →ₗ[ℂ] E₁ × E₂)) := by
  set p := LinearMap.range (P : E₁ →ₗ[ℂ] E₁)
  set q := LinearMap.range (Q : E₂ →ₗ[ℂ] E₂)
  have hr : LinearMap.range ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) : E₁ × E₂ →ₗ[ℂ] E₁ × E₂) =
      p.prod q := by
    rw [show ((P.prodMap Q : E₁ × E₂ →L[ℂ] E₁ × E₂) : E₁ × E₂ →ₗ[ℂ] E₁ × E₂) =
      (P : E₁ →ₗ[ℂ] E₁).prodMap (Q : E₂ →ₗ[ℂ] E₂) from rfl, LinearMap.range_prodMap]
  let e : (p.prod q) ≃ₗ[ℂ] (p × q) :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      invFun := fun y => ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  rw [hr]
  exact LinearEquiv.finiteDimensional e.symm

/-- **Lemma `centralv4:pole-count`, the count formula, with the trace index in place of the
`det₂` winding**: for any circle in the resolvent sets of `A`, `T` and `𝓛` on which `I - S_z` is
invertible,
`n_𝓛 - (n_T + n_A) = (2πi)⁻¹∮ -btr((I - S)⁻¹S')`,
each `n` the rank of the Riesz projection (the algebraic multiplicity inside). -/
theorem pole_count_formula {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗} {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)}
    (HΓ : IsResolventOn (ouGenLin ha) (nonEig (ouGenLin ha)) Γ)
    (hΓd : DifferentiableOn ℂ Γ (nonEig (ouGenLin ha))) (hΓo : IsOpen (nonEig (ouGenLin ha)))
    (HΦ : IsResolventOn (commonLin ha hν1 hν2 P.Vm) (nonEig (commonLin ha hν1 hν2 P.Vm)) Φ)
    (hΦd : DifferentiableOn ℂ Φ (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (hΦo : IsOpen (nonEig (commonLin ha hν1 hν2 P.Vm)))
    (HR : IsResolventOn (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))
      (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))) R)
    (hRd : DifferentiableOn ℂ R (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRo : IsOpen (nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν))))
    (hRc : ∀ z, IsCompactOperator (R z)) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hΓS : sphere c r ⊆ nonEig (ouGenLin ha))
    (hΦS : sphere c r ⊆ nonEig (commonLin ha hν1 hν2 P.Vm))
    (hRS : sphere c r ⊆ nonEig (coupledLin ha hν1 hν2 P.Vm P.Bm (P.Cm hν) (P.Rm hν)))
    (hunit : ∀ z ∈ sphere c r, IsUnit (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
    (hfΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)))
    (hfΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗))) :
    (Module.finrank ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) : ℂ) -
        ((Module.finrank ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) : ℂ) +
          Module.finrank ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗))) =
      (2 * π * I : ℂ)⁻¹ * ∮ z in C(c, r), -btr (hermiteBasis ha)
        (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
          schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) := by
  have h1re : -(a / 8) ≤ (1 : ℂ).re := by simp; linarith
  have h1Γ : (1 : ℂ) ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha h1re one_ne_zero
  have hz₀ : c + r ∈ sphere c r := by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
  -- continuity and Hilbert–Schmidt continuity
  have hΓc : ContinuousOn Γ (sphere c r) := hΓd.continuousOn.mono hΓS
  have hΦc : ContinuousOn Φ (sphere c r) := hΦd.continuousOn.mono hΦS
  have hΓhs : HSContinuousOn (hermiteBasis ha) Γ (sphere c r) :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΓ h1Γ
      (isHS_thermal_resolvent ha HΓ h1Γ h1re one_ne_zero) hΓS hΓc
  have hΓHS : ∀ z ∈ sphere c r, IsHS (hermiteBasis ha) (Γ z) := fun z hz => hΓhs.1 z hz
  have hΦhs : HSContinuousOn (hermiteBasis ha) Φ (sphere c r) :=
    hsContinuousOn_resolvent (hermiteBasis ha) HΦ (hΦS hz₀)
      (isHS_fuel_resolvent ha hν1 hν2 P.Vm HΦ (hΦS hz₀)) hΦS hΦc
  have hSc : ContinuousOn (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) (sphere c r) := by
    refine ContinuousOn.congr (f := fun z => ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) *
      (Γ z * ((1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)))) ?_
      fun z _ => schurOp_eq_assoc _ _ _ _
    exact continuousOn_const.mul (hΓc.mul ((continuousOn_const.sub
      (continuousOn_const.mul hΦc)).mul continuousOn_const))
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
      (sphere c r) := by
    intro z hz
    have hu := hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
        (sphere c r) z := continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w)) (x := z) h2 h1
  obtain ⟨h11', h22', -⟩ := tc_blocks_abstract (hermiteBasis ha) hΓhs hΦhs hJc
    ((P.Sr hν).op) (P.ME.op) (P.Bm.op) ((P.Cm hν).op)
  have h11 : TCContinuousOn (hermiteBasis ha) (fun z => blk₁₁ (R z - (Φ z).prodMap (Γ z)))
      (sphere c r) := by
    refine h11'.congr_ct _ fun z hz => ?_
    rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz)
      (hRS hz) (hunit z hz)).1, aOneF_eq]
  have h22 : TCContinuousOn (hermiteBasis ha) (fun z => blk₂₂ (R z - (Φ z).prodMap (Γ z)))
      (sphere c r) := by
    refine h22'.congr_ct _ fun z hz => ?_
    rw [(coupled_resolvent_blocks P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz)
      (hRS hz) (hunit z hz)).2, aOneF_eq]
  -- the two Riesz projections
  have hRcS : ContinuousOn R (sphere c r) := hRd.continuousOn.mono hRS
  have hRDc : ContinuousOn (fun z => (Φ z).prodMap (Γ z)) (sphere c r) := by
    have hL := (ContinuousLinearMap.prodMapL ℂ 𝓗 𝓗 𝓗 𝓗).continuous.comp_continuousOn
      (hΦc.prodMk hΓc)
    exact hL.congr fun z _ => rfl
  have hPP := rieszP_idem HR hRo hRd hr hRS
  have hfin : FiniteDimensional ℂ (LinearMap.range (rieszP R c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) :=
    finiteDimensional_range_of_compact_idem
      (rieszP_compact HR hr.le hRS hRcS (hRS hz₀) (hRc _)) hPP
  have hPΦ := rieszP_idem HΦ hΦo hΦd hr hΦS
  have hPΓ := rieszP_idem HΓ hΓo hΓd hr hΓS
  have hP₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
      (rieszP Φ c r).prodMap (rieszP Γ c r) := rieszP_prodMap hr.le hΦc hΓc
  have hP₀P₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) c r *
      rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
        rieszP (fun z => (Φ z).prodMap (Γ z)) c r := by
    rw [hP₀]
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨p1, p2⟩ := p
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply]
    rw [← ContinuousLinearMap.mul_apply (rieszP Φ c r) (rieszP Φ c r), hPΦ,
      ← ContinuousLinearMap.mul_apply (rieszP Γ c r) (rieszP Γ c r), hPΓ]
  have hrank₀ : Module.finrank ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) =
        Module.finrank ℂ (LinearMap.range (rieszP Φ c r : 𝓗 →ₗ[ℂ] 𝓗)) +
          Module.finrank ℂ (LinearMap.range (rieszP Γ c r : 𝓗 →ₗ[ℂ] 𝓗)) := by
    rw [hP₀, finrank_range_prodMap]
  have hfin₀ : FiniteDimensional ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) c r : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) := by
    rw [hP₀]
    exact finiteDimensional_range_prodMap hfΦ hfΓ
  have hPdef : rieszP R c r = (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), R z := by
    simp only [rieszP, cInt, one_smul]
  have hP₀def : rieszP (fun z => (Φ z).prodMap (Γ z)) c r =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(c, r), (Φ z).prodMap (Γ z) := by
    simp only [rieszP, cInt, one_smul]
  have hformula := rank_sub_rank_eq_circleIntegral (hermiteBasis ha) hr.le hRcS hRDc hPdef
    hP₀def hPP hP₀P₀ hfin hfin₀ h11 h22
  rw [hrank₀, circleIntegral.integral_congr hr.le fun z hz =>
    btr₂_coupled_eq P ha hν1 hν2 hν HΓ HΦ HR (hΓS hz) (hΦS hz) (hRS hz) (hunit z hz)
      (hΓHS z hz)] at hformula
  push_cast at hformula
  exact hformula

/-- **Theorem `centralv4:two` for the central data**: if `Kc < a`, the Riesz projection of `𝓛`
on `|z| = ρa` has rank exactly two (`n_𝓛 = n_T + n_A + 0 = 2`). -/
theorem central_count_two {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {hν : 0 < ν}
    {ρ Kc : ℝ} {P : CoupledProfile} {Γ Φ : ℂ → 𝓗 →L[ℂ] 𝓗}
    {R : ℂ → (𝓗 × 𝓗 →L[ℂ] 𝓗 × 𝓗)} {U : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (D : CentralData ha hν1 hν2 hν ρ Kc P Γ Φ R U) (hKa : Kc < a) :
    Module.finrank ℂ (LinearMap.range (rieszP R 0 (ρ * a) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 2 := by
  have hr := D.hr
  have hS0 : ((ρ * a : ℝ) : ℂ) ∈ sphere (0 : ℂ) (ρ * a) := by
    rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hre : ∀ z ∈ sphere (0 : ℂ) (ρ * a), -(a / 8) ≤ z.re ∧ z ≠ 0 := by
    intro z hz
    refine ⟨?_, ne_zero_of_mem_sphere_zero hr hz⟩
    have hra := D.hra
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 := Complex.abs_re_le_norm z
    rw [hz] at h1
    linarith [(abs_le.mp h1).1]
  -- continuity on the circle and Hilbert–Schmidt continuity
  have hΓc : ContinuousOn Γ (sphere (0 : ℂ) (ρ * a)) := D.hΓd.continuousOn.mono D.hΓS
  have hΦc : ContinuousOn Φ (sphere (0 : ℂ) (ρ * a)) := D.hΦd.continuousOn.mono D.hΦS
  have hΓHS : ∀ z ∈ sphere (0 : ℂ) (ρ * a), IsHS (hermiteBasis ha) (Γ z) := fun z hz =>
    isHS_thermal_resolvent ha D.HΓ (D.hΓS hz) (hre z hz).1 (hre z hz).2
  have hΓhs : HSContinuousOn (hermiteBasis ha) Γ (sphere (0 : ℂ) (ρ * a)) :=
    hsContinuousOn_resolvent (hermiteBasis ha) D.HΓ (D.hΓS hS0) (hΓHS _ hS0) D.hΓS hΓc
  have hΦhs : HSContinuousOn (hermiteBasis ha) Φ (sphere (0 : ℂ) (ρ * a)) :=
    hsContinuousOn_resolvent (hermiteBasis ha) D.HΦ (D.hΦS hS0)
      (isHS_fuel_resolvent ha hν1 hν2 P.Vm D.HΦ (D.hΦS hS0)) D.hΦS hΦc
  have hSc : ContinuousOn (fun z => schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
      (sphere (0 : ℂ) (ρ * a)) := by
    refine ContinuousOn.congr (f := fun z => ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗) *
      (Γ z * ((1 - (P.ME.op : 𝓗 →L[ℂ] 𝓗) * Φ z) * ((P.Sr hν).op : 𝓗 →L[ℂ] 𝓗)))) ?_
      fun z _ => schurOp_eq_assoc _ _ _ _
    exact continuousOn_const.mul (hΓc.mul ((continuousOn_const.sub
      (continuousOn_const.mul hΦc)).mul continuousOn_const))
  have hJc : ContinuousOn (fun z => Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)))
      (sphere (0 : ℂ) (ρ * a)) := by
    intro z hz
    have hu := D.hunit z hz
    have h1 : ContinuousWithinAt (fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
        (sphere (0 : ℂ) (ρ * a)) z := continuousWithinAt_const.sub (hSc z hz)
    have h2 := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h2
    exact ContinuousAt.comp_continuousWithinAt
      (f := fun w => 1 - schurOp (P.Sr hν) P.ME (Γ w) (Φ w)) (x := z) h2 h1
  obtain ⟨h11', h22', hS'tc⟩ := tc_blocks_abstract (hermiteBasis ha) hΓhs hΦhs hJc
    ((P.Sr hν).op) (P.ME.op) (P.Bm.op) ((P.Cm hν).op)
  have h11 : TCContinuousOn (hermiteBasis ha) (fun z => blk₁₁ (R z - (Φ z).prodMap (Γ z)))
      (sphere (0 : ℂ) (ρ * a)) := by
    refine h11'.congr_ct _ fun z hz => ?_
    rw [(coupled_resolvent_blocks P ha hν1 hν2 hν D.HΓ D.HΦ D.HR (D.hΓS hz) (D.hΦS hz)
      (D.hRS hz) (D.hunit z hz)).1, aOneF_eq]
  have h22 : TCContinuousOn (hermiteBasis ha) (fun z => blk₂₂ (R z - (Φ z).prodMap (Γ z)))
      (sphere (0 : ℂ) (ρ * a)) := by
    refine h22'.congr_ct _ fun z hz => ?_
    rw [(coupled_resolvent_blocks P ha hν1 hν2 hν D.HΓ D.HΦ D.HR (D.hΓS hz) (D.hΦS hz)
      (D.hRS hz) (D.hunit z hz)).2, aOneF_eq]
  -- the two Riesz projections
  have hRcS : ContinuousOn R (sphere (0 : ℂ) (ρ * a)) := D.hRd.continuousOn.mono D.hRS
  have hRDc : ContinuousOn (fun z => (Φ z).prodMap (Γ z)) (sphere (0 : ℂ) (ρ * a)) := by
    have hL := (ContinuousLinearMap.prodMapL ℂ 𝓗 𝓗 𝓗 𝓗).continuous.comp_continuousOn
      (hΦc.prodMk hΓc)
    exact hL.congr fun z _ => rfl
  have hPP := rieszP_idem D.HR D.hRo D.hRd hr D.hRS
  have hfin : FiniteDimensional ℂ (LinearMap.range
      (rieszP R 0 (ρ * a) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) :=
    finiteDimensional_range_of_compact_idem
      (rieszP_compact D.HR hr.le D.hRS hRcS (D.hRS hS0) (D.hRc _)) hPP
  have hPΦ := rieszP_idem D.HΦ D.hΦo D.hΦd hr D.hΦS
  have hPΓ := rieszP_idem D.HΓ D.hΓo D.hΓd hr D.hΓS
  have hP₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) =
      (rieszP Φ 0 (ρ * a)).prodMap (rieszP Γ 0 (ρ * a)) := rieszP_prodMap hr.le hΦc hΓc
  have hP₀P₀ : rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) *
      rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) =
        rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) := by
    rw [hP₀]
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨p1, p2⟩ := p
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply]
    rw [← ContinuousLinearMap.mul_apply (rieszP Φ 0 (ρ * a)) (rieszP Φ 0 (ρ * a)), hPΦ,
      ← ContinuousLinearMap.mul_apply (rieszP Γ 0 (ρ * a)) (rieszP Γ 0 (ρ * a)), hPΓ]
  have hfΦ : FiniteDimensional ℂ (LinearMap.range (rieszP Φ 0 (ρ * a) : 𝓗 →ₗ[ℂ] 𝓗)) :=
    Module.finite_of_finrank_pos (by rw [D.hrankΦ]; norm_num)
  have hfΓ : FiniteDimensional ℂ (LinearMap.range (rieszP Γ 0 (ρ * a) : 𝓗 →ₗ[ℂ] 𝓗)) :=
    Module.finite_of_finrank_pos (by rw [D.hrankΓ]; norm_num)
  have hrank₀ : Module.finrank ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) = 2 := by
    rw [hP₀, finrank_range_prodMap, D.hrankΦ, D.hrankΓ]
  have hfin₀ : FiniteDimensional ℂ (LinearMap.range
      (rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) : 𝓗 × 𝓗 →ₗ[ℂ] 𝓗 × 𝓗)) :=
    Module.finite_of_finrank_pos (by rw [hrank₀]; norm_num)
  have hPdef : rieszP R 0 (ρ * a) = (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ * a), R z := by
    simp only [rieszP, cInt, one_smul]
  have hP₀def : rieszP (fun z => (Φ z).prodMap (Γ z)) 0 (ρ * a) =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, ρ * a), (Φ z).prodMap (Γ z) := by
    simp only [rieszP, cInt, one_smul]
  have hformula := rank_sub_rank_eq_circleIntegral (hermiteBasis ha) hr.le hRcS hRDc hPdef
    hP₀def hPP hP₀P₀ hfin hfin₀ h11 h22
  -- the trace identity on the circle
  have hid : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      btr₂ (hermiteBasis ha) (R z - (Φ z).prodMap (Γ z)) =
        -btr (hermiteBasis ha) (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
          schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) := fun z hz =>
    btr₂_coupled_eq P ha hν1 hν2 hν D.HΓ D.HΦ D.HR (D.hΓS hz) (D.hΦS hz) (D.hRS hz)
      (D.hunit z hz) (hΓHS z hz)
  -- the index
  obtain ⟨Vc, hVco, hVcS, hcd⟩ := D.hcU
  have hΓdA : ∀ z ∈ nonEig (ouGenLin ha), HasDerivAt Γ (-(Γ z * Γ z)) z := fun z hz =>
    D.HΓ.hasDerivAt_of_differentiableOn D.hΓo D.hΓd hz
  have hΦdA : ∀ z ∈ nonEig (commonLin ha hν1 hν2 P.Vm), HasDerivAt Φ (-(Φ z * Φ z)) z :=
    fun z hz => D.HΦ.hasDerivAt_of_differentiableOn D.hΦo D.hΦd hz
  have hSd : ∀ z ∈ nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm),
      HasDerivAt (fun w => schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
        (schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) z := fun z hz =>
    schurOp_hasDerivAt (P.Sr hν) P.ME (hΓdA z hz.1) (hΦdA z hz.2)
  have hW₁o : IsOpen (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) :=
    (D.hΓo.inter D.hΦo).inter hVco
  have hcont : ContinuousOn (fun z => 1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
      (nonEig (ouGenLin ha) ∩ nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) := fun z hz =>
    (continuousAt_const.sub (hSd z hz.1).continuousAt).continuousWithinAt
  have hV₀o := hcont.isOpen_inter_preimage hW₁o (Units.isOpen (R := 𝓗 →L[ℂ] 𝓗))
  have hSV₀ : sphere (0 : ℂ) (ρ * a) ⊆ (nonEig (ouGenLin ha) ∩
      nonEig (commonLin ha hν1 hν2 P.Vm) ∩ Vc) ∩
        (fun z => 1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) ⁻¹' {x | IsUnit x} := fun z hz =>
    ⟨⟨⟨D.hΓS hz, D.hΦS hz⟩, hVcS hz⟩, D.hunit z hz⟩
  have hsmall : ∀ z ∈ sphere (0 : ℂ) (ρ * a),
      ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ *
        ‖schurOp (P.Sr hν) P.ME (Γ z) (Φ z) - conjU U thresholdOp - cOut a ν P.μ z •
          InnerProductSpace.rankOne ℂ (U.symm uL) (U.symm vL)‖ < 1 := by
    intro z hz
    have h1 := D.hinv z hz
    have h2 := (reduction_transport U (schurOp (P.Sr hν) P.ME (Γ z) (Φ z))
      (cOut a ν P.μ z)).trans (D.hred z hz)
    have ha3 : 0 < a ^ 3 := by positivity
    calc ‖Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z))‖ *
          ‖schurOp (P.Sr hν) P.ME (Γ z) (Φ z) - conjU U thresholdOp - cOut a ν P.μ z •
            InnerProductSpace.rankOne ℂ (U.symm uL) (U.symm vL)‖
        ≤ (Kc * a ^ 2) * (1 / a ^ 3) :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)
      _ = Kc / a := by field_simp
      _ < 1 := by rw [div_lt_one ha]; exact hKa
  obtain ⟨he, heu⟩ := threshold_transport U
  have hindex := index_factor_abstract (hermiteBasis ha)
    (S := fun w => schurOp (P.Sr hν) P.ME (Γ w) (Φ w))
    (S' := fun z => schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) (c := cOut a ν P.μ)
    (c' := deriv (cOut a ν P.μ)) (conjU U thresholdOp) (e := U.symm eL) hr hV₀o hSV₀
    (fun z hz => hSd z hz.1.1)
    (fun z hz => (hcd.differentiableAt (hVco.mem_nhds hz.1.2)).hasDerivAt)
    ((hcd.deriv hVco).continuousOn.mono fun z hz => hz.1.2) (fun z hz => hz.2) hS'tc he heu
    D.hc0 hsmall D.hwind
  have hint : (∮ z in C(0, ρ * a), btr₂ (hermiteBasis ha) (R z - (Φ z).prodMap (Γ z))) = 0 := by
    rw [circleIntegral.integral_congr hr.le hid]
    have : (∮ z in C(0, ρ * a), -btr (hermiteBasis ha)
        (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
          schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z))) =
        -∮ z in C(0, ρ * a), btr (hermiteBasis ha)
          (Ring.inverse (1 - schurOp (P.Sr hν) P.ME (Γ z) (Φ z)) *
            schurDeriv (P.Sr hν) P.ME (Γ z) (Φ z)) := by
      simp [circleIntegral, intervalIntegral.integral_neg]
    rw [this, hindex, neg_zero]
  rw [hint, mul_zero, hrank₀, sub_eq_zero] at hformula
  exact_mod_cast hformula

/-- **Theorem `centralv4:two` for the constructed family**: fix `ν ∈ [1/2, 1)`, a small `μ₀` and
`0 < ρ ≤ 1/32`. For all large `β`, the circle `|z| = ρa` lies in the resolvent set of the coupled
operator `𝓛` and the disc `|z| < ρa` contains exactly two eigenvalues counted with algebraic
multiplicity: the Riesz projection has rank two. The coupled profile is the family's own
(`E = profE`, `F = profE·asmF`, `μ = mMu` at the matching zero). -/
theorem centralv4_two_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 32) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile)
        (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))),
        P.μ ∈ Icc 0 μ₀ ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        IsResolventOn (coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
          (P.Rm (ν := ν) (by linarith))) (nonEig (coupledLin ha hν1 hν2.le P.Vm P.Bm
          (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)))) R ∧
        sphere (0 : ℂ) (ρ * (mZero K K' β ν).2.2.2.1) ⊆ nonEig (coupledLin ha hν1 hν2.le P.Vm
          P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith))) ∧
        Module.finrank ℂ (LinearMap.range (rieszP R 0 (ρ * (mZero K K' β ν).2.2.2.1) :
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →ₗ[ℂ]
          (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) = 2 := by
  obtain ⟨β₁, Kc, -, hdata⟩ := central_count_family_data hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ1
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF (Kc + 1) hμ₀
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPμ, hPE, hPμ', hPF, D⟩ := hdata β (le_of_max_le_left hβ)
  obtain ⟨haA, -, -⟩ := hlarge β (le_of_max_le_right hβ) ν ⟨hν1, hν2.le⟩
  exact ⟨ha, P, R, hPμ, hPE, hPμ', hPF, D.HR, D.hRS, central_count_two D (by linarith)⟩

/-- Two nested projections `P₁P₂ = P₁` of the same finite rank: `P₁` is injective on the range of
`P₂`. -/
lemma injOn_range_of_nested {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P₁ P₂ : E →L[ℂ] E} (h12 : P₁ * P₂ = P₁)
    (hf1 : FiniteDimensional ℂ (LinearMap.range (P₁ : E →ₗ[ℂ] E)))
    (hf2 : FiniteDimensional ℂ (LinearMap.range (P₂ : E →ₗ[ℂ] E)))
    (hrk : Module.finrank ℂ (LinearMap.range (P₂ : E →ₗ[ℂ] E)) =
      Module.finrank ℂ (LinearMap.range (P₁ : E →ₗ[ℂ] E)))
    {w : E} (hw : P₂ w = w) (h1 : P₁ w = 0) : w = 0 := by
  set f : LinearMap.range (P₂ : E →ₗ[ℂ] E) →ₗ[ℂ] LinearMap.range (P₁ : E →ₗ[ℂ] E) :=
    (P₁ : E →ₗ[ℂ] E).restrict (fun x _ => LinearMap.mem_range_self _ x) with hf
  have hsurj : Function.Surjective f := by
    rintro ⟨y, x, rfl⟩
    refine ⟨⟨P₂ x, LinearMap.mem_range_self _ x⟩, ?_⟩
    apply Subtype.ext
    show P₁ (P₂ x) = P₁ x
    rw [← ContinuousLinearMap.mul_apply, h12]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrk).mpr hsurj
  have hwmem : w ∈ LinearMap.range (P₂ : E →ₗ[ℂ] E) := ⟨w, hw⟩
  have : f ⟨w, hwmem⟩ = 0 := by
    apply Subtype.ext
    show P₁ w = 0
    exact h1
  have h0 := hinj (this.trans (map_zero f).symm)
  exact congrArg Subtype.val h0

/-- **Theorem `centralv4:two`, last assertion: the two central eigenvalues are `o(a)`**. For
`0 < ρ₁ ≤ ρ₂ ≤ 1/32` and all large `β`, every eigenvalue of `𝓛` in `|z| < ρ₂a` lies in
`|z| < ρ₁a`; as `ρ₁` is arbitrary, the maximum of their absolute values divided by `a` tends to
zero. -/
theorem centralv4_two_small {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν μ₀ ρ₁ ρ₂ : ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hμ₀ : 0 < μ₀) (hμ₀s : μ₀ ≤ (1 - ν) / 400)
    (hρ0 : 0 < ρ₁) (hρ12 : ρ₁ ≤ ρ₂) (hρ2 : ρ₂ ≤ 1 / 32) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile), P.μ ∈ Icc 0 μ₀ ∧
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x *
          asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        ∀ (w : (ouDomain ha).prod (ouDomain ha)) (lam : ℂ),
          (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ≠ 0 →
          coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
            (P.Rm (ν := ν) (by linarith)) w = lam • (w : Lp ℂ 2 (ouMeasure
              (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →
          ‖lam‖ < ρ₂ * (mZero K K' β ν).2.2.2.1 → ‖lam‖ < ρ₁ * (mZero K K' β ν).2.2.2.1 := by
  obtain ⟨β₁, Kc, -, hdata⟩ := central_count_family_data₂ hF hν1 hν2 hμ₀ hμ₀s hρ0 hρ12 hρ2
  obtain ⟨β₂, hlarge⟩ := family_a_mu_large hF (Kc + 1) hμ₀
  refine ⟨max β₁ β₂, fun β hβ => ?_⟩
  obtain ⟨ha, P, Γ, Φ, R, Ps, hPs, hPμ, hPE, hPμ', hPF, D₁, D₂⟩ := hdata β (le_of_max_le_left hβ)
  obtain ⟨haA, -, -⟩ := hlarge β (le_of_max_le_right hβ) ν ⟨hν1, hν2.le⟩
  refine ⟨ha, P, hPμ, hPE, hPμ', hPF, fun w lam hw0 hw hlam => ?_⟩
  have hK : Kc < (mZero K K' β ν).2.2.2.1 := by linarith
  have hrk1 := central_count_two D₁ hK
  have hrk2 := central_count_two D₂ hK
  rcases eq_or_lt_of_le hρ12 with heq | hlt
  · rw [heq]; exact hlam
  by_contra hge
  push_neg at hge
  have hr1 := D₁.hr
  have hr2 := D₂.hr
  have hRc1 : ContinuousOn R (sphere (0 : ℂ) (ρ₁ * (mZero K K' β ν).2.2.2.1)) :=
    D₁.hRd.continuousOn.mono D₁.hRS
  have hRc2 : ContinuousOn R (sphere (0 : ℂ) (ρ₂ * (mZero K K' β ν).2.2.2.1)) :=
    D₂.hRd.continuousOn.mono D₂.hRS
  have hwT : coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith))
      (P.Rm (ν := ν) (by linarith)) w = lam • (w : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
        Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := hw
  -- `λ` is not on the inner circle
  rcases eq_or_lt_of_le hge with hon | hout
  · apply hw0
    have hS := D₁.hRS (show lam ∈ sphere (0 : ℂ) (ρ₁ * (mZero K K' β ν).2.2.2.1) by
      rw [mem_sphere_zero_iff_norm]; exact hon.symm)
    exact hS w hwT
  -- otherwise `P₂w = w`, `P₁w = 0`
  have hP2 := rieszP_eigen_in D₂.HR hr2.le D₂.hRS hRc2 w hwT (by rwa [dist_zero_right])
  have hP1 := rieszP_eigen_out D₁.HR hr1.le D₁.hRS hRc1 w hwT (by rwa [dist_zero_right])
  have h12 := rieszP_mul_of_inside D₁.HR hr1.le hr2.le D₁.hRS D₂.hRS hRc1 hRc2
    (closedBall_subset_ball (by nlinarith))
  have hf1 : FiniteDimensional ℂ (LinearMap.range (rieszP R 0 (ρ₁ * (mZero K K' β ν).2.2.2.1) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        →ₗ[ℂ] (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) :=
    Module.finite_of_finrank_pos (by rw [hrk1]; norm_num)
  have hf2 : FiniteDimensional ℂ (LinearMap.range (rieszP R 0 (ρ₂ * (mZero K K' β ν).2.2.2.1) :
      (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))
        →ₗ[ℂ] (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)))) :=
    Module.finite_of_finrank_pos (by rw [hrk2]; norm_num)
  exact hw0 (injOn_range_of_nested h12 hf1 hf2 (by rw [hrk1, hrk2]) hP2 hP1)

end ThermoBlowup
