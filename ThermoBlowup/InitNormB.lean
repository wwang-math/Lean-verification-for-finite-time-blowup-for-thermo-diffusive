import ThermoBlowup.InitNormA

/-!
# Proposition `rc9:initialstate`: the norms of the unstable columns of the final family
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- Admissible cuts with all widths at least `K`. -/
lemma bigCuts (K : ℝ) : ∃ C : CutsData, C.H = 6 ∧ K ≤ C.Kin ∧ K ≤ C.K ∧ K ≤ C.M := by
  obtain ⟨C, hC⟩ : ∃ C : CutsData, C = PF.mkCutsData 6 4 8 (max K 1) 1 1 1 1 le_rfl le_rfl le_rfl
      (lt_of_lt_of_le one_pos (le_max_right _ _)) one_pos one_pos one_pos le_rfl := ⟨_, rfl⟩
  have h1 : K ≤ max K 1 := le_max_left _ _
  have h2 : (1 : ℝ) ≤ max K 1 := le_max_right _ _
  have e1 : C.Kin = max (2 * max K 1 + 5) (20 * (6 + 1) + 6) := by rw [hC]; rfl
  have k1 : K ≤ C.Kin := by rw [e1]; exact le_trans (by linarith) (le_max_left _ _)
  have k0 : 0 ≤ C.Kin := by rw [e1]; exact le_trans (by linarith) (le_max_left _ _)
  have k2 : C.Kin ≤ C.K := by
    have h3 := C.hK_ge_out
    have h4 := C.hKout_eq
    have := abs_nonneg innerC0
    linarith
  have k3 : C.Kin ≤ C.M := by linarith [C.hM_gt_Kin]
  exact ⟨C, by rw [hC]; rfl, k1, k1.trans k2, k1.trans k3⟩

/-- `ϖ₂ ≤ P^κ`. -/
theorem frameVarpi_frame2_le {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (Np : PosPoly) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
      frameVarpi ν β ((Φ.PF.five β hβ).eig .frame2) Np ≤ Dyn.refP ν β ^ κ := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have hlog : ∀ᶠ β : ℝ in atTop, (Np.coeff 0)⁻¹ ≤ β := eventually_ge_atTop _
  filter_upwards [frameVarpi_frame1_le Φ Np hκ, frame_eigs Φ (ε := 1 / 4) (by norm_num), ev_scales hν, hlog]
    with β h1 h2 ⟨s1, s2, s3, _, s5, _⟩ h3 hβ
  obtain ⟨e1, e2⟩ := h2 hβ
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  refine le_trans ?_ (h1 hβ)
  have hle : (Φ.PF.five β hβ).eig .frame1 ≤ (Φ.PF.five β hβ).eig .frame2 := by
    have h5 : (Φ.PF.five β hβ).eig .frame1 / refA ν β ≤ (Φ.PF.five β hβ).eig .frame2 / refA ν β := by
      have k1 := (abs_le.mp e1).2
      have k2 := (abs_le.mp e2).1
      linarith
    exact (div_le_div_iff_of_pos_right ha0).mp h5
  unfold frameVarpi
  have hN0 : 0 < Np.coeff 0 := Np.pos_zero
  have hbase : 1 ≤ Np.eval (refA ν β) * Dyn.refP ν β := by
    have k1 : Np.coeff 0 ≤ Np.eval (refA ν β) := Np.eval_ge_const ha0.le
    have k2 : (Np.coeff 0)⁻¹ ≤ Dyn.refP ν β := h3.trans s5
    calc (1 : ℝ) = Np.coeff 0 * (Np.coeff 0)⁻¹ := (mul_inv_cancel₀ hN0.ne').symm
      _ ≤ Np.eval (refA ν β) * Dyn.refP ν β :=
        mul_le_mul k1 k2 (inv_nonneg.mpr hN0.le) (hN0.le.trans k1)
  refine Real.rpow_le_rpow_of_exponent_le hbase ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hν0.le)
  unfold frameDelta
  refine add_le_add_left (max_le_max le_rfl ?_) _
  refine sub_le_sub_left ?_ 1
  exact div_le_div_of_nonneg_right (by linarith) ha0.le

set_option maxHeartbeats 1000000 in
/-- **The norms of the unstable columns**: `c_j = 1`, `|k_j| ≤ 1`, `‖χ_j‖_{Y₀} ≤ N(a)P^κ`, `‖φ_j‖_{X²} ≤ N(a)√P` for the
frame, `|c_f| ≤ N(a)`, `|k_f| ≤ N(a)/P`, `‖φ_f‖_{X²} ≤ N(a)P`. -/
theorem ev_columns {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) (hF : FinalColumns Φ.PF) (M : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ N : PosPoly, ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
      (∀ j ∈ frameModes, (Φ.PF.five β hβ).pinCoeff j = 1 ∧ |(Φ.PF.five β hβ).kMode j| ≤ 1 ∧
        y0FnNorm (refA ν β) (Dyn.refP ν β) M (profEvalE ν β) ((Φ.PF.five β hβ).chiU j) ((Φ.PF.five β hβ).chiV j) ≤
          N.eval (refA ν β) * Dyn.refP ν β ^ κ ∧
        x2Norm (refA ν β) ((Φ.PF.five β hβ).phiU j) ((Φ.PF.five β hβ).phiV j) ≤ N.eval (refA ν β) * √(Dyn.refP ν β)) ∧
      |(Φ.PF.five β hβ).pinCoeff .fast| ≤ N.eval (refA ν β) ∧
      |(Φ.PF.five β hβ).kMode .fast| ≤ N.eval (refA ν β) / Dyn.refP ν β ∧
      x2Norm (refA ν β) ((Φ.PF.five β hβ).phiU .fast) ((Φ.PF.five β hβ).phiV .fast) ≤ N.eval (refA ν β) * Dyn.refP ν β := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  have h23 : 2 / 3 ≤ ν := Φ.two_thirds_lt.le
  obtain ⟨Np, h0⟩ := PF.profileHypH1_H9_unif
  obtain ⟨K1, -, h1⟩ := hF.pinned h23 Φ.hν2 Np (1 / 800) 40000 (1 / 100) 21 6 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨K2, K3, -, -, h2⟩ := hF.fastcol h23 Φ.hν2 Np (1 / 800) 40000 (1 / 100) 21 6 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨K4, -, h3⟩ := hF.Qfree h23 Φ.hν2 Np (1 / 800) 40000 (1 / 100) 21 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C, hC1, hC2, hC3, hC4⟩ := bigCuts (max (max K1 K2) (max (max K3 K4) M))
  simp only [max_le_iff] at hC2 hC3 hC4
  obtain ⟨N1, β1, hb1, h1⟩ := h1 C hC1.le hC2.1.1
  obtain ⟨N2, β2, hb2, h2⟩ := h2 C hC1.le hC2.1.2 hC3.2.1.1
  obtain ⟨N3, β3, hb3, h3⟩ := h3 C hC4.2.1.2
  obtain ⟨β4, h0⟩ := h0 C
  obtain ⟨β5, -, h5⟩ := columns_contDiff Φ.PF
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = √(∫ x in Ioi (0 : ℝ), (1 + x) ^ ((2 * 1 : ℕ) : ℝ) * gw 1 x) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; exact Real.sqrt_nonneg _
  refine ⟨N1.add (N2.mul (PosPoly.const (c₁ + 1) (by linarith))), ?_⟩
  filter_upwards [eventually_ge_atTop β1, eventually_ge_atTop β2, eventually_ge_atTop β3, eventually_ge_atTop β4,
    eventually_ge_atTop β5, ev_scales hν, frameVarpi_frame1_le Φ Np hκ, frameVarpi_frame2_le Φ Np hκ,
    frame_eigs Φ (ε := 1 / 4) (by norm_num)]
    with β b1 b2 b3 b4 b5 ⟨s1, s2, s3, _, s5, _⟩ w1 w2 e hβ
  have ha0 : 0 < refA ν β := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β := by linarith
  have hprof := h0 β b4 ν hν
  obtain ⟨hQ, -⟩ := h3 β hβ b3 hprof
  have n1 := N1.eval_nonneg ha0.le
  have n2 := N2.eval_nonneg ha0.le
  rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const]
  have hN2 : N2.eval (refA ν β) ≤ N1.eval (refA ν β) + N2.eval (refA ν β) * (c₁ + 1) := by
    have := mul_nonneg n2 hc₁0; linarith
  have hN1 : N1.eval (refA ν β) ≤ N1.eval (refA ν β) + N2.eval (refA ν β) * (c₁ + 1) := by
    have := mul_nonneg n2 (by linarith : 0 ≤ c₁ + 1); linarith
  refine ⟨?_, ?_⟩
  · intro j hj
    have hju : j ∈ unstableModes := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [unstableModes, Finset.mem_insert, Finset.mem_singleton]
      tauto
    obtain ⟨-, -, p1, -, p3, -⟩ := h1 β hβ b1 hprof j hj (hQ j hju)
    have hcj : (Φ.PF.five β hβ).pinCoeff j = 1 := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact (Φ.PF.five β hβ).hnorm_frame1
      · exact (Φ.PF.five β hβ).hnorm_frame2
    have hw : frameVarpi ν β ((Φ.PF.five β hβ).eig j) Np ≤ Dyn.refP ν β ^ κ := by
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact w1 hβ
      · exact w2 hβ
    have hlam : 0 ≤ (Φ.PF.five β hβ).eig j := by
      obtain ⟨e1, e2⟩ := e hβ
      simp only [frameModes, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · have k := (abs_le.mp e1).1
        have k' : 0 ≤ (Φ.PF.five β hβ).eig .frame1 / refA ν β := by linarith
        have := mul_nonneg k' ha0.le
        rwa [div_mul_cancel₀ _ ha0.ne'] at this
      · have k := (abs_le.mp e2).1
        have k' : 0 ≤ (Φ.PF.five β hβ).eig .frame2 / refA ν β := by linarith
        have := mul_nonneg k' ha0.le
        rwa [div_mul_cancel₀ _ ha0.ne'] at this
    rw [hcj, abs_one, mul_one] at p1 p3
    refine ⟨hcj, ?_, ?_, ?_⟩
    · unfold FiveModeData.kMode
      rw [hcj, mul_one, abs_of_nonneg (by positivity), div_le_one (by linarith)]
      linarith
    · obtain ⟨-, -, -, -, hc⟩ := h5 β hβ b5
      refine (PF.y0FnNorm_mono_M hP1 hC4.2.2 (hc j).2.2.1.continuous.continuousOn (hc j).2.2.2.continuous.continuousOn).trans
        (p1.trans ?_)
      exact mul_le_mul hN1 hw (Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha0.le) hP0.le) _) (n1.trans hN1)
    · exact p3.trans (mul_le_mul_of_nonneg_right hN1 (Real.sqrt_nonneg _))
  · obtain ⟨p1, -, -, -, -, p5, p6⟩ := h2 β hβ b2 hprof (hQ .fast (by simp [unstableModes]))
    refine ⟨p5.trans hN2, p6.trans (div_le_div_of_nonneg_right hN2 hP0.le), ?_⟩
    obtain ⟨-, -, -, -, hc⟩ := h5 β hβ b5
    refine (VIIA.x2Norm_le_of_poly_bound (M := N2.eval (refA ν β) * Dyn.refP ν β) ha1 (mul_nonneg n2 hP0.le) 1
      (hc .fast).1.continuous.measurable (hc .fast).2.1.continuous.measurable fun x hx => ?_).trans ?_
    · rw [pow_one]; exact (p1 x hx).1
    · rw [← hc₁]
      have k1 : N2.eval (refA ν β) * Dyn.refP ν β * c₁ = N2.eval (refA ν β) * c₁ * Dyn.refP ν β := by ring
      rw [k1]
      refine mul_le_mul_of_nonneg_right ?_ hP0.le
      linarith

end ThermoBlowup.Datum
