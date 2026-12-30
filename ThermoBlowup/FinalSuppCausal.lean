import ThermoBlowup.DynStmt3

/-!
# Proposition `ct17:causal`, parts (i) and (ii)

(i) The integral of a nonnegative measurement of the causal kernel over the past is at most the two-sided integral.
(ii) The impulses `(φ_i(s), 0)` and the pair source `(−F_s, 1)` lie in the stable spectral subspace of `B_s`, so their
two-sided kernels vanish for `τ < 0` and the two forms coincide (supplement to `FinB5a.lean`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup ThermoBlowup.Dyn

section Causal

variable {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}

/-- For `τ ≥ 0` the two-sided kernel `𝖪_s(τ)` and the causal kernel `e^{τB_s}P_s^−` coincide. -/
theorem splitKernel_eq_causalKernel (S : FiveModeData ν β a wPin D) {τ : ℝ} (hτ : 0 ≤ τ)
    (x : AugSpace a) : S.splitKernel τ x = S.causalKernel τ x := by
  unfold FiveModeData.splitKernel FiveModeData.causalKernel
  by_cases h : 0 < τ
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg (not_lt.mpr hτ), if_neg h]

/-- **Proposition `ct17:causal`, (i).** For every source `G_t` and every nonnegative measurement `N` of the output, the
causal integral over `[s₀, s]` is at most the two-sided integral over `[s₀, S₁]`: a bound of the form
`∫ N(𝖪_s(s − t)G_t) dt ≤ M` holds with the same right-hand side for `∫_{s₀}^s N(e^{(s−t)B_s}P_s^−G_t) dt`. -/
theorem causal_integral_le_split (S : FiveModeData ν β a wPin D) {N : AugSpace a → ℝ}
    (hN : ∀ x, 0 ≤ N x) (G : ℝ → AugSpace a) {s₀ s S₁ : ℝ} (hs : s ∈ Icc s₀ S₁)
    (hint : IntegrableOn (fun t => N (S.splitKernel (s - t) (G t))) (Icc s₀ S₁)) :
    IntegrableOn (fun t => N (S.causalKernel (s - t) (G t))) (Icc s₀ s) ∧
    (∫ t in Icc s₀ s, N (S.causalKernel (s - t) (G t))) ≤
      ∫ t in Icc s₀ S₁, N (S.splitKernel (s - t) (G t)) := by
  have hsub : Icc s₀ s ⊆ Icc s₀ S₁ := Icc_subset_Icc_right hs.2
  have heq : ∀ t ∈ Icc s₀ s, N (S.splitKernel (s - t) (G t)) = N (S.causalKernel (s - t) (G t)) := fun t ht => by
    rw [splitKernel_eq_causalKernel S (sub_nonneg.mpr ht.2)]
  refine ⟨(hint.mono_set hsub).congr_fun heq measurableSet_Icc, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Icc heq]
  exact setIntegral_mono_set hint (Eventually.of_forall fun t => hN _) (Eventually.of_forall fun x hx => hsub hx)

/-- The unstable rows vanish on the central columns `(φ_i, 0)`, `i ∈ {s, amp}`. -/
theorem PsiAug_central (S : FiveModeData ν β a wPin D) {i j : ModeIdx} (hi : i ∈ centralModes)
    (hj : j ∈ unstableModes) (c : ℂ) : S.PsiAug j (c • (S.phi i : H2Space a), 0) = 0 := by
  have hne : j ≠ i := by
    rintro rfl
    simp only [centralModes, unstableModes, Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> simp at hj
  simp only [FiveModeData.PsiAug, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', zero_smul,
    add_zero, map_smul, S.hbiorth, ite_eq_right hne, smul_zero]

/-- The unstable rows vanish on the pair direction `(−F_a, 1)`. -/
theorem PsiAug_pair (S : FiveModeData ν β a wPin D) (j : ModeIdx) (c : ℂ) :
    S.PsiAug j (-(c • refColAt ν β a), c) = 0 := by
  simp only [FiveModeData.PsiAug, ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', neg_add_cancel,
    map_zero]

/-- **Proposition `ct17:causal`, (ii).** The two-sided kernels of the central impulses `(φ_i(s), 0)` and of the pair
`(−F_s, 1)` vanish for `τ < 0`. -/
theorem splitKernel_neg_of_stable (S : FiveModeData ν β a wPin D) {τ : ℝ} (hτ : τ < 0) {x : AugSpace a}
    (hx : ∀ j ∈ unstableModes, S.PsiAug j x = 0) : S.splitKernel τ x = 0 := by
  unfold FiveModeData.splitKernel
  rw [if_neg (not_lt.mpr hτ.le), if_pos hτ, neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [hx j hj, zero_smul, smul_zero]

/-- **Proposition `ct17:causal`, (ii): the two forms coincide.** If the source `G_t` lies in the stable spectral subspace
of `B_s` for every `t` (this is the case for `c_t(φ_i(s), 0)` and `c_t(−F_s, 1)`), then
`∫_{s₀}^{S₁} 𝖪_s(s − t)G_t dt = ∫_{s₀}^s e^{(s−t)B_s}P_s^−G_t dt`. -/
theorem split_integral_eq_causal (S : FiveModeData ν β a wPin D) (G : ℝ → AugSpace a)
    (hG : ∀ t, ∀ j ∈ unstableModes, S.PsiAug j (G t) = 0) {s₀ s S₁ : ℝ} (hs : s ∈ Icc s₀ S₁) :
    (∫ t in Icc s₀ S₁, S.splitKernel (s - t) (G t)) =
      ∫ t in Icc s₀ s, S.causalKernel (s - t) (G t) := by
  have hsub : Icc s₀ s ⊆ Icc s₀ S₁ := Icc_subset_Icc_right hs.2
  rw [← setIntegral_congr_fun measurableSet_Icc fun t (ht : t ∈ Icc s₀ s) =>
    splitKernel_eq_causalKernel S (sub_nonneg.mpr ht.2) (G t)]
  refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Icc hsub fun t ht => ?_).symm.symm
  have hts : s < t := by
    by_contra h
    exact ht.2 ⟨ht.1.1, not_lt.mp h⟩
  exact splitKernel_neg_of_stable S (sub_neg.mpr hts) (hG t)

end Causal

end ThermoBlowup.Dyn.Final
