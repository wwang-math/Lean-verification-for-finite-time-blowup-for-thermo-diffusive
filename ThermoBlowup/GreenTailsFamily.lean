/-
# Corollary `greenV4:tails` for the constructed family

The input of Corollary `greenV4:tails` is the size of the profile masses: with
`D_P = (c₀ - P, ∞)`, the cut `J = D_P ∩ [-K log P, K log P]`, `M_all = ∫_{D_P} q_βf_β` and
`M_tail = ∫_{D_P ∖ J} q_βf_β`. For the constructed family (`ext_tails`, Lemma `extcutv4:tails`):
for every `N > 0` there is a fixed `K_N` with `M_tail ≤ P^{-N}` and `M_all ≤ 2`, for all large
`β`, uniformly in `ν`, at the matching zero (`P` the maximum-defined scale). Hence the
Hilbert–Schmidt chain of `greenV4:tails` (`hs_tail_chain`) gives: whenever the omitted kernel
satisfies `HS² ≤ P²B²·2M_allM_tail` (the bracket bound `B = C(R^{-1/2} + P²R^{-3/2})`),
`HS ≤ 2PB·P^{-N/2}`.
-/
import ThermoBlowup.GreenScalar
import ThermoBlowup.ExtTails

open Real Set Filter MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 1000000 in
/-- **Corollary `greenV4:tails` for the constructed family.** For every `N > 0` there is a fixed
logarithmic cut `K_N > 0` such that for all sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`,
at the matching zero (with a maximum point `ξm` of `w` and `P = (2e^{w(ξm)}/ν)^{1/2}`):
`0 ≤ M_all ≤ 2`, `0 ≤ M_tail ≤ P^{-N}`, and every `HS, B ≥ 0` with
`HS² ≤ P²B²(2M_allM_tail)` satisfy `HS ≤ 2PB·P^{-N/2}`. -/
theorem green_tails_family (hF : ColdFamily K K') {N : ℝ} (hN : 0 < N) :
    ∃ KN : ℝ, 0 < KN ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        0 ≤ ∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η ∧
        (∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤ 2 ∧
        0 ≤ (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * log (asmP K K' β ν y ξm))),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
          (∫ η in Ioi (KN * log (asmP K K' β ν y ξm)),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ∧
        (∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * log (asmP K K' β ν y ξm))),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) +
          (∫ η in Ioi (KN * log (asmP K K' β ν y ξm)),
            momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) ≤
          asmP K K' β ν y ξm ^ (-N) ∧
        ∀ {HS B : ℝ}, 0 ≤ HS → 0 ≤ B →
          HS ^ 2 ≤ asmP K K' β ν y ξm ^ 2 * B ^ 2 *
            (2 * (∫ η in Ioi (innerC0 - asmP K K' β ν y ξm),
              momQ K K' β ν y (asmP K K' β ν y ξm) η * momF K K' β ν y (asmP K K' β ν y ξm) η) *
              ((∫ η in (innerC0 - asmP K K' β ν y ξm)..(-(KN * log (asmP K K' β ν y ξm))),
                momQ K K' β ν y (asmP K K' β ν y ξm) η *
                  momF K K' β ν y (asmP K K' β ν y ξm) η) +
               (∫ η in Ioi (KN * log (asmP K K' β ν y ξm)),
                momQ K K' β ν y (asmP K K' β ν y ξm) η *
                  momF K K' β ν y (asmP K K' β ν y ξm) η))) →
          HS ≤ 2 * asmP K K' β ν y ξm * B * asmP K K' β ν y ξm ^ (-(N / 2)) := by
  obtain ⟨KN, hKN, βT, hT⟩ := ext_tails hF hN
  obtain ⟨βA, hA⟩ := asm_facts hF
  refine ⟨KN, hKN, max βT βA, fun β hβ ν hν y hy hG => ?_⟩
  have F := hA β (le_trans (le_max_right _ _) hβ) ν hν y hy hG
  obtain ⟨ξm, hξm, hmax, hlt, htail, hall, -⟩ := hT β (le_trans (le_max_left _ _) hβ) ν hν y hy hG
  refine ⟨ξm, hξm, hmax, ?_⟩
  set P := asmP K K' β ν y ξm with hPdef
  have hν0 : 0 < ν := by linarith [hν.1]
  have hP0 : 0 < P := by
    rw [hPdef]; unfold asmP
    exact Real.sqrt_pos.mpr (by positivity)
  -- the integrand is nonnegative on `[c₀ - P, ∞)`
  have hnn : ∀ η, innerC0 - P ≤ η → 0 ≤ momQ K K' β ν y P η * momF K K' β ν y P η := by
    intro η hη
    have hx : 0 ≤ 1 + (η - innerC0) / P := by
      have : -1 ≤ (η - innerC0) / P := by
        rw [le_div_iff₀ hP0]; linarith
      linarith
    have hq : 0 ≤ momQ K K' β ν y P η := by unfold momQ; positivity
    have hf : 0 ≤ momF K K' β ν y P η := by unfold momF; exact (F.fpos _ hx).le
    exact mul_nonneg hq hf
  have hP1 : 1 ≤ P := by
    have hR2 := F.hR2
    have hR1 := F.hR1
    have hR0 : 0 < aR β y := by linarith
    have hE : Pstar y.2.2.2.1 ^ 2 / (50 * aR β y ^ 2) ≤ exp (asmW K K' β ν y ξm) :=
      (F.hotE (aR β y) le_rfl).1.trans (Real.exp_le_exp.mpr (hmax _ (by linarith)))
    have hR4 : aR β y ^ 2 ≤ 4 := by nlinarith
    have hbig : 2 * ν ≤ Pstar y.2.2.2.1 ^ 2 / (50 * aR β y ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h8 := F.hPb
      have h16 : (10 : ℝ) ^ 16 ≤ Pstar y.2.2.2.1 ^ 2 := by nlinarith
      have hν1 := hν.2
      nlinarith
    have hP2 : 1 ≤ P ^ 2 := by
      rw [hPdef]; unfold asmP
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ hν0]
      linarith
    nlinarith
  have hlogP : 0 ≤ log P := Real.log_nonneg hP1
  have hcut : innerC0 - P ≤ -(KN * log P) := hlt.le
  have hKl : 0 ≤ KN * log P := mul_nonneg hKN.le hlogP
  -- the masses
  have hMall0 : 0 ≤ ∫ η in Ioi (innerC0 - P), momQ K K' β ν y P η * momF K K' β ν y P η :=
    setIntegral_nonneg measurableSet_Ioi fun η hη => hnn η (le_of_lt hη)
  have hT1 : 0 ≤ ∫ η in (innerC0 - P)..(-(KN * log P)),
      momQ K K' β ν y P η * momF K K' β ν y P η :=
    intervalIntegral.integral_nonneg hcut fun η hη => hnn η hη.1
  have hT2 : 0 ≤ ∫ η in Ioi (KN * log P), momQ K K' β ν y P η * momF K K' β ν y P η :=
    setIntegral_nonneg measurableSet_Ioi fun η hη => hnn η (by
      have := mem_Ioi.mp hη; linarith)
  refine ⟨hMall0, hall, by linarith, htail, ?_⟩
  intro HS B hHS hB hsq
  set Mall := ∫ η in Ioi (innerC0 - P), momQ K K' β ν y P η * momF K K' β ν y P η
  set Mtail := (∫ η in (innerC0 - P)..(-(KN * log P)), momQ K K' β ν y P η * momF K K' β ν y P η) +
    ∫ η in Ioi (KN * log P), momQ K K' β ν y P η * momF K K' β ν y P η
  have hMt0 : 0 ≤ Mtail := by linarith
  have hM : 0 ≤ 2 * Mall * Mtail := by positivity
  have h1 := hs_tail_chain hHS hP0.le hB hM hsq
  -- `2M_allM_tail ≤ 4P^{-N}`
  have hPN : 0 < P ^ (-N) := Real.rpow_pos_of_pos hP0 _
  have h2 : 2 * Mall * Mtail ≤ 4 * P ^ (-N) := by
    have := mul_le_mul hall htail hMt0 (by norm_num)
    linarith
  have h3 : √(2 * Mall * Mtail) ≤ 2 * P ^ (-(N / 2)) := by
    have e : 4 * P ^ (-N) = (2 * P ^ (-(N / 2))) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (P ^ (-(N / 2))) 2, ← Real.rpow_mul hP0.le]
      norm_num
    calc √(2 * Mall * Mtail) ≤ √(4 * P ^ (-N)) := Real.sqrt_le_sqrt h2
      _ = 2 * P ^ (-(N / 2)) := by
        rw [e, Real.sqrt_sq (by positivity)]
  have hPB : 0 ≤ P * B := mul_nonneg hP0.le hB
  calc HS ≤ P * B * √(2 * Mall * Mtail) := h1
    _ ≤ P * B * (2 * P ^ (-(N / 2))) := mul_le_mul_of_nonneg_left h3 hPB
    _ = 2 * P * B * P ^ (-(N / 2)) := by ring

end ThermoBlowup
