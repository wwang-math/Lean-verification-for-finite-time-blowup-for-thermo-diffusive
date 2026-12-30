import ThermoBlowup.CentralSp9a

open Real Set Filter Topology MeasureTheory
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.CentralSp

section ForcingFamily

set_option maxHeartbeats 600000 in
/-- **Complete Lemma `centralenvv4:forcing` for the constructed family** (`paper.txt` lines
17762–17843): for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width
`K_strip ≥ 0`, hot decay exponent `H > 0`, and eigenvalue-derivative polynomial bound
`(C_ld, k_ld)`, for all sufficiently large `β`, with the actual matching velocities
`aDot = β a'`, `μDot = β μ'` (`AmpGamma.fixedCut_sharp`), profile derivatives `wDot, rDot`
(`ProfileMult.profile_H6_dot` + `dot_continuousOn_family`), and actual central columns
`φS, φA`, BOTH forcings `F_i = (𝓛̇ - λ̇_i) φ_i` (`i ∈ {s, amp}`) satisfy:
1. Exact equation `centralenvv4:equation` (`forcing_eq_diff_eigen`) and a.e. identification
   `forcingVec_ae` with continuous real components `(F_{i,u}, F_{i,v})` on `[0, ∞)`;
2. Reaction-derivative bound `‖𝓑_β φ_i‖_X ≤ N(a)` (`ampparamv4:reaction`);
3. Global Gaussian norm `‖F_i‖_{X²} ≤ N(a) P`;
4. Sharp hot forcing `centralenvv4:forcinghot` on the entire half-line `x ≥ x_h`:
   `|F_{i,u}(x)| ≤ N_H(a) P^{-H} (1 + x)^{1/2}`, `|F_{i,v}(x)| ≤ N_H(a) P^{-1} (1 + x)^{1/2}`;
5. Cold forcing `|F_{i,u}(x)| + |F_{i,v}(x)| ≤ N(a)` on `[0, x_c]`;
6. Strip forcing `|F_{i,u}(x)| + |F_{i,v}(x)| ≤ N(a) P^2` on `I_{K_h}` (containing `I_{K_strip}`). -/
theorem centralenvv4_forcing_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ r K_strip H C_ld : ℝ} {k_ld : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hK_strip : 0 ≤ K_strip)
    (hH0 : 0 < H) (hCld0 : 0 ≤ C_ld) :
    ∃ (K_h C_B C_F C_hot C_cold C_str C_h N_mode N_D KA KN Cq : ℝ),
      K_strip ≤ K_h ∧ 100 ≤ K_h ∧ 50 * (H + 5) ≤ K_h ∧
      0 ≤ C_B ∧ 0 ≤ C_F ∧ 0 ≤ C_hot ∧ 0 ≤ C_cold ∧ 0 ≤ C_str ∧
      0 ≤ C_h ∧ 0 ≤ N_mode ∧ 0 ≤ N_D ∧ 0 ≤ KA ∧ 0 ≤ KN ∧ 0 < Cq ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (R : ℂ → ((Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ]
            (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
              Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))))
          (Ps lamS lamA a' z' μ' : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          let aDot := β * a'
          let μDot := β * μ'
          let wD := wDot K K' ν β
          let rD := rDot K K' ν β
          -- Profile, scale, velocities, and actual columns
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ a ∧ 100 ≤ Ps ∧
          DirectHyp a ν Pr.μ Ps innerC0 Cq Pr.E Pr.F
            (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν)) ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.2.1) a' β ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.1) z' β ∧
          HasDerivAt (fun b => mMu K ν (mZero K K' b ν).2.2.2.1 (mZero K K' b ν).2.2.1) μ' β ∧
          |aDot| ≤ 3 ∧ |μDot| ≤ 4 * Pr.μ ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧ |lamS * ((1 - ν) * Ps / a ^ 4) + 1| ≤ 1 / 2 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) •
            (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ = 1 ∧
          star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS ∧
          |lamA| ≤ KA * (a + 1) ^ 21 * Pr.μ ∧ |lamA| ≤ 1 ∧
          |lamA| < 2 * a * N₀ / kumG (a / 2) ∧
          2 * a * N₀ / kumG (a / 2) ≤ 12 * N₀ * a ^ 2 / Ps ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) •
            (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) ∧
          ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 0 = 1 ∧
          ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ KN * (a + 1) ^ 2 ∧
          star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA ∧
          ψA (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1 ∧
          ‖ψA‖ ≤ KN * (a + 1) ^ 19 ∧
          -- Strip, hot, and dilation bounds on `φS, φA` (reused by `centralenvv4:hot, spatial`)
          (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * (a + 1) ^ 22) ∧
          (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
              N_mode * (a + 1) ^ 22) ∧
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
              C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
              C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
              C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
            ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
              C_h * (a + 1) ^ 22 * (|lamS| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ))) ∧
          (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
              C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
            ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
              C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
              C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
            ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
              C_h * (a + 1) ^ 22 * (|lamA| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ))) ∧
          (‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φS.2).1⟩‖ ≤
              (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 ∧
            ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φS.2).2⟩‖ ≤
              (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24) ∧
          (‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φA.2).1⟩‖ ≤
              (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 ∧
            ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φA.2).2⟩‖ ≤
              (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24) ∧
          -- Exact `centralenvv4:forcing` bounds for BOTH `φS` and `φA`
          (∀ lamDotS : ℝ, |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            let uS := fun x => (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
            let uS' := fun x => (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
            let vS := fun x => (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
            let vS' := fun x => (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
            let FS_u := forcingFu aDot μDot lamDotS ν Pr.E wD rD uS uS' vS
            let FS_v := forcingFv aDot lamDotS ν Pr.E wD rD uS vS vS'
            let FS := forcingVec ha Pr ν aDot μDot lamDotS wD rD φS
            ContinuousOn FS_u (Ici 0) ∧ ContinuousOn FS_v (Ici 0) ∧
            ((FS.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_u x : ℂ)) ∧
            ((FS.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_v x : ℂ)) ∧
            ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uS vS x : ℂ))‖ ≤
              C_B * (a + 1) ^ 27 ∧
            ‖FS‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
            (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
              |FS_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
              |FS_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
              |Pr.E x * wD x * uS x| + |ν * rD x * vS x| ≤
                7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
            (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
              |FS_u x| + |FS_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧
              |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
            (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
              |FS_u (xof Ps innerC0 η)| + |FS_v (xof Ps innerC0 η)| ≤
                C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
            (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
              |Pr.E x * wD x * uS x + ν * rD x * vS x| ≤
                9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Pr.E x)) ∧
          (∀ lamDotA : ℝ, |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            let uA := fun x => (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
            let uA' := fun x => (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
            let vA := fun x => (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
            let vA' := fun x => (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
            let FA_u := forcingFu aDot μDot lamDotA ν Pr.E wD rD uA uA' vA
            let FA_v := forcingFv aDot lamDotA ν Pr.E wD rD uA vA vA'
            let FA := forcingVec ha Pr ν aDot μDot lamDotA wD rD φA
            ContinuousOn FA_u (Ici 0) ∧ ContinuousOn FA_v (Ici 0) ∧
            ((FA.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_u x : ℂ)) ∧
            ((FA.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_v x : ℂ)) ∧
            ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uA vA x : ℂ))‖ ≤
              C_B * (a + 1) ^ 27 ∧
            ‖FA‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
            (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
              |FA_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
              |FA_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
              |Pr.E x * wD x * uA x| + |ν * rD x * vA x| ≤
                7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
            (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
              |FA_u x| + |FA_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧
              |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
            (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
              |FA_u (xof Ps innerC0 η)| + |FA_v (xof Ps innerC0 η)| ≤
                C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
            (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
              |Pr.E x * wD x * uA x + ν * rD x * vA x| ≤
                9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Pr.E x)) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let K_need : ℝ := max (max K_strip 100) (50 * (H + 5))
  have hKneed0 : 0 ≤ K_need := le_trans hK_strip (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨K_h, C_h, N_mode, N_D, KA, KN, Cq, hKh_need, _, hCh0, hNmode0, hND0, hKA0, hKN0, hCq0,
      β_hot, hhot⟩ :=
    centralspacev4_hot_family hF hν1 hν2 hN₀ hr0 hr hKneed0 (by linarith only [hH0] : 0 < H + 5) le_rfl
  have hKh_strip : K_strip ≤ K_h :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKh_need
  have hKh100 : 100 ≤ K_h :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKh_need
  have hKh_H : 50 * (H + 5) ≤ K_h := le_trans (le_max_right _ _) hKh_need
  obtain ⟨β_vel, hvel⟩ := fixedCut_sharp hF
  obtain ⟨β_vErr, hvErr⟩ := eventually_atTop.mp (vErr_tendsto.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨β_H6, hH6⟩ := profile_H6_dot hF
  obtain ⟨β_dc, hdc⟩ := dot_continuousOn_family hF
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  obtain ⟨β_A, hAsm_f⟩ := asm_facts hF
  obtain ⟨β_H1, hH1_f⟩ := assembled_scales hF
  obtain ⟨C_an, hCan0, β_H2, hH2_f⟩ := profile_hyp_H hF (M := K_h + 20) (by linarith only [hKh100])
  obtain ⟨A_thr, hA_thr800, hA_thr⟩ := forcing_scale_thresholds hKh100 hCq0.le hH0
  -- Opaque combined constants (keeps `positivity`/`linarith` fast)
  obtain ⟨N_col, hNcol_eq, hNcol1⟩ : ∃ C : ℝ, C = max KN 1 ∧ 1 ≤ C := ⟨max KN 1, rfl, le_max_right _ _⟩
  have hNcol0 : 0 < N_col := by linarith only [hNcol1]
  obtain ⟨C_lam, hClam_eq, hClam0⟩ : ∃ C : ℝ, C = max (2 / (1 - ν)) (12 * N₀) ∧ 0 ≤ C :=
    ⟨_, rfl, le_trans (by positivity) (le_max_left _ _)⟩
  obtain ⟨B_cb, hBcb_eq, hBcb0⟩ : ∃ C : ℝ, C = KA + 1 ∧ 0 ≤ C := ⟨_, rfl, by positivity⟩
  obtain ⟨N_nat, hNnat_eq, hNnat0⟩ : ∃ C : ℝ, C = 24 * (4 * (N_mode + 1) * 10 ^ 12 + B_cb) + 1 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨N_D_dil, hNDdil_eq, hNDdil0⟩ : ∃ C : ℝ, C = 2 * N_D + 2 * C_h + 1 ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_B, hCB_eq, hCB0⟩ : ∃ C : ℝ, C = 10 ^ 10 * (K_h + 1) ^ 2 * (N_col + N_mode + C_h + 1) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_F, hCF_eq, hCF0⟩ : ∃ C : ℝ, C = 3 * N_D_dil + (4 + C_ld) * N_col + 2 * C_B ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_hot, hChot_eq, hChot0⟩ : ∃ C : ℝ, C = 3 * 10 ^ 8 * (C_h + 1) * (C_lam + C_ld + 1) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_cold, hCcold_eq, hCcold0⟩ :
      ∃ C : ℝ, C = 3 * 10 ^ 10 * (N_nat + (4 * C_lam + 2) * N_col + N_mode + 1) * (C_ld + 1) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨C_str, hCstr_eq, hCstr0⟩ :
      ∃ C : ℝ, C = C_cold + 4 * 10 ^ 7 * (K_h + 1) ^ 2 * (N_mode + 1) * (C_ld + 1) ∧ 0 ≤ C :=
    ⟨_, rfl, by positivity⟩
  -- Thresholds for `cold_fuel_variation_at`, `cold_temp_deriv_bound_at`, and `scale_align_Ps_Pan_at`
  let C₁_thr : ℝ := max (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) (4 * Cq)
  let C₂_thr : ℝ := 5 * (C_lam + 10 ^ 5)
  let C₃_thr : ℝ := 16 * 10 ^ 17
  obtain ⟨A_var, hA_var⟩ :=
    variation_scale_thresholds hν1 hν2 (C₁ := C₁_thr) (C₂ := C₂_thr) (C₃ := C₃_thr)
      (by positivity) (by positivity) (by positivity)
  obtain ⟨A_sc, hAsc⟩ := forcing_aux_thresholds (Cq := Cq) hKh100
  let A_all : ℝ := max (max A_thr A_var) (max A_sc 800)
  let β_0 : ℝ := max (max (max β_hot β_vel) (max β_vErr β_H6))
    (max (max (max β_dc β_Z) (max β_A β_H1)) (max β_H2 (Real.exp A_all + 2)))
  exists K_h, C_B, C_F, C_hot, C_cold, C_str, C_h, N_mode, N_D, KA, KN, Cq
  refine ⟨hKh_strip, hKh100, hKh_H, hCB0, hCF0, hChot0, hCcold0, hCstr0,
    hCh0, hNmode0, hND0, hKA0, hKN0, hCq0, ?_⟩
  exists β_0
  intro β hβ
  -- Unpack β thresholds
  have hβ_hot : β_hot ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ_vel : β_vel ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hβ
  have hβ_vErr : β_vErr ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβ_H6 : β_H6 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hβ
  have hβ_dc : β_dc ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_Z : β_Z ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_A : β_A ≤ β := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_H1 : β_H1 ≤ β := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβ_H2 : β_H2 ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ
  have hβ_exp : Real.exp A_all + 2 ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ
  -- Unpack `centralspacev4_hot_family`
  obtain ⟨ha, Pr, R, Ps, lamS, lamA, φS, φA, ψA,
      hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs0, hDir, _hR,
      hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star, _hφS_proj,
      hlamA_μ, hlamA_rad, hrad_le, hlamA_le1, hφA_eig, hφA0, _hφA_lo, hφA_hi, hφA_star,
      hψA_1, _hψA_proj, hψA_norm,
      hφS_modes, hφA_modes, hφS_f1, hφS_f2, hφA_f1, hφA_f2,
      _hxh1, _hxh2, hS_hot_pt, hA_hot_pt, _, _, _, _, _, _, _, _⟩ := hhot β hβ_hot
  -- Unpack velocities from `fixedCut_sharp`
  obtain ⟨a', z', μ', ha_d, hz_d, hμ_d, hμ_pos, hlogβ_le_a, ha_vel, _, hμ_vel⟩ := hvel β hβ_vel ν hνI
  let a := (mZero K K' β ν).2.2.2.1
  let P_b := Pstar a
  let wD := wDot K K' ν β
  let rD := rDot K K' ν β
  have hv_lt : vErr β < 1 / 2 := hvErr β hβ_vErr
  have haDot_bd : |β * a'| ≤ 3 := by
    have h1 := (abs_le.mp (ha_vel.trans hv_lt.le)).1
    have h2 := (abs_le.mp (ha_vel.trans hv_lt.le)).2
    exact abs_le.mpr ⟨by linarith only [h1], by linarith only [h2]⟩
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμ_pos
  have hμDot_bd : |β * μ'| ≤ 4 * Pr.μ := by
    have h1 := hμ_vel.trans hv_lt.le
    rw [← hPμ] at h1
    have h2 : |β * μ' / Pr.μ| ≤ 1 / 2 + |β * a' / (2 * ν)| := by
      have htri := abs_sub (β * μ' / Pr.μ + β * a' / (2 * ν)) (β * a' / (2 * ν))
      rw [add_sub_cancel_right] at htri
      linarith only [htri, h1]
    have h3 : |β * a' / (2 * ν)| ≤ 3 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ν), div_le_iff₀ (by positivity : 0 < 2 * ν)]
      have : (1 : ℝ) ≤ 2 * ν := by linarith only [hν1]
      nlinarith only [haDot_bd, this]
    have h4 : |β * μ'| / Pr.μ ≤ 4 := by
      rw [← abs_of_pos hμ0, ← abs_div]; linarith only [h2, h3]
    rwa [div_le_iff₀ hμ0] at h4
  -- `a ≥ A_all`
  have ha_ge_all : A_all ≤ a := by
    have h1 : A_all ≤ Real.log β := by
      rw [Real.le_log_iff_exp_le (by linarith only [Real.exp_pos A_all, hβ_exp])]
      linarith only [hβ_exp]
    exact h1.trans hlogβ_le_a
  have hA_thr_a : A_thr ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ha_ge_all
  have hA_var_a : A_var ≤ a := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ha_ge_all
  have hA_sc_a : A_sc ≤ a := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ha_ge_all
  obtain ⟨hPs100, hxc_le1, hxc_pos, hxh_ge1, hKh_half, hxc_le_xh, hlogPs_le,
    hCq_le, hcold_E, hexp50, haT⟩ := hA_thr a hA_thr_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hSc_Cq, hSc_160, hSc_Pb, hSc_Kh⟩ := hAsc a hA_sc_a
  -- Profile facts (`hAsm`, `hscales`, `hH2`, `hEw`, `hPb_le_2Ps`, `hP_hotE`)
  obtain ⟨hyZ, hGZ⟩ := hZ β hβ_Z ν hνI
  have hAsm := hAsm_f β hβ_A ν hνI _ hyZ hGZ
  obtain ⟨_, _, ξm, hξm0, hξm_max, hξm_sc⟩ := hH1_f β hβ_H1 ν hνI _ hyZ hGZ
  have hPb0 : 0 < P_b := Pstar_pos ha
  have hβ0 : 0 < β := by linarith only [Real.exp_pos A_all, hβ_exp]
  have hEw : ∀ x ≥ 0, Pr.E x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]
  have hE_pos : ∀ x ≥ 0, 0 < Pr.E x := fun x hx => by rw [hEw x hx]; exact Real.exp_pos _
  -- Scale alignment, hot `E` envelope, and `μ ≤ 1`
  obtain ⟨ξm', hξm'0, hξm'_max, hH1_an, hH2_an, _, _⟩ := hH2_f β hβ_H2 ν hνI _ hyZ hGZ
  obtain ⟨hPb_le_2Ps, hP_hotE, hμ1⟩ := forcing_family_scale_align ha ha800 hν1 hν2 hPs0 hPs100 hPb0 hβ0
    hCq0 hCan0 hKh100 hDir hAsm hξm0 hξm_max hξm_sc hξm'0 hξm'_max ⟨hH1_an.1, hH1_an.2.1⟩ rfl hH2_an
    hEw rfl hxh_ge1 hSc_Cq hSc_160 hSc_Kh
  -- Eigenvalues, dilation norms, and cold derivatives for `φS` and `φA`
  obtain ⟨hP_xc_diff, hP_C1, hP_C2, hP_C3, _⟩ := hA_var a hA_var_a Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hlamS_P, hlamA_P, hS_dil1, hS_dil2, hA_dil1, hA_dil2, hφS_nle, hφA_nle,
      hS_cold_u', hA_cold_u', hS_cold_v', hA_cold_v'⟩ :=
    forcing_family_cold_and_dil (a := a) (C₁_thr := C₁_thr) (C₂_thr := C₂_thr)
      Pr ha ha800 hν1 hν2 hPs0 hPs100 hμ0 hμ1 hCq0 hKh100 hH0
      hKA0 hCh0 hNmode0 hND0 hNcol0 hNcol1 hNcol_eq hClam0 hClam_eq hBcb0 hBcb_eq
      hNnat_eq hNDdil_eq (le_max_left (8 * 10 ^ 5 * Cq * (2 * N_col + 2 * N_D)) (4 * Cq)) rfl
      hDir hPEc hPFc hKh_half hcold_E
      hP_xc_diff hP_C1 hP_C2 hP_C3 φS φA hlamS_neg hlamS_le1 hlamS_asymp hφS_eig hφS_norm hφS_star
      hlamA_μ hlamA_le1 (hlamA_rad.trans_le hrad_le) hφA_eig hφA0 hφA_hi hφA_star
      hφS_modes hφA_modes hφS_f1 hφS_f2 hφA_f1 hφA_f2
      (fun x hx => ⟨(hS_hot_pt x hx).2.2.1, (hS_hot_pt x hx).2.2.2.2⟩)
      (fun x hx => ⟨(hA_hot_pt x hx).2.2.1, (hA_hot_pt x hx).2.2.2.2⟩)
  -- Continuity and `profile_H6_dot` hypotheses in terms of `Pr.E`
  obtain ⟨hEwD_cont_exp, hrD_cont⟩ := hdc β hβ_dc ν hνI
  have hEwD_cont : ContinuousOn (fun x => Pr.E x * wD x) (Ici 0) :=
    hEwD_cont_exp.congr fun x hx => by rw [hEw x hx]
  have hH6_strip : ∀ x ≥ 0, ∀ Y : ℝ, |innerC0 + P_b * (x - 1)| ≤ Y →
      |wD x| * (1 / ν * Pr.E x * asmF K K' β ν (mZero K K' β ν) x) + |rD x| ≤
        10400 * (1 + Y) * (1 / ν * Pr.E x * asmF K K' β ν (mZero K K' β ν) x) := by
    intro x hx Y hY
    rw [hEw x hx]
    exact (hH6 β hβ_H6 ν hνI x hx).2.2.1 Y hY
  have hH6_hot : ∀ x ≥ 1, |wD x| ≤ 450 ∧
      |rD x| ≤ 30600 * P_b * (1 + x) * (1 / ν * Pr.E x * asmF K K' β ν (mZero K K' β ν) x) := by
    intro x hx
    rw [hEw x (by linarith only [hx])]
    exact (hH6 β hβ_H6 ν hνI x (by linarith only [hx])).2.2.2.1 hx
  have hH6_cold : ∀ x, 0 ≤ x → x ≤ 1 →
      |Pr.E x * wD x| ≤ 650 * P_b * Pr.E x ∧ |ν * rD x| ≤ 33150 * P_b ^ 2 * Pr.E x := by
    intro x hx0 hx1
    rw [hEw x hx0]
    exact (hH6 β hβ_H6 ν hνI x hx0).2.2.2.2 hx1
  have hS_hot4 : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamS| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)) := fun x hx =>
    ⟨(hS_hot_pt x hx).2.1, (hS_hot_pt x hx).1, (hS_hot_pt x hx).2.2.1, (hS_hot_pt x hx).2.2.2.2⟩
  have hA_hot4 : ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-(H + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lamA| + Ps ^ (-(H + 5))) * (1 + x) ^ (-(1 / 2 : ℝ)) := fun x hx =>
    ⟨(hA_hot_pt x hx).2.1, (hA_hot_pt x hx).1, (hA_hot_pt x hx).2.2.1, (hA_hot_pt x hx).2.2.2.2⟩
  have hS_dil1' : ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φS.2).1⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 := by rwa [hNDdil_eq] at hS_dil1
  have hS_dil2' : ‖dilOp ha ⟨(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φS.2).2⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 := by rwa [hNDdil_eq] at hS_dil2
  have hA_dil1' : ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp φA.2).1⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 := by rwa [hNDdil_eq] at hA_dil1
  have hA_dil2' : ‖dilOp ha ⟨(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp φA.2).2⟩‖ ≤
      (2 * N_D + 2 * C_h + 1) * (a + 1) ^ 24 := by rwa [hNDdil_eq] at hA_dil2
  have hforS : ∀ lamDotS : ℝ, |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps →
      let uS := fun x => (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let uS' := fun x => (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let vS := fun x => (ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let vS' := fun x => (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let FS_u := forcingFu (β * a') (β * μ') lamDotS ν Pr.E wD rD uS uS' vS
      let FS_v := forcingFv (β * a') lamDotS ν Pr.E wD rD uS vS vS'
      let FS := forcingVec ha Pr ν (β * a') (β * μ') lamDotS wD rD φS
      ContinuousOn FS_u (Ici 0) ∧ ContinuousOn FS_v (Ici 0) ∧
      ((FS.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_u x : ℂ)) ∧
      ((FS.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FS_v x : ℂ)) ∧
      ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uS vS x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
      ‖FS‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
      (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
        |FS_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |FS_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Pr.E x * wD x * uS x| + |ν * rD x * vS x| ≤
          7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
        |FS_u x| + |FS_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
      (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
        |FS_u (xof Ps innerC0 η)| + |FS_v (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
      (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
        |Pr.E x * wD x * uS x + ν * rD x * vS x| ≤
          9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Pr.E x) := fun lamDotS hlamDotS =>
    forcing_column_pack (k_ld := k_ld) Pr ha ha800 hν1 hν2 hDir rfl rfl
      hCq0.le hPs100 hPb0 hPb_le_2Ps hμ0 hμ1 hKh100 hH0 hKh_H hCld0 hNcol0 hNmode0 hCh0 hNnat0 hNDdil0 hClam0
      hCB_eq hCF_eq hChot_eq hCcold_eq hCstr_eq
      hxc_le1 hxc_pos hxh_ge1 hKh_half hxc_le_xh hlogPs_le hCq_le hcold_E hexp50 haT hP_hotE hE_pos
      hPEc.continuousOn hEwD_cont hrD_cont hH6_strip hH6_hot hH6_cold haDot_bd hμDot_bd hlamS_P hlamDotS
      φS hφS_star hφS_nle hS_dil1 hS_dil2 hφS_modes hS_hot4 hS_cold_u' hS_cold_v'
  have hforA : ∀ lamDotA : ℝ, |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps →
      let uA := fun x => (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let uA' := fun x => (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re
      let vA := fun x => (ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let vA' := fun x => (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re
      let FA_u := forcingFu (β * a') (β * μ') lamDotA ν Pr.E wD rD uA uA' vA
      let FA_v := forcingFv (β * a') lamDotA ν Pr.E wD rD uA vA vA'
      let FA := forcingVec ha Pr ν (β * a') (β * μ') lamDotA wD rD φA
      ContinuousOn FA_u (Ici 0) ∧ ContinuousOn FA_v (Ici 0) ∧
      ((FA.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_u x : ℂ)) ∧
      ((FA.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (FA_v x : ℂ)) ∧
      ‖R10.toLpOU a (fun x => (forcingReactDensity ν Pr.E wD rD uA vA x : ℂ))‖ ≤ C_B * (a + 1) ^ 27 ∧
      ‖FA‖ ≤ C_F * (a + 1) ^ (max k_ld 27 + 2) * Ps ∧
      (∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps),
        |FA_u x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |FA_v x| ≤ C_hot * (a + 1) ^ (max k_ld 4 + 22) * Ps ^ (-1 : ℝ) * (1 + x) ^ (1 / 2 : ℝ) ∧
        |Pr.E x * wD x * uA x| + |ν * rD x * vA x| ≤
          7 * 10 ^ 7 * (C_h + 1) * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ)) ∧
      (∀ x ∈ Icc 0 (xof Ps innerC0 (-(100 * Real.log Ps))),
        |FA_u x| + |FA_v x| ≤ C_cold * (a + 1) ^ (k_ld + 41) ∧ |Pr.E x * wD x| + |ν * rD x| ≤ 1) ∧
      (∀ η : ℝ, |η| ≤ K_h * Real.log Ps →
        |FA_u (xof Ps innerC0 η)| + |FA_v (xof Ps innerC0 η)| ≤ C_str * (a + 1) ^ (k_ld + 41) * Ps ^ 2) ∧
      (∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_h * Real.log Ps)),
        |Pr.E x * wD x * uA x + ν * rD x * vA x| ≤
          9 * 10 ^ 6 * (K_h + 1) * N_mode * (a + 1) ^ 24 * Pr.E x) := fun lamDotA hlamDotA =>
    forcing_column_pack (k_ld := k_ld) Pr ha ha800 hν1 hν2 hDir rfl rfl
      hCq0.le hPs100 hPb0 hPb_le_2Ps hμ0 hμ1 hKh100 hH0 hKh_H hCld0 hNcol0 hNmode0 hCh0 hNnat0 hNDdil0 hClam0
      hCB_eq hCF_eq hChot_eq hCcold_eq hCstr_eq
      hxc_le1 hxc_pos hxh_ge1 hKh_half hxc_le_xh hlogPs_le hCq_le hcold_E hexp50 haT hP_hotE hE_pos
      hPEc.continuousOn hEwD_cont hrD_cont hH6_strip hH6_hot hH6_cold haDot_bd hμDot_bd hlamA_P hlamDotA
      φA hφA_star hφA_nle hA_dil1 hA_dil2 hφA_modes hA_hot4 hA_cold_u' hA_cold_v'
  exact ⟨ha, Pr, R, Ps, lamS, lamA, a', z', μ', φS, φA, ψA,
    hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, hDir,
    ha_d, hz_d, hμ_d, haDot_bd, hμDot_bd,
    hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star,
    hlamA_μ, hlamA_le1, hlamA_rad, hrad_le, hφA_eig, hφA0, hφA_hi, hφA_star, hψA_1, hψA_norm,
    hφS_modes, hφA_modes, hS_hot4, hA_hot4, ⟨hS_dil1', hS_dil2'⟩, ⟨hA_dil1', hA_dil2'⟩, hforS, hforA⟩

end ForcingFamily

end ThermoBlowup.CentralSp
