/-
# Complete Lemma `cutv3:explicit-beta` and Proposition `inputv3:all-premises`

Upgrades `InputMatch.lean`, `InputMatchF.lean`, and `FixedCutDeriv.lean` from directional
line-differentiability and Lipschitz bounds to full joint `ContDiffOn ℝ 1` / `ContDiffAt ℝ 1`
Fréchet regularity of all regional matching maps and the exact matching map `Gt`:

1. `contDiffAt_LambdaM` & `hasDerivAt_LambdaM_beta`: `LambdaM` is jointly `C^∞` in `(β, a, z)`
   with `β ∂_β LambdaM = 1`.
2. `cL_F_eq_coldCan` & `coldParam_mem_coldShootOpen_boxF`: on the matching box (and on open
   neighborhoods of interior points in `(y, β)`), the fixed-cut cold data `cL1F, cL2F, cL3F, cGF`
   coincide identically with the jointly `ContDiffOn ℝ 1` canonical maps
   `coldCanE1, coldCanE2, coldCanE3, coldCanGCold` on the open set `ColdShootOpen ν innerC0 (cutZ βh)`.
3. `bcfIntegralZCLM`, `zMid_local_C1`, `hotCent_eq_hotCanHPlus`: the middle centroid `zMid` and hot
   centroid `hotCent` admit local `ContDiffOn ℝ 1` extensions on open balls around every point of
   `HotRegSet 1000 innerC0 βh ν` (and are completely independent of `β` at fixed cut `βh`).
4. `matchDataF_box_local_C1`, `matchDataF_Gt_contDiffAt`, `matchDataF_box_contDiffOn`: ALL 8
   regional matching maps `(l1, l2, l3, e1, e2, de, dEta, R5)` and `Gt` admit local `ContDiffOn ℝ 1`
   extensions around every point of the closed matching box, are `ContDiffOn ℝ 1` on the box, and
   are jointly `ContDiffAt ℝ 1` in `(y, β)` at every interior point of the box.
5. `cutv3_explicit_beta`: complete Lemma `cutv3:explicit-beta` (`paper.txt:2718–2781`), proving
   joint `ContDiffAt ℝ 1` of `F(y, β) = (matchDataF K K' β βh ν).Gt y`, all 5 exact `β`-derivative
   row identities (`cutv3:exact-beta-rows`), and `β₀ • fderiv ℝ F (y₀, β₀) (0, 1) = -e₄ + R_β` with
   `‖R_β‖ ≤ 10⁹ β₀ P_*(a) q_- ≤ 10¹⁵ a / β₀⁴` and `‖R_β‖ + 100 C ε Z⁵ ≤ 1/100`.
6. `inputv3_all_premises`: complete Proposition `inputv3:all-premises` (`paper.txt:2238–2265`),
   uniting `MatchHyp (matchData K K' β ν)`, full joint `ContDiffOn ℝ 1` on the box with explicit
   Fréchet Jacobian norm bounds `‖fderiv ℝ g y‖ ≤ C ε Z⁴` on `interior box`, the exact localized
   centroid split `inputv3:centroid-split` (both in regional form and as exact physical integrals
   before matching), `inputv3:centroid-final`, and `matching_closure`.
-/
import ThermoBlowup.ProfileC1_9

open Real Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped BoundedContinuousFunction

namespace ThermoBlowup.ProfileC1

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Section 1: Regional `C¹` / `C^∞` building blocks at fixed cut `βh` -/

set_option maxHeartbeats 400000 in
/-- `LambdaM K K' β ν c₀ a z` is jointly `C^∞` in `(β, a, z)` whenever `β > 0`, `a > 0`,
`ξ_z > 0`, `b > 1`, and `g(b) > 0`. -/
lemma contDiffAt_LambdaM (hF : ColdFamily K K') {ν c₀ β₀ a₀ z₀ : ℝ}
    (hν : 0 < ν) (hβ : 0 < β₀) (ha : 0 < a₀) (hxi : 0 < xiM c₀ a₀ z₀)
    (hb : 1 < bM ν c₀ a₀ z₀) (hg : 0 < gK K K' (bM ν c₀ a₀ z₀)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => LambdaM K K' p.1 ν c₀ p.2.1 p.2.2)
      (β₀, a₀, z₀) := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => log p.1) (β₀, a₀, z₀) :=
    contDiffAt_fst.log hβ.ne'
  have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => log p.2.1) (β₀, a₀, z₀) :=
    (contDiffAt_fst.comp (β₀, a₀, z₀) contDiffAt_snd).log ha.ne'
  have hP : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => Pstar p.2.1) (β₀, a₀, z₀) :=
    contDiff_Pstar.contDiffAt.comp (β₀, a₀, z₀) (contDiffAt_fst.comp (β₀, a₀, z₀) contDiffAt_snd)
  have h3 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => log (Pstar p.2.1)) (β₀, a₀, z₀) :=
    hP.log (Pstar_pos ha).ne'
  have hxi_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => xiM c₀ p.2.1 p.2.2) (β₀, a₀, z₀) := by
    unfold xiM
    exact contDiffAt_const.add
      (((contDiffAt_snd.comp (β₀, a₀, z₀) contDiffAt_snd).sub contDiffAt_const).div hP
        (Pstar_pos ha).ne')
  have h4 : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => log (xiM c₀ p.2.1 p.2.2)) (β₀, a₀, z₀) :=
    hxi_cd.log hxi.ne'
  have hb_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ × ℝ => bM ν c₀ p.2.1 p.2.2) (β₀, a₀, z₀) :=
    ContDiffAt.comp (f := fun p : ℝ × ℝ × ℝ => p.2) (g := fun q : ℝ × ℝ => bM ν c₀ q.1 q.2)
      (β₀, a₀, z₀) (contDiffAt_bM hν ha) contDiffAt_snd
  have hb0 : 0 < bM ν c₀ a₀ z₀ := by linarith
  have hσ_cd : ContDiffAt ℝ (⊤ : ℕ∞) (ColdFamily.sigmaOf K) (bM ν c₀ a₀ z₀) :=
    (contDiffOn_sigmaOf hF).contDiffAt (Ici_mem_nhds hb)
  have hσ0 : 0 < ColdFamily.sigmaOf K (bM ν c₀ a₀ z₀) :=
    (hF.sigmaOf_spec (by linarith)).1.1
  have hK'_cd : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => K' q.1 q.2)
      (ColdFamily.sigmaOf K (bM ν c₀ a₀ z₀), bM ν c₀ a₀ z₀) :=
    contDiffAt_K'_joint hF hσ0 hb0
  have hg_cd : ContDiffAt ℝ (⊤ : ℕ∞) (gK K K') (bM ν c₀ a₀ z₀) := by
    unfold gK
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun b : ℝ => K' (ColdFamily.sigmaOf K b) b)
        (bM ν c₀ a₀ z₀) :=
      ContDiffAt.comp (g := fun q : ℝ × ℝ => K' q.1 q.2)
        (f := fun b : ℝ => (ColdFamily.sigmaOf K b, b))
        (bM ν c₀ a₀ z₀) hK'_cd (hσ_cd.prodMk contDiffAt_id)
    exact hcomp.neg.div contDiffAt_id hb0.ne'
  have h5 : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ × ℝ => log (gK K K' (bM ν c₀ p.2.1 p.2.2))) (β₀, a₀, z₀) :=
    (ContDiffAt.comp (g := gK K K') (f := fun p : ℝ × ℝ × ℝ => bM ν c₀ p.2.1 p.2.2)
      (β₀, a₀, z₀) hg_cd hb_cd).log hg.ne'
  unfold LambdaM
  exact (((h1.add h2).sub h3).add h4).add h5

/-- Explicit `β`-derivative of `LambdaM`: `∂_β Λ = 1/β`, i.e. `D_β Λ = 1`. -/
lemma hasDerivAt_LambdaM_beta (K K' : ℝ → ℝ → ℝ) (ν c₀ a z : ℝ) {β₀ : ℝ} (hβ : 0 < β₀) :
    HasDerivAt (fun β => LambdaM K K' β ν c₀ a z) β₀⁻¹ β₀ := by
  have heq : (fun β => LambdaM K K' β ν c₀ a z) = fun β => log β + LambdaM K K' 1 ν c₀ a z := by
    funext β; exact LambdaM_eq K K' β ν c₀ a z
  rw [heq]
  exact (Real.hasDerivAt_log hβ.ne').add_const _

/-- Exact identification of the fixed-cut cold maps `cL1F, cL2F, cL3F, cGF` with the canonical
`ContDiffOn ℝ 1` shooting maps `coldCanE1, coldCanE2, coldCanE3, coldCanGCold` on
`ColdShootOpen ν innerC0 (cutZ βh)`. -/
lemma cL_F_eq_coldCan (hF : ColdFamily K K') {ν β βh a z θ : ℝ}
    (hν : ν ∈ Icc (1 / 2 : ℝ) 1)
    (hp : ((a, z, θ, β) : ColdParam) ∈ ColdShootOpen ν innerC0 (cutZ βh))
    (hC : ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.2.1
      (coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ).2.2.2) :
    cL1F K K' ν β βh a z θ = coldCanE1 hF ν innerC0 (cutZ βh) (a, z, θ, β) ∧
    cL2F K K' ν β βh a z θ = coldCanE2 hF ν innerC0 (cutZ βh) (a, z, θ, β) ∧
    cL3F K K' ν β βh a z θ = coldCanE3 hF ν innerC0 (cutZ βh) (a, z, θ, β) ∧
    cGF K K' ν β βh a z θ = coldCanGCold hF ν innerC0 (cutZ βh) (a, z, θ, β) := by
  have hell_eq : ellC (innerC0 + (cutZ βh - cutZ β)) β a = ellZ innerC0 (cutZ βh) a := by
    unfold ellC ellZ; ring
  have hmu_eq : muK K ν (innerC0 + (cutZ βh - cutZ β)) a (z + (cutZ βh - cutZ β)) =
      muK K ν innerC0 a z := by rw [muK_shift]
  set cs := coldSol K K' ν (innerC0 + (cutZ βh - cutZ β)) β a (z + (cutZ βh - cutZ β)) θ with hcs_def
  have hcl : ColdClass ν a (muK K ν innerC0 a z) (ellZ innerC0 (cutZ βh) a) β θ
      cs.1 cs.2.1 cs.2.2.1 cs.2.2.2 := by
    obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -⟩ := hC
    rw [hell_eq, hmu_eq] at h1
    rw [hell_eq] at h5 h6
    refine ⟨h1, h2, h3, h4, h5, fun ξ hξ => ⟨(h6 ξ hξ).1, ?_⟩⟩
    have hq_lt := hp.2.2.2.2.2.2
    have hβ0 := hp.2.2.2.2.2.1
    have hν0 : 0 < ν := by linarith [hν.1]
    have hq0 : 0 ≤ exp θ / (ν * Pstar a ^ 2) := by positivity
    have h800 : 800 * β * (exp θ / (ν * Pstar a ^ 2)) ≤ 1 := by
      have : 800 * β ≤ 20000 * (1 + β) := by linarith
      have := mul_le_mul_of_nonneg_right this hq0
      linarith
    exact (h6 ξ hξ).2.trans h800
  have huniq := coldCan_unique hF hν hp hcl
  have hℓ0 : 0 ≤ ellZ innerC0 (cutZ βh) a := (coldShootOpen_data hF hν hp).1.hℓ.le
  obtain ⟨eU, eU', eW, eW'⟩ := huniq (ellZ innerC0 (cutZ βh) a) ⟨hℓ0, le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cL1F_eq, ← hcs_def, eU]; rfl
  · rw [cL2F_eq, ← hcs_def, eU, eU']; rfl
  · rw [cL3F_eq, ← hcs_def, eW']; rfl
  · rw [cGF_eq, ← hcs_def]; unfold coldCanGCold
    refine congrArg (fun I => β * I) ?_
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [uIcc_of_le hℓ0] at hξ
    obtain ⟨h1, -, h3, -⟩ := huniq ξ hξ
    rw [h1, h3]

/-- Every point `y ∈ (matchDataF K K' β₀ βh ν).box` maps into the open shooting domain
`ColdShootOpen ν innerC0 (cutZ βh)`. -/
lemma coldParam_mem_coldShootOpen_boxF {β₀ βh ν : ℝ}
    (I : InputFactsF K K' β₀ βh ν) {y : V5} (hy : y ∈ (matchDataF K K' β₀ βh ν).box) :
    ((y.2.2.2.1, y.2.2.1, cutZ βh * y.2.2.2.2, β₀) : ColdParam) ∈
      ColdShootOpen ν innerC0 (cutZ βh) := by
  have S := I.S
  obtain ⟨-, -, hz, ha, -, hθw⟩ := I.box_mem hy
  have hb0 := S.β_pos
  have hZh := S.Z_ge
  have hac := S.ac_ge
  have hc := innerC0_bounds
  have hq := S.hq _ ha _ hθw
  have hβ28 : (2 : ℝ) * 10 ^ 28 ≤ β₀ := by
    have h7 : (1 : ℝ) ≤ cutZ βh ^ 7 := one_le_pow₀ S.Z_one
    have h1 := S.hbig
    nlinarith
  refine ⟨by linarith [ha.1], abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩,
    by linarith [hz.1, hc.1], by linarith [hc.1], ?_, hb0, ?_⟩
  · have hlogh : cutZ βh ≤ 6 * log β₀ + 1 / 2 := by
      have := (abs_le.mp S.hhh).2
      unfold cutZ; linarith
    have hac1 := S.hac₁
    have hlog := S.hlog
    linarith [ha.1, hc.2]
  · unfold coldQ at hq
    have hν0 : 0 < ν := by linarith [S.hν.1]
    have h1 : 20000 * (1 + β₀) * (exp (cutZ βh * y.2.2.2.2) / (ν * Pstar y.2.2.2.1 ^ 2)) ≤
        20000 * (2 * β₀) * (10 ^ 4 / β₀ ^ 6) :=
      mul_le_mul (by linarith) hq (by positivity) (by positivity)
    have h2 : 20000 * (2 * β₀) * (10 ^ 4 / β₀ ^ 6) = 4 * 10 ^ 8 / β₀ ^ 5 := by
      field_simp [hb0.ne']; ring
    have h3 : 4 * 10 ^ 8 / β₀ ^ 5 < 1 := by
      rw [div_lt_one (pow_pos hb0 5)]
      have : (2 : ℝ) * 10 ^ 28 ≤ β₀ ^ 5 := hβ28.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    linarith

/-- Bounded linear integration functional `f ↦ ∫_{-Z}^Z f(η) dη` on `Icc (-Z) Z →ᵇ ℝ`. -/
noncomputable def bcfIntegralZCLM {Z : ℝ} (hZ : 0 ≤ Z) : (Icc (-Z) Z →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ η in (-Z)..Z, f (Set.projIcc (-Z) Z (by linarith) η)
      map_add' := fun f g => by
        have hf : IntervalIntegrable (fun η => f (Set.projIcc (-Z) Z (by linarith) η))
            volume (-Z) Z :=
          (f.continuous.comp continuous_projIcc).intervalIntegrable (-Z) Z
        have hg : IntervalIntegrable (fun η => g (Set.projIcc (-Z) Z (by linarith) η))
            volume (-Z) Z :=
          (g.continuous.comp continuous_projIcc).intervalIntegrable (-Z) Z
        exact intervalIntegral.integral_add hf hg
      map_smul' := fun c f => by
        simp [smul_eq_mul, intervalIntegral.integral_const_mul] }
    (2 * Z)
    (fun f => by
      have hb : ∀ η ∈ Set.uIoc (-Z) Z, ‖f (Set.projIcc (-Z) Z (by linarith) η)‖ ≤ ‖f‖ :=
        fun η _ => f.norm_coe_le_norm _
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
      have hlen : |Z - -Z| = 2 * Z := by rw [show Z - -Z = 2 * Z by ring, abs_of_nonneg (by linarith)]
      calc ‖∫ η in (-Z)..Z, f (Set.projIcc (-Z) Z (by linarith) η)‖
          ≤ ‖f‖ * |Z - -Z| := h
        _ = 2 * Z * ‖f‖ := by rw [hlen]; ring)

lemma bcfIntegralZCLM_apply {Z : ℝ} (hZ : 0 ≤ Z) (f : Icc (-Z) Z →ᵇ ℝ) :
    bcfIntegralZCLM hZ f = ∫ η in (-Z)..Z, f (Set.projIcc (-Z) Z (by linarith) η) := rfl

private noncomputable def zPrF : Zone4 →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)

private noncomputable def zPrF' : Zone4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))

private noncomputable def zPrD : Zone4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

private noncomputable def zPrD' : Zone4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))

/-- Local `ContDiffOn ℝ 1` extension of `q ↦ zMid C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2` on an
open ball around EVERY point `q₀ ∈ HotRegSet C₀ c₀ βh ν`. -/
theorem zMid_local_C1 {C₀ c₀ βh ν : ℝ} {q₀ : HotParam} (hq₀ : q₀ ∈ HotRegSet C₀ c₀ βh ν) :
    ∃ r > 0, ∃ M_loc : HotParam → ℝ,
      ContDiffOn ℝ 1 M_loc (ball q₀ r) ∧
      ∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ βh ν,
        M_loc q = zMid C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  obtain ⟨r, hr, Φ_loc, hΦ_cd, hΦ_eq⟩ := zoneAt_local_C1 hq₀
  have hZ0 : 0 < cutZ βh := hq₀.zoneHyp.Z_pos
  let F_bcf : HotParam → (Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ) := fun q => bcfCompCLM zPrF (Φ_loc q)
  let D_bcf : HotParam → (Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ) := fun q => bcfCompCLM zPrD (Φ_loc q)
  have hF_cd : ContDiffOn ℝ 1 F_bcf (ball q₀ r) :=
    (bcfCompCLM zPrF).contDiff.comp_contDiffOn hΦ_cd
  have hD_cd : ContDiffOn ℝ 1 D_bcf (ball q₀ r) :=
    (bcfCompCLM zPrD).contDiff.comp_contDiffOn hΦ_cd
  let DF_bcf : HotParam → (Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ) := fun q => D_bcf q - F_bcf q
  have hDF_cd : ContDiffOn ℝ 1 DF_bcf (ball q₀ r) := hD_cd.sub hF_cd
  let expDF_bcf : HotParam → (Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ) := fun q =>
    BoundedContinuousFunction.mkOfCompact ⟨fun η => exp (DF_bcf q η),
      Real.continuous_exp.comp (DF_bcf q).continuous⟩
  have hexpDF_cd : ContDiffOn ℝ 1 expDF_bcf (ball q₀ r) := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    set M := ‖DF_bcf q‖ + 1
    refine contDiffAt_bcf_comp (L₀ := -M) (U₀ := M)
      (hDF_cd.contDiffAt (isOpen_ball.mem_nhds hq))
      (Real.contDiff_exp.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
      (fun η => by
        have hb : |DF_bcf q η| ≤ ‖DF_bcf q‖ := by
          simpa [Real.norm_eq_abs] using (DF_bcf q).norm_coe_le_norm η
        exact ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩)
      (Eventually.of_forall fun _ _ => rfl)
  let wt : Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun η => (η : ℝ) - innerC0, continuous_subtype_val.sub continuous_const⟩
  let integ : HotParam → (Icc (-cutZ βh) (cutZ βh) →ᵇ ℝ) := fun q =>
    (1 / 2 : ℝ) • (wt * (expDF_bcf q * F_bcf q))
  have hinteg_cd : ContDiffOn ℝ 1 integ (ball q₀ r) :=
    (contDiffOn_const.mul (hexpDF_cd.mul hF_cd)).const_smul (1 / 2 : ℝ)
  let M_loc : HotParam → ℝ := fun q => bcfIntegralZCLM hZ0.le (integ q)
  have hM_cd : ContDiffOn ℝ 1 M_loc (ball q₀ r) :=
    (bcfIntegralZCLM hZ0.le).contDiff.comp_contDiffOn hinteg_cd
  refine ⟨r, hr, M_loc, hM_cd, fun q hq => ?_⟩
  have hΦq := hΦ_eq q hq
  have hXq := zoneAt_spec hq.2
  have hXc := zoneSol_continuousOn hXq.1
  show bcfIntegralZCLM hZ0.le (integ q) = zMid C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [bcfIntegralZCLM_apply]
  unfold zMid
  refine intervalIntegral.integral_congr fun η hη => ?_
  rw [uIcc_of_le (by linarith : -cutZ βh ≤ cutZ βh)] at hη
  have hproj : Set.projIcc (-cutZ βh) (cutZ βh) (by linarith) η = ⟨η, hη⟩ :=
    Set.projIcc_of_mem _ hη
  rw [hproj]
  have hFeq : F_bcf q ⟨η, hη⟩ = (zoneAt C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2).1 η := by
    simp only [F_bcf, bcfCompCLM_apply, hΦq, zoneBcf_apply hXc, zPrF, ContinuousLinearMap.coe_fst']
  have hDeq : D_bcf q ⟨η, hη⟩ = (zoneAt C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2).2.2.1 η := by
    simp only [D_bcf, bcfCompCLM_apply, hΦq, zoneBcf_apply hXc, zPrD,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hEval : integ q ⟨η, hη⟩ = (1 / 2 : ℝ) * (((η : ℝ) - innerC0) *
      (exp (D_bcf q ⟨η, hη⟩ - F_bcf q ⟨η, hη⟩) * F_bcf q ⟨η, hη⟩)) := rfl
  rw [hEval, hFeq, hDeq]
  ring

/-- `hotCent` equals `hotCanHPlus` on all of `HotRegSet`. -/
lemma hotCent_eq_hotCanHPlus {C₀ c₀ βh ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ βh ν) :
    hotCent C₀ c₀ βh ν q.1 q.2.1 q.2.2.1 q.2.2.2 = hotCanHPlus C₀ c₀ βh ν q := by
  have heq := hotSol_eq_hotCan hq
  have hR2 : hotR c₀ βh q.1 ≤ 2 := by linarith [hq.facts.2.2.2.2.2.1]
  unfold hotCent hotCanHPlus
  refine congrArg (fun I => 1 / ν * I) ?_
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hR2] at hx
  obtain ⟨h1, -, h3, -⟩ := heq.1 x hx.1
  rw [h1, h3]

/-! ### Section 2: Local `C¹` extensions of ALL regional maps & `Gt`, and joint `ContDiffAt ℝ 1` -/

/-- Exact `MatchInputs.Gt` formula applied to arbitrary local regional maps at fixed cut `Z = cutZ βh`. -/
private noncomputable def gtFromRegional (Z ν : ℝ)
    (l1 l2 l3 e1 e2 de dEta R5 Λ : V5 × ℝ → ℝ) (p : V5 × ℝ) : V5 :=
  let y := p.1
  let hh := y.2.2.1 + Z
  let fzo := innerC0 + y.1 * (Z + y.2.1) + e1 p
  let fzoEta := -(y.1 * (1 + e2 p))
  let uzo := -fzoEta / fzo
  let upo := (1 + l2 p) / hh
  let fpo := exp (Λ p) * hh * exp (l1 p)
  let G1 := log (fzo * uzo / (fpo * upo))
  let G2 := log (uzo / upo)
  let G3 := Z * y.2.2.2.2 - (log (ν * Pstar y.2.2.2.1 ^ 2 / 2) - fzo + (2 * log y.1 + de p))
  let G4 := -fzoEta + dEta p - (1 + l3 p)
  let G5 := y.1 * (y.2.1 - innerC0) + innerC0 + R5 p
  (G4, G5, Z * G2, G1, G3 / Z)

/-- `gtFromRegional` is `ContDiffOn ℝ 1` on an open set `U` whenever its 9 regional/scalar inputs
are `ContDiffOn ℝ 1` on `U` and the interface quantities stay positive on `U`. -/
private lemma contDiffOn_gtFromRegional {Z ν : ℝ} (hν : 0 < ν) {U : Set (V5 × ℝ)}
    {l1 l2 l3 e1 e2 de dEta R5 Λ : V5 × ℝ → ℝ}
    (hl1 : ContDiffOn ℝ 1 l1 U) (hl2 : ContDiffOn ℝ 1 l2 U) (hl3 : ContDiffOn ℝ 1 l3 U)
    (he1 : ContDiffOn ℝ 1 e1 U) (he2 : ContDiffOn ℝ 1 e2 U) (hde : ContDiffOn ℝ 1 de U)
    (hdEta : ContDiffOn ℝ 1 dEta U) (hR5 : ContDiffOn ℝ 1 R5 U) (hΛ : ContDiffOn ℝ 1 Λ U)
    (hpos : ∀ p ∈ U,
      0 < p.1.1 ∧ 0 < p.1.2.2.2.1 ∧ 0 < p.1.2.2.1 + Z ∧
      0 < innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p ∧
      0 < -(-(p.1.1 * (1 + e2 p))) / (innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p) ∧
      0 < (1 + l2 p) / (p.1.2.2.1 + Z)) :
    ContDiffOn ℝ 1 (gtFromRegional Z ν l1 l2 l3 e1 e2 de dEta R5 Λ) U := by
  have hy1 : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.1) U :=
    contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
  have hy2 : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.1) U :=
    (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).comp contDiffOn_fst (mapsTo_univ _ _)
  have hy3 : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.2.1) U :=
    (contDiffOn_fst.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
      (mapsTo_univ _ _)).comp contDiffOn_fst (mapsTo_univ _ _)
  have hy4 : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.2.2.1) U :=
    (contDiffOn_fst.comp (contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
      (mapsTo_univ _ _)) (mapsTo_univ _ _)).comp contDiffOn_fst (mapsTo_univ _ _)
  have hy5 : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.2.2.2) U :=
    (contDiffOn_snd.comp (contDiffOn_snd.comp (contDiffOn_snd.comp contDiffOn_snd (mapsTo_univ _ _))
      (mapsTo_univ _ _)) (mapsTo_univ _ _)).comp contDiffOn_fst (mapsTo_univ _ _)
  have hhh : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.2.1 + Z) U := hy3.add contDiffOn_const
  have hfzo : ContDiffOn ℝ 1 (fun p : V5 × ℝ => innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p) U :=
    (contDiffOn_const.add (hy1.mul (contDiffOn_const.add hy2))).add he1
  have hfzoEta : ContDiffOn ℝ 1 (fun p : V5 × ℝ => -(p.1.1 * (1 + e2 p))) U :=
    (hy1.mul (contDiffOn_const.add he2)).neg
  have huzo : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      -(-(p.1.1 * (1 + e2 p))) / (innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p)) U :=
    hfzoEta.neg.div hfzo fun p hp => (hpos p hp).2.2.2.1.ne'
  have hupo : ContDiffOn ℝ 1 (fun p : V5 × ℝ => (1 + l2 p) / (p.1.2.2.1 + Z)) U :=
    (contDiffOn_const.add hl2).div hhh fun p hp => (hpos p hp).2.2.1.ne'
  have hfpo : ContDiffOn ℝ 1 (fun p : V5 × ℝ => exp (Λ p) * (p.1.2.2.1 + Z) * exp (l1 p)) U :=
    (hΛ.exp.mul hhh).mul hl1.exp
  have hfpo_pos : ∀ p ∈ U, 0 < exp (Λ p) * (p.1.2.2.1 + Z) * exp (l1 p) := fun p hp =>
    mul_pos (mul_pos (exp_pos _) (hpos p hp).2.2.1) (exp_pos _)
  have hG1 : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      log ((innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p) *
        (-(-(p.1.1 * (1 + e2 p))) / (innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p)) /
        (exp (Λ p) * (p.1.2.2.1 + Z) * exp (l1 p) * ((1 + l2 p) / (p.1.2.2.1 + Z))))) U :=
    ((hfzo.mul huzo).div (hfpo.mul hupo) fun p hp =>
      (mul_pos (hfpo_pos p hp) (hpos p hp).2.2.2.2.2).ne').log fun p hp =>
      (div_pos (mul_pos (hpos p hp).2.2.2.1 (hpos p hp).2.2.2.2.1)
        (mul_pos (hfpo_pos p hp) (hpos p hp).2.2.2.2.2)).ne'
  have hG2 : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      log ((-(-(p.1.1 * (1 + e2 p))) / (innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p)) /
        ((1 + l2 p) / (p.1.2.2.1 + Z)))) U :=
    (huzo.div hupo fun p hp => (hpos p hp).2.2.2.2.2.ne').log fun p hp =>
      (div_pos (hpos p hp).2.2.2.2.1 (hpos p hp).2.2.2.2.2).ne'
  have hws : ContDiffOn ℝ 1 (fun p : V5 × ℝ => log (ν * Pstar p.1.2.2.2.1 ^ 2 / 2)) U := by
    have hP : ContDiffOn ℝ 1 (fun p : V5 × ℝ => Pstar p.1.2.2.2.1) U :=
      (contDiff_Pstar.of_le (by simp)).comp_contDiffOn hy4
    exact ((contDiffOn_const.mul (hP.pow 2)).div_const 2).log fun p hp =>
      (div_pos (mul_pos hν (pow_pos (Pstar_pos (hpos p hp).2.1) 2)) two_pos).ne'
  have hG3 : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      Z * p.1.2.2.2.2 - (log (ν * Pstar p.1.2.2.2.1 ^ 2 / 2) -
        (innerC0 + p.1.1 * (Z + p.1.2.1) + e1 p) + (2 * log p.1.1 + de p))) U :=
    (contDiffOn_const.mul hy5).sub
      ((hws.sub hfzo).add ((contDiffOn_const.mul (hy1.log fun p hp => (hpos p hp).1.ne')).add hde))
  have hG4 : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      -(-(p.1.1 * (1 + e2 p))) + dEta p - (1 + l3 p)) U :=
    (hfzoEta.neg.add hdEta).sub (contDiffOn_const.add hl3)
  have hG5 : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      p.1.1 * (p.1.2.1 - innerC0) + innerC0 + R5 p) U :=
    ((hy1.mul (hy2.sub contDiffOn_const)).add contDiffOn_const).add hR5
  unfold gtFromRegional
  exact hG4.prodMk (hG5.prodMk ((contDiffOn_const.mul hG2).prodMk (hG1.prodMk (hG3.div_const Z))))

set_option maxHeartbeats 4000000 in
/-- **Local `ContDiffOn ℝ 1` extensions of ALL 8 regional matching maps and `Gt` around EVERY
point of the matching box `(matchDataF K K' β₀ βh ν).box`** (including boundary points!).
At fixed cut `βh`, the middle and hot local extensions are completely independent of `β`, and
whenever `(y, β)` lies in the local ball AND inside the regional domains, all 9 extensions agree
identically with `(matchDataF K K' β βh ν).{l1, l2, l3, e1, e2, de, dEta, R5, Gt} y`. -/
theorem matchDataF_box_local_C1 (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y₀ ∈ (matchDataF K K' β₀ βh ν).box,
      ∃ r > 0, ∃ l1L l2L l3L e1L e2L deL dEtaL R5L : V5 × ℝ → ℝ, ∃ GtL : V5 × ℝ → V5,
        ContDiffOn ℝ 1 l1L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 l2L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 l3L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 e1L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 e2L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 deL (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 dEtaL (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 R5L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 GtL (ball (y₀, β₀) r) ∧
        (∀ p ∈ ball (y₀, β₀) r,
          p.1 ∈ (matchDataF K K' β₀ βh ν).box →
          |cutZ βh - cutZ p.2| ≤ 1 →
          |p.1.2.2.2.1 - mAc K K' p.2 ν| ≤ 1 →
          coldQ ν p.1.2.2.2.1 (cutZ βh * p.1.2.2.2.2) ≤ 2 * 10 ^ 4 / p.2 ^ 6 →
          β₁ ≤ p.2 →
          l1L p = (matchDataF K K' p.2 βh ν).l1 p.1 ∧
          l2L p = (matchDataF K K' p.2 βh ν).l2 p.1 ∧
          l3L p = (matchDataF K K' p.2 βh ν).l3 p.1 ∧
          e1L p = (matchDataF K K' p.2 βh ν).e1 p.1 ∧
          e2L p = (matchDataF K K' p.2 βh ν).e2 p.1 ∧
          deL p = (matchDataF K K' p.2 βh ν).de p.1 ∧
          dEtaL p = (matchDataF K K' p.2 βh ν).dEta p.1 ∧
          R5L p = (matchDataF K K' p.2 βh ν).R5 p.1 ∧
          GtL p = (matchDataF K K' p.2 βh ν).Gt p.1) := by
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βU, hU⟩ := hF.cold_region_edge_unif (|innerC0| + 1) (2 * 10 ^ 4)
  refine ⟨max (max βI βU) 2, fun β₀ hβ₀ βh hβh hlogh ν hν y₀ hy₀ => ?_⟩
  have hβI : βI ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβU : βU ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have I := hI β₀ hβI βh hβh hlogh ν hν
  have H := I.matchHyp
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZh0 : 0 < cutZ βh := S.Z_pos
  obtain ⟨h1, h2, hz, ha, -, hθw⟩ := I.box_mem hy₀
  have ha0 : 0 < y₀.2.2.2.1 := S.a_pos ha
  have hP0 : 0 < Pstar y₀.2.2.2.1 := Pstar_pos ha0
  have hμ0 := I.hμ _ ha _ hz
  have hreg₀ : (y₀.2.2.2.1, mMu K ν y₀.2.2.2.1 y₀.2.2.1, y₀.1, y₀.2.1) ∈
      HotRegSet 1000 innerC0 βh ν :=
    I.hotBox.reg ha hμ0.1 hμ0.2 h1 h2
  set q₀ : HotParam := (y₀.2.2.2.1, mMu K ν y₀.2.2.2.1 y₀.2.2.1, y₀.1, y₀.2.1) with hq₀_def
  -- (1) Cold canonical maps on `ColdShootOpen ν innerC0 (cutZ βh)`
  let coldMap : V5 × ℝ → ColdParam := fun p => (p.1.2.2.2.1, p.1.2.2.1, cutZ βh * p.1.2.2.2.2, p.2)
  have hcoldMap_cd : ContDiff ℝ (⊤ : ℕ∞) coldMap :=
    ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).comp contDiff_fst).prodMk
      (((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp contDiff_fst).prodMk
        ((contDiff_const.mul ((contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).comp
          contDiff_fst)).prodMk contDiff_snd))
  have hcold0 : coldMap (y₀, β₀) ∈ ColdShootOpen ν innerC0 (cutZ βh) :=
    coldParam_mem_coldShootOpen_boxF I hy₀
  have hcold_open : IsOpen (coldMap ⁻¹' ColdShootOpen ν innerC0 (cutZ βh)) :=
    (isOpen_coldShootOpen hν0 innerC0 (cutZ βh)).preimage hcoldMap_cd.continuous
  obtain ⟨rC, hrC, hrC_sub⟩ := Metric.isOpen_iff.mp hcold_open (y₀, β₀) hcold0
  have hcoldAll := coldCan_all_contDiffOn hF hν (c₀ := innerC0) (Z := cutZ βh)
  let l1L : V5 × ℝ → ℝ := fun p => coldCanE1 hF ν innerC0 (cutZ βh) (coldMap p)
  let l2L : V5 × ℝ → ℝ := fun p => coldCanE2 hF ν innerC0 (cutZ βh) (coldMap p)
  let l3L : V5 × ℝ → ℝ := fun p => coldCanE3 hF ν innerC0 (cutZ βh) (coldMap p)
  let GcL : V5 × ℝ → ℝ := fun p => coldCanGCold hF ν innerC0 (cutZ βh) (coldMap p)
  have hl1_cd : ContDiffOn ℝ 1 l1L (ball (y₀, β₀) rC) :=
    hcoldAll.2.2.2.2.2.2.2.2.1.comp (hcoldMap_cd.of_le (by simp)).contDiffOn
      fun p hp => hrC_sub hp
  have hl2_cd : ContDiffOn ℝ 1 l2L (ball (y₀, β₀) rC) :=
    hcoldAll.2.2.2.2.2.2.2.2.2.1.comp (hcoldMap_cd.of_le (by simp)).contDiffOn
      fun p hp => hrC_sub hp
  have hl3_cd : ContDiffOn ℝ 1 l3L (ball (y₀, β₀) rC) :=
    hcoldAll.2.2.2.2.2.2.2.2.2.2.1.comp (hcoldMap_cd.of_le (by simp)).contDiffOn
      fun p hp => hrC_sub hp
  have hGc_cd : ContDiffOn ℝ 1 GcL (ball (y₀, β₀) rC) :=
    hcoldAll.2.2.2.2.2.2.2.2.2.2.2.comp (hcoldMap_cd.of_le (by simp)).contDiffOn
      fun p hp => hrC_sub hp
  -- (2) `μ_K(a, z)` and `LambdaM` are `C^∞` near `(y₀, β₀)`
  have h400 : (400 : ℝ) ≤ y₀.2.2.2.1 := by linarith [S.ac_ge, ha.1]
  have hzw : |y₀.2.2.1 - innerC0| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hxi0 : 1 / 2 ≤ xiM innerC0 y₀.2.2.2.1 y₀.2.2.1 := by
    unfold xiM
    have h1' : -1 / Pstar y₀.2.2.2.1 ≤ (y₀.2.2.1 - innerC0) / Pstar y₀.2.2.2.1 :=
      div_le_div_of_nonneg_right (abs_le.mp hzw).1 hP0.le
    have h2' : 1 / Pstar y₀.2.2.2.1 ≤ 1 / 2 := by
      have hP2 : 2 ≤ Pstar y₀.2.2.2.1 := by
        have h1 := (S.hPwin _ ha).1; have h2 := S.hPc₁; have h3 := S.ac_ge; have h4 := S.hβ
        nlinarith
      rw [div_le_div_iff₀ hP0 two_pos]; linarith
    rw [neg_div] at h1'; linarith
  have hb1 : 1 < bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1 := by
    have hr20 : 20 ≤ √(y₀.2.2.2.1 / ν) := by
      rw [show (20 : ℝ) = √(20 ^ 2) by rw [sqrt_sq (by norm_num)]]
      apply sqrt_le_sqrt; rw [le_div_iff₀ hν0]; nlinarith [hν.2]
    show 1 < xiM innerC0 y₀.2.2.2.1 y₀.2.2.1 * √(y₀.2.2.2.1 / ν); nlinarith
  have hg0 : 0 < gK K K' (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
    unfold gK
    have hsp := hF.sigmaOf_spec (by linarith : 1 ≤ bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1)
    have hbz : IsFirstZero (K (ColdFamily.sigmaOf K (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1)))
        (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
      have := hF.isFirstZero hsp.1.1; rwa [hsp.2] at this
    have hk : 0 < -K' (ColdFamily.sigmaOf K (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1))
        (bM ν innerC0 y₀.2.2.2.1 y₀.2.2.1) := by
      have := ((hF _ hsp.1.1).cold_signs hsp.1.1 hbz).2; linarith
    exact div_pos hk (by linarith)
  have hΛ_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ =>
      LambdaM K K' p.2 ν innerC0 p.1.2.2.2.1 p.1.2.2.1) (y₀, β₀) := by
    have h1' : ContDiffAt ℝ 1 (fun p : ℝ × ℝ × ℝ => LambdaM K K' p.1 ν innerC0 p.2.1 p.2.2)
        (β₀, y₀.2.2.2.1, y₀.2.2.1) :=
      (contDiffAt_LambdaM hF hν0 hb0 ha0 (by linarith) hb1 hg0).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hmap : ContDiff ℝ 1 (fun p : V5 × ℝ => (p.2, p.1.2.2.2.1, p.1.2.2.1)) :=
      contDiff_snd.prodMk
        (((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).comp
          contDiff_fst).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp contDiff_fst))
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ => LambdaM K K' q.1 ν innerC0 q.2.1 q.2.2)
      (f := fun p : V5 × ℝ => (p.2, p.1.2.2.2.1, p.1.2.2.1)) (y₀, β₀) h1' hmap.contDiffAt
  obtain ⟨rΛ, hrΛ, hrΛ_cd⟩ := Metric.mem_nhds_iff.mp (hΛ_at.eventually (by simp))
  have hΛ_cd : ContDiffOn ℝ 1 (fun p : V5 × ℝ =>
      LambdaM K K' p.2 ν innerC0 p.1.2.2.2.1 p.1.2.2.1) (ball (y₀, β₀) rΛ) :=
    fun p hp => (hrΛ_cd hp).contDiffWithinAt
  -- (3) Middle & hot local extensions on `ball q₀ rQ`, pulled back by `qMap : V5 × ℝ → HotParam`
  let qMap : V5 × ℝ → HotParam := fun p =>
    (p.1.2.2.2.1, mMu K ν p.1.2.2.2.1 p.1.2.2.1, p.1.1, p.1.2.1)
  have hqMap_at : ContDiffAt ℝ 1 qMap (y₀, β₀) := by
    have ha_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ => p.1.2.2.2.1) (y₀, β₀) :=
      ((contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).comp
        contDiff_fst).contDiffAt
    have hz_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ => p.1.2.2.1) (y₀, β₀) :=
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp contDiff_fst).contDiffAt
    have hmu_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ => mMu K ν p.1.2.2.2.1 p.1.2.2.1) (y₀, β₀) :=
      ContDiffAt.comp (g := fun q : ℝ × ℝ => muK K ν innerC0 q.1 q.2)
        (f := fun p : V5 × ℝ => (p.1.2.2.2.1, p.1.2.2.1)) (y₀, β₀)
        ((contDiffAt_muK hF hν0 ha0 hb1).of_le (WithTop.coe_le_coe.mpr le_top))
        (ha_at.prodMk hz_at)
    have hlam_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ => p.1.1) (y₀, β₀) :=
      (contDiff_fst.comp contDiff_fst).contDiffAt
    have hs_at : ContDiffAt ℝ 1 (fun p : V5 × ℝ => p.1.2.1) (y₀, β₀) :=
      ((contDiff_fst.comp contDiff_snd).comp contDiff_fst).contDiffAt
    exact ha_at.prodMk (hmu_at.prodMk (hlam_at.prodMk hs_at))
  obtain ⟨rZ, hrZ, Φ_loc, hΦ_cd, hΦ_eq⟩ := zoneAt_local_C1 hreg₀
  obtain ⟨rM, hrM, M_loc, hM_cd, hM_eq⟩ := zMid_local_C1 hreg₀
  obtain ⟨rH, _, _, _, _, _, H_loc, _, _, hrH, _, _, _, _, _, hH_cd, _, hH_eq⟩ :=
    hotCan_local_C1 hreg₀
  set rQ := min (min rZ rM) rH
  have hrQ : 0 < rQ := lt_min (lt_min hrZ hrM) hrH
  have hqMap_nhds : ∀ᶠ p in 𝓝 (y₀, β₀), ContDiffAt ℝ 1 qMap p ∧ qMap p ∈ ball q₀ rQ :=
    (hqMap_at.eventually (by simp)).and
      (hqMap_at.continuousAt.eventually (isOpen_ball.mem_nhds (mem_ball_self hrQ)))
  obtain ⟨rQ', hrQ', hrQ'_sub⟩ := Metric.eventually_nhds_iff.mp hqMap_nhds
  have hqMap_cd : ContDiffOn ℝ 1 qMap (ball (y₀, β₀) rQ') :=
    fun p hp => (hrQ'_sub hp).1.contDiffWithinAt
  have hqMap_maps : MapsTo qMap (ball (y₀, β₀) rQ') (ball q₀ rQ) :=
    fun p hp => (hrQ'_sub hp).2
  -- Evaluate `Φ_loc (qMap p)` at `η = -cutZ βh` via bounded linear evaluation
  let mZ : Icc (-cutZ βh) (cutZ βh) := ⟨-cutZ βh, le_rfl, by linarith⟩
  let evMZ : (Icc (-cutZ βh) (cutZ βh) →ᵇ Zone4) →L[ℝ] Zone4 :=
    BoundedContinuousFunction.evalCLM ℝ mZ
  let F_loc : V5 × ℝ → ℝ := fun p => zPrF (evMZ (Φ_loc (qMap p)))
  let F'_loc : V5 × ℝ → ℝ := fun p => zPrF' (evMZ (Φ_loc (qMap p)))
  let D_loc : V5 × ℝ → ℝ := fun p => zPrD (evMZ (Φ_loc (qMap p)))
  let D'_loc : V5 × ℝ → ℝ := fun p => zPrD' (evMZ (Φ_loc (qMap p)))
  have hΦ_comp : ContDiffOn ℝ 1 (fun p => Φ_loc (qMap p)) (ball (y₀, β₀) rQ') :=
    (hΦ_cd.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))).comp
      hqMap_cd hqMap_maps
  have hFloc_cd : ContDiffOn ℝ 1 F_loc (ball (y₀, β₀) rQ') :=
    (zPrF.comp evMZ).contDiff.comp_contDiffOn hΦ_comp
  have hF'loc_cd : ContDiffOn ℝ 1 F'_loc (ball (y₀, β₀) rQ') :=
    (zPrF'.comp evMZ).contDiff.comp_contDiffOn hΦ_comp
  have hDloc_cd : ContDiffOn ℝ 1 D_loc (ball (y₀, β₀) rQ') :=
    (zPrD.comp evMZ).contDiff.comp_contDiffOn hΦ_comp
  have hD'loc_cd : ContDiffOn ℝ 1 D'_loc (ball (y₀, β₀) rQ') :=
    (zPrD'.comp evMZ).contDiff.comp_contDiffOn hΦ_comp
  have hMloc_cd : ContDiffOn ℝ 1 (fun p => M_loc (qMap p)) (ball (y₀, β₀) rQ') :=
    (hM_cd.mono (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))).comp
      hqMap_cd hqMap_maps
  have hHloc_cd : ContDiffOn ℝ 1 (fun p => H_loc (qMap p)) (ball (y₀, β₀) rQ') :=
    (hH_cd.mono (ball_subset_ball (min_le_right _ _))).comp hqMap_cd hqMap_maps
  -- Define `e1L, e2L, deL, dEtaL, R5L`
  let e1L : V5 × ℝ → ℝ := fun p => F_loc p - (innerC0 + p.1.1 * (cutZ βh + p.1.2.1))
  let e2L : V5 × ℝ → ℝ := fun p => -F'_loc p / p.1.1 - 1
  let deL : V5 × ℝ → ℝ := fun p => D_loc p - 2 * log p.1.1
  let dEtaL : V5 × ℝ → ℝ := D'_loc
  let R5L : V5 × ℝ → ℝ := fun p =>
    GcL p + M_loc (qMap p) + H_loc (qMap p) - (p.1.1 * (p.1.2.1 - innerC0) + innerC0)
  -- Shrink radius so `p.1.1 > 0` and all positivity conditions for `gtFromRegional` hold
  set r₁ := min (min rC rΛ) rQ'
  have hr₁ : 0 < r₁ := lt_min (lt_min hrC hrΛ) hrQ'
  have hlam₀ : 0 < y₀.1 := by linarith [h1.1]
  have hpos_r1 : ∃ r > 0, r ≤ r₁ ∧ ∀ p ∈ ball (y₀, β₀) r,
      0 < p.1.1 ∧ 0 < p.1.2.2.2.1 ∧ 0 < p.1.2.2.1 + cutZ βh ∧
      0 < innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p ∧
      0 < -(-(p.1.1 * (1 + e2L p))) / (innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p) ∧
      0 < (1 + l2L p) / (p.1.2.2.1 + cutZ βh) := by
    -- At `(y₀, β₀)`, all 6 quantities match `(matchDataF K K' β₀ βh ν)` at `y₀ ∈ box`, hence > 0!
    have hXc0 := zoneSol_continuousOn (zoneAt_spec hreg₀).1
    have hΦ0 : Φ_loc q₀ = zoneBcf (cutZ βh) (zoneAt 1000 innerC0 βh ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2) :=
      hΦ_eq q₀ ⟨mem_ball_self hrZ, hreg₀⟩
    have hF0_eq : F_loc (y₀, β₀) = (zoneAt 1000 innerC0 βh ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2).1 (-cutZ βh) := by
      change zPrF (Φ_loc q₀ mZ) = _
      rw [hΦ0, zoneBcf_apply hXc0]; rfl
    have hF'0_eq : F'_loc (y₀, β₀) = (zoneAt 1000 innerC0 βh ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2).2.1 (-cutZ βh) := by
      change zPrF' (Φ_loc q₀ mZ) = _
      rw [hΦ0, zoneBcf_apply hXc0]; rfl
    have hC0_ex : ∃ U U' w w',
        ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ β₀)) β₀ y₀.2.2.2.1
          (y₀.2.2.1 + (cutZ βh - cutZ β₀)) (cutZ βh * y₀.2.2.2.2) U U' w w' ∧
        ColdRegionEdge K K' ν (innerC0 + (cutZ βh - cutZ β₀)) β₀ y₀.2.2.2.1
          (y₀.2.2.1 + (cutZ βh - cutZ β₀)) (cutZ βh * y₀.2.2.2.2) U U' w w' := by
      have hc_abs : |innerC0 + (cutZ βh - cutZ β₀)| ≤ |innerC0| + 1 := by
        have hcd : |cutZ βh - cutZ β₀| ≤ 1 / 2 := by
          have : cutZ βh - cutZ β₀ = 6 * (log βh - log β₀) := by unfold cutZ; ring
          rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
        linarith [abs_add_le innerC0 (cutZ βh - cutZ β₀)]
      exact hU _ hc_abs β₀ hβU ν hν y₀.2.2.2.1 (y₀.2.2.1 + (cutZ βh - cutZ β₀))
        (cutZ βh * y₀.2.2.2.2)
        (by rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ β₀)) innerC0]; exact hy₀.2.2.2.1)
        (by rw [add_sub_add_right_eq_sub]; exact hy₀.2.2.1)
        ((S.hq _ ha _ hθw).trans (div_le_div_of_nonneg_right (by norm_num) (pow_pos hb0 6).le))
    have hl2_0_eq : l2L (y₀, β₀) = (matchDataF K K' β₀ βh ν).l2 y₀ :=
      (cL_F_eq_coldCan hF hν hcold0 (coldSol_spec hC0_ex).1).2.1.symm
    have hmZ_mem : -cutZ βh ∈ Icc (-cutZ βh) (cutZ βh) := ⟨le_rfl, by linarith⟩
    have hMpt0 := (zoneAt_spec hreg₀).2.2.2.2.2.1 (-cutZ βh) hmZ_mem
    have hp1 : 0 < y₀.1 := hlam₀
    have hp2 : 0 < y₀.2.2.2.1 := ha0
    have hp3 : 0 < y₀.2.2.1 + cutZ βh := by linarith [hz.1, innerC0_bounds.1, S.Z_ge]
    have hp4 : 0 < innerC0 + y₀.1 * (cutZ βh + y₀.2.1) + e1L (y₀, β₀) := by
      have : innerC0 + y₀.1 * (cutZ βh + y₀.2.1) + e1L (y₀, β₀) = F_loc (y₀, β₀) := by
        simp only [e1L]; ring
      rw [this, hF0_eq]; exact hMpt0.1
    have hp5 : 0 < -(-(y₀.1 * (1 + e2L (y₀, β₀)))) /
        (innerC0 + y₀.1 * (cutZ βh + y₀.2.1) + e1L (y₀, β₀)) := by
      have e_num : -(-(y₀.1 * (1 + e2L (y₀, β₀)))) = -F'_loc (y₀, β₀) := by
        simp only [e2L]; field_simp [hlam₀.ne']; ring
      rw [e_num, hF'0_eq]
      exact div_pos (by linarith [hMpt0.2.1]) hp4
    have hp6 : 0 < (1 + l2L (y₀, β₀)) / (y₀.2.2.1 + cutZ βh) := by
      rw [hl2_0_eq]
      have hC0a := H.hC0a y₀ hy₀
      have hsm : (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε ≤ 1 / 100 := by
        have h1' : (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε ≤
            (matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε *
              (matchDataF K K' β₀ βh ν).Z ^ 2 :=
          le_mul_of_one_le_right H.κ_nonneg (one_le_pow₀ S.Z_one)
        linarith [H.κZ2]
      have hl2_abs : |(matchDataF K K' β₀ βh ν).l2 y₀| ≤ 1 / 100 := by
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).l1 y₀)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).l3 y₀)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).e2 y₀)
        have := abs_nonneg ((matchDataF K K' β₀ βh ν).dEta y₀)
        linarith
      exact div_pos (by linarith [(abs_le.mp hl2_abs).1]) hp3
    -- Continuity of all 6 expressions at `(y₀, β₀)`
    have hc_lam : ContinuousAt (fun p : V5 × ℝ => p.1.1) (y₀, β₀) :=
      continuousAt_fst.comp continuousAt_fst
    have hc_a : ContinuousAt (fun p : V5 × ℝ => p.1.2.2.2.1) (y₀, β₀) :=
      (continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd))).comp
        continuousAt_fst
    have hc_hh : ContinuousAt (fun p : V5 × ℝ => p.1.2.2.1 + cutZ βh) (y₀, β₀) :=
      ((continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).comp continuousAt_fst).add
        continuousAt_const
    have hc_F : ContinuousAt F_loc (y₀, β₀) :=
      (hFloc_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrQ'))).continuousAt
    have hc_F' : ContinuousAt F'_loc (y₀, β₀) :=
      (hF'loc_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrQ'))).continuousAt
    have hc_l2 : ContinuousAt l2L (y₀, β₀) :=
      (hl2_cd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hrC))).continuousAt
    have hc_s : ContinuousAt (fun p : V5 × ℝ => p.1.2.1) (y₀, β₀) :=
      (continuousAt_fst.comp continuousAt_snd).comp continuousAt_fst
    have hc_e1 : ContinuousAt e1L (y₀, β₀) :=
      hc_F.sub (continuousAt_const.add (hc_lam.mul (continuousAt_const.add hc_s)))
    have hc_e2 : ContinuousAt e2L (y₀, β₀) :=
      (hc_F'.neg.div hc_lam hlam₀.ne').sub continuousAt_const
    have hc_fzo : ContinuousAt (fun p : V5 × ℝ =>
        innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p) (y₀, β₀) :=
      (continuousAt_const.add (hc_lam.mul (continuousAt_const.add hc_s))).add hc_e1
    have hc_uzo : ContinuousAt (fun p : V5 × ℝ =>
        -(-(p.1.1 * (1 + e2L p))) / (innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p)) (y₀, β₀) :=
      ((hc_lam.mul (continuousAt_const.add hc_e2)).neg.neg).div hc_fzo hp4.ne'
    have hc_upo : ContinuousAt (fun p : V5 × ℝ => (1 + l2L p) / (p.1.2.2.1 + cutZ βh)) (y₀, β₀) :=
      (continuousAt_const.add hc_l2).div hc_hh hp3.ne'
    have hev : ∀ᶠ p in 𝓝 (y₀, β₀),
        0 < p.1.1 ∧ 0 < p.1.2.2.2.1 ∧ 0 < p.1.2.2.1 + cutZ βh ∧
        0 < innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p ∧
        0 < -(-(p.1.1 * (1 + e2L p))) / (innerC0 + p.1.1 * (cutZ βh + p.1.2.1) + e1L p) ∧
        0 < (1 + l2L p) / (p.1.2.2.1 + cutZ βh) := by
      filter_upwards [hc_lam.eventually (Ioi_mem_nhds hp1), hc_a.eventually (Ioi_mem_nhds hp2),
        hc_hh.eventually (Ioi_mem_nhds hp3), hc_fzo.eventually (Ioi_mem_nhds hp4),
        hc_uzo.eventually (Ioi_mem_nhds hp5), hc_upo.eventually (Ioi_mem_nhds hp6)]
        with p a1 a2 a3 a4 a5 a6
      exact ⟨a1, a2, a3, a4, a5, a6⟩
    obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hev
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, min_le_left _ _,
      fun p hp => hr₂_sub (ball_subset_ball (min_le_right _ _) hp)⟩
  obtain ⟨r, hr, hr_le, hpos⟩ := hpos_r1
  have hrC_le : r ≤ rC := hr_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrΛ_le : r ≤ rΛ := hr_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrQ'_le : r ≤ rQ' := hr_le.trans (min_le_right _ _)
  have hy1_cd : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.1) (ball (y₀, β₀) r) :=
    contDiffOn_fst.comp contDiffOn_fst (mapsTo_univ _ _)
  have hy2_cd : ContDiffOn ℝ 1 (fun p : V5 × ℝ => p.1.2.1) (ball (y₀, β₀) r) :=
    (contDiffOn_fst.comp contDiffOn_snd (mapsTo_univ _ _)).comp contDiffOn_fst (mapsTo_univ _ _)
  have hl1_r := hl1_cd.mono (ball_subset_ball hrC_le)
  have hl2_r := hl2_cd.mono (ball_subset_ball hrC_le)
  have hl3_r := hl3_cd.mono (ball_subset_ball hrC_le)
  have hGc_r := hGc_cd.mono (ball_subset_ball hrC_le)
  have hΛ_r := hΛ_cd.mono (ball_subset_ball hrΛ_le)
  have hF_r := hFloc_cd.mono (ball_subset_ball hrQ'_le)
  have hF'_r := hF'loc_cd.mono (ball_subset_ball hrQ'_le)
  have hD_r := hDloc_cd.mono (ball_subset_ball hrQ'_le)
  have hD'_r := hD'loc_cd.mono (ball_subset_ball hrQ'_le)
  have hM_r := hMloc_cd.mono (ball_subset_ball hrQ'_le)
  have hH_r := hHloc_cd.mono (ball_subset_ball hrQ'_le)
  have he1_r : ContDiffOn ℝ 1 e1L (ball (y₀, β₀) r) :=
    hF_r.sub (contDiffOn_const.add (hy1_cd.mul (contDiffOn_const.add hy2_cd)))
  have he2_r : ContDiffOn ℝ 1 e2L (ball (y₀, β₀) r) :=
    (hF'_r.neg.div hy1_cd fun p hp => (hpos p hp).1.ne').sub contDiffOn_const
  have hde_r : ContDiffOn ℝ 1 deL (ball (y₀, β₀) r) :=
    hD_r.sub (contDiffOn_const.mul (hy1_cd.log fun p hp => (hpos p hp).1.ne'))
  have hdEta_r : ContDiffOn ℝ 1 dEtaL (ball (y₀, β₀) r) := hD'_r
  have hR5_r : ContDiffOn ℝ 1 R5L (ball (y₀, β₀) r) :=
    ((hGc_r.add hM_r).add hH_r).sub ((hy1_cd.mul (hy2_cd.sub contDiffOn_const)).add contDiffOn_const)
  let GtL : V5 × ℝ → V5 := gtFromRegional (cutZ βh) ν l1L l2L l3L e1L e2L deL dEtaL R5L
    (fun p => LambdaM K K' p.2 ν innerC0 p.1.2.2.2.1 p.1.2.2.1)
  have hGt_r : ContDiffOn ℝ 1 GtL (ball (y₀, β₀) r) :=
    contDiffOn_gtFromRegional hν0 hl1_r hl2_r hl3_r he1_r he2_r hde_r hdEta_r hR5_r hΛ_r hpos
  refine ⟨r, hr, l1L, l2L, l3L, e1L, e2L, deL, dEtaL, R5L, GtL,
    hl1_r, hl2_r, hl3_r, he1_r, he2_r, hde_r, hdEta_r, hR5_r, hGt_r, ?_⟩
  intro p hp hpy_box hcut_p ha_p hq_p hβ_p
  -- Agreement of cold maps at `p`
  have hpC : coldMap p ∈ ColdShootOpen ν innerC0 (cutZ βh) :=
    hrC_sub (ball_subset_ball hrC_le hp)
  have hCp_ex : ∃ U U' w w',
      ColdRegionSol K K' ν (innerC0 + (cutZ βh - cutZ p.2)) p.2 p.1.2.2.2.1
        (p.1.2.2.1 + (cutZ βh - cutZ p.2)) (cutZ βh * p.1.2.2.2.2) U U' w w' ∧
      ColdRegionEdge K K' ν (innerC0 + (cutZ βh - cutZ p.2)) p.2 p.1.2.2.2.1
        (p.1.2.2.1 + (cutZ βh - cutZ p.2)) (cutZ βh * p.1.2.2.2.2) U U' w w' := by
    have hc_abs : |innerC0 + (cutZ βh - cutZ p.2)| ≤ |innerC0| + 1 :=
      (abs_add_le innerC0 (cutZ βh - cutZ p.2)).trans (by linarith)
    exact hU _ hc_abs p.2 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ_p) ν hν
      p.1.2.2.2.1 (p.1.2.2.1 + (cutZ βh - cutZ p.2)) (cutZ βh * p.1.2.2.2.2)
      (by rw [acRoot_congr K K' ν (innerC0 + (cutZ βh - cutZ p.2)) innerC0]; exact ha_p)
      (by rw [add_sub_add_right_eq_sub]; exact hpy_box.2.2.1) hq_p
  obtain ⟨el1, el2, el3, eGc⟩ := cL_F_eq_coldCan hF hν hpC (coldSol_spec hCp_ex).1
  -- Agreement of middle & hot maps at `qMap p`
  obtain ⟨hp1, hp2, hpz, hpa, -, -⟩ := I.box_mem hpy_box
  have hμp := I.hμ _ hpa _ hpz
  have hregp : qMap p ∈ HotRegSet 1000 innerC0 βh ν := I.hotBox.reg hpa hμp.1 hμp.2 hp1 hp2
  have hqp_ball : qMap p ∈ ball q₀ rQ := hqMap_maps (ball_subset_ball hrQ'_le hp)
  have hΦp := hΦ_eq (qMap p) ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hqp_ball, hregp⟩
  have hMp := hM_eq (qMap p) ⟨ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hqp_ball, hregp⟩
  have hHp := (hH_eq (qMap p) ⟨ball_subset_ball (min_le_right _ _) hqp_ball, hregp⟩).2.2.2.2.2.1
  have hXcp := zoneSol_continuousOn (zoneAt_spec hregp).1
  have eF : F_loc p = (zoneAt 1000 innerC0 βh ν (qMap p).1 (qMap p).2.1 (qMap p).2.2.1 (qMap p).2.2.2).1
      (-cutZ βh) := by
    change zPrF (Φ_loc (qMap p) mZ) = _; rw [hΦp, zoneBcf_apply hXcp]; rfl
  have eF' : F'_loc p = (zoneAt 1000 innerC0 βh ν (qMap p).1 (qMap p).2.1 (qMap p).2.2.1 (qMap p).2.2.2).2.1
      (-cutZ βh) := by
    change zPrF' (Φ_loc (qMap p) mZ) = _; rw [hΦp, zoneBcf_apply hXcp]; rfl
  have eD : D_loc p = (zoneAt 1000 innerC0 βh ν (qMap p).1 (qMap p).2.1 (qMap p).2.2.1 (qMap p).2.2.2).2.2.1
      (-cutZ βh) := by
    change zPrD (Φ_loc (qMap p) mZ) = _; rw [hΦp, zoneBcf_apply hXcp]; rfl
  have eD' : D'_loc p = (zoneAt 1000 innerC0 βh ν (qMap p).1 (qMap p).2.1 (qMap p).2.2.1 (qMap p).2.2.2).2.2.2
      (-cutZ βh) := by
    change zPrD' (Φ_loc (qMap p) mZ) = _; rw [hΦp, zoneBcf_apply hXcp]; rfl
  have ee1 : e1L p = (matchDataF K K' p.2 βh ν).e1 p.1 := by show F_loc p - _ = _; rw [eF]; rfl
  have ee2 : e2L p = (matchDataF K K' p.2 βh ν).e2 p.1 := by show -F'_loc p / _ - 1 = _; rw [eF']; rfl
  have ede : deL p = (matchDataF K K' p.2 βh ν).de p.1 := by show D_loc p - _ = _; rw [eD]; rfl
  have edEta : dEtaL p = (matchDataF K K' p.2 βh ν).dEta p.1 := eD'
  have eH_cent : H_loc (qMap p) = hotCent 1000 innerC0 βh ν (qMap p).1 (qMap p).2.1 (qMap p).2.2.1
      (qMap p).2.2.2 := hHp.trans (hotCent_eq_hotCanHPlus hregp).symm
  have eR5 : R5L p = (matchDataF K K' p.2 βh ν).R5 p.1 := by
    show GcL p + M_loc (qMap p) + H_loc (qMap p) - _ = _
    dsimp only [GcL, coldMap]
    rw [← eGc, hMp, eH_cent]; rfl
  have eGt : GtL p = (matchDataF K K' p.2 βh ν).Gt p.1 := by
    change gtFromRegional (cutZ βh) ν l1L l2L l3L e1L e2L deL dEtaL R5L
      (fun p => LambdaM K K' p.2 ν innerC0 p.1.2.2.2.1 p.1.2.2.1) p = _
    unfold gtFromRegional
    dsimp only [l1L, l2L, l3L, coldMap]
    rw [← el1, ← el2, ← el3, ee1, ee2, ede, edEta, eR5]
    rfl
  exact ⟨el1.symm, el2.symm, el3.symm, ee1, ee2, ede, edEta, eR5, eGt⟩

/-- **Joint `ContDiffAt ℝ 1` of ALL 8 regional maps and `Gt` in `(y, β)` at fixed cut `βh`** at
every interior point `y₀` of `(matchDataF K K' β₀ βh ν).box`. -/
theorem matchDataF_Gt_contDiffAt (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y₀ : V5,
      |y₀.1 - 1| < 1 / 10 → |y₀.2.1| < 1 → |y₀.2.2.1 - innerC0| < 1 →
      |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1 → |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| < 1 →
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).l1 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).l2 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).l3 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).e1 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).e2 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).de p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).dEta p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).R5 p.1) (y₀, β₀) ∧
      ContDiffAt ℝ 1 (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀) := by
  obtain ⟨βL, hL⟩ := matchDataF_box_local_C1 hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βA, _, _, hroot⟩ := hF.coldA_spec
  refine ⟨max (max βL βI) (βA + 2) + 1, fun β₀ hβ₀ βh hβh hlogh ν hν y₀ hy1 hy2 hy3 hy4 hy5 => ?_⟩
  have hβL : βL ≤ β₀ := by linarith [le_max_left (max βL βI) (βA + 2), le_max_left βL βI]
  have hβI : βI ≤ β₀ := by linarith [le_max_left (max βL βI) (βA + 2), le_max_right βL βI]
  have hβA : βA < β₀ := by linarith [le_max_right (max βL βI) (βA + 2)]
  have hβL_lt : βL < β₀ := by linarith [le_max_left (max βL βI) (βA + 2), le_max_left βL βI]
  have I := hI β₀ hβI βh hβh hlogh ν hν
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZh0 : 0 < cutZ βh := S.Z_pos
  have hy₀_box : y₀ ∈ (matchDataF K K' β₀ βh ν).box := by
    refine ⟨hy1.le, hy2.le, hy3.le, hy4.le, ?_⟩
    show |y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh| ≤ 1 / cutZ βh
    have e : y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh =
        (cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν) / cutZ βh := by field_simp [hZh0.ne']
    rw [e, abs_div, abs_of_pos hZh0]
    exact div_le_div_of_nonneg_right hy5.le hZh0.le
  obtain ⟨r, hr, l1L, l2L, l3L, e1L, e2L, deL, dEtaL, R5L, GtL,
    c1, c2, c3, c4, c5, c6, c7, c8, c9, hagree⟩ := hL β₀ hβL βh hβh hlogh ν hν y₀ hy₀_box
  -- Show all conditions of `hagree` hold eventually in `𝓝 (y₀, β₀)`!
  obtain ⟨-, -, -, -, -, ⟨Dac, hDac, -⟩, -⟩ := hroot ν hν innerC0 β₀ hβA
  have hc_ac : ContinuousAt (fun p : V5 × ℝ => mAc K K' p.2 ν) (y₀, β₀) :=
    hDac.continuousAt.comp continuousAt_snd
  have hc_y1 : ContinuousAt (fun p : V5 × ℝ => p.1.1) (y₀, β₀) :=
    continuousAt_fst.comp continuousAt_fst
  have hc_y2 : ContinuousAt (fun p : V5 × ℝ => p.1.2.1) (y₀, β₀) :=
    (continuousAt_fst.comp continuousAt_snd).comp continuousAt_fst
  have hc_y3 : ContinuousAt (fun p : V5 × ℝ => p.1.2.2.1) (y₀, β₀) :=
    (continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)).comp continuousAt_fst
  have hc_y4 : ContinuousAt (fun p : V5 × ℝ => p.1.2.2.2.1) (y₀, β₀) :=
    (continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd))).comp
      continuousAt_fst
  have hc_y5 : ContinuousAt (fun p : V5 × ℝ => p.1.2.2.2.2) (y₀, β₀) :=
    (continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd))).comp
      continuousAt_fst
  have hc_cut : ContinuousAt (fun p : V5 × ℝ => |cutZ βh - cutZ p.2|) (y₀, β₀) := by
    have hcz : ContinuousAt (fun p : V5 × ℝ => cutZ p.2) (y₀, β₀) :=
      continuousAt_const.mul
        (ContinuousAt.comp (g := Real.log) (f := fun p : V5 × ℝ => p.2)
          (Real.continuousAt_log hb0.ne') continuousAt_snd)
    exact (continuousAt_const.sub hcz).abs
  have hcut0 : |cutZ βh - cutZ β₀| < 1 := by
    have : cutZ βh - cutZ β₀ = 6 * (log βh - log β₀) := by unfold cutZ; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have hq0 : coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) < 2 * 10 ^ 4 / β₀ ^ 6 := by
    have hq := S.hq _ (I.box_mem hy₀_box).2.2.2.1 _ hy5.le
    have hlt : (10 : ℝ) ^ 4 / β₀ ^ 6 < 2 * 10 ^ 4 / β₀ ^ 6 :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hb0 6)
    linarith
  have hc_q : ContinuousAt (fun p : V5 × ℝ =>
      coldQ ν p.1.2.2.2.1 (cutZ βh * p.1.2.2.2.2) - 2 * 10 ^ 4 / p.2 ^ 6) (y₀, β₀) := by
    have hP0 := Pstar_pos (S.a_pos (I.box_mem hy₀_box).2.2.2.1)
    have hPc : ContinuousAt (fun p : V5 × ℝ => Pstar p.1.2.2.2.1) (y₀, β₀) :=
      contDiff_Pstar.continuous.continuousAt.comp hc_y4
    have hq_c : ContinuousAt (fun p : V5 × ℝ =>
        coldQ ν p.1.2.2.2.1 (cutZ βh * p.1.2.2.2.2)) (y₀, β₀) :=
      ((continuousAt_const.mul hc_y5).rexp).div (continuousAt_const.mul (hPc.pow 2))
        (mul_pos hν0 (pow_pos hP0 2)).ne'
    exact hq_c.sub (continuousAt_const.div (continuousAt_snd.pow 6) (pow_pos hb0 6).ne')
  have hev : ∀ᶠ p in 𝓝 (y₀, β₀),
      p ∈ ball (y₀, β₀) r ∧
      p.1 ∈ (matchDataF K K' β₀ βh ν).box ∧
      |cutZ βh - cutZ p.2| ≤ 1 ∧
      |p.1.2.2.2.1 - mAc K K' p.2 ν| ≤ 1 ∧
      coldQ ν p.1.2.2.2.1 (cutZ βh * p.1.2.2.2.2) ≤ 2 * 10 ^ 4 / p.2 ^ 6 ∧
      βL ≤ p.2 := by
    have e1 := (hc_y1.sub (continuousAt_const (y := (1 : ℝ)))).abs.eventually
      (Iio_mem_nhds (by change |y₀.1 - 1| < 1 / 10; exact hy1))
    have e2 := hc_y2.abs.eventually (Iio_mem_nhds hy2)
    have e3 := (hc_y3.sub (continuousAt_const (y := innerC0))).abs.eventually
      (Iio_mem_nhds (by change |y₀.2.2.1 - innerC0| < 1; exact hy3))
    have e4 := (hc_y4.sub (continuousAt_const (y := mAc K K' β₀ ν))).abs.eventually
      (Iio_mem_nhds (by change |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1; exact hy4))
    have e5 := ((continuousAt_const.mul hc_y5).sub
      (continuousAt_const (y := mThcF K K' β₀ βh ν))).abs.eventually
      (Iio_mem_nhds (by change |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| < 1; exact hy5))
    have e6 := hc_cut.eventually (Iio_mem_nhds hcut0)
    have e7 := (hc_y4.sub hc_ac).abs.eventually
      (Iio_mem_nhds (by change |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1; exact hy4))
    have e8 := hc_q.eventually (Iio_mem_nhds
      (by change coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) - 2 * 10 ^ 4 / β₀ ^ 6 < 0; linarith))
    have e9 := (continuousAt_snd (p := (y₀, β₀))).eventually (Ioi_mem_nhds hβL_lt)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr), e1, e2, e3, e4, e5, e6, e7, e8, e9]
      with p hp b1 b2 b3 b4 b5 b6 b7 b8 b9
    have hbox : p.1 ∈ (matchDataF K K' β₀ βh ν).box := by
      refine ⟨b1.le, b2.le, b3.le, b4.le, ?_⟩
      show |p.1.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh| ≤ 1 / cutZ βh
      have e : p.1.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh =
          (cutZ βh * p.1.2.2.2.2 - mThcF K K' β₀ βh ν) / cutZ βh := by field_simp [hZh0.ne']
      rw [e, abs_div, abs_of_pos hZh0]
      exact div_le_div_of_nonneg_right b5.le hZh0.le
    exact ⟨hp, hbox, b6.le, b7.le, by change coldQ _ _ _ - _ < 0 at b8; linarith, b9.le⟩
  have hnb : ball (y₀, β₀) r ∈ 𝓝 (y₀, β₀) := isOpen_ball.mem_nhds (mem_ball_self hr)
  refine ⟨(c1.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).1.symm),
    (c2.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.1.symm),
    (c3.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.1.symm),
    (c4.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.1.symm),
    (c5.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.2.1.symm),
    (c6.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.2.2.1.symm),
    (c7.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.2.2.2.1.symm),
    (c8.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.2.2.2.2.1.symm),
    (c9.contDiffAt hnb).congr_of_eventuallyEq (hev.mono fun p hp => (hagree p hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2).2.2.2.2.2.2.2.2.symm)⟩

/-- **Global `ContDiffOn ℝ 1` on the closed matching box** for fixed `(β₀, βh, ν)`:
all 8 regional maps `(l1, l2, l3, e1, e2, de, dEta, R5)` and `Gt` are `ContDiffOn ℝ 1` on
`(matchDataF K K' β₀ βh ν).box`. -/
theorem matchDataF_box_contDiffOn (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let M := matchDataF K K' β₀ βh ν
      ContDiffOn ℝ 1 M.l1 M.box ∧ ContDiffOn ℝ 1 M.l2 M.box ∧ ContDiffOn ℝ 1 M.l3 M.box ∧
      ContDiffOn ℝ 1 M.e1 M.box ∧ ContDiffOn ℝ 1 M.e2 M.box ∧ ContDiffOn ℝ 1 M.de M.box ∧
      ContDiffOn ℝ 1 M.dEta M.box ∧ ContDiffOn ℝ 1 M.R5 M.box ∧ ContDiffOn ℝ 1 M.Gt M.box := by
  obtain ⟨βL, hL⟩ := matchDataF_box_local_C1 hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  refine ⟨max βL βI, fun β₀ hβ₀ βh hβh hlogh ν hν => ?_⟩
  have hβL : βL ≤ β₀ := le_trans (le_max_left _ _) hβ₀
  have hβI : βI ≤ β₀ := le_trans (le_max_right _ _) hβ₀
  have I := hI β₀ hβI βh hβh hlogh ν hν
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hcut0 : |cutZ βh - cutZ β₀| ≤ 1 := by
    have : cutZ βh - cutZ β₀ = 6 * (log βh - log β₀) := by unfold cutZ; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have lift : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (f : V5 → Y),
      (∀ y₀ ∈ (matchDataF K K' β₀ βh ν).box, ∃ r > 0, ∃ fL : V5 × ℝ → Y,
        ContDiffOn ℝ 1 fL (ball (y₀, β₀) r) ∧
        ∀ y ∈ ball y₀ r ∩ (matchDataF K K' β₀ βh ν).box, fL (y, β₀) = f y) →
      ContDiffOn ℝ 1 f (matchDataF K K' β₀ βh ν).box := by
    intro Y _ _ f hf y₀ hy₀
    obtain ⟨r, hr, fL, hcd, heq⟩ := hf y₀ hy₀
    have hslice : ContDiffAt ℝ 1 (fun y : V5 => fL (y, β₀)) y₀ :=
      (hcd.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp y₀
        (contDiffAt_id.prodMk contDiffAt_const)
    refine hslice.contDiffWithinAt.congr_of_eventuallyEq ?_ (heq y₀ ⟨mem_ball_self hr, hy₀⟩).symm
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)),
      self_mem_nhdsWithin] with y hyB hyM
    exact (heq y ⟨hyB, hyM⟩).symm
  have hpt : ∀ y₀ ∈ (matchDataF K K' β₀ βh ν).box,
      ∃ r > 0, ∃ l1L l2L l3L e1L e2L deL dEtaL R5L : V5 × ℝ → ℝ, ∃ GtL : V5 × ℝ → V5,
        ContDiffOn ℝ 1 l1L (ball (y₀, β₀) r) ∧ ContDiffOn ℝ 1 l2L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 l3L (ball (y₀, β₀) r) ∧ ContDiffOn ℝ 1 e1L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 e2L (ball (y₀, β₀) r) ∧ ContDiffOn ℝ 1 deL (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 dEtaL (ball (y₀, β₀) r) ∧ ContDiffOn ℝ 1 R5L (ball (y₀, β₀) r) ∧
        ContDiffOn ℝ 1 GtL (ball (y₀, β₀) r) ∧
        ∀ y ∈ ball y₀ r ∩ (matchDataF K K' β₀ βh ν).box,
          l1L (y, β₀) = (matchDataF K K' β₀ βh ν).l1 y ∧
          l2L (y, β₀) = (matchDataF K K' β₀ βh ν).l2 y ∧
          l3L (y, β₀) = (matchDataF K K' β₀ βh ν).l3 y ∧
          e1L (y, β₀) = (matchDataF K K' β₀ βh ν).e1 y ∧
          e2L (y, β₀) = (matchDataF K K' β₀ βh ν).e2 y ∧
          deL (y, β₀) = (matchDataF K K' β₀ βh ν).de y ∧
          dEtaL (y, β₀) = (matchDataF K K' β₀ βh ν).dEta y ∧
          R5L (y, β₀) = (matchDataF K K' β₀ βh ν).R5 y ∧
          GtL (y, β₀) = (matchDataF K K' β₀ βh ν).Gt y := by
    intro y₀ hy₀
    obtain ⟨r, hr, l1L, l2L, l3L, e1L, e2L, deL, dEtaL, R5L, GtL,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, hag⟩ := hL β₀ hβL βh hβh hlogh ν hν y₀ hy₀
    refine ⟨r, hr, l1L, l2L, l3L, e1L, e2L, deL, dEtaL, R5L, GtL,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, fun y hy => ?_⟩
    have hp : ((y, β₀) : V5 × ℝ) ∈ ball (y₀, β₀) r := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt hy.1 hr
    obtain ⟨-, -, -, ha, -, hθw⟩ := I.box_mem hy.2
    have hq : coldQ ν y.2.2.2.1 (cutZ βh * y.2.2.2.2) ≤ 2 * 10 ^ 4 / β₀ ^ 6 :=
      (S.hq _ ha _ hθw).trans (div_le_div_of_nonneg_right (by norm_num) (pow_pos hb0 6).le)
    exact hag (y, β₀) hp hy.2 hcut0 hy.2.2.2.2.1 hq hβL
  refine ⟨lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, f, _, _, _, _, _, _, _, _, c, _, _, _, _, _, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, f, _, _, _, _, _, _, _, _, c, _, _, _, _, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, f, _, _, _, _, _, _, _, _, c, _, _, _, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, f, _, _, _, _, _, _, _, _, c, _, _, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, _, f, _, _, _, _, _, _, _, _, c, _, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, _, _, f, _, _, _, _, _, _, _, _, c, _, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.2.2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, _, _, _, f, _, _, _, _, _, _, _, _, c, _, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.2.2.2.1⟩),
    lift (Y := ℝ) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, _, _, _, _, f, _, _, _, _, _, _, _, _, c, _, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.2.2.2.2.1⟩),
    lift (Y := V5) _ (fun y₀ hy₀ => by obtain ⟨r, hr, _, _, _, _, _, _, _, _, f, _, _, _, _, _, _, _, _, c, h⟩ := hpt y₀ hy₀; exact ⟨r, hr, f, c, fun y hy => (h y hy).2.2.2.2.2.2.2.2⟩)⟩

/-! ### Section 3: Complete Lemma `cutv3:explicit-beta` (`paper.txt:2718–2781`) -/

set_option maxHeartbeats 4000000 in
/-- **Complete Lemma `cutv3:explicit-beta`** (`paper.txt` lines 2718–2781):
Holding the admissible cut `Ẑ = cutZ βh` and the five matching parameters `y₀ = (λ, s, η_z, a, θ/Ẑ)`
fixed at any interior point of `(matchDataF K K' β₀ βh ν).box`, let `F(y, β) = (matchDataF K K' β βh ν).Gt y`.
Then:
1. `F` is jointly `ContDiffAt ℝ 1` at `(y₀, β₀)`, with `HasFDerivAt F (fderiv ℝ F (y₀, β₀)) (y₀, β₀)`.
2. All 5 exact `β`-derivative row formulas (`cutv3:exact-beta-rows`, `paper.txt:2759–2768`) hold:
   with `D_β = β₀ ∂_β`,
   - `D_β G₁ = -1 - D_β ℓ₁ - (D_β ℓ₂) / (1 + ℓ₂)`
   - `D_β G₂ = -(D_β ℓ₂) / (1 + ℓ₂)`
   - `D_β G₃ = 0`
   - `D_β G₄ = -D_β ℓ₃`
   - `D_β G₅ = D_β G_cold`
3. Writing `R_β := β₀ • fderiv ℝ F (y₀, β₀) (0, 1) + (0, 0, 0, 1, 0)`:
   `β₀ • fderiv ℝ F (y₀, β₀) (0, 1) = -(0, 0, 0, 1, 0) + R_β`, with
   `‖R_β‖ ≤ 10⁹ · β₀ P_*(a) q_- ≤ 10¹⁵ a / β₀⁴` (`q_- = coldQ ν a (Ẑ y₀.5)`),
   `‖R_β‖ ≤ 1/1000`, and `‖R_β‖ + 100 C ε Ẑ⁵ ≤ 1/100` (so `MatchHyp.parameter_C1_stated`
   applies directly to `F`). -/
theorem cutv3_explicit_beta (hF : ColdFamily K K') :
    ∃ β₁ : ℝ, ∀ β₀ ≥ β₁, ∀ βh : ℝ, 0 < βh → |log βh - log β₀| ≤ 1 / 12 →
      ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y₀ : V5,
      |y₀.1 - 1| < 1 / 10 → |y₀.2.1| < 1 → |y₀.2.2.1 - innerC0| < 1 →
      |y₀.2.2.2.1 - mAc K K' β₀ ν| < 1 → |cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν| < 1 →
      let F : V5 × ℝ → V5 := fun p => (matchDataF K K' p.2 βh ν).Gt p.1
      let a := y₀.2.2.2.1
      let z := y₀.2.2.1
      let θ := cutZ βh * y₀.2.2.2.2
      let dl1 := deriv (fun β => cL1F K K' ν β βh a z θ) β₀
      let dl2 := deriv (fun β => cL2F K K' ν β βh a z θ) β₀
      let dl3 := deriv (fun β => cL3F K K' ν β βh a z θ) β₀
      let dGc := deriv (fun β => cGF K K' ν β βh a z θ) β₀
      let Rβ : V5 := β₀ • fderiv ℝ F (y₀, β₀) ((0 : V5), (1 : ℝ)) + ((0, 0, 0, 1, 0) : V5)
      -- (1) Joint `C¹` regularity in `(y, β)`
      ContDiffAt ℝ 1 F (y₀, β₀) ∧
      HasFDerivAt F (fderiv ℝ F (y₀, β₀)) (y₀, β₀) ∧
      -- (2) Exact 5 row identities (`cutv3:exact-beta-rows`)
      HasDerivAt (fun β => (matchDataF K K' β βh ν).G1 y₀)
        (-(1 / β₀) - dl1 - dl2 / (1 + (matchDataF K K' β₀ βh ν).l2 y₀)) β₀ ∧
      HasDerivAt (fun β => (matchDataF K K' β βh ν).G2 y₀)
        (-dl2 / (1 + (matchDataF K K' β₀ βh ν).l2 y₀)) β₀ ∧
      HasDerivAt (fun β => (matchDataF K K' β βh ν).G3 y₀) 0 β₀ ∧
      HasDerivAt (fun β => (matchDataF K K' β βh ν).G4 y₀) (-dl3) β₀ ∧
      HasDerivAt (fun β => (matchDataF K K' β βh ν).G5 y₀) dGc β₀ ∧
      -- (3) Cold `β`-derivative bounds
      |β₀ * dl1| ≤ 10 ^ 8 * β₀ * coldQ ν a θ ∧
      |β₀ * dl2| ≤ 10 ^ 8 * β₀ * coldQ ν a θ ∧
      |β₀ * dl3| ≤ 10 ^ 8 * β₀ * coldQ ν a θ ∧
      |β₀ * dGc| ≤ 10 ^ 8 * β₀ * Pstar a * coldQ ν a θ ∧
      -- (4) Explicit `D_β G̃ = -e₄ + R_β` and remainder estimates (`cutv3:beta-map`)
      β₀ • fderiv ℝ F (y₀, β₀) ((0 : V5), (1 : ℝ)) = -((0, 0, 0, 1, 0) : V5) + Rβ ∧
      ‖Rβ‖ ≤ 10 ^ 9 * (β₀ * Pstar a * coldQ ν a θ) ∧
      10 ^ 9 * (β₀ * Pstar a * coldQ ν a θ) ≤ 10 ^ 15 * a / β₀ ^ 4 ∧
      ‖Rβ‖ ≤ 1 / 1000 ∧
      ‖Rβ‖ + 100 * ((matchDataF K K' β₀ βh ν).C * (matchDataF K K' β₀ βh ν).ε *
        (matchDataF K K' β₀ βh ν).Z ^ 5) ≤ 1 / 100 := by
  obtain ⟨βG, hG⟩ := matchDataF_Gt_contDiffAt hF
  obtain ⟨βI, hI⟩ := input_factsF hF
  obtain ⟨βC, hC⟩ := coldF_curve hF (2 * 10 ^ 4)
  refine ⟨max (max βG βI) (max βC (exp (10 ^ 42))), fun β₀ hβ₀ βh hβh hlogh ν hν y₀ hy1 hy2 hy3 hy4 hy5 => ?_⟩
  have hβG : βG ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ₀
  have hβI : βI ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ₀
  have hβC : βC ≤ β₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ₀
  have hβ42 : exp (10 ^ 42) ≤ β₀ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ₀
  have I := hI β₀ hβI βh hβh hlogh ν hν
  have H := I.matchHyp
  have S := I.S
  have hb0 : 0 < β₀ := S.β_pos
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZh0 : 0 < cutZ βh := S.Z_pos
  have hy₀_box : y₀ ∈ (matchDataF K K' β₀ βh ν).box := by
    refine ⟨hy1.le, hy2.le, hy3.le, hy4.le, ?_⟩
    show |y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh| ≤ 1 / cutZ βh
    have e : y₀.2.2.2.2 - mThcF K K' β₀ βh ν / cutZ βh =
        (cutZ βh * y₀.2.2.2.2 - mThcF K K' β₀ βh ν) / cutZ βh := by field_simp [hZh0.ne']
    rw [e, abs_div, abs_of_pos hZh0]
    exact div_le_div_of_nonneg_right hy5.le hZh0.le
  obtain ⟨-, -, -, ha, -, hθw⟩ := I.box_mem hy₀_box
  have ha0 : 0 < y₀.2.2.2.1 := S.a_pos ha
  have hP0 : 0 < Pstar y₀.2.2.2.1 := Pstar_pos ha0
  have hcd := (hG β₀ hβG βh hβh hlogh ν hν y₀ hy1 hy2 hy3 hy4 hy5).2.2.2.2.2.2.2.2
  have hfd : HasFDerivAt (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1)
      (fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀)) (y₀, β₀) :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  -- Cold `β`-derivatives and bounds from `coldF_curve`
  have hcut_lt : |cutZ βh - cutZ β₀| < 1 := by
    have : cutZ βh - cutZ β₀ = 6 * (log βh - log β₀) := by unfold cutZ; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have hq_lt : coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) < 2 * 10 ^ 4 / β₀ ^ 6 := by
    have hq := S.hq _ ha _ hθw
    have hlt : (10 : ℝ) ^ 4 / β₀ ^ 6 < 2 * 10 ^ 4 / β₀ ^ 6 :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hb0 6)
    linarith
  obtain ⟨⟨D1, hD1, hB1⟩, ⟨D2, hD2, hB2⟩, ⟨D3, hD3, hB3⟩, ⟨DG, hDG, hBG⟩⟩ :=
    hC βh ν hν (β := id) (a := fun _ => y₀.2.2.2.1) (z := fun _ => y₀.2.2.1)
      (θ := fun _ => cutZ βh * y₀.2.2.2.2) (t₀ := β₀)
      (hasDerivAt_id β₀) (hasDerivAt_const β₀ _) (hasDerivAt_const β₀ _)
      (hasDerivAt_const β₀ _) hβC hcut_lt hy4 hy3 hq_lt
  have edl1 : deriv (fun β => cL1F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) β₀ = D1 :=
    hD1.deriv
  have edl2 : deriv (fun β => cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) β₀ = D2 :=
    hD2.deriv
  have edl3 : deriv (fun β => cL3F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) β₀ = D3 :=
    hD3.deriv
  have edGc : deriv (fun β => cGF K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) β₀ = DG :=
    hDG.deriv
  -- Simplify the 4 cold `β`-derivative bounds
  simp only [id_eq, abs_zero, abs_one, add_zero, mul_zero, zero_add] at hB1 hB2 hB3 hBG
  have hq0 : 0 ≤ coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by unfold coldQ; positivity
  have hB1' : |β₀ * D1| ≤ 10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 := mul_le_mul_of_nonneg_left hB1 hb0.le
    have e : β₀ * (10 ^ 8 * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) * (1 / β₀))) =
        10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by field_simp [hb0.ne']
    linarith
  have hB2' : |β₀ * D2| ≤ 10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 := mul_le_mul_of_nonneg_left hB2 hb0.le
    have e : β₀ * (10 ^ 8 * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) * (1 / β₀))) =
        10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by field_simp [hb0.ne']
    linarith
  have hB3' : |β₀ * D3| ≤ 10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 := mul_le_mul_of_nonneg_left hB3 hb0.le
    have e : β₀ * (10 ^ 8 * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) * (1 / β₀))) =
        10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by field_simp [hb0.ne']
    linarith
  have hBG' : |β₀ * DG| ≤ 10 ^ 8 * β₀ * Pstar y₀.2.2.2.1 * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
    rw [abs_mul, abs_of_pos hb0]
    have h1 := mul_le_mul_of_nonneg_left hBG hb0.le
    have e : β₀ * (10 ^ 8 * (1 / β₀) * (β₀ * Pstar y₀.2.2.2.1 *
        coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2))) =
        10 ^ 8 * β₀ * Pstar y₀.2.2.2.1 * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
      field_simp [hb0.ne']
    linarith
  -- Positivity of `1 + l2`, `hh`, `fzo`, `uzo`, `upo` at `(y₀, β₀)`
  set M₀ := matchDataF K K' β₀ βh ν with hM₀
  have hsm : M₀.C * M₀.ε ≤ 1 / 100 := by
    have h1' : M₀.C * M₀.ε ≤ M₀.C * M₀.ε * M₀.Z ^ 2 :=
      le_mul_of_one_le_right H.κ_nonneg (one_le_pow₀ S.Z_one)
    linarith [H.κZ2]
  have hl2_abs : |M₀.l2 y₀| ≤ 1 / 100 := by
    have hC0a := H.hC0a y₀ hy₀_box
    have := abs_nonneg (M₀.l1 y₀); have := abs_nonneg (M₀.l3 y₀)
    have := abs_nonneg (M₀.e2 y₀); have := abs_nonneg (M₀.dEta y₀)
    linarith
  have hl2_pos : 1 / 2 ≤ 1 + M₀.l2 y₀ := by linarith [(abs_le.mp hl2_abs).1]
  have hhh_pos : 0 < M₀.hh y₀ := by linarith [(H.hh_bounds hy₀_box).1, H.hZ]
  have hfzo_pos : 0 < M₀.fzo y₀ := by
    have hC0b := H.hC0b y₀ hy₀_box
    have h1' : M₀.C * M₀.ε * M₀.Z ≤ 1 / 100 := by
      have : M₀.Z ≤ M₀.Z ^ 2 := by nlinarith [H.hZ]
      have := mul_le_mul_of_nonneg_left this H.κ_nonneg
      linarith [H.κZ2]
    have he1 : |M₀.e1 y₀| ≤ 1 / 100 := by
      have := abs_nonneg (M₀.de y₀); have := abs_nonneg (M₀.R5 y₀); linarith
    have hf0 := (H.f0_bounds hy₀_box).1
    show 0 < M₀.f0 y₀ + M₀.e1 y₀
    linarith [(abs_le.mp he1).1, H.hZ]
  have huzo_pos : 0 < M₀.uzo y₀ := by
    have hC0a := H.hC0a y₀ hy₀_box
    have he2 : |M₀.e2 y₀| ≤ 1 / 100 := by
      have := abs_nonneg (M₀.l1 y₀); have := abs_nonneg (M₀.l2 y₀)
      have := abs_nonneg (M₀.l3 y₀); have := abs_nonneg (M₀.dEta y₀); linarith
    show 0 < -(-(y₀.1 * (1 + M₀.e2 y₀))) / M₀.fzo y₀
    rw [neg_neg]
    exact div_pos (mul_pos (by linarith [(H.lam_bounds hy₀_box).1]) (by linarith [(abs_le.mp he2).1]))
      hfzo_pos
  -- Exact 5 row `β`-derivatives at fixed `(y₀, βh)`
  have hG1_d : HasDerivAt (fun β => (matchDataF K K' β βh ν).G1 y₀)
      (-(1 / β₀) - D1 - D2 / (1 + M₀.l2 y₀)) β₀ := by
    have heq : (fun β => (matchDataF K K' β βh ν).G1 y₀) =ᶠ[𝓝 β₀]
        fun β => log (M₀.fzo y₀ * M₀.uzo y₀) -
          (LambdaM K K' β ν innerC0 y₀.2.2.2.1 y₀.2.2.1 +
            cL1F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2) +
            log (1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2))) := by
      have hl2_ev : ∀ᶠ β in 𝓝 β₀, 0 < 1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2) :=
        (continuousAt_const.add hD2.continuousAt).eventually
          (Ioi_mem_nhds (by show 0 < 1 + M₀.l2 y₀; linarith))
      filter_upwards [hl2_ev] with β hβl2
      show log (M₀.fzo y₀ * M₀.uzo y₀ /
        ((exp (LambdaM K K' β ν innerC0 y₀.2.2.2.1 y₀.2.2.1) * M₀.hh y₀ *
          exp (cL1F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2))) *
        ((1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) / M₀.hh y₀))) = _
      have hden_eq : (exp (LambdaM K K' β ν innerC0 y₀.2.2.2.1 y₀.2.2.1) * M₀.hh y₀ *
          exp (cL1F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2))) *
          ((1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) / M₀.hh y₀) =
          exp (LambdaM K K' β ν innerC0 y₀.2.2.2.1 y₀.2.2.1) *
          exp (cL1F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) *
          (1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) := by
        field_simp [hhh_pos.ne']
      rw [hden_eq, Real.log_div (mul_pos hfzo_pos huzo_pos).ne'
        (mul_pos (mul_pos (exp_pos _) (exp_pos _)) hβl2).ne',
        Real.log_mul (mul_pos (exp_pos _) (exp_pos _)).ne' hβl2.ne',
        Real.log_mul (exp_pos _).ne' (exp_pos _).ne', Real.log_exp, Real.log_exp]
    have hΛd := hasDerivAt_LambdaM_beta K K' ν innerC0 y₀.2.2.2.1 y₀.2.2.1 hb0
    have hlog2 : HasDerivAt (fun β => log (1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1
        (cutZ βh * y₀.2.2.2.2))) (D2 / (1 + M₀.l2 y₀)) β₀ :=
      (hD2.const_add 1).log (by show 1 + M₀.l2 y₀ ≠ 0; linarith)
    have hdiff := ((hΛd.add hD1).add hlog2).const_sub (log (M₀.fzo y₀ * M₀.uzo y₀))
    refine (hdiff.congr_of_eventuallyEq heq).congr_deriv ?_
    rw [one_div]; ring
  have hG2_d : HasDerivAt (fun β => (matchDataF K K' β βh ν).G2 y₀) (-D2 / (1 + M₀.l2 y₀)) β₀ := by
    have heq : (fun β => (matchDataF K K' β βh ν).G2 y₀) =ᶠ[𝓝 β₀]
        fun β => log (M₀.uzo y₀ * M₀.hh y₀) -
          log (1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) := by
      have hl2_ev : ∀ᶠ β in 𝓝 β₀, 0 < 1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2) :=
        (continuousAt_const.add hD2.continuousAt).eventually
          (Ioi_mem_nhds (by show 0 < 1 + M₀.l2 y₀; linarith))
      filter_upwards [hl2_ev] with β hβl2
      show log (M₀.uzo y₀ /
        ((1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2)) / M₀.hh y₀)) = _
      rw [div_div_eq_mul_div, Real.log_div (mul_pos huzo_pos hhh_pos).ne' hβl2.ne']
    have hlog2 : HasDerivAt (fun β => log (1 + cL2F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1
        (cutZ βh * y₀.2.2.2.2))) (D2 / (1 + M₀.l2 y₀)) β₀ :=
      (hD2.const_add 1).log (by show 1 + M₀.l2 y₀ ≠ 0; linarith)
    refine ((hlog2.const_sub (log (M₀.uzo y₀ * M₀.hh y₀))).congr_of_eventuallyEq heq).congr_deriv ?_
    ring
  have hG3_d : HasDerivAt (fun β => (matchDataF K K' β βh ν).G3 y₀) 0 β₀ :=
    hasDerivAt_const β₀ (M₀.G3 y₀)
  have hG4_d : HasDerivAt (fun β => (matchDataF K K' β βh ν).G4 y₀) (-D3) β₀ := by
    have heq : (fun β => (matchDataF K K' β βh ν).G4 y₀) =
        fun β => (-M₀.fzoEta y₀ + M₀.dEta y₀ - 1) -
          cL3F K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2) := by
      funext β; show -M₀.fzoEta y₀ + M₀.dEta y₀ - (1 + cL3F _ _ _ _ _ _ _ _) = _; ring
    rw [heq]
    exact hD3.const_sub _
  have hG5_d : HasDerivAt (fun β => (matchDataF K K' β βh ν).G5 y₀) DG β₀ := by
    have heq : (fun β => (matchDataF K K' β βh ν).G5 y₀) =
        fun β => cGF K K' ν β βh y₀.2.2.2.1 y₀.2.2.1 (cutZ βh * y₀.2.2.2.2) +
          (zMid 1000 innerC0 βh ν y₀.2.2.2.1 (mMu K ν y₀.2.2.2.1 y₀.2.2.1) y₀.1 y₀.2.1 +
            hotCent 1000 innerC0 βh ν y₀.2.2.2.1 (mMu K ν y₀.2.2.2.1 y₀.2.2.1) y₀.1 y₀.2.1) := by
      funext β
      show y₀.1 * (y₀.2.1 - innerC0) + innerC0 +
        (mG5F K K' β βh ν y₀ - (y₀.1 * (y₀.2.1 - innerC0) + innerC0)) = _
      unfold mG5F; ring
    rw [heq]
    exact hDG.add_const _
  -- Assemble the `β`-directional derivative of `F` and compare with `fderiv ℝ F (y₀, β₀) (0, 1)`
  have hF_beta : HasDerivAt (fun β => (matchDataF K K' β βh ν).Gt y₀)
      (-D3, DG, cutZ βh * (-D2 / (1 + M₀.l2 y₀)), -(1 / β₀) - D1 - D2 / (1 + M₀.l2 y₀),
        0 / cutZ βh) β₀ :=
    hG4_d.prodMk (hG5_d.prodMk ((hG2_d.const_mul (cutZ βh)).prodMk
      (hG1_d.prodMk (hG3_d.div_const (cutZ βh)))))
  have hF_dir : HasDerivAt (fun β => (matchDataF K K' β βh ν).Gt y₀)
      (fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀) ((0 : V5), (1 : ℝ)))
      β₀ := by
    have hc : HasDerivAt (fun β : ℝ => ((y₀, β) : V5 × ℝ)) ((0 : V5), (1 : ℝ)) β₀ :=
      (hasDerivAt_const β₀ y₀).prodMk (hasDerivAt_id β₀)
    exact hfd.comp_hasDerivAt β₀ hc
  have hfd_eq : fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀)
      ((0 : V5), (1 : ℝ)) =
      (-D3, DG, cutZ βh * (-D2 / (1 + M₀.l2 y₀)), -(1 / β₀) - D1 - D2 / (1 + M₀.l2 y₀), 0) := by
    rw [hF_dir.unique hF_beta, zero_div]
  set Rβ : V5 := β₀ • fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀)
      ((0 : V5), (1 : ℝ)) + ((0, 0, 0, 1, 0) : V5) with hRβ_def
  have hRβ_eq : Rβ = (-(β₀ * D3), β₀ * DG, -(cutZ βh * (β₀ * D2) / (1 + M₀.l2 y₀)),
      -(β₀ * D1) - (β₀ * D2) / (1 + M₀.l2 y₀), 0) := by
    rw [hRβ_def, hfd_eq]
    refine Prod.ext (by simp [smul_eq_mul]) (Prod.ext (by simp [smul_eq_mul])
      (Prod.ext ?_ (Prod.ext ?_ (by simp))))
    · show β₀ * (cutZ βh * (-D2 / (1 + M₀.l2 y₀))) + 0 = _; ring
    · show β₀ * (-(1 / β₀) - D1 - D2 / (1 + M₀.l2 y₀)) + 1 = _
      field_simp [hb0.ne', (by linarith : 1 + M₀.l2 y₀ ≠ 0)]; ring
  -- Bound each component of `Rβ` by `10^9 * (β₀ * Pstar a * coldQ)`
  have hZP : cutZ βh + 2 ≤ Pstar y₀.2.2.2.1 := by
    have h7 : cutZ βh ≤ cutZ βh ^ 7 := by
      calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
        _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
    have hZ7_ge : (1 : ℝ) ≤ cutZ βh ^ 7 := one_le_pow₀ S.Z_one
    have h4 : β₀ * 10 ^ 6 ≤ β₀ * mAc K K' β₀ ν := mul_le_mul_of_nonneg_left S.ac_ge hb0.le
    have h5 := (S.hPwin _ ha).1
    nlinarith [S.hPc₁, S.hbig]
  have hP1 : (1 : ℝ) ≤ Pstar y₀.2.2.2.1 := by linarith [S.Z_one]
  set B := β₀ * Pstar y₀.2.2.2.1 * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) with hB_def
  have hB0 : 0 ≤ B := by positivity
  have hβq_le_B : β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) ≤ B := by
    rw [hB_def, show β₀ * Pstar y₀.2.2.2.1 * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) =
      (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2)) * Pstar y₀.2.2.2.1 by ring]
    exact le_mul_of_one_le_right (by positivity) hP1
  have hZβq_le_B : cutZ βh * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2)) ≤ B := by
    rw [hB_def, show β₀ * Pstar y₀.2.2.2.1 * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) =
      Pstar y₀.2.2.2.1 * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2)) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hRβ_norm : ‖Rβ‖ ≤ 10 ^ 9 * B := by
    rw [hRβ_eq]
    simp only [Prod.norm_def, Real.norm_eq_abs]
    refine max_le ?_ (max_le ?_ (max_le ?_ (max_le ?_ ?_)))
    · rw [abs_neg]; linarith
    · linarith
    · rw [abs_neg, abs_div, abs_mul, abs_of_pos hZh0, abs_of_pos (by linarith : 0 < 1 + M₀.l2 y₀),
        div_le_iff₀ (by linarith : 0 < 1 + M₀.l2 y₀)]
      have h1 : cutZ βh * |β₀ * D2| ≤ cutZ βh * (10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2)) :=
        mul_le_mul_of_nonneg_left hB2' hZh0.le
      have h2 : cutZ βh * (10 ^ 8 * β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2)) =
          10 ^ 8 * (cutZ βh * (β₀ * coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2))) := by ring
      nlinarith
    · have h1 := abs_sub (-(β₀ * D1)) ((β₀ * D2) / (1 + M₀.l2 y₀))
      rw [abs_neg, abs_div, abs_of_pos (by linarith : 0 < 1 + M₀.l2 y₀)] at h1
      have h2 : |β₀ * D2| / (1 + M₀.l2 y₀) ≤ 2 * |β₀ * D2| := by
        rw [div_le_iff₀ (by linarith : 0 < 1 + M₀.l2 y₀)]; nlinarith [abs_nonneg (β₀ * D2)]
      linarith
    · rw [abs_zero]; positivity
  have hB_poly : 10 ^ 9 * B ≤ 10 ^ 15 * y₀.2.2.2.1 / β₀ ^ 4 := by
    have hP32 : Pstar y₀.2.2.2.1 ≤ 32 * β₀ * y₀.2.2.2.1 := S.hP32 _ ha
    have hq_bd : coldQ ν y₀.2.2.2.1 (cutZ βh * y₀.2.2.2.2) ≤ 10 ^ 4 / β₀ ^ 6 := S.hq _ ha _ hθw
    have h1 : B ≤ β₀ * (32 * β₀ * y₀.2.2.2.1) * (10 ^ 4 / β₀ ^ 6) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hP32 hb0.le) hq_bd hq0 (by positivity)
    have h2 : 10 ^ 9 * (β₀ * (32 * β₀ * y₀.2.2.2.1) * (10 ^ 4 / β₀ ^ 6)) =
        32 * 10 ^ 13 * y₀.2.2.2.1 / β₀ ^ 4 := by field_simp [hb0.ne']
    have h3 : 32 * 10 ^ 13 * y₀.2.2.2.1 / β₀ ^ 4 ≤ 10 ^ 15 * y₀.2.2.2.1 / β₀ ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 4).le
    linarith
  have hRβ_small : ‖Rβ‖ ≤ 1 / 1000 := by
    have hβ28 : (2 : ℝ) * 10 ^ 28 ≤ β₀ := by
      have h7 : (1 : ℝ) ≤ cutZ βh ^ 7 := one_le_pow₀ S.Z_one
      nlinarith [S.hbig]
    have ha_le : y₀.2.2.2.1 ≤ β₀ := by
      have h1 : y₀.2.2.2.1 ≤ cutZ βh / 2 := by linarith [ha.2, S.ac_le]
      have h7 : cutZ βh ≤ cutZ βh ^ 7 := by
        calc cutZ βh = cutZ βh ^ 1 := (pow_one _).symm
          _ ≤ cutZ βh ^ 7 := pow_le_pow_right₀ S.Z_one (by norm_num)
      nlinarith [S.hbig]
    have h1 : 10 ^ 15 * y₀.2.2.2.1 / β₀ ^ 4 ≤ 10 ^ 15 * β₀ / β₀ ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (pow_pos hb0 4).le
    have h2 : 10 ^ 15 * β₀ / β₀ ^ 4 = 10 ^ 15 / β₀ ^ 3 := by field_simp [hb0.ne']
    have h3 : 10 ^ 15 / β₀ ^ 3 ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ (pow_pos hb0 3) (by norm_num)]
      have : (2 : ℝ) * 10 ^ 28 ≤ β₀ ^ 3 := hβ28.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith
    linarith
  have herr : ‖Rβ‖ + 100 * (M₀.C * M₀.ε * M₀.Z ^ 5) ≤ 1 / 100 := by
    have hlog42 : (10 : ℝ) ^ 42 ≤ log β₀ := by
      rw [← Real.log_exp (10 ^ 42)]; exact Real.log_le_log (exp_pos _) hβ42
    have hx0 : 0 < log β₀ := by linarith
    have hZle : cutZ βh ≤ 7 * log β₀ := by
      have h1 := (abs_le.mp S.hhh).2
      unfold cutZ; linarith
    have h8 := Real.pow_div_factorial_le_exp (x := log β₀) hx0.le 8
    have hf8 : ((Nat.factorial 8 : ℕ) : ℝ) = 40320 := by norm_num [Nat.factorial]
    rw [hf8, exp_log hb0] at h8
    have hbig42 : 4 * 10 ^ 29 * cutZ βh ^ 7 ≤ β₀ := by
      have hZ7 : cutZ βh ^ 7 ≤ (7 * log β₀) ^ 7 := pow_le_pow_left₀ hZh0.le hZle 7
      have hX : (4 * 10 ^ 29 * 7 ^ 7 * 40320 : ℝ) ≤ log β₀ := by
        have : (4 * 10 ^ 29 * 7 ^ 7 * 40320 : ℝ) ≤ 10 ^ 42 := by norm_num
        linarith
      have h1 : 4 * 10 ^ 29 * (7 * log β₀) ^ 7 ≤ (log β₀) ^ 8 / 40320 := by
        rw [le_div_iff₀ (by norm_num)]
        have e1 : 4 * 10 ^ 29 * (7 * log β₀) ^ 7 * 40320 =
            (4 * 10 ^ 29 * 7 ^ 7 * 40320) * (log β₀) ^ 7 := by ring
        have e2 : (log β₀) ^ 8 = log β₀ * (log β₀) ^ 7 := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right hX (pow_nonneg hx0.le 7)
      nlinarith
    have hsm5 : 100 * (M₀.C * M₀.ε * M₀.Z ^ 5) ≤ 1 / 200 := by
      change 100 * (10 ^ 25 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
        cutZ βh ^ 5) ≤ 1 / 200
      have hac0 : 0 < mAc K K' β₀ ν := by linarith [S.ac_ge]
      have hPc0 : 0 < Pstar (mAc K K' β₀ ν) := S.Pc_pos
      have hrat : mAc K K' β₀ ν / Pstar (mAc K K' β₀ ν) ≤ 2 / β₀ := by
        rw [div_le_div_iff₀ hPc0 hb0]; linarith [S.hPc₁]
      have h1 : 100 * (10 ^ 25 * (mAc K K' β₀ ν * cutZ βh ^ 2 / Pstar (mAc K K' β₀ ν)) *
          cutZ βh ^ 5) = 10 ^ 27 * cutZ βh ^ 7 * (mAc K K' β₀ ν / Pstar (mAc K K' β₀ ν)) := by
        ring
      rw [h1]
      calc 10 ^ 27 * cutZ βh ^ 7 * (mAc K K' β₀ ν / Pstar (mAc K K' β₀ ν))
          ≤ 10 ^ 27 * cutZ βh ^ 7 * (2 / β₀) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 2 * 10 ^ 27 * cutZ βh ^ 7 / β₀ := by ring
        _ ≤ 1 / 200 := by rw [div_le_div_iff₀ hb0 (by norm_num)]; linarith
    linarith
  refine ⟨hcd, hfd, ?_, ?_, hG3_d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRβ_norm, hB_poly, hRβ_small, herr⟩
  · rwa [edl1, edl2]
  · rwa [edl2]
  · rwa [edl3]
  · rwa [edGc]
  · rwa [edl1]
  · rwa [edl2]
  · rwa [edl3]
  · rwa [edGc]
  · show β₀ • fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀) (0, 1) =
        -((0, 0, 0, 1, 0) : V5) +
          (β₀ • fderiv ℝ (fun p : V5 × ℝ => (matchDataF K K' p.2 βh ν).Gt p.1) (y₀, β₀) (0, 1) +
            ((0, 0, 0, 1, 0) : V5))
    abel

/-! ### Section 4: Complete Proposition `inputv3:all-premises` (`paper.txt:2238–2265`) -/

/-- If `g : E → ℝ` has Fréchet derivative `g'` at `y` and satisfies `|g y' - g y| ≤ L * dist y' y`
on a ball around `y`, then `‖g'‖ ≤ L`. -/
lemma opNorm_le_of_hasFDerivAt_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {g' : E →L[ℝ] ℝ} {y : E} {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r)
    (hfd : HasFDerivAt g g' y) (hlip : ∀ y' ∈ ball y r, |g y' - g y| ≤ L * dist y' y) :
    ‖g'‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound g' hL fun v => ?_
  by_cases hv : v = 0
  · subst hv; simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hc : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hline : HasDerivAt (fun t : ℝ => g (y + t • v)) (g' v) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := g) (f := fun t : ℝ => y + t • v) 0
      (by rw [zero_smul, add_zero]; exact hfd) hc
  have hslope : Tendsto (fun t : ℝ => (g (y + t • v) - g y) / t) (𝓝[>] 0) (𝓝 (g' v)) := by
    have h1 : Tendsto (slope (fun t : ℝ => g (y + t • v)) 0) (𝓝[>] 0) (𝓝 (g' v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
        (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun t ht => ne_of_gt ht))
    exact h1.congr fun t => by simp [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul]
  have habs : Tendsto (fun t : ℝ => |(g (y + t • v) - g y) / t|) (𝓝[>] 0) (𝓝 |g' v|) :=
    continuous_abs.continuousAt.tendsto.comp hslope
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(g (y + t • v) - g y) / t| ≤ L * ‖v‖ := by
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hv0)] with t ht
    have hball : y + t • v ∈ ball y r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht.1]
      exact (lt_div_iff₀ hv0).mp ht.2
    have h1 := hlip (y + t • v) hball
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1] at h1
    rw [abs_div, abs_of_pos ht.1, div_le_iff₀ ht.1]
    linarith
  have hle := le_of_tendsto habs hev
  simpa [Real.norm_eq_abs] using hle

set_option maxHeartbeats 4000000 in
/-- **Complete Proposition `inputv3:all-premises`** (`paper.txt` lines 2238–2265):
For every sufficiently large `β`, uniformly in `ν ∈ [1/2, 1]`, with `M = matchData K K' β ν`
(`ε = ε_c = a_c Z² / P_c`, `C = 10²⁵`, `Z = 6 log β`):
1. `MatchHyp M` holds (`matchv3:scalar-inputs`, `matchv3:regional-C0a`–`matchv3:regional-C1`).
2. All 8 regional maps `(l1, l2, l3, e1, e2, de, dEta, R5)` and `Gt` are genuinely
   **`ContDiffOn ℝ 1` on `M.box`** (with local `ContDiffOn ℝ 1` extensions on open balls around
   every point of `M.box`, including boundary points!), and at every `y ∈ interior M.box`, each of
   the 8 regional maps has Fréchet derivative norm `‖fderiv ℝ g y‖ ≤ M.C * M.ε * M.Z ^ 4`.
3. **Exact localized centroid split (`inputv3:centroid-split`, `paper.txt:2244–2248, 2308–2311`)**:
   for EVERY `y ∈ M.box` (including before the three pieces are matched!),
   `M.G5 y = G_cold + ∫_{-Z}^Z (η - c₀) q f dη + H_+`, AND the three terms equal the exact
   physical-variable reaction centroid integrals on `[0, ℓ(y)]`, `[ℓ(y), R(y)]`, `[R(y), 2]`.
4. **`inputv3:centroid-final`**: for every `y ∈ M.box`, `|M.R5 y| ≤ M.C * M.ε * M.Z`, and for
   every `y ∈ interior M.box`, `‖fderiv ℝ M.R5 y‖ ≤ M.C * M.ε * M.Z ^ 4`.
5. Consequently `matching_closure` applies: unique zero in `M.box`, parameter error bounds,
   global injectivity `dist y y' ≤ 10 * dist (M.Gt y) (M.Gt y')`, and `M.C * M.ε * M.Z ^ 5 ≤ 1/1000`. -/
theorem inputv3_all_premises (hF : ColdFamily K K') :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      let M := matchData K K' β ν
      -- (1) Full `MatchHyp` premises of Lemma `matchv3:closure`
      MatchHyp M ∧
      -- (2) Genuine joint `ContDiffOn ℝ 1` of all 8 regional maps and `Gt` on `M.box`
      (ContDiffOn ℝ 1 M.l1 M.box ∧ ContDiffOn ℝ 1 M.l2 M.box ∧ ContDiffOn ℝ 1 M.l3 M.box ∧
        ContDiffOn ℝ 1 M.e1 M.box ∧ ContDiffOn ℝ 1 M.e2 M.box ∧ ContDiffOn ℝ 1 M.de M.box ∧
        ContDiffOn ℝ 1 M.dEta M.box ∧ ContDiffOn ℝ 1 M.R5 M.box ∧ ContDiffOn ℝ 1 M.Gt M.box) ∧
      -- (3) Fréchet Jacobian norm bounds on `interior M.box` (`matchv3:regional-C1` + `inputv3:centroid-final`)
      (∀ y ∈ interior M.box, ∀ g ∈ [M.l1, M.l2, M.l3, M.e1, M.e2, M.de, M.dEta, M.R5],
        ContDiffAt ℝ 1 g y ∧ ‖fderiv ℝ g y‖ ≤ M.C * M.ε * M.Z ^ 4) ∧
      -- (4) Exact localized centroid split `inputv3:centroid-split` (before matching!) and `inputv3:centroid-final`
      (∀ y ∈ M.box,
        let a := y.2.2.2.1
        let z := y.2.2.1
        let θ := cutZ β * y.2.2.2.2
        let μ := mMu K ν a z
        let lam := y.1
        let s := y.2.1
        let ℓ := ellZ innerC0 (cutZ β) a
        let R := hotR innerC0 β a
        let cP := coldSol K K' ν innerC0 β a z θ
        let mP := zoneAt 1000 innerC0 β ν a μ lam s
        let hP := hotSol 1000 innerC0 β ν a μ lam s
        M.G5 y = cG K K' ν innerC0 β a z θ + zMid 1000 innerC0 β ν a μ lam s +
            hotCent 1000 innerC0 β ν a μ lam s ∧
        cG K K' ν innerC0 β a z θ =
          ∫ ξ in (0 : ℝ)..ℓ, (ξ - 1) * (1 / ν * exp (cP.2.2.1 ξ) * (β * ν * cP.1 ξ)) ∧
        zMid 1000 innerC0 β ν a μ lam s =
          ∫ ξ in ℓ..R, (ξ - 1) * (1 / ν *
            exp (log (ν * Pstar a ^ 2 / 2) - mP.1 (innerC0 + Pstar a * (ξ - 1)) +
              mP.2.2.1 (innerC0 + Pstar a * (ξ - 1))) *
            mP.1 (innerC0 + Pstar a * (ξ - 1))) ∧
        hotCent 1000 innerC0 β ν a μ lam s =
          ∫ ξ in R..2, (ξ - 1) * (1 / ν * exp (hP.2.2.1 ξ) * hP.1 ξ) ∧
        |M.R5 y| ≤ M.C * M.ε * M.Z) ∧
      -- (5) Matching closure consequences
      (∃! y, y ∈ M.box ∧ M.Gt y = 0) ∧
      (∀ y ∈ M.box, ∀ y' ∈ M.box, dist y y' ≤ 10 * dist (M.Gt y) (M.Gt y')) ∧
      M.C * M.ε * M.Z ^ 5 ≤ 1 / 1000 := by
  obtain ⟨βP, hP⟩ := input_all_premises hF
  obtain ⟨βC1, hC1⟩ := matchDataF_box_contDiffOn hF
  obtain ⟨βI, hI⟩ := input_facts hF
  refine ⟨max (max βP βC1) (max βI 2), fun β hβ ν hν => ?_⟩
  have hβP : βP ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβC1 : βC1 ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβI : βI ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβ0 : 0 < β := by linarith [le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ]
  have hν0 : 0 < ν := by linarith [hν.1]
  have H := hP β hβP ν hν
  have I := hI β hβI ν hν
  have hcd := hC1 β hβC1 β hβ0 (by simp) ν hν
  rw [matchDataF_self] at hcd
  set M := matchData K K' β ν with hMdef
  have hclos := H.matching_closure
  refine ⟨H, hcd, ?_, ?_, hclos.1, hclos.2.2, H.hsmall⟩
  · -- Fréchet Jacobian norm bounds on `interior M.box`
    intro y hy g hg
    have hy_nb : M.box ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hy
    have hcd_g : ContDiffOn ℝ 1 g M.box := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcd.1
      · exact hcd.2.1
      · exact hcd.2.2.1
      · exact hcd.2.2.2.1
      · exact hcd.2.2.2.2.1
      · exact hcd.2.2.2.2.2.1
      · exact hcd.2.2.2.2.2.2.1
      · exact hcd.2.2.2.2.2.2.2.1
    have hcdAt : ContDiffAt ℝ 1 g y := hcd_g.contDiffAt hy_nb
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hy_nb
    have hL0 : 0 ≤ M.C * M.ε * M.Z ^ 4 := by
      have := H.hC; have := H.hε; have := H.Z_pos; positivity
    refine ⟨hcdAt, opNorm_le_of_hasFDerivAt_lip hL0 hr (hcdAt.differentiableAt (by simp)).hasFDerivAt
      fun y' hy' => ?_⟩
    exact H.hLip g hg y' (hball hy') y (interior_subset hy)
  · -- Exact centroid split (before matching!) and `|R5| ≤ C ε Z`
    intro y hy
    have hG5_eq : M.G5 y = mG5 K K' β ν y := by
      show y.1 * (y.2.1 - innerC0) + innerC0 + (mG5 K K' β ν y - (y.1 * (y.2.1 - innerC0) +
        innerC0)) = _; ring
    obtain ⟨-, -, -, ha, -, -⟩ := I.box_mem hy
    have hPa0 : 0 < Pstar y.2.2.2.1 := Pstar_pos (I.S.a_pos ha)
    refine ⟨hG5_eq, ?_, ?_, ?_, ?_⟩
    · unfold cG
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      field_simp [hν0.ne']
    · unfold zMid
      rw [← middle_centroid hPa0 hν0]
      rfl
    · unfold hotCent
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      ring
    · have hC0b := H.hC0b y hy
      have := abs_nonneg (M.e1 y); have := abs_nonneg (M.de y)
      linarith

end ThermoBlowup.ProfileC1
