/-
Copyright (c) 2026. All rights reserved.

# Corollary `centralenvv4:prepared` (The actual complementary modal derivative is a prepared source)

Proves the complete constructed-family Corollary `centralenvv4:prepared` (`paper.txt` lines
18118–18172) for BOTH actual central differentiated columns `W_i` (`i ∈ {s, amp}`) solving
`(λ_i - 𝓛) W_i = F_i = (𝓛̇ - λ̇_i) φ_i`, and their complementary parts
`M_i = Q W_i = W_i - ψ_s(W_i) φ_s - ψ_amp(W_i) φ_amp`:

For every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width `K_strip ≥ 0`,
hot fuel decay exponent `H ≥ 6`, polynomial weight exponent `J ≥ 3`, eigenvalue-derivative
polynomial bound `(C_ld, k_ld)`, column polynomial bound `(C_W, k_W)`, and continuous pin
weight `ω` vanishing on `|η| ≥ 1` with `∫ ω ϑ' ≠ 0`, there exist a fixed hot cut `K_g ≥ K_strip`
and polynomial constants `(C_pr, k_pr)` such that for all sufficiently large `β`:
1. `ψ_s M_i = 0`, `ψ_amp M_i = 0`, and `star M_i = M_i`.
2. **Equation `centralenvv4:preparedbound`**: with the concrete prepared norm
   `‖g‖_{𝒢_β} = √P ‖g‖_{X²} + sup_{[0, 3]} |g| + P^H sup_{x ≥ x_g} (1 + x)^{-J} |g_u(x)|`,
   `preparedNorm Ps H J K_g (dilPair ha W_i) ... + preparedNorm Ps H J K_g (dilPair ha M_i) ... ≤ C_pr (a + 1)^{k_pr} Ps`.
3. `R10.PreparedLow Ps H J K_g (C_pr (a + 1)^{k_pr} Ps) (dilPair ha W_i)` and
   `R10.PreparedLow Ps H J K_g (C_pr (a + 1)^{k_pr} Ps) (dilPair ha M_i)`.
4. `‖M_i‖_{X²} ≤ C_pr (a + 1)^{k_pr}`.
5. Strip bound `sup_{I_{K_strip}} |M_i| ≤ C_pr (a + 1)^{k_pr}` (both pointwise on `|η| ≤ K_strip log Ps`
   and via `R10.stripSup ha Ps K_strip M_i ≤ C_pr (a + 1)^{k_pr}`).
6. Compact pin bound `‖R10.pinX ha ω (Pstar a) (asmW' ...) M_i‖ ≤ C_pr (a + 1)^{k_pr} / Pstar a`
   (and `≤ C_pr (a + 1)^{k_pr} / Ps`).
7. Actual hot envelopes on the entire hot half-line `x ≥ x_g = xof Ps innerC0 (K_g log Ps)`:
   * `‖M_{i,u}(x)‖ + ‖D M_{i,u}(x)‖ ≤ C_pr (a + 1)^{k_pr} Ps^{-H} (1 + x)^{5/4}`,
   * `‖M_{i,v}(x)‖ ≤ C_pr (a + 1)^{k_pr} (1 + x)`,
   * `‖D M_{i,v}(x)‖ ≤ C_pr (a + 1)^{k_pr} Ps^{-1} (1 + x)`.
-/
import ThermoBlowup.CentralSp11a
import ThermoBlowup.CentralSp8
import ThermoBlowup.CentralSp12a
import ThermoBlowup.CentralEnv
import ThermoBlowup.HighCoeffStated
import ThermoBlowup.ProfileC1_11
import ThermoBlowup.ProfileHyp
import ThermoBlowup.PocketTwoFamily

open Real Set Filter Topology MeasureTheory Metric
open scoped ComplexConjugate BoundedContinuousFunction

namespace ThermoBlowup.CentralSp

/-! ### Section 1: Pairwise spatial dilation `dilPair`, `ouRepD` linearity, and `preparedNorm` -/

section PreparedNorm

/-- Pairwise spatial dilation `D W = (D W_1, D W_2) ∈ X²` for `W ∈ (ouDomain ha)²`. -/
noncomputable def dilPair {a : ℝ} (ha : 0 < a) (W : (ouDomain ha).prod (ouDomain ha)) :
    Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a) :=
  (dilOp ha ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩,
   dilOp ha ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩)

/-- Concrete prepared norm of Corollary `centralenvv4:prepared` (`paper.txt` lines 18124–18128):
`‖g‖_{𝒢_β} = √P ‖g‖_{X²} + sup_{[0, 3]} |g| + P^H sup_{x ≥ x_g} (1 + x)^{-J} |g_u(x)|`
evaluated on continuous representatives `(gu, gv)` of `g`. -/
noncomputable def preparedNorm {a : ℝ} (P H J K_g : ℝ)
    (g : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) (gu gv : ℝ → ℂ) : ℝ :=
  Real.sqrt P * ‖g‖ +
    sSup ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) +
    P ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici (xof P innerC0 (K_g * Real.log P)))

/-- Additivity of `ouRepD` on `ouDomain ha` for `x ≥ 0`. -/
lemma ouRepD_add_of_ouDomain {a : ℝ} (ha : 0 < a) (u v : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRepD ha ((u + v : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) x =
      ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x + ouRepD ha (v : Lp ℂ 2 (ouMeasure a)) x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [(ouRep_domain ha (u + v)).2.1, (ouRep_domain ha u).2.1, (ouRep_domain ha v).2.1, add_zero]
  · have hfu := mem_formDomain_of_ouDomain ha u
    have hfv := mem_formDomain_of_ouDomain ha v
    have hfuv := mem_formDomain_of_ouDomain ha (u + v)
    have hdu := (ouRep_domain ha u).2.2.1 x hxpos
    have hdv := (ouRep_domain ha v).2.2.1 x hxpos
    have hduv := (ouRep_domain ha (u + v)).2.2.1 x hxpos
    have hev : ouRep ha ((u + v : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) =ᶠ[𝓝 x]
        fun t => ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t + ouRep ha (v : Lp ℂ 2 (ouMeasure a)) t := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      exact ouRep_add_of_mem ha hfu hfv hfuv ht.le
    exact hduv.unique ((hdu.add hdv).congr_of_eventuallyEq hev)

/-- Scalar linearity of `ouRepD` on `ouDomain ha` for `x ≥ 0`. -/
lemma ouRepD_smul_of_ouDomain {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha) {x : ℝ} (hx : 0 ≤ x) :
    ouRepD ha ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) x =
      c * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [(ouRep_domain ha (c • u)).2.1, (ouRep_domain ha u).2.1, mul_zero]
  · have hfu := mem_formDomain_of_ouDomain ha u
    have hfcu := mem_formDomain_of_ouDomain ha (c • u)
    have hdu := (ouRep_domain ha u).2.2.1 x hxpos
    have hdcu := (ouRep_domain ha (c • u)).2.2.1 x hxpos
    have hev : ouRep ha ((c • u : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) =ᶠ[𝓝 x]
        fun t => c * ouRep ha (u : Lp ℂ 2 (ouMeasure a)) t := by
      filter_upwards [Ioi_mem_nhds hxpos] with t ht
      exact ouRep_smul_of_mem ha c hfu hfcu ht.le
    exact hdcu.unique ((hdu.const_mul c).congr_of_eventuallyEq hev)

/-- Linearity of `dilOp ha`: additivity and scalar multiplication. -/
lemma dilOp_add {a : ℝ} (ha : 0 < a) (u v : ouDomain ha) :
    dilOp ha (u + v) = dilOp ha u + dilOp ha v := by
  apply Lp.ext
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [dilOp_ae ha (u + v), dilOp_ae ha u, dilOp_ae ha v,
    Lp.coeFn_add (dilOp ha u) (dilOp ha v), hpos] with x huv hu hv hadd hx
  rw [huv, hadd, Pi.add_apply, hu, hv, ouRepD_add_of_ouDomain ha u v hx.le, mul_add]

lemma dilOp_smul {a : ℝ} (ha : 0 < a) (c : ℂ) (u : ouDomain ha) :
    dilOp ha (c • u) = c • dilOp ha u := by
  apply Lp.ext
  have hpos : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [dilOp_ae ha (c • u), dilOp_ae ha u,
    Lp.coeFn_smul c (dilOp ha u), hpos] with x hcu hu hsm hx
  rw [hcu, hsm, Pi.smul_apply, hu, ouRepD_smul_of_ouDomain ha c u hx.le, smul_eq_mul]
  ring

lemma dilOp_sub {a : ℝ} (ha : 0 < a) (u v : ouDomain ha) :
    dilOp ha (u - v) = dilOp ha u - dilOp ha v := by
  have heq : u - v = u + (-1 : ℂ) • v := by rw [neg_one_smul ℂ v, sub_eq_add_neg]
  rw [heq, dilOp_add, dilOp_smul, neg_one_smul ℂ (dilOp ha v), sub_eq_add_neg]

lemma dilPair_sub {a : ℝ} (ha : 0 < a) (U V : (ouDomain ha).prod (ouDomain ha)) :
    dilPair ha (U - V) = dilPair ha U - dilPair ha V := by
  apply Prod.ext
  · exact dilOp_sub ha ⟨(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp U.2).1⟩
      ⟨(V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp V.2).1⟩
  · exact dilOp_sub ha ⟨(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp U.2).2⟩
      ⟨(V : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp V.2).2⟩

lemma dilPair_smul {a : ℝ} (ha : 0 < a) (c : ℂ) (U : (ouDomain ha).prod (ouDomain ha)) :
    dilPair ha (c • U) = c • dilPair ha U := by
  apply Prod.ext
  · exact dilOp_smul ha c ⟨(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp U.2).1⟩
  · exact dilOp_smul ha c ⟨(U : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp U.2).2⟩

/-- From Gaussian dilation norm `‖D W‖ ≤ N`, compact dilation bound `≤ N P` on `[0, 3]`, and
hot fuel dilation envelope `|x U'(x)| ≤ N P^{-H} (1 + x)^{5/4}` on `x ≥ x_g`, deduces BOTH
the concrete prepared-norm bound `‖D W‖_{𝒢_β} ≤ 3 N P` (`centralenvv4:preparedbound`) AND
membership in `R10.PreparedLow P H J K_g (N * P) (dilPair ha W)`. -/
lemma prepared_of_dil_bounds {a P H J K_g N : ℝ} (ha : 0 < a)
    (hP1 : 1 ≤ P) (hxg1 : 1 ≤ xof P innerC0 (K_g * Real.log P))
    (_hH6 : 6 ≤ H) (hJ3 : 3 ≤ J) (hN0 : 0 ≤ N)
    (W : (ouDomain ha).prod (ouDomain ha))
    (hnorm : ‖dilPair ha W‖ ≤ N)
    (hcomp : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖((x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x,
        (x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x)‖ ≤ N * P)
    (hhot : ∀ x ≥ xof P innerC0 (K_g * Real.log P),
      ‖(x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N * P ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) :
    preparedNorm P H J K_g (dilPair ha W)
      (fun x => (x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x)
      (fun x => (x : ℂ) * ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x) ≤
        3 * (N * P) ∧
    R10.PreparedLow P H J K_g (N * P) (dilPair ha W) := by
  have hP0 : 0 < P := lt_of_lt_of_le one_pos hP1
  let W1 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1, (Submodule.mem_prod.mp W.2).1⟩
  let W2 : ouDomain ha := ⟨(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2, (Submodule.mem_prod.mp W.2).2⟩
  let gu : ℝ → ℂ := fun x => (x : ℂ) * ouRepD ha (W1 : Lp ℂ 2 (ouMeasure a)) x
  let gv : ℝ → ℂ := fun x => (x : ℂ) * ouRepD ha (W2 : Lp ℂ 2 (ouMeasure a)) x
  let x_g : ℝ := xof P innerC0 (K_g * Real.log P)
  have hJ54 : (5 : ℝ) / 4 ≤ J := by linarith only [hJ3]
  have hcomp_sup : sSup ((fun x => ‖(gu x, gv x)‖) '' Icc (0 : ℝ) 3) ≤ N * P := by
    refine csSup_le (Nonempty.image _ ⟨0, le_rfl, by norm_num⟩) ?_
    rintro _ ⟨x, hx, rfl⟩; exact hcomp x hx
  have hhot_sup : P ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici x_g) ≤ N := by
    have hpt : ∀ x ∈ Ici x_g, (1 + x) ^ (-J) * ‖gu x‖ ≤ N * P ^ (-H) := fun x hx => by
      have hx0 : 0 ≤ x := le_trans (by linarith only [hxg1]) (mem_Ici.mp hx)
      have h1x : 0 < 1 + x := by linarith only [hx0]
      have htab := tail_weight_absorb hx0 hJ54
      have hrew : (1 + x) ^ (-J) * (N * P ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) =
          N * P ^ (-H) * ((1 + x) ^ (5 / 4 : ℝ) / (1 + x) ^ J) := by
        rw [Real.rpow_neg h1x.le, div_eq_mul_inv]; ring
      calc (1 + x) ^ (-J) * ‖gu x‖
          ≤ (1 + x) ^ (-J) * (N * P ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hhot x hx) (Real.rpow_nonneg h1x.le _)
        _ = N * P ^ (-H) * ((1 + x) ^ (5 / 4 : ℝ) / (1 + x) ^ J) := hrew
        _ ≤ N * P ^ (-H) * 1 :=
            mul_le_mul_of_nonneg_left htab (mul_nonneg hN0 (Real.rpow_nonneg hP0.le _))
        _ = N * P ^ (-H) := mul_one _
    have hsup : sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici x_g) ≤ N * P ^ (-H) := by
      refine csSup_le (Nonempty.image _ ⟨x_g, mem_Ici.mpr le_rfl⟩) ?_
      rintro _ ⟨x, hx, rfl⟩; exact hpt x hx
    calc P ^ H * sSup ((fun x => (1 + x) ^ (-J) * ‖gu x‖) '' Ici x_g)
        ≤ P ^ H * (N * P ^ (-H)) := mul_le_mul_of_nonneg_left hsup (Real.rpow_nonneg hP0.le _)
      _ = N * (P ^ H * P ^ (-H)) := by ring
      _ = N := by rw [← Real.rpow_add hP0, add_neg_cancel, Real.rpow_zero, mul_one]
  refine ⟨?_, ?_⟩
  · exact prepared_three_terms hP1 hN0 (norm_nonneg _) hnorm hcomp_sup hhot_sup
  · have hgu_c : ContinuousOn gu (Ici 0) :=
      (Complex.continuous_ofReal.continuousOn).mul (ouRep_domain ha W1).1
    have hgv_c : ContinuousOn gv (Ici 0) :=
      (Complex.continuous_ofReal.continuousOn).mul (ouRep_domain ha W2).1
    have hN_div : N ≤ N * P / Real.sqrt P := by
      have hsP0 : 0 < Real.sqrt P := Real.sqrt_pos.mpr hP0
      have hsP_le : Real.sqrt P ≤ P := by rw [Real.sqrt_le_left hP0.le]; nlinarith only [hP1]
      rw [le_div_iff₀ hsP0]
      exact mul_le_mul_of_nonneg_left hsP_le hN0
    refine ⟨⟨gu, gv, hgu_c, hgv_c, dilOp_ae ha W1, dilOp_ae ha W2, ?_, ?_⟩, ?_, ?_⟩
    · intro x hx
      have h := hcomp x hx
      rw [Prod.norm_def] at h
      exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
    · intro x hx0 hxg
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have hp54 : (1 + x) ^ (5 / 4 : ℝ) ≤ (1 + x) ^ J :=
        Real.rpow_le_rpow_of_exponent_le h1x hJ54
      have hNP : N ≤ N * P := le_mul_of_one_le_right hN0 hP1
      calc ‖gu x‖ ≤ N * P ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := hhot x hxg
        _ ≤ (N * P) * P ^ (-H) * (1 + x) ^ J :=
            mul_le_mul (mul_le_mul_of_nonneg_right hNP (Real.rpow_nonneg hP0.le _)) hp54
              (Real.rpow_nonneg (by linarith only [hx0]) _) (mul_nonneg (mul_nonneg hN0 hP0.le) (Real.rpow_nonneg hP0.le _))
    · exact ((norm_fst_le (dilPair ha W)).trans hnorm).trans hN_div
    · exact ((norm_snd_le (dilPair ha W)).trans hnorm).trans hN_div

end PreparedNorm

/-! ### Section 2: Hot fuel decay & homogeneous eigenmode compact dilation bound -/

section EigenCompactDil

/-- Hot fuel decay `f x ≤ Ps^{-2} (1 + x)^{1/4}` on `x ≥ x_h = xof Ps innerC0 (K_h log Ps)`
whenever `50 * (max (H + 5) 9 + 11) ≤ K_h`, `6 ≤ H`, `1 ≤ x_h ≤ 3/2`. -/
lemma directHyp_f_hot_le {a ν μ Ps Cq K_h H : ℝ} {E Ff f f' : ℝ → ℝ}
    (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (_hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq E Ff f f')
    (hPs100 : 100 ≤ Ps) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hKH100 : 100 ≤ K_h) (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_h)
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_h * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_h * Real.log Ps) ≤ 3 / 2) :
    ∀ x ≥ xof Ps innerC0 (K_h * Real.log Ps), f x ≤ Ps ^ (-2 : ℝ) * (1 + x) ^ (1 / 4 : ℝ) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  let x_h := xof Ps innerC0 (K_h * Real.log Ps)
  have hfxh : f x_h ≤ Ps ^ (-2 : ℝ) := by
    have hη_eq : innerC0 + Ps * (x_h - 1) = K_h * Real.log Ps := by
      simp only [x_h, xof]; field_simp [hPs0.ne']; ring
    have hη20 : 20 ≤ innerC0 + Ps * (x_h - 1) := by rw [hη_eq]; nlinarith only [hKH100, hlogP1]
    have h3 := hDir.hH3iii x_h hη20 (by linarith only [hP_xh32])
    rw [hη_eq] at h3
    have hsplit : Real.exp (-((K_h * Real.log Ps - 20) / 50)) =
        Real.exp (20 / 50) * Real.exp (-(K_h / 50 * Real.log Ps)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, exp_neg_mul_log_eq_rpow hPs0] at h3
    have he25 : 23 * Real.exp (20 / 50 : ℝ) ≤ 40 := by
      have h1 := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 3) (by norm_num) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero,
        Nat.factorial, pow_one, Nat.cast_one, div_one, zero_add] at h1
      norm_num at h1
      have : Real.exp (20 / 50 : ℝ) = Real.exp (2 / 5 : ℝ) := by norm_num
      rw [this]; linarith only [(abs_le.mp h1).2]
    have hKH_4 : 4 ≤ K_h / 50 := by
      have : 9 ≤ max (H + 5) 9 := le_max_right _ _
      linarith only [hKH_50, this]
    have hP_le : Ps ^ (-(K_h / 50)) ≤ Ps ^ (-3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hKH_4])
    have hP3 : 40 * Ps ^ (-3 : ℝ) ≤ Ps ^ (-2 : ℝ) := by
      have hsp : Ps ^ (-3 : ℝ) = Ps⁻¹ * Ps ^ (-2 : ℝ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hPs0]; congr 1; norm_num
      rw [hsp, ← mul_assoc]
      have h40 : 40 * Ps⁻¹ ≤ 1 := by rw [mul_inv_le_iff₀ hPs0]; linarith only [hPs100]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hPs0.le _) h40
    calc f x_h ≤ 23 * (Real.exp (20 / 50) * Ps ^ (-(K_h / 50))) := h3
      _ = (23 * Real.exp (20 / 50)) * Ps ^ (-(K_h / 50)) := by ring
      _ ≤ 40 * Ps ^ (-3 : ℝ) := mul_le_mul he25 hP_le (Real.rpow_nonneg hPs0.le _) (by norm_num)
      _ ≤ Ps ^ (-2 : ℝ) := hP3
  have htail := htail_comparison ha hν0 hμ0 (by linarith only [ha800, hμ1])
    (by linarith only [hP_xh1] : 0 < x_h)
    (f := f) (f' := f') (f'' := fun x => (a * x * f' x - (μ - E x) * f x) / ν)
    (fun x hx => (hDir.hode x (by linarith only [hP_xh1, hx])).1)
    (fun x hx => (hDir.hode x (by linarith only [hP_xh1, hx])).2)
    (fun x _ => by field_simp [hν0.ne']; ring)
    (fun x hx => (hDir.hE x (by linarith only [hP_xh1, hx])).1)
    (fun x hx => (hDir.henv x (by linarith only [hP_xh1, hx])).1)
    ⟨f 0, 1, fun x hx => by
      have h1 := (hDir.henv x (by linarith only [hP_xh1, hx])).2
      have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hP_xh1, hx]) (by norm_num)
      rw [Real.rpow_one] at h2
      simpa [pow_one] using h1.trans (mul_le_mul_of_nonneg_left h2 (hDir.henv 0 le_rfl).1.le)⟩
  intro x hx
  have h1 := (htail.2 x hx).2
  have h2 : 1 ≤ x / x_h := (one_le_div (by linarith only [hP_xh1])).mpr hx
  have h3 : x / x_h ≤ 1 + x := by rw [div_le_iff₀ (by linarith only [hP_xh1])]; nlinarith only [hP_xh1, hx]
  have h4 : (x / x_h) ^ (μ / a) ≤ (x / x_h) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h2 (by rw [div_le_iff₀ ha]; linarith only [ha800, hμ1])
  have hxh_div0 : 0 ≤ x / x_h := div_nonneg (by linarith only [hP_xh1, hx]) (by linarith only [hP_xh1])
  have h5 : (x / x_h) ^ (1 / 4 : ℝ) ≤ (1 + x) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow hxh_div0 h3 (by norm_num)
  exact h1.trans (mul_le_mul hfxh (h4.trans h5) (Real.rpow_nonneg hxh_div0 _) (Real.rpow_nonneg hPs0.le _))

set_option maxHeartbeats 2000000 in
/-- **Compact dilation bound on `[0, 3]` for an actual homogeneous central eigenmode `φ ∈ {φS, φA}`**:
applies `spatial_energy_and_dil_at` (`F_ord = 0, hB = 0, J = 0`) + `real_coupled_forced_ode` (`F = 0`)
+ `spatial_compact_dil_at` (`Fu = 0, Fv = 0`) to obtain `|x u'(x)| + |x v'(x)| ≤ 3 M_d Ps` on `[0, 3]`. -/
lemma eigenmode_compact_dil_at
    {a ν μ Ps Cq K_s K_g H lam M_φ N_mode C_h : ℝ} {f f' : ℝ → ℝ}
    (Pr : CoupledProfile) (ha : 0 < a) (ha800 : 800 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    (hDir : DirectHyp a ν μ Ps innerC0 Cq Pr.E Pr.F f f')
    (hPμ : Pr.μ = μ) (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (hE_pos : ∀ x ≥ 0, 0 < Pr.E x)
    (hPs100 : 100 ≤ Ps) (hKs100 : 100 ≤ K_s) (hKs_le_Kg : K_s ≤ K_g)
    (hH6 : 6 ≤ H) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hlam1 : |lam| ≤ 1)
    (hMφ0 : 0 ≤ M_φ) (hNm0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h)
    (hP_drift : 10000 * a ≤ Ps) (hP_aT : 102 * a * (a + 1) ≤ Ps)
    (hP_xc_half : 1 / 2 ≤ xof Ps innerC0 (-(100 * Real.log Ps)))
    (hP_xc_1 : xof Ps innerC0 (-(100 * Real.log Ps)) ≤ 1)
    (hP_xh1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (hP_xh32 : xof Ps innerC0 (K_g * Real.log Ps) ≤ 3 / 2)
    (hP_gap : 2 / Ps ≤ xof Ps innerC0 (K_g * Real.log Ps) - xof Ps innerC0 (-(100 * Real.log Ps)))
    (hlogPs_le : Real.log Ps ≤ a + 1)
    (hCq_strip : Cq * a ^ 6 * (1 + 100 * Real.log Ps) ≤ Ps)
    (hCq_cold : Cq * Ps ^ (-97 : ℝ) ≤ 1)
    (hfh_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps), f x ≤ Ps ^ (-2 : ℝ) * (1 + x) ^ (1 / 4 : ℝ))
    (φ : (ouDomain ha).prod (ouDomain ha))
    (hφ_eig : coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
      (Pr.Rm (ν := ν) (by linarith)) φ = (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)))
    (hφ_star : star (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φ)
    (hφ_norm : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_φ * (a + 1) ^ 2)
    (hφ_m : ∀ η : ℝ, |η| ≤ K_s * Real.log Ps →
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η) / (Ps : ℂ)‖ +
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η) / (Ps : ℂ)‖ ≤
        N_mode * (a + 1) ^ 22)
    (hφ_h4 : ∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
      ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :
    let M_base : ℝ := (M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22
    let M_E : ℝ := 500 * (K_g + 100) * (a + 1) ^ 2 * M_base
    ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
      |x * (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤
        6000 * (a + 1) ^ 2 * (M_base + M_E + M_base + 1) * Ps := by
  intro M_base M_E
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hT1 : 1 ≤ a + 1 := by linarith only [ha800]
  have hT0 : 0 < a + 1 := by linarith only [ha800]
  have hKg100 : 100 ≤ K_g := le_trans hKs100 hKs_le_Kg
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hMbase0 : 0 ≤ M_base := mul_nonneg (by linarith only [hMφ0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
  have hME0 : 0 ≤ M_E := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith only [hKg100]))
    (pow_nonneg hT0.le 2)) hMbase0
  have hxs_le_xg : xof Ps innerC0 (K_s * Real.log Ps) ≤ xof Ps innerC0 (K_g * Real.log Ps) := by
    unfold xof
    have h1 := mul_le_mul_of_nonneg_right hKs_le_Kg (by linarith only [hlogP1] : 0 ≤ Real.log Ps)
    have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps - innerC0 ≤ K_g * Real.log Ps - innerC0 by
      linarith only [h1]) hPs0.le
    linarith only [h2]
  have hP_negH : Ps ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hH6])
  have hφ_norm_M : ‖(φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ M_base := by
    have hp2 : (a + 1) ^ 2 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
    exact hφ_norm.trans (mul_le_mul (by linarith only [hNm0, hCh0]) hp2 (pow_nonneg hT0.le 2)
      (by linarith only [hMφ0, hNm0, hCh0]))
  have hφ_strip : ∀ x ∈ Icc (xof Ps innerC0 (-(100 * Real.log Ps))) (xof Ps innerC0 (K_g * Real.log Ps)),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤ M_base ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_base := by
    intro x hx
    rcases le_or_gt x (xof Ps innerC0 (K_s * Real.log Ps)) with hle | hgt
    · let η := innerC0 + Ps * (x - 1)
      have hxη : x = xof Ps innerC0 η := by simp only [η, xof]; field_simp [hPs0.ne']; ring
      have hη_abs : |η| ≤ K_s * Real.log Ps := by
        rw [abs_le]; constructor
        · have h1 := hx.1; unfold xof at h1
          have h2 : (-(100 * Real.log Ps) - innerC0) / Ps ≤ x - 1 := by linarith only [h1]
          have h3 := (div_le_iff₀ hPs0).mp h2
          have h4 : 100 * Real.log Ps ≤ K_s * Real.log Ps :=
            mul_le_mul_of_nonneg_right hKs100 (by linarith only [hlogP1])
          simp only [η]; linarith only [h3, h4]
        · unfold xof at hle
          have h2 : x - 1 ≤ (K_s * Real.log Ps - innerC0) / Ps := by linarith only [hle]
          have h3 := (le_div_iff₀ hPs0).mp h2
          simp only [η]; linarith only [h3]
      have hm := hφ_m η hη_abs; rw [← hxη] at hm
      have hNm_M : N_mode * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hMφ0, hCh0]) (pow_nonneg hT0.le 22)
      exact ⟨by linarith only [hm, hNm_M, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x / (Ps : ℂ)),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x / (Ps : ℂ))],
        by linarith only [hm, hNm_M, norm_nonneg (ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x / (Ps : ℂ)),
          norm_nonneg (ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x / (Ps : ℂ))]⟩
    · have hh := hφ_h4 x hgt.le
      have hx32 : x ≤ 3 / 2 := hx.2.trans hP_xh32
      have h1x0 : 0 ≤ 1 + x := by linarith only [hP_xc_half, hx.1]
      have h1x_le4 : 1 + x ≤ 4 := by linarith only [hx32]
      have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow h1x0 h1x_le4 (by norm_num)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith only [h1, h4]
      have hq4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hP_xc_half, hx.1]) (by norm_num)).trans hsq
      have h2Ch_M : 2 * C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hMφ0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
      refine ⟨?_, ?_⟩
      · calc ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖
            ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := hh.1
          _ ≤ C_h * (a + 1) ^ 22 * 1 * 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_negH (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) hsq
                (Real.rpow_nonneg h1x0 _) (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) zero_le_one)
          _ = 2 * C_h * (a + 1) ^ 22 := by ring
          _ ≤ M_base := h2Ch_M
      · calc ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
            ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) := hh.2.1
          _ ≤ C_h * (a + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left hq4 (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
          _ = 2 * C_h * (a + 1) ^ 22 := by ring
          _ ≤ M_base := h2Ch_M
  have hφ_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        M_base * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_base * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        M_base * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖(x : ℂ) * ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ M_base * (1 + x) := by
    intro x hx
    have hh := hφ_h4 x (hxs_le_xg.trans hx)
    have hx0 : 0 ≤ x := by linarith only [hP_xh1, hx]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x0 : 0 < 1 + x := by linarith only [hx0]
    have hCh_M : C_h * (a + 1) ^ 22 ≤ M_base :=
      mul_le_mul_of_nonneg_right (by linarith only [hMφ0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
    have h2Ch_M : 2 * C_h * (a + 1) ^ 22 ≤ M_base :=
      mul_le_mul_of_nonneg_right (by linarith only [hMφ0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hh.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCh_M (Real.rpow_nonneg hPs0.le _))
        (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)) (Real.rpow_nonneg h1x0.le _)
        (mul_nonneg hMbase0 (Real.rpow_nonneg hPs0.le _)))
    · exact hh.2.1.trans (mul_le_mul hCh_M
        ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
        (Real.rpow_nonneg h1x0.le _) hMbase0)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      calc x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖
          ≤ x * (C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hh.2.2.1 hx0
        _ = C_h * (a + 1) ^ 22 * Ps ^ (-H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ M_base * 1 * (1 + x) ^ (5 / 4 : ℝ) :=
            mul_le_mul (mul_le_mul hCh_M hP_negH (Real.rpow_nonneg hPs0.le _) hMbase0)
              (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)))
              (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg hMbase0 zero_le_one)
        _ = M_base * (1 + x) ^ (5 / 4 : ℝ) := by rw [mul_one]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      have hlp : |lam| + Ps ^ (-H) ≤ 2 := by linarith only [hlam1, hP_negH]
      calc x * ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖
          ≤ x * (C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hh.2.2.2 hx0
        _ = (C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H))) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (2 * C_h * (a + 1) ^ 22) * (1 + x) :=
            mul_le_mul (by
              have := mul_le_mul_of_nonneg_left hlp (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
              linarith only [this])
              (hx_rpow.trans ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
              (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg (mul_nonneg zero_le_two hCh0) (pow_nonneg hT0.le 22))
        _ ≤ M_base * (1 + x) := mul_le_mul_of_nonneg_right h2Ch_M h1x0.le
  -- Homogeneous equation `(lam - L) φ = 0 = 0 + burnSource 0`
  have heq0 : (lam : ℂ) • (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) -
      coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
        (Pr.Rm (ν := ν) (by linarith)) φ = 0 := by rw [hφ_eig, sub_self]
  have hEn := spatial_energy_and_dil_at
    (K_h := K_g) (H := H) (M_W := M_base) (M_h := M_base) (M_ord := 0) (M_φ := M_base)
    (M_Jc := 0) (M_Js := 0) (M_Jh := 0) (J := fun _ => 0)
    Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) hPμ hPEc.continuousOn hE_pos hPs100 hKg100
    (by linarith only [hH6]) hμ0.le hμ1 hlam1 hMbase0 hMbase0 le_rfl hMbase0 le_rfl le_rfl le_rfl
    (by linarith only [hP_xc_half]) (hP_xc_1.trans hP_xh1) hP_xh1 hP_xh32 hlogPs_le hP_aT
    hCq_strip hCq_cold hfh_hot φ φ 0 0
    (by rw [heq0, map_zero, add_zero]) hφ_norm_M hφ_norm_M (by rw [norm_zero])
    (by rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by rw [h, Pi.zero_apply, Complex.ofReal_zero])
    hφ_strip hφ_hot (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
  have hEtot_le : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_g + 100) * (a + 1) ^ 4 * M_base ^ 2 +
      4800 * M_base ^ 2 + 2 * M_base * 0 + 6 * 0 * (M_base ^ 2 + M_base ^ 2) +
      540 * (K_g + 100) * (a + 1) ^ 3 * 0 * M_base + 144 * 0 * M_base) ≤ M_E ^ 2 := by
    have hKg1 : 1 ≤ K_g + 100 := by linarith only [hKg100]
    have hKg_sq : K_g + 100 ≤ (K_g + 100) ^ 2 := le_self_pow₀ hKg1 two_ne_zero
    have hT4_sq : (a + 1) ^ 4 = ((a + 1) ^ 2) ^ 2 := by ring
    have ha12 : a + 12 + 4800 ≤ 10 * (K_g + 100) ^ 2 * (a + 1) ^ 4 := by
      have h1 : a + 12 + 4800 ≤ 10 * (a + 1) := by linarith only [ha800]
      have h2 : (a + 1) ≤ (a + 1) ^ 4 := le_self_pow₀ hT1 (by norm_num)
      have h3 : (1 : ℝ) ≤ (K_g + 100) ^ 2 := one_le_pow₀ hKg1
      calc a + 12 + 4800 ≤ 10 * (a + 1) := h1
        _ ≤ 10 * (a + 1) ^ 4 := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ 10 * ((K_g + 100) ^ 2 * (a + 1) ^ 4) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hT0.le 4) h3) (by norm_num)
        _ = 10 * (K_g + 100) ^ 2 * (a + 1) ^ 4 := by ring
    have hmid : 120000 * (K_g + 100) * (a + 1) ^ 4 ≤ 120000 * (K_g + 100) ^ 2 * (a + 1) ^ 4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKg_sq (by norm_num)) (pow_nonneg hT0.le 4)
    have hcoef : 2 * (a + 12 + 120000 * (K_g + 100) * (a + 1) ^ 4 + 4800) ≤
        500 ^ 2 * (K_g + 100) ^ 2 * (a + 1) ^ 4 := by
      have h0 : 0 ≤ (K_g + 100) ^ 2 * (a + 1) ^ 4 := mul_nonneg (sq_nonneg _) (pow_nonneg hT0.le 4)
      linarith only [ha12, hmid, h0]
    have hlhs : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_g + 100) * (a + 1) ^ 4 * M_base ^ 2 +
        4800 * M_base ^ 2 + 2 * M_base * 0 + 6 * 0 * (M_base ^ 2 + M_base ^ 2) +
        540 * (K_g + 100) * (a + 1) ^ 3 * 0 * M_base + 144 * 0 * M_base) =
        2 * (a + 12 + 120000 * (K_g + 100) * (a + 1) ^ 4 + 4800) * M_base ^ 2 := by ring
    have hrhs : M_E ^ 2 = 500 ^ 2 * (K_g + 100) ^ 2 * (a + 1) ^ 4 * M_base ^ 2 := by
      simp only [M_E]; ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg M_base)
  obtain ⟨hode_u, hode_v⟩ := real_coupled_forced_ode Pr ha hν1 hν2.le hPEc hPFc φ hφ_star
    0 (fun _ => 0) (fun _ => 0) continuousOn_const continuousOn_const
    ((Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by simp only [Prod.fst_zero, Complex.ofReal_zero]; rw [h, Pi.zero_apply])
    ((Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by simp only [Prod.snd_zero, Complex.ofReal_zero]; rw [h, Pi.zero_apply]) heq0
  have hComp := spatial_compact_dil_at
    (K_h := K_g) (M_W := M_base) (M_E := M_E) (M_Fc := 0) (M_Fs := 0) (M_hd := M_base)
    Pr ha ha800 hν1 hν2 hDir rfl (fun _ _ => rfl) hPμ hPEc.continuousOn hPFc.continuousOn
    continuousOn_const continuousOn_const hPs100 hμ0.le hμ1 hlam1 hMbase0 hME0 le_rfl le_rfl hMbase0
    hP_drift hP_xc_half hP_xc_1 hP_xh1 hP_xh32 hP_gap hlogPs_le hCq_strip hCq_cold
    φ hφ_star hφ_norm_M (hEn.1.trans hEtot_le) (hEn.2.1.trans hEtot_le)
    hode_u hode_v hφ_strip (fun _ _ => by simp) (fun _ _ => by simp)
    (fun x hx => by
      have hh := hφ_h4 x (hxs_le_xg.trans hx.1)
      have h1x : 1 ≤ 1 + x := by linarith only [hP_xh1, hx.1]
      have hneg12 : (1 + x) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1x (by norm_num)
      have h1 : |(ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| ≤
          C_h * (a + 1) ^ 22 := by
        calc _ ≤ ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ := Complex.abs_re_le_norm _
          _ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) := hh.2.2.1
          _ ≤ C_h * (a + 1) ^ 22 * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hP_negH (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) hneg12
                (Real.rpow_nonneg (by linarith only [h1x]) _) (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) zero_le_one)
          _ = C_h * (a + 1) ^ 22 := by ring
      have h2 : |(ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤
          2 * C_h * (a + 1) ^ 22 := by
        calc _ ≤ ‖ouRepD ha (φ : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ := Complex.abs_re_le_norm _
          _ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ)) := hh.2.2.2
          _ ≤ C_h * (a + 1) ^ 22 * 2 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hlam1, hP_negH]) (mul_nonneg hCh0 (pow_nonneg hT0.le 22)))
                hneg12 (Real.rpow_nonneg (by linarith only [h1x]) _) (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) zero_le_two)
          _ = 2 * C_h * (a + 1) ^ 22 := by ring
      have h3Ch_M : 3 * C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hMφ0, hNm0]) (pow_nonneg hT0.le 22)
      linarith only [h1, h2, h3Ch_M])
  intro x hx
  have h := (hComp x hx).2
  refine h.trans_eq ?_
  ring

end EigenCompactDil

/-! ### Section 3: Complementary-mode transfer & complete `centralenvv4_prepared_family` -/

section PreparedFamily

/-- Rank-1 identification `rieszP R c r g = ψ g • φ` from `finrank = 1` and a dual pair `(φ, ψ)`
for an eigenvalue `lam ∈ ball c r` (self-contained helper for eigenmode alignment). -/
private lemma rieszP_rank_one_align {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {D : Submodule ℂ E} {T : D →ₗ[ℂ] E}
    {R : ℂ → E →L[ℂ] E} {c : ℂ} {r lam : ℝ} {φ : D} {ψ : E →L[ℂ] ℂ}
    (HR : IsResolventOn T (nonEig T) R) (hRc : ContinuousOn R (sphere c r))
    (hr : 0 < r) (hS : sphere c r ⊆ nonEig T)
    (hrank : Module.finrank ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) = 1)
    (hlam : (lam : ℂ) ∈ ball c r)
    (hφ : T φ = (lam : ℂ) • (φ : E))
    (hψ : ∀ w : D, ψ (T w) = (lam : ℂ) * ψ (w : E))
    (hψφ : ψ (φ : E) = 1) :
    ∀ g : E, rieszP R c r g = ψ g • (φ : E) := by
  have hne : ∀ z ∈ sphere c r, z - (lam : ℂ) ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero] at h0; subst h0
    rw [mem_sphere] at hz; rw [mem_ball] at hlam; linarith only [hz, hlam]
  have hfix : rieszP R c r (φ : E) = (φ : E) := by
    have hpt : EqOn (fun z => R z (φ : E)) (fun z => (z - (lam : ℂ))⁻¹ • (φ : E)) (sphere c r) :=
      fun z hz => (eq_inv_smul_iff₀ (hne z hz)).mpr (HR.apply_eigen (hS hz) φ hφ)
    have hev : (∮ z in C(c, r), R z) (φ : E) = ∮ z in C(c, r), R z (φ : E) :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E (φ : E)) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt; simp only [smul_apply, one_smul]
    rw [hev, circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_smul_const,
      circleIntegral_sub_inv_in (mem_ball.mp hlam), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hrow : ∀ g : E, ψ (rieszP R c r g) = ψ g := fun g => by
    have hpt : EqOn (fun z => ψ (R z g)) (fun z => (z - (lam : ℂ))⁻¹ • ψ g) (sphere c r) := fun z hz => by
      have h1 := congrArg ψ (HR.right z (hS hz) g)
      rw [map_sub, map_smul, smul_eq_mul, hψ ⟨R z g, HR.mem z (hS hz) g⟩] at h1
      have h2 : (z - (lam : ℂ)) * ψ (R z g) = ψ g := by linear_combination h1
      simpa only [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (hne z hz), one_mul] using
        congrArg ((z - (lam : ℂ))⁻¹ * ·) h2
    have hint_g : CircleIntegrable (fun z => R z g) c r :=
      ((ContinuousLinearMap.apply ℂ E g).continuous.comp_continuousOn hRc).circleIntegrable hr.le
    have hev : (∮ z in C(c, r), R z) g = ∮ z in C(c, r), R z g :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ E g) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt; simp only [smul_apply, one_smul]
    rw [map_smul, hev, ← clm_circleIntegral ψ hint_g, circleIntegral.integral_congr hr.le hpt,
      circleIntegral.integral_smul_const, circleIntegral_sub_inv_in (mem_ball.mp hlam),
      smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hφ_ne : (φ : E) ≠ 0 := fun h0 => by rw [h0, map_zero] at hψφ; exact zero_ne_one hψφ
  have hsub : Submodule.span ℂ {(φ : E)} ≤ LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) :=
    Submodule.span_le.mpr (by rintro _ rfl; exact ⟨(φ : E), hfix⟩)
  have hfin : FiniteDimensional ℂ (LinearMap.range (rieszP R c r : E →ₗ[ℂ] E)) :=
    Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  have heq : Submodule.span ℂ {(φ : E)} = LinearMap.range (rieszP R c r : E →ₗ[ℂ] E) :=
    Submodule.eq_of_le_of_finrank_eq hsub (by rw [finrank_span_singleton hφ_ne, hrank])
  intro g
  have hmem : rieszP R c r g ∈ Submodule.span ℂ {(φ : E)} := by rw [heq]; exact ⟨g, rfl⟩
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hmem
  have hα_eq : α = ψ g := by
    have h1 := congrArg ψ hα
    rw [map_smul, hψφ, smul_eq_mul, mul_one, hrow g] at h1
    exact h1
  rw [← hα, hα_eq]

set_option maxHeartbeats 2000000 in
/-- **Single-column transfer to the complementary mode `M = W - (ψS W) • φS - (ψA W) • φA`**:
packages all 7 conclusions of Corollary `centralenvv4:prepared` (`paper.txt` lines 18118–18172)
from the `spatial_column_pack` output for `W` and the established bounds for `φS, φA, ψS, ψA`. -/
lemma comp_mode_transfer_at
    {a Ps P_st K_strip K_g H J N_W N_φ N_ψ N_dilW N_dilφ N_compW N_compφ N_hotW N_hotφ K_ω : ℝ}
    {ω w' : ℝ → ℝ} (ha : 0 < a)
    (hPs100 : 100 ≤ Ps) (hPst0 : 0 < P_st) (hPs_le : Ps ≤ 9 / 2 * P_st)
    (hKstrip0 : 0 ≤ K_strip) (hKstrip_le : K_strip ≤ K_g) (hKg100 : 100 ≤ K_g)
    (hH6 : 6 ≤ H) (hJ3 : 3 ≤ J) (hxg1 : 1 ≤ xof Ps innerC0 (K_g * Real.log Ps))
    (hstrip_x0 : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps → 0 ≤ xof Ps innerC0 η)
    (hNW0 : 0 ≤ N_W) (hNφ0 : 0 ≤ N_φ) (hNψ0 : 0 ≤ N_ψ)
    (_hNdW0 : 0 ≤ N_dilW) (hNdφ0 : 0 ≤ N_dilφ)
    (_hNcW0 : 0 ≤ N_compW) (hNcφ0 : 0 ≤ N_compφ)
    (_hNhW0 : 0 ≤ N_hotW) (hNhφ0 : 0 ≤ N_hotφ)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hpin_pos : ∀ x, |innerC0 + P_st * (x - 1)| ≤ 1 → 0 < x)
    (hpin_den : 1 / 2 ≤ |R10.pinNormDenom ω P_st w'|)
    (hKω_eq : K_ω = |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η|)
    (φS φA W : (ouDomain ha).prod (ouDomain ha))
    (ψS ψA : (Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) →L[ℂ] ℂ)
    (hψS_S : ψS (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψS_A : ψS (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψA_S : ψA (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 0)
    (hψA_A : ψA (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = 1)
    (hψS_real : ∀ g, ψS (star g) = conj (ψS g))
    (hψA_real : ∀ g, ψA (star g) = conj (ψA g))
    (hψS_n : ‖ψS‖ ≤ N_ψ) (hψA_n : ‖ψA‖ ≤ N_ψ)
    (hφS_star : star (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φS)
    (hφA_star : star (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = φA)
    (hW_star : star (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) = W)
    (hW_n : ‖(W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_W)
    (hφS_n : ‖(φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_φ)
    (hφA_n : ‖(φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))‖ ≤ N_φ)
    (hW_strip : ∀ η : ℝ, |η| ≤ K_g * Real.log Ps →
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤ N_W)
    (hφS_strip : ∀ η : ℝ, |η| ≤ max K_strip 100 * Real.log Ps →
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤ N_φ)
    (hφA_strip : ∀ η : ℝ, |η| ≤ max K_strip 100 * Real.log Ps →
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 (xof Ps innerC0 η)‖ +
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 (xof Ps innerC0 η)‖ ≤ N_φ)
    (hW_dil : ‖dilPair ha W‖ ≤ N_dilW)
    (hφS_dil : ‖dilPair ha φS‖ ≤ N_dilφ)
    (hφA_dil : ‖dilPair ha φA‖ ≤ N_dilφ)
    (hW_comp : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
      |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ N_compW * Ps)
    (hφS_comp : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
      |x * (ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ N_compφ * Ps)
    (hφA_comp : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
      |x * (ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ N_compφ * Ps)
    (hW_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      |(ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| +
        |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x).re| ≤
        N_hotW * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      |(ouRep ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤ N_hotW * (1 + x) ∧
      |x * (ouRepD ha (W : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x).re| ≤
        N_hotW * Ps ^ (-1 : ℝ) * (1 + x))
    (hφS_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_hotφ * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ N_hotφ * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (φS : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        N_hotφ * Ps ^ (-1 : ℝ) * (1 + x))
    (hφA_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ +
        ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x‖ ≤
        N_hotφ * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤ N_hotφ * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (φA : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x‖ ≤
        N_hotφ * Ps ^ (-1 : ℝ) * (1 + x)) :
    let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
    let M : (ouDomain ha).prod (ouDomain ha) :=
      W - (ψS (W : H₀)) • φS - (ψA (W : H₀)) • φA
    let N_base : ℝ := max (N_W + 2 * N_ψ * N_W * N_φ)
      (max (N_dilW + 2 * N_ψ * N_W * N_dilφ)
        (max (N_compW + 2 * N_ψ * N_W * N_compφ) (N_hotW + 2 * N_ψ * N_W * N_hotφ)))
    ψS (M : H₀) = 0 ∧ ψA (M : H₀) = 0 ∧ star (M : H₀) = M ∧
    preparedNorm Ps H J K_g (dilPair ha W)
        (fun x => (x : ℂ) * ouRepD ha (W : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (W : H₀).2 x) +
      preparedNorm Ps H J K_g (dilPair ha M)
        (fun x => (x : ℂ) * ouRepD ha (M : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (M : H₀).2 x) ≤
      6 * N_base * Ps ∧
    R10.PreparedLow Ps H J K_g (N_base * Ps) (dilPair ha W) ∧
    R10.PreparedLow Ps H J K_g (N_base * Ps) (dilPair ha M) ∧
    ‖(M : H₀)‖ ≤ N_base ∧
    (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
      ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ N_base) ∧
    R10.stripSup ha Ps K_strip (M : H₀) ≤ N_base ∧
    ‖R10.pinX ha ω P_st w' (M : H₀)‖ ≤ 2 * K_ω * N_base / P_st ∧
    ‖R10.pinX ha ω P_st w' (M : H₀)‖ ≤ 9 * K_ω * N_base / Ps ∧
    (∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤
        N_base * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (M : H₀).2 x‖ ≤ N_base * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ N_base * Ps ^ (-1 : ℝ) * (1 + x)) := by
  intro H₀ M N_base
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hlogP1 : 1 ≤ Real.log Ps := by
    rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
  have hKω0 : 0 ≤ K_ω := by
    rw [hKω_eq]; exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  let cS : ℂ := ψS (W : H₀)
  let cA : ℂ := ψA (W : H₀)
  have hcS_le : ‖cS‖ ≤ N_ψ * N_W := (ψS.le_opNorm (W : H₀)).trans (mul_le_mul hψS_n hW_n (norm_nonneg _) hNψ0)
  have hcA_le : ‖cA‖ ≤ N_ψ * N_W := (ψA.le_opNorm (W : H₀)).trans (mul_le_mul hψA_n hW_n (norm_nonneg _) hNψ0)
  have hNbase0 : 0 ≤ N_base := le_trans (add_nonneg hNW0 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hNψ0) hNW0) hNφ0)) (le_max_left _ _)
  have hN_W_le : N_W + 2 * N_ψ * N_W * N_φ ≤ N_base := le_max_left _ _
  have hN_d_le : N_dilW + 2 * N_ψ * N_W * N_dilφ ≤ N_base := (le_max_left _ _).trans (le_max_right _ _)
  have hN_c_le : N_compW + 2 * N_ψ * N_W * N_compφ ≤ N_base := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hN_h_le : N_hotW + 2 * N_ψ * N_W * N_hotφ ≤ N_base := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  -- (1) Orthogonality & reality of `M`
  have hM_coe : (M : H₀) = (W : H₀) - cS • (φS : H₀) - cA • (φA : H₀) := rfl
  have hψS_M : ψS (M : H₀) = 0 := by
    rw [hM_coe, map_sub, map_sub, map_smul, map_smul, hψS_S, hψS_A, smul_eq_mul, smul_eq_mul]; simp [cS]
  have hψA_M : ψA (M : H₀) = 0 := by
    rw [hM_coe, map_sub, map_sub, map_smul, map_smul, hψA_S, hψA_A, smul_eq_mul, smul_eq_mul]; simp [cA]
  have hM_star : star (M : H₀) = M := by
    have hstar_add : ∀ x y : H₀, star (x + y) = star x + star y := fun x y =>
      Prod.ext (Lp_star_add x.1 y.1) (Lp_star_add x.2 y.2)
    have hstar_sub : ∀ x y : H₀, star (x - y) = star x - star y := fun x y => by
      rw [sub_eq_add_neg, show -y = (-1 : ℂ) • y from (neg_one_smul ℂ y).symm,
        hstar_add, Prod_Lp_star_smul, map_neg, map_one, neg_one_smul, ← sub_eq_add_neg]
    have hcS_st : conj cS = cS := by
      change conj (ψS (W : H₀)) = ψS (W : H₀); rw [← hψS_real (W : H₀), hW_star]
    have hcA_st : conj cA = cA := by
      change conj (ψA (W : H₀)) = ψA (W : H₀); rw [← hψA_real (W : H₀), hW_star]
    rw [hM_coe, hstar_sub, hstar_sub, Prod_Lp_star_smul, Prod_Lp_star_smul,
      hcS_st, hcA_st, hW_star, hφS_star, hφA_star]
  -- Pointwise linearity of `ouRep` and `ouRepD` on `M`
  have hM_rep1 : ∀ x ≥ 0, ouRep ha (M : H₀).1 x =
      ouRep ha (W : H₀).1 x - cS * ouRep ha (φS : H₀).1 x - cA * ouRep ha (φA : H₀).1 x := fun x hx => by
    let W1 : ouDomain ha := ⟨(W : H₀).1, (Submodule.mem_prod.mp W.2).1⟩
    let S1 : ouDomain ha := ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
    let A1 : ouDomain ha := ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hM1 : (M : H₀).1 = (W1 : Lp ℂ 2 (ouMeasure a)) + (-cS) • (S1 : Lp ℂ 2 (ouMeasure a)) +
        (-cA) • (A1 : Lp ℂ 2 (ouMeasure a)) := by
      rw [hM_coe]; simp only [neg_smul, sub_eq_add_neg]; rfl
    have h1 := mem_formDomain_of_ouDomain ha W1
    have h2 : (-cS) • (S1 : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ((-cS) • S1)
    have h3 : (-cA) • (A1 : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ((-cA) • A1)
    have h12 := add_mem_formDomain ha h1 h2
    have h123 := add_mem_formDomain ha h12 h3
    rw [hM1, ouRep_add_of_mem ha h12 h3 h123 hx, ouRep_add_of_mem ha h1 h2 h12 hx,
      ouRep_smul_of_mem ha (-cS) (mem_formDomain_of_ouDomain ha S1) h2 hx,
      ouRep_smul_of_mem ha (-cA) (mem_formDomain_of_ouDomain ha A1) h3 hx]
    ring
  have hM_rep2 : ∀ x ≥ 0, ouRep ha (M : H₀).2 x =
      ouRep ha (W : H₀).2 x - cS * ouRep ha (φS : H₀).2 x - cA * ouRep ha (φA : H₀).2 x := fun x hx => by
    let W2 : ouDomain ha := ⟨(W : H₀).2, (Submodule.mem_prod.mp W.2).2⟩
    let S2 : ouDomain ha := ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩
    let A2 : ouDomain ha := ⟨(φA : H₀).2, (Submodule.mem_prod.mp φA.2).2⟩
    have hM2 : (M : H₀).2 = (W2 : Lp ℂ 2 (ouMeasure a)) + (-cS) • (S2 : Lp ℂ 2 (ouMeasure a)) +
        (-cA) • (A2 : Lp ℂ 2 (ouMeasure a)) := by
      rw [hM_coe]; simp only [neg_smul, sub_eq_add_neg]; rfl
    have h1 := mem_formDomain_of_ouDomain ha W2
    have h2 : (-cS) • (S2 : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ((-cS) • S2)
    have h3 : (-cA) • (A2 : Lp ℂ 2 (ouMeasure a)) ∈ formDomain ha := mem_formDomain_of_ouDomain ha ((-cA) • A2)
    have h12 := add_mem_formDomain ha h1 h2
    have h123 := add_mem_formDomain ha h12 h3
    rw [hM2, ouRep_add_of_mem ha h12 h3 h123 hx, ouRep_add_of_mem ha h1 h2 h12 hx,
      ouRep_smul_of_mem ha (-cS) (mem_formDomain_of_ouDomain ha S2) h2 hx,
      ouRep_smul_of_mem ha (-cA) (mem_formDomain_of_ouDomain ha A2) h3 hx]
    ring
  have hM_repD1 : ∀ x ≥ 0, ouRepD ha (M : H₀).1 x =
      ouRepD ha (W : H₀).1 x - cS * ouRepD ha (φS : H₀).1 x - cA * ouRepD ha (φA : H₀).1 x := fun x hx => by
    let W1 : ouDomain ha := ⟨(W : H₀).1, (Submodule.mem_prod.mp W.2).1⟩
    let S1 : ouDomain ha := ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩
    let A1 : ouDomain ha := ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hM1 : (⟨(M : H₀).1, (Submodule.mem_prod.mp M.2).1⟩ : ouDomain ha) = W1 + (-cS) • S1 + (-cA) • A1 := by
      apply Subtype.ext
      change (M : H₀).1 = (W1 : Lp ℂ 2 (ouMeasure a)) + (-cS) • (S1 : Lp ℂ 2 (ouMeasure a)) +
        (-cA) • (A1 : Lp ℂ 2 (ouMeasure a))
      rw [hM_coe]; simp only [neg_smul, sub_eq_add_neg]; rfl
    change ouRepD ha (⟨(M : H₀).1, (Submodule.mem_prod.mp M.2).1⟩ : ouDomain ha) x = _
    rw [hM1, ouRepD_add_of_ouDomain ha (W1 + (-cS) • S1) ((-cA) • A1) hx,
      ouRepD_add_of_ouDomain ha W1 ((-cS) • S1) hx,
      ouRepD_smul_of_ouDomain ha (-cS) S1 hx, ouRepD_smul_of_ouDomain ha (-cA) A1 hx]
    ring
  have hM_repD2 : ∀ x ≥ 0, ouRepD ha (M : H₀).2 x =
      ouRepD ha (W : H₀).2 x - cS * ouRepD ha (φS : H₀).2 x - cA * ouRepD ha (φA : H₀).2 x := fun x hx => by
    let W2 : ouDomain ha := ⟨(W : H₀).2, (Submodule.mem_prod.mp W.2).2⟩
    let S2 : ouDomain ha := ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩
    let A2 : ouDomain ha := ⟨(φA : H₀).2, (Submodule.mem_prod.mp φA.2).2⟩
    have hM2 : (⟨(M : H₀).2, (Submodule.mem_prod.mp M.2).2⟩ : ouDomain ha) = W2 + (-cS) • S2 + (-cA) • A2 := by
      apply Subtype.ext
      change (M : H₀).2 = (W2 : Lp ℂ 2 (ouMeasure a)) + (-cS) • (S2 : Lp ℂ 2 (ouMeasure a)) +
        (-cA) • (A2 : Lp ℂ 2 (ouMeasure a))
      rw [hM_coe]; simp only [neg_smul, sub_eq_add_neg]; rfl
    change ouRepD ha (⟨(M : H₀).2, (Submodule.mem_prod.mp M.2).2⟩ : ouDomain ha) x = _
    rw [hM2, ouRepD_add_of_ouDomain ha (W2 + (-cS) • S2) ((-cA) • A2) hx,
      ouRepD_add_of_ouDomain ha W2 ((-cS) • S2) hx,
      ouRepD_smul_of_ouDomain ha (-cS) S2 hx, ouRepD_smul_of_ouDomain ha (-cA) A2 hx]
    ring
  -- Reality conversion `‖ouRep ...‖ = |(ouRep ...).re|` and `‖x * ouRepD ...‖ = |x * (ouRepD ...).re|` for `W, φS, φA`
  have hW_re1 := ouRep_re_of_star ha ⟨(W : H₀).1, (Submodule.mem_prod.mp W.2).1⟩ (congrArg Prod.fst hW_star)
  have hW_re2 := ouRep_re_of_star ha ⟨(W : H₀).2, (Submodule.mem_prod.mp W.2).2⟩ (congrArg Prod.snd hW_star)
  have hS_re1 := ouRep_re_of_star ha ⟨(φS : H₀).1, (Submodule.mem_prod.mp φS.2).1⟩ (congrArg Prod.fst hφS_star)
  have hS_re2 := ouRep_re_of_star ha ⟨(φS : H₀).2, (Submodule.mem_prod.mp φS.2).2⟩ (congrArg Prod.snd hφS_star)
  have hA_re1 := ouRep_re_of_star ha ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩ (congrArg Prod.fst hφA_star)
  have hA_re2 := ouRep_re_of_star ha ⟨(φA : H₀).2, (Submodule.mem_prod.mp φA.2).2⟩ (congrArg Prod.snd hφA_star)
  have hxd_norm : ∀ {u : ouDomain ha} (hre : ∀ x > 0,
      ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x‖ = |(ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re|) {x : ℝ} (hx : 0 ≤ x),
      ‖(x : ℂ) * ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x‖ = |x * (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) x).re| := by
    intro u hre x hx
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hre x hxpos, abs_mul]
  -- (4) `‖M‖ ≤ N_base`
  have hM_norm : ‖(M : H₀)‖ ≤ N_base := by
    have h1 : ‖(M : H₀)‖ ≤ ‖(W : H₀)‖ + ‖cS‖ * ‖(φS : H₀)‖ + ‖cA‖ * ‖(φA : H₀)‖ := by
      rw [hM_coe]
      calc ‖(W : H₀) - cS • (φS : H₀) - cA • (φA : H₀)‖
          ≤ ‖(W : H₀) - cS • (φS : H₀)‖ + ‖cA • (φA : H₀)‖ := norm_sub_le _ _
        _ ≤ (‖(W : H₀)‖ + ‖cS • (φS : H₀)‖) + ‖cA • (φA : H₀)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖(W : H₀)‖ + ‖cS‖ * ‖(φS : H₀)‖ + ‖cA‖ * ‖(φA : H₀)‖ := by rw [norm_smul, norm_smul]
    have tS := mul_le_mul hcS_le hφS_n (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
    have tA := mul_le_mul hcA_le hφA_n (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
    linarith only [h1, hW_n, tS, tA, hN_W_le]
  -- `‖dilPair ha M‖ ≤ N_base` and `‖dilPair ha W‖ ≤ N_base`
  have hW_dil_N : ‖dilPair ha W‖ ≤ N_base :=
    hW_dil.trans (le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hNψ0) hNW0) hNdφ0)) hN_d_le)
  have hM_dil_N : ‖dilPair ha M‖ ≤ N_base := by
    have hdm : dilPair ha M = dilPair ha W - cS • dilPair ha φS - cA • dilPair ha φA := by
      simp only [M, dilPair_sub, dilPair_smul, cS, cA]
    have h1 : ‖dilPair ha M‖ ≤ ‖dilPair ha W‖ + ‖cS‖ * ‖dilPair ha φS‖ + ‖cA‖ * ‖dilPair ha φA‖ := by
      rw [hdm]
      calc ‖dilPair ha W - cS • dilPair ha φS - cA • dilPair ha φA‖
          ≤ ‖dilPair ha W - cS • dilPair ha φS‖ + ‖cA • dilPair ha φA‖ := norm_sub_le _ _
        _ ≤ (‖dilPair ha W‖ + ‖cS • dilPair ha φS‖) + ‖cA • dilPair ha φA‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = ‖dilPair ha W‖ + ‖cS‖ * ‖dilPair ha φS‖ + ‖cA‖ * ‖dilPair ha φA‖ := by rw [norm_smul, norm_smul]
    have tS := mul_le_mul hcS_le hφS_dil (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
    have tA := mul_le_mul hcA_le hφA_dil (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
    linarith only [h1, hW_dil, tS, tA, hN_d_le]
  -- Compact dilation bounds on `[0, 3]` for `W` and `M`
  have hW_comp_N : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖((x : ℂ) * ouRepD ha (W : H₀).1 x, (x : ℂ) * ouRepD ha (W : H₀).2 x)‖ ≤ N_base * Ps := by
    intro x hx
    rw [Prod.norm_def, hxd_norm (fun t ht => (hW_re1.2 t ht).2.2) hx.1, hxd_norm (fun t ht => (hW_re2.2 t ht).2.2) hx.1]
    have h1 := hW_comp x hx
    have hle : N_compW * Ps ≤ N_base * Ps :=
      mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hNψ0) hNW0) hNcφ0)) hN_c_le) hPs0.le
    exact (max_le (by linarith only [h1, abs_nonneg (x * (ouRepD ha (W : H₀).2 x).re)])
      (by linarith only [h1, abs_nonneg (x * (ouRepD ha (W : H₀).1 x).re)])).trans hle
  have hM_comp_N : ∀ x ∈ Icc (0 : ℝ) 3,
      ‖((x : ℂ) * ouRepD ha (M : H₀).1 x, (x : ℂ) * ouRepD ha (M : H₀).2 x)‖ ≤ N_base * Ps := by
    intro x hx
    have h1 : ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ N_base * Ps := by
      have hm1 : ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).1 x‖ +
          ‖cS‖ * ‖(x : ℂ) * ouRepD ha (φS : H₀).1 x‖ + ‖cA‖ * ‖(x : ℂ) * ouRepD ha (φA : H₀).1 x‖ := by
        rw [hM_repD1 x hx.1]
        have heq : (x : ℂ) * (ouRepD ha (W : H₀).1 x - cS * ouRepD ha (φS : H₀).1 x - cA * ouRepD ha (φA : H₀).1 x) =
            (x : ℂ) * ouRepD ha (W : H₀).1 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x) -
            cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x) := by ring
        rw [heq]
        calc _ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).1 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x)‖ +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x)‖ := norm_sub_le _ _
          _ ≤ (‖(x : ℂ) * ouRepD ha (W : H₀).1 x‖ + ‖cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x)‖) +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      have hm2 : ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).2 x‖ +
          ‖cS‖ * ‖(x : ℂ) * ouRepD ha (φS : H₀).2 x‖ + ‖cA‖ * ‖(x : ℂ) * ouRepD ha (φA : H₀).2 x‖ := by
        rw [hM_repD2 x hx.1]
        have heq : (x : ℂ) * (ouRepD ha (W : H₀).2 x - cS * ouRepD ha (φS : H₀).2 x - cA * ouRepD ha (φA : H₀).2 x) =
            (x : ℂ) * ouRepD ha (W : H₀).2 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x) -
            cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x) := by ring
        rw [heq]
        calc _ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).2 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x)‖ +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x)‖ := norm_sub_le _ _
          _ ≤ (‖(x : ℂ) * ouRepD ha (W : H₀).2 x‖ + ‖cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x)‖) +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      rw [hxd_norm (fun t ht => (hW_re1.2 t ht).2.2) hx.1, hxd_norm (fun t ht => (hS_re1.2 t ht).2.2) hx.1,
        hxd_norm (fun t ht => (hA_re1.2 t ht).2.2) hx.1] at hm1
      rw [hxd_norm (fun t ht => (hW_re2.2 t ht).2.2) hx.1, hxd_norm (fun t ht => (hS_re2.2 t ht).2.2) hx.1,
        hxd_norm (fun t ht => (hA_re2.2 t ht).2.2) hx.1] at hm2
      have hS := mul_le_mul hcS_le (hφS_comp x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hNψ0 hNW0)
      have hA := mul_le_mul hcA_le (hφA_comp x hx) (add_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hNψ0 hNW0)
      have hW := hW_comp x hx
      have hsum : (N_compW + 2 * N_ψ * N_W * N_compφ) * Ps ≤ N_base * Ps := mul_le_mul_of_nonneg_right hN_c_le hPs0.le
      linarith only [hm1, hm2, hW, hS, hA, hsum]
    rw [Prod.norm_def]
    exact max_le (by linarith only [h1, norm_nonneg ((x : ℂ) * ouRepD ha (M : H₀).2 x)])
      (by linarith only [h1, norm_nonneg ((x : ℂ) * ouRepD ha (M : H₀).1 x)])
  -- Hot envelopes on `x ≥ x_g` for `W` and `M`
  have hW_hot_u_N : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖(x : ℂ) * ouRepD ha (W : H₀).1 x‖ ≤ N_base * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := fun x hx => by
    have hx0 : 0 ≤ x := by linarith only [hxg1, hx]
    rw [hxd_norm (fun t ht => (hW_re1.2 t ht).2.2) hx0]
    have h1 := (hW_hot x hx).1
    have hle : N_hotW ≤ N_base :=
      le_trans (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hNψ0) hNW0) hNhφ0)) hN_h_le
    exact (by linarith only [h1, abs_nonneg (ouRep ha (W : H₀).1 x).re] : _ ≤ N_hotW * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPs0.le _))
        (Real.rpow_nonneg (by linarith only [hx0]) _))
  have hM_hot : ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
      ‖ouRep ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤
        N_base * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
      ‖ouRep ha (M : H₀).2 x‖ ≤ N_base * (1 + x) ∧
      ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ N_base * Ps ^ (-1 : ℝ) * (1 + x) := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith only [hxg1, hx]
    have h1x0 : 0 ≤ 1 + x := by linarith only [hx0]
    have hWh := hW_hot x hx
    have hSh := hφS_hot x hx
    have hAh := hφA_hot x hx
    refine ⟨?_, ?_, ?_⟩
    · have hm1 : ‖ouRep ha (M : H₀).1 x‖ ≤ ‖ouRep ha (W : H₀).1 x‖ +
          ‖cS‖ * ‖ouRep ha (φS : H₀).1 x‖ + ‖cA‖ * ‖ouRep ha (φA : H₀).1 x‖ := by
        rw [hM_rep1 x hx0]
        calc _ ≤ ‖ouRep ha (W : H₀).1 x - cS * ouRep ha (φS : H₀).1 x‖ + ‖cA * ouRep ha (φA : H₀).1 x‖ := norm_sub_le _ _
          _ ≤ (‖ouRep ha (W : H₀).1 x‖ + ‖cS * ouRep ha (φS : H₀).1 x‖) + ‖cA * ouRep ha (φA : H₀).1 x‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      have hm2 : ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).1 x‖ +
          ‖cS‖ * ‖(x : ℂ) * ouRepD ha (φS : H₀).1 x‖ + ‖cA‖ * ‖(x : ℂ) * ouRepD ha (φA : H₀).1 x‖ := by
        rw [hM_repD1 x hx0]
        have heq : (x : ℂ) * (ouRepD ha (W : H₀).1 x - cS * ouRepD ha (φS : H₀).1 x - cA * ouRepD ha (φA : H₀).1 x) =
            (x : ℂ) * ouRepD ha (W : H₀).1 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x) -
            cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x) := by ring
        rw [heq]
        calc _ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).1 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x)‖ +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x)‖ := norm_sub_le _ _
          _ ≤ (‖(x : ℂ) * ouRepD ha (W : H₀).1 x‖ + ‖cS * ((x : ℂ) * ouRepD ha (φS : H₀).1 x)‖) +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).1 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      rw [(hW_re1.1 x hx0).2] at hm1; rw [hxd_norm (fun t ht => (hW_re1.2 t ht).2.2) hx0] at hm2
      have tS := mul_le_mul hcS_le hSh.1 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hNψ0 hNW0)
      have tA := mul_le_mul hcA_le hAh.1 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hNψ0 hNW0)
      have hsum : (N_hotW + 2 * N_ψ * N_W * N_hotφ) * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ≤
          N_base * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_h_le (Real.rpow_nonneg hPs0.le _))
          (Real.rpow_nonneg h1x0 _)
      linarith only [hm1, hm2, hWh.1, tS, tA, hsum]
    · have hm : ‖ouRep ha (M : H₀).2 x‖ ≤ ‖ouRep ha (W : H₀).2 x‖ +
          ‖cS‖ * ‖ouRep ha (φS : H₀).2 x‖ + ‖cA‖ * ‖ouRep ha (φA : H₀).2 x‖ := by
        rw [hM_rep2 x hx0]
        calc _ ≤ ‖ouRep ha (W : H₀).2 x - cS * ouRep ha (φS : H₀).2 x‖ + ‖cA * ouRep ha (φA : H₀).2 x‖ := norm_sub_le _ _
          _ ≤ (‖ouRep ha (W : H₀).2 x‖ + ‖cS * ouRep ha (φS : H₀).2 x‖) + ‖cA * ouRep ha (φA : H₀).2 x‖ :=
              add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      rw [(hW_re2.1 x hx0).2] at hm
      have tS := mul_le_mul hcS_le hSh.2.1 (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
      have tA := mul_le_mul hcA_le hAh.2.1 (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
      have hsum : (N_hotW + 2 * N_ψ * N_W * N_hotφ) * (1 + x) ≤ N_base * (1 + x) :=
        mul_le_mul_of_nonneg_right hN_h_le h1x0
      linarith only [hm, hWh.2.1, tS, tA, hsum]
    · have hm : ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).2 x‖ +
          ‖cS‖ * ‖(x : ℂ) * ouRepD ha (φS : H₀).2 x‖ + ‖cA‖ * ‖(x : ℂ) * ouRepD ha (φA : H₀).2 x‖ := by
        rw [hM_repD2 x hx0]
        have heq : (x : ℂ) * (ouRepD ha (W : H₀).2 x - cS * ouRepD ha (φS : H₀).2 x - cA * ouRepD ha (φA : H₀).2 x) =
            (x : ℂ) * ouRepD ha (W : H₀).2 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x) -
            cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x) := by ring
        rw [heq]
        calc _ ≤ ‖(x : ℂ) * ouRepD ha (W : H₀).2 x - cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x)‖ +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x)‖ := norm_sub_le _ _
          _ ≤ (‖(x : ℂ) * ouRepD ha (W : H₀).2 x‖ + ‖cS * ((x : ℂ) * ouRepD ha (φS : H₀).2 x)‖) +
              ‖cA * ((x : ℂ) * ouRepD ha (φA : H₀).2 x)‖ := add_le_add (norm_sub_le _ _) le_rfl
          _ = _ := by rw [norm_mul cS, norm_mul cA]
      rw [hxd_norm (fun t ht => (hW_re2.2 t ht).2.2) hx0] at hm
      have tS := mul_le_mul hcS_le hSh.2.2 (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
      have tA := mul_le_mul hcA_le hAh.2.2 (norm_nonneg _) (mul_nonneg hNψ0 hNW0)
      have hsum : (N_hotW + 2 * N_ψ * N_W * N_hotφ) * Ps ^ (-1 : ℝ) * (1 + x) ≤
          N_base * Ps ^ (-1 : ℝ) * (1 + x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hN_h_le (Real.rpow_nonneg hPs0.le _)) h1x0
      linarith only [hm, hWh.2.2, tS, tA, hsum]
  -- (2) & (3) Prepared norm and `R10.PreparedLow` for `D W` and `D M`
  obtain ⟨hprepW, hPL_W⟩ := prepared_of_dil_bounds ha hPs1 hxg1 hH6 hJ3 hNbase0 W hW_dil_N hW_comp_N hW_hot_u_N
  obtain ⟨hprepM, hPL_M⟩ := prepared_of_dil_bounds ha hPs1 hxg1 hH6 hJ3 hNbase0 M hM_dil_N hM_comp_N
    (fun x hx => by linarith only [(hM_hot x hx).1, norm_nonneg (ouRep ha (M : H₀).1 x)])
  -- (5) Strip bound on `|η| ≤ max K_strip 100 * log Ps` (when `0 ≤ xof Ps innerC0 η`) and `R10.stripSup`
  have hM_strip_max : ∀ η : ℝ, |η| ≤ max K_strip 100 * Real.log Ps → 0 ≤ xof Ps innerC0 η →
      ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ N_base := by
    intro η hη hx0
    have hη_g : |η| ≤ K_g * Real.log Ps :=
      hη.trans (mul_le_mul_of_nonneg_right (max_le hKstrip_le hKg100) (by linarith only [hlogP1]))
    have hm1 : ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ ≤
        ‖ouRep ha (W : H₀).1 (xof Ps innerC0 η)‖ +
        ‖cS‖ * ‖ouRep ha (φS : H₀).1 (xof Ps innerC0 η)‖ +
        ‖cA‖ * ‖ouRep ha (φA : H₀).1 (xof Ps innerC0 η)‖ := by
      rw [hM_rep1 _ hx0]
      calc _ ≤ ‖ouRep ha (W : H₀).1 (xof Ps innerC0 η) - cS * ouRep ha (φS : H₀).1 (xof Ps innerC0 η)‖ +
            ‖cA * ouRep ha (φA : H₀).1 (xof Ps innerC0 η)‖ := norm_sub_le _ _
        _ ≤ (‖ouRep ha (W : H₀).1 (xof Ps innerC0 η)‖ + ‖cS * ouRep ha (φS : H₀).1 (xof Ps innerC0 η)‖) +
            ‖cA * ouRep ha (φA : H₀).1 (xof Ps innerC0 η)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by rw [norm_mul, norm_mul]
    have hm2 : ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤
        ‖ouRep ha (W : H₀).2 (xof Ps innerC0 η)‖ +
        ‖cS‖ * ‖ouRep ha (φS : H₀).2 (xof Ps innerC0 η)‖ +
        ‖cA‖ * ‖ouRep ha (φA : H₀).2 (xof Ps innerC0 η)‖ := by
      rw [hM_rep2 _ hx0]
      calc _ ≤ ‖ouRep ha (W : H₀).2 (xof Ps innerC0 η) - cS * ouRep ha (φS : H₀).2 (xof Ps innerC0 η)‖ +
            ‖cA * ouRep ha (φA : H₀).2 (xof Ps innerC0 η)‖ := norm_sub_le _ _
        _ ≤ (‖ouRep ha (W : H₀).2 (xof Ps innerC0 η)‖ + ‖cS * ouRep ha (φS : H₀).2 (xof Ps innerC0 η)‖) +
            ‖cA * ouRep ha (φA : H₀).2 (xof Ps innerC0 η)‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ = _ := by rw [norm_mul, norm_mul]
    have tS := mul_le_mul hcS_le (hφS_strip η hη) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hNψ0 hNW0)
    have tA := mul_le_mul hcA_le (hφA_strip η hη) (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hNψ0 hNW0)
    linarith only [hm1, hm2, hW_strip η hη_g, tS, tA, hN_W_le]
  have hM_strip_K : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
      ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ N_base :=
    fun η hη => hM_strip_max η
      (hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlogP1])))
      (hstrip_x0 η hη)
  -- (6) Compact pin bound `‖R10.pinX ha ω P_st w' M‖ ≤ 2 * K_ω * N_base / P_st`
  have hpin_st : ‖R10.pinX ha ω P_st w' (M : H₀)‖ ≤ 2 * K_ω * N_base / P_st := by
    unfold R10.pinX R10.pinRawX
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_eq_inv_mul]
    have hraw := R10.pinRawC_bound (ω := ω) (V := ouRep ha (M : H₀).2) (P := P_st) (S := N_base)
      hPst0 hω hωs hpin_pos fun x hx => by
        have hc0 := innerC0_bounds
        have hc0_abs : |innerC0| ≤ 2 := abs_le.mpr ⟨by linarith only [hc0.1], by linarith only [hc0.2]⟩
        have hx0 := hpin_pos x hx
        have hxm1 : |x - 1| ≤ 3 / P_st := by
          have h1 : P_st * |x - 1| ≤ 3 := by
            have h2 := abs_sub_abs_le_abs_sub (P_st * (x - 1)) (-innerC0)
            rw [sub_neg_eq_add, add_comm, abs_neg] at h2
            rw [abs_mul, abs_of_pos hPst0] at h2
            linarith only [h2, hx, hc0_abs]
          exact (le_div_iff₀ hPst0).mpr (by linarith only [h1])
        let η_s := innerC0 + Ps * (x - 1)
        have hxη : x = xof Ps innerC0 η_s := by simp only [η_s, xof]; field_simp [hPs0.ne']; ring
        have hη_s : |η_s| ≤ max K_strip 100 * Real.log Ps := by
          have h1 : |η_s| ≤ |innerC0| + Ps * |x - 1| := by
            have := abs_add_le innerC0 (Ps * (x - 1))
            rwa [abs_mul, abs_of_pos hPs0] at this
          have h2 : Ps * |x - 1| ≤ 27 / 2 := by
            calc Ps * |x - 1| ≤ (9 / 2 * P_st) * (3 / P_st) :=
                  mul_le_mul hPs_le hxm1 (abs_nonneg _) (mul_nonneg (by norm_num) hPst0.le)
              _ = 27 / 2 := by field_simp [hPst0.ne']; ring
          have h100 : (100 : ℝ) ≤ max K_strip 100 * Real.log Ps := by
            have h100m : (100 : ℝ) ≤ max K_strip 100 := le_max_right _ _
            nlinarith only [h100m, hlogP1]
          linarith only [h1, h2, hc0_abs, h100]
        have hM_s := hM_strip_max η_s hη_s (by rw [← hxη]; exact hx0.le)
        rw [← hxη] at hM_s
        linarith only [hM_s, norm_nonneg (ouRep ha (M : H₀).1 x)]
    have hinv2 : |R10.pinNormDenom ω P_st w'|⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hpin_den) two_pos]; linarith only [hpin_den]
    have hrew : |∫ η, ω η * deriv innerTheta η|⁻¹ * N_base * (∫ η, |ω η|) / P_st =
        K_ω * N_base / P_st := by rw [hKω_eq]; ring
    rw [hrew] at hraw
    calc |R10.pinNormDenom ω P_st w'|⁻¹ * ‖R10.pinRawC ω P_st (ouRep ha (M : H₀).2)‖
        ≤ 2 * (K_ω * N_base / P_st) := mul_le_mul hinv2 hraw (norm_nonneg _) zero_le_two
      _ = 2 * K_ω * N_base / P_st := by ring
  have hpin_Ps : ‖R10.pinX ha ω P_st w' (M : H₀)‖ ≤ 9 * K_ω * N_base / Ps := by
    have h1 : 2 / P_st ≤ 9 / Ps := by
      rw [div_le_div_iff₀ hPst0 hPs0]; linarith only [hPs_le]
    have hnn : 0 ≤ K_ω * N_base := mul_nonneg hKω0 hNbase0
    calc ‖R10.pinX ha ω P_st w' (M : H₀)‖ ≤ 2 / P_st * (K_ω * N_base) := by
          linarith only [hpin_st, show 2 * K_ω * N_base / P_st = 2 / P_st * (K_ω * N_base) by ring]
      _ ≤ 9 / Ps * (K_ω * N_base) := mul_le_mul_of_nonneg_right h1 hnn
      _ = 9 * K_ω * N_base / Ps := by ring
  have hstripSup : R10.stripSup ha Ps K_strip (M : H₀) ≤ N_base := by
    unfold R10.stripSup
    have hne : (R10.obsStrip Ps K_strip).Nonempty :=
      R10.obsStrip_nonempty hPs1 hKstrip0 (by linarith only [innerC0_bounds.2, hPs100])
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx0, η, hη, rfl⟩ := (R10.mem_obsStrip_iff_eta hPs0).mp hx
    have h1 := hM_strip_max η (hη.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith only [hlogP1]))) hx0
    dsimp only; rw [Prod.norm_def]
    exact max_le (by linarith only [h1, norm_nonneg (ouRep ha (M : H₀).2 (xof Ps innerC0 η))])
      (by linarith only [h1, norm_nonneg (ouRep ha (M : H₀).1 (xof Ps innerC0 η))])
  refine ⟨hψS_M, hψA_M, hM_star, by linarith only [hprepW, hprepM], hPL_W, hPL_M,
    hM_norm, hM_strip_K, hstripSup, hpin_st, hpin_Ps, hM_hot⟩

set_option maxHeartbeats 2400000 in
/-- **Complete Corollary `centralenvv4:prepared` for the constructed family** (`paper.txt` lines
18118–18172): for every fixed `ν ∈ [1/2, 1)`, `N₀ ≥ pocketN0`, `r ∈ (0, 1/4]`, strip width
`K_strip ≥ 0`, hot fuel exponent `H ≥ 6`, polynomial weight `J ≥ 3`, eigenvalue-derivative
polynomial bound `(C_ld, k_ld)`, column polynomial bound `(C_W, k_W)`, and continuous pin weight
`ω` vanishing on `|η| ≥ 1` with `∫ ω ϑ' ≠ 0`, there exist a fixed hot cut `K_g ≥ K_strip` and
polynomial constants `(C_pr, k_pr)` such that for all sufficiently large `β` and BOTH central
modes `i ∈ {s, amp}`, every real solution `W_i ∈ (ouDomain ha)²` of `(λ_i - 𝓛) W_i = (𝓛̇ - λ̇_i) φ_i`
with `‖W_i‖_{X²} ≤ C_W (a + 1)^{k_W}` and strip values `≤ C_W (a + 1)^{k_W}` on `I_{K_g}` satisfies,
for `M_i := W_i - ψ_s(W_i) φ_s - ψ_amp(W_i) φ_amp`:
1. `ψ_s M_i = 0`, `ψ_amp M_i = 0`, and `star M_i = M_i`;
2. **Equation `centralenvv4:preparedbound`**:
   `preparedNorm Ps H J K_g (dilPair ha W_i) ... + preparedNorm Ps H J K_g (dilPair ha M_i) ... ≤ C_pr (a + 1)^{k_pr} Ps`;
3. `R10.PreparedLow Ps H J K_g (C_pr (a + 1)^{k_pr} Ps) (dilPair ha W_i)` and
   `R10.PreparedLow Ps H J K_g (C_pr (a + 1)^{k_pr} Ps) (dilPair ha M_i)`;
4. `‖M_i‖_{X²} ≤ C_pr (a + 1)^{k_pr}`;
5. Strip bound `‖M_{i,u}(x)‖ + ‖M_{i,v}(x)‖ ≤ C_pr (a + 1)^{k_pr}` on `|η| ≤ K_strip log Ps`
   and `R10.stripSup ha Ps K_strip M_i ≤ C_pr (a + 1)^{k_pr}`;
6. Compact pin bound `‖R10.pinX ha ω (Pstar a) (asmW' ...) M_i‖ ≤ C_pr (a + 1)^{k_pr} / Pstar a`
   and `≤ C_pr (a + 1)^{k_pr} / Ps`;
7. Actual hot envelopes on the entire hot half-line `x ≥ x_g = xof Ps innerC0 (K_g log Ps)`:
   * `‖M_{i,u}(x)‖ + ‖x M_{i,u}'(x)‖ ≤ C_pr (a + 1)^{k_pr} Ps^{-H} (1 + x)^{5/4}`,
   * `‖M_{i,v}(x)‖ ≤ C_pr (a + 1)^{k_pr} (1 + x)`,
   * `‖x M_{i,v}'(x)‖ ≤ C_pr (a + 1)^{k_pr} Ps^{-1} (1 + x)`. -/
theorem centralenvv4_prepared_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K')
    {ν N₀ r K_strip H J C_ld C_W : ℝ} {k_ld k_W : ℕ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hN₀ : pocketN0 ≤ N₀)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hK_strip : 0 ≤ K_strip)
    (hH6 : 6 ≤ H) (hJ3 : 3 ≤ J)
    (hCld0 : 0 ≤ C_ld) (hCW0 : 0 ≤ C_W)
    {ω : ℝ → ℝ} (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ (K_g C_pr : ℝ) (k_pr : ℕ),
      K_strip ≤ K_g ∧ 100 ≤ K_g ∧ 0 ≤ C_pr ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀,
        ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile)
          (Ps lamS lamA a' z' μ' : ℝ)
          (φS φA : (ouDomain ha).prod (ouDomain ha))
          (ψS ψA : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
          let a := (mZero K K' β ν).2.2.2.1
          let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
          let aDot := β * a'
          let μDot := β * μ'
          let wD := wDot K K' ν β
          let rD := rDot K K' ν β
          let x_g := xof Ps innerC0 (K_g * Real.log Ps)
          let w' := asmW' K K' β ν (mZero K K' β ν)
          Pr.E = profE K K' β ν (mZero K K' β ν) ∧
          Pr.μ = mMu K ν a (mZero K K' β ν).2.2.1 ∧
          (∀ x, Pr.F x = profE K K' β ν (mZero K K' β ν) x *
            asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
          Continuous Pr.E ∧ Continuous Pr.F ∧ 800 ≤ a ∧ 100 ≤ Ps ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.2.1) a' β ∧
          HasDerivAt (fun b => (mZero K K' b ν).2.2.1) z' β ∧
          HasDerivAt (fun b => mMu K ν (mZero K K' b ν).2.2.2.1 (mZero K K' b ν).2.2.1) μ' β ∧
          lamS < 0 ∧ |lamS| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φS = (lamS : ℂ) • (φS : H₀) ∧
          ‖(φS : H₀)‖ = 1 ∧ star (φS : H₀) = φS ∧
          0 < lamA ∧ |lamA| ≤ 1 ∧
          coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
            (Pr.Rm (ν := ν) (by linarith)) φA = (lamA : ℂ) • (φA : H₀) ∧
          ouRep ha (φA : H₀).1 0 = 1 ∧ star (φA : H₀) = φA ∧
          ψS (φS : H₀) = 1 ∧ ψS (φA : H₀) = 0 ∧ (∀ g, ψS (star g) = conj (ψS g)) ∧
          ψA (φS : H₀) = 0 ∧ ψA (φA : H₀) = 1 ∧ (∀ g, ψA (star g) = conj (ψA g)) ∧
          1 ≤ x_g ∧ x_g ≤ 3 / 2 ∧
          -- Weak differentiated column `W_s` and complementary derivative `M_s = Q W_s`:
          (∀ (lamDotS : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotS| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : H₀) = W →
            (lamS : ℂ) • (W : H₀) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotS wD rD φS →
            ‖(W : H₀)‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_g * Real.log Ps →
              ‖ouRep ha (W : H₀).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : H₀).2 (xof Ps innerC0 η)‖ ≤ C_W * (a + 1) ^ k_W) →
            let M : (ouDomain ha).prod (ouDomain ha) := W - (ψS (W : H₀)) • φS - (ψA (W : H₀)) • φA
            ψS (M : H₀) = 0 ∧ ψA (M : H₀) = 0 ∧ star (M : H₀) = M ∧
            preparedNorm Ps H J K_g (dilPair ha W)
                (fun x => (x : ℂ) * ouRepD ha (W : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (W : H₀).2 x) +
              preparedNorm Ps H J K_g (dilPair ha M)
                (fun x => (x : ℂ) * ouRepD ha (M : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (M : H₀).2 x) ≤
              C_pr * (a + 1) ^ k_pr * Ps ∧
            R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha W) ∧
            R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha M) ∧
            ‖(M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr ∧
            (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
              ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ C_pr * (a + 1) ^ k_pr) ∧
            R10.stripSup ha Ps K_strip (M : H₀) ≤ C_pr * (a + 1) ^ k_pr ∧
            ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr / Pstar a ∧
            ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr / Ps ∧
            (∀ x ≥ x_g,
              ‖ouRep ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤
                C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
              ‖ouRep ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ∧
              ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x))) ∧
          -- Amplitude differentiated column `W_amp` and complementary derivative `M_amp = Q W_amp`:
          (∀ (lamDotA : ℝ) (W : (ouDomain ha).prod (ouDomain ha)),
            |lamDotA| ≤ C_ld * (a + 1) ^ k_ld / Ps →
            star (W : H₀) = W →
            (lamA : ℂ) • (W : H₀) -
              coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith))
                (Pr.Rm (ν := ν) (by linarith)) W =
              forcingVec ha Pr ν aDot μDot lamDotA wD rD φA →
            ‖(W : H₀)‖ ≤ C_W * (a + 1) ^ k_W →
            (∀ η : ℝ, |η| ≤ K_g * Real.log Ps →
              ‖ouRep ha (W : H₀).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (W : H₀).2 (xof Ps innerC0 η)‖ ≤ C_W * (a + 1) ^ k_W) →
            let M : (ouDomain ha).prod (ouDomain ha) := W - (ψS (W : H₀)) • φS - (ψA (W : H₀)) • φA
            ψS (M : H₀) = 0 ∧ ψA (M : H₀) = 0 ∧ star (M : H₀) = M ∧
            preparedNorm Ps H J K_g (dilPair ha W)
                (fun x => (x : ℂ) * ouRepD ha (W : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (W : H₀).2 x) +
              preparedNorm Ps H J K_g (dilPair ha M)
                (fun x => (x : ℂ) * ouRepD ha (M : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (M : H₀).2 x) ≤
              C_pr * (a + 1) ^ k_pr * Ps ∧
            R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha W) ∧
            R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_pr * Ps) (dilPair ha M) ∧
            ‖(M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr ∧
            (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
              ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ +
              ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ C_pr * (a + 1) ^ k_pr) ∧
            R10.stripSup ha Ps K_strip (M : H₀) ≤ C_pr * (a + 1) ^ k_pr ∧
            ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr / Pstar a ∧
            ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_pr / Ps ∧
            (∀ x ≥ x_g,
              ‖ouRep ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤
                C_pr * (a + 1) ^ k_pr * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
              ‖ouRep ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * (1 + x) ∧
              ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_pr * Ps ^ (-1 : ℝ) * (1 + x))) := by
  have hν0 : 0 < ν := by linarith only [hν1]
  have h1mν : 0 < 1 - ν := by linarith only [hν2]
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  let H₂ : ℝ := max (H + 5) 9
  let H₁ : ℝ := H₂ + 3
  have hH1_pos : 0 < H₁ := by
    have : (9 : ℝ) ≤ H₂ := le_max_right _ _
    simp only [H₁]; linarith only [this]
  -- Gather all upstream constructed-family theorems
  obtain ⟨K_s, _, C_F, C_hot, C_cold, C_str, C_h, N_mode, N_D, _, KN, Cq,
      hKs_strip, hKs100, _, _, hCF0, hChot0, hCcold0, hCstr0, hCh0, hNmode0, hND0, _, hKN0, hCq0,
      β_for, hfor⟩ :=
    centralenvv4_forcing_family hF hν1 hν2 hN₀ hr0 hr hK_strip hH1_pos hCld0
  obtain ⟨_, C_left, k_left, _, hCleft0, β_left, hleft⟩ :=
    centralgraphv4_left_family hF hν1 hν2 hN₀ (A := 1) one_pos
  obtain ⟨β_pk, hpk⟩ :=
    pocketv4_two_family hF hν1 hν2 hN₀ (ρ := 1 / 32) (by norm_num) le_rfl (ε := 1 / 2) (by norm_num)
  obtain ⟨_, _, hhc_all⟩ := highv4_coefficients_family hF hω hωs hd₀ (M := 10) (by norm_num)
  obtain ⟨β_hc, hhc⟩ := hhc_all (1 / 2) (by norm_num)
  obtain ⟨β_asm, hasm_all⟩ := ProfileC1.assemblev3_theorem hF
  obtain ⟨_, _, _, _, _, _, _, hasm⟩ := hasm_all ν hνI
  obtain ⟨C_an, hCan0, β_hyp, hhyp⟩ := profile_hyp_H hF (M := 100) (by norm_num)
  obtain ⟨β_vel, hvel⟩ := fixedCut_sharp hF
  obtain ⟨β_core, hcore⟩ := core_facts hF
  obtain ⟨β_Z, hZ⟩ := mZero_spec hF
  -- Fixed hot cut `K_g` and opaque polynomial constants
  let K_g : ℝ := max (max K_strip (K_s + 200 * (H₂ + 7))) (50 * (H₂ + 11))
  have hKg_strip : K_strip ≤ K_g := le_trans (le_max_left _ _) (le_max_left _ _)
  have hKg_s : K_s + 200 * (H₂ + 7) ≤ K_g := le_trans (le_max_right _ _) (le_max_left _ _)
  have hKg_50 : 50 * (H₂ + 11) ≤ K_g := le_max_right _ _
  have hKs_le_Kg : K_s ≤ K_g := by
    have : (9 : ℝ) ≤ H₂ := le_max_right _ _
    linarith only [hKg_s, this]
  have hKg100 : 100 ≤ K_g := le_trans hKs100 hKs_le_Kg
  obtain ⟨C_lam, hClam_eq⟩ : ∃ c : ℝ, c = max (2 / (1 - ν)) (12 * N₀) := ⟨_, rfl⟩
  have hClam0 : 0 ≤ C_lam := by rw [hClam_eq]; exact le_trans (div_nonneg (by norm_num) h1mν.le) (le_max_left _ _)
  let k_F : ℕ := max k_ld 27 + 2
  let k_hot : ℕ := max k_ld 4 + 22
  let k_H : ℕ := 2 * max (max k_W k_F) k_hot + 8
  obtain ⟨C_H, hCH_eq⟩ : ∃ c : ℝ, c = 10 ^ 19 * (C_W + C_F + C_hot + 1) ^ 2 * (C_lam + 1) := ⟨_, rfl⟩
  have hCH0 : 0 ≤ C_H := by
    rw [hCH_eq]; exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith only [hClam0])
  obtain ⟨M_φ, hMφ_eq⟩ : ∃ c : ℝ, c = max KN 1 := ⟨_, rfl⟩
  have hMφ0 : 0 ≤ M_φ := by rw [hMφ_eq]; exact le_trans zero_le_one (le_max_right _ _)
  obtain ⟨M_dil, hMdil_eq⟩ : ∃ c : ℝ, c = 2 * N_D + 2 * C_h + 1 := ⟨_, rfl⟩
  have hMdil0 : 0 ≤ M_dil := by rw [hMdil_eq]; linarith only [hND0, hCh0]
  let k_m : ℕ := max (max k_W k_H) (max (k_ld + 2 + 24 + 41) 24)
  obtain ⟨B, hB_eq⟩ : ∃ c : ℝ, c =
      C_W + C_H + C_cold + C_str + C_hot + C_h + N_mode + M_φ + M_dil + C_ld + K_g + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB_eq]; linarith only [hCW0, hCH0, hCcold0, hCstr0, hChot0, hCh0, hNmode0, hMφ0, hMdil0, hCld0, hKg100]
  obtain ⟨C_sp, hCsp_eq⟩ : ∃ c : ℝ, c = 10 ^ 13 * B ^ 2 := ⟨_, rfl⟩
  let k_sp : ℕ := k_m + 6
  have hCsp0 : 0 ≤ C_sp := by rw [hCsp_eq]; exact mul_nonneg (by norm_num) (sq_nonneg B)
  obtain ⟨K_ω, hKω_eq⟩ : ∃ c : ℝ, c = |∫ η, ω η * deriv innerTheta η|⁻¹ * ∫ η, |ω η| := ⟨_, rfl⟩
  have hKω0 : 0 ≤ K_ω := by
    rw [hKω_eq]; exact mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (integral_nonneg fun _ => abs_nonneg _)
  -- Opaque combined constants for `comp_mode_transfer_at`
  obtain ⟨C_φv, hCφv_eq⟩ : ∃ c : ℝ, c = M_φ + N_mode + 3 * C_h + 1 := ⟨_, rfl⟩
  have hCφv0 : 0 ≤ C_φv := by rw [hCφv_eq]; linarith only [hMφ0, hNmode0, hCh0]
  obtain ⟨C_φc, hCφc_eq⟩ : ∃ c : ℝ, c = 6000 * (2 * C_φv + 500 * (K_g + 100) * C_φv + 1) := ⟨_, rfl⟩
  have hCφc0 : 0 ≤ C_φc := by
    rw [hCφc_eq]; exact mul_nonneg (by norm_num) (by linarith only [hCφv0, mul_nonneg (by linarith only [hKg100] : 0 ≤ 500 * (K_g + 100)) hCφv0])
  obtain ⟨C_φh, hCφh_eq⟩ : ∃ c : ℝ, c = 2 * C_h * (C_lam + 1) := ⟨_, rfl⟩
  have hCφh0 : 0 ≤ C_φh := by rw [hCφh_eq]; exact mul_nonneg (mul_nonneg zero_le_two hCh0) (by linarith only [hClam0])
  obtain ⟨C_top, hCtop_eq⟩ : ∃ c : ℝ, c =
      max (C_W + 2 * C_left * C_W * C_φv)
        (max (C_sp + 2 * C_left * C_W * M_dil)
          (max (C_sp + 2 * C_left * C_W * C_φc) (C_H + 2 * C_left * C_W * C_φh))) := ⟨_, rfl⟩
  have hCtop0 : 0 ≤ C_top := by
    rw [hCtop_eq]
    exact le_trans (add_nonneg hCW0 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCleft0) hCW0) hCφv0)) (le_max_left _ _)
  obtain ⟨k_top, hktop_eq⟩ : ∃ k : ℕ, k = max (max k_sp k_H) (k_left + k_W + 26) := ⟨_, rfl⟩
  obtain ⟨C_pr, hCpr_eq⟩ : ∃ c : ℝ, c = (9 * K_ω + 6) * C_top := ⟨_, rfl⟩
  have hCpr0 : 0 ≤ C_pr := by rw [hCpr_eq]; exact mul_nonneg (by linarith only [hKω0]) hCtop0
  -- Large-`a` thresholds
  obtain ⟨A_all, _, hA_all⟩ := spatial_scale_thresholds
    (K_s := K_s) (K_h := K_g) (Cq := Cq)
    (C_aux := 40 * (10 ^ 18 * (C_W + C_F + C_hot + 1) ^ 2))
    (k_aux := 2 * max (max k_W k_F) k_hot + 4) (H := H)
    hKs100 hKg100 hCq0 (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
  obtain ⟨A_ext, hA_ext⟩ := eventually_atTop.mp (show ∀ᶠ a : ℝ in atTop,
      1000 ≤ Real.exp (a / 3) ∧
      12 * Cq * a ^ 6 ≤ Real.exp (a / 3) ∧
      2 * 10 ^ 32 * a ^ 3 ≤ Real.exp (a / 2) ∧
      72 * a ^ 2 * Real.exp (-(a / 2 * (1 / ν - 1))) < 2 * a * N₀ ∧
      (K_strip + 3) * (a + 1) ≤ Real.exp (a / 3) by
    have hδ : 0 < 1 / ν - 1 := by rw [sub_pos, one_lt_div hν0]; exact hν2
    have hN₀_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
    have he1 : Tendsto (fun a : ℝ => Real.exp (a / 3)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 3))
    have hp6 := eventually_poly_le_exp (12 * Cq) (1 / 3) 6 (by norm_num)
    have hp3 := eventually_poly_le_exp (2 * 10 ^ 32 : ℝ) (1 / 2) 3 (by norm_num)
    have hp1 := eventually_poly_le_exp (K_strip + 3) (1 / 3) 1 (by norm_num)
    have hmu := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 : ℝ) ((1 / ν - 1) / 2)
      (div_pos hδ two_pos)).eventually (gt_mem_nhds (div_pos (mul_pos two_pos hN₀_pos) (by norm_num : (0 : ℝ) < 72)))
    filter_upwards [eventually_ge_atTop (1 : ℝ), he1.eventually (eventually_ge_atTop 1000),
      hp6, hp3, hp1, hmu] with a ha1 h1000 h6 h3 h1 hm
    refine ⟨h1000, ?_, ?_, ?_, ?_⟩
    · have ha6 : a ^ 6 ≤ (a + 1) ^ 6 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only) 6
      have hrew : (1 / 3 : ℝ) * a = a / 3 := by ring
      rw [hrew] at h6
      exact (mul_le_mul_of_nonneg_left ha6 (mul_nonneg (by norm_num) hCq0.le)).trans h6
    · have ha3 : a ^ 3 ≤ (a + 1) ^ 3 := pow_le_pow_left₀ (by linarith only [ha1]) (by linarith only) 3
      have hrew : (1 / 2 : ℝ) * a = a / 2 := by ring
      rw [hrew] at h3
      exact (mul_le_mul_of_nonneg_left ha3 (by norm_num)).trans h3
    · have ha0 : 0 < a := by linarith only [ha1]
      have heq : -(a / 2 * (1 / ν - 1)) = -((1 / ν - 1) / 2) * a := by ring
      rw [heq]
      have hmul := mul_lt_mul_of_pos_left hm (mul_pos (by norm_num : (0 : ℝ) < 72) ha0)
      rw [Real.rpow_one] at hmul
      have hl : 72 * a * (a * Real.exp (-((1 / ν - 1) / 2) * a)) = 72 * a ^ 2 * Real.exp (-((1 / ν - 1) / 2) * a) := by ring
      have hr' : 72 * a * (2 * N₀ / 72) = 2 * a * N₀ := by ring
      linarith only [hmul, hl, hr']
    · have hrew : (1 / 3 : ℝ) * a = a / 3 := by ring
      rw [hrew, pow_one] at h1; exact h1)
  let A_need : ℝ := max A_all A_ext
  let β_lo : ℝ := max (max (max β_for β_left) (max β_pk β_hc))
    (max (max β_asm β_hyp) (max (max β_vel β_core) (max β_Z (Real.exp A_need + 2))))
  refine ⟨K_g, C_pr, k_top, hKg_strip, hKg100, hCpr0, β_lo + 1, fun β hβ => ?_⟩
  have hβ_ge : β_lo ≤ β := by linarith only [hβ]
  have hβ1 : max (max β_for β_left) (max β_pk β_hc) ≤ β := (le_max_left _ _).trans hβ_ge
  have hβ2 : max (max β_asm β_hyp) (max (max β_vel β_core) (max β_Z (Real.exp A_need + 2))) ≤ β :=
    (le_max_right _ _).trans hβ_ge
  have hβ_for : β_for ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_left : β_left ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ1
  have hβ_pk : β_pk ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_hc : β_hc ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ1
  have hβ_asm : β_asm ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_hyp : β_hyp ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ2
  have hβ_vel : β_vel ≤ β := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_core : β_core ≤ β := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_Z : β_Z ≤ β := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2
  have hβ_exp : Real.exp A_need + 2 ≤ β := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hβ2
  -- Unpack all upstream theorems at `β`
  obtain ⟨ha, Pr, _R, Ps, lamS, lamA, a', z', μ', φS, φA, _,
      hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, hDir,
      ha_d, hz_d, hμ_d, haDot_bd, hμDot_bd,
      hlamS_neg, hlamS_le1, hlamS_asymp, hφS_eig, hφS_norm, hφS_star,
      _, hlamA_le1, hlamA_rad, hrad_le, hφA_eig, hφA0, hφA_hi, hφA_star, _, _,
      hφS_m, hφA_m, hS_h4, hA_h4, hS_dil, hA_dil, hforS, hforA⟩ := hfor β hβ_for
  obtain ⟨_, Pr_l, _, lamS_l, lamA_l, φS_l, φA_l, ψS_l, ψA_l, _, _, _, _, _, _, _, _,
      D_S_l, hlamS_l_neg, hlamS_l_le1, D_A_l, hlamA_l_pos, hlamA_l_3μ, _, _, _, _, _, _, _, _, _, _,
      hψSl_n, hψAl_n⟩ := hleft β hβ_left
  obtain ⟨_, P_pk, R_pk, _, lamS_pk, lamA_pk, hPE_pk, hPμ_pk, hPF_pk, _, _, HR_pk,
      _, _, _, hSs_pk, hranks_pk, hdistS_pk, _, _, habsA_pk, _, hSa_pk, hranka_pk, honlyA_pk,
      _, _, _, honly_both_pk⟩ := hpk β hβ_pk
  obtain ⟨_, _, hpin_pos_hc, _, hpin_den_hc, _, _, _, _⟩ := hhc β hβ_hc ν hνI
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _,
      ⟨ξm, hξm0, hmaxm, _, _, hP_rat_poly, _, _, _, _, _, _⟩, _⟩ := hasm β hβ_asm
  obtain ⟨hy_box, hy_Gt⟩ := hZ β hβ_Z ν hνI
  obtain ⟨ξm₂, hξm₂0, hmax₂, hH1_an, hH2_an, _, _⟩ := hhyp β hβ_hyp ν hνI _ hy_box hy_Gt
  obtain ⟨_, _, _, _, _, _, hμ_pos, hlogβ_le_a, _, _, _⟩ := hvel β hβ_vel ν hνI
  obtain ⟨-, _, -, -, -, -, _, hμ_up_core, -⟩ := hcore β hβ_core ν hνI
  let a : ℝ := (mZero K K' β ν).2.2.2.1
  let H₀ := Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)
  let L₀ := coupledLin ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hPs0 : 0 < Ps := by linarith only [hPs100]
  have hPs1 : 1 ≤ Ps := by linarith only [hPs100]
  have hT1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha800]
  have hT0 : 0 < a + 1 := by linarith only [ha800]
  have ha1 : (1 : ℝ) ≤ a := by linarith only [ha800]
  have ha_ge_need : A_need ≤ a :=
    ((Real.le_log_iff_exp_le (by linarith only [Real.exp_pos A_need, hβ_exp])).mpr (by linarith only [hβ_exp])).trans hlogβ_le_a
  have ha_ge_all : A_all ≤ a := (le_max_left _ _).trans ha_ge_need
  have ha_ge_ext : A_ext ≤ a := (le_max_right _ _).trans ha_ge_need
  obtain ⟨hP_drift, hP_aT, hP_xc_half, hP_xc_1, hP_s1, hP_xh1, hP_xh32, hP_gap, hP_exp3, hP_aux,
      hCq_strip, hCq_cold⟩ := hA_all a ha_ge_all Ps hDir.hPa.1 hDir.hPa.2
  obtain ⟨hE1000, hCq_a6, hPst_poly, hmu_ra, hKstrip_exp⟩ := hA_ext a ha_ge_ext
  have hlogPs_le : Real.log Ps ≤ a + 1 :=
    ((Real.log_le_iff_le_exp hPs0).mpr hDir.hPa.2).trans (by linarith only)
  have hE_pos : ∀ x ≥ 0, 0 < Pr.E x := fun x hx => by
    rw [hPE]; unfold profE; rw [max_eq_left hx]; exact Real.exp_pos _
  have hμ0 : 0 < Pr.μ := by rw [hPμ]; exact hμ_pos
  have hμ1 : Pr.μ ≤ 1 := by
    have h1 := hDir.hμ.2
    have hνi : 1 ≤ 1 / ν := by rw [le_div_iff₀ hν0]; linarith only [hν2]
    have hP_le : Ps ^ (-(1 / ν)) ≤ Ps⁻¹ := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hνi])
    have h3 : 10 ^ 5 * a ^ 6 ≤ Ps := by
      have h14 := Real.pow_div_factorial_le_exp (a / 3) (by linarith only [ha800]) 14
      have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by norm_num [Nat.factorial]
      rw [hf14] at h14
      have ha6 : (266 : ℝ) ^ 8 * (a / 3) ^ 6 ≤ (a / 3) ^ 14 := by
        have h8 := pow_le_pow_left₀ (by norm_num) (show (266 : ℝ) ≤ a / 3 by linarith only [ha800]) 8
        have he : (a / 3) ^ 14 = (a / 3) ^ 8 * (a / 3) ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right h8 (pow_nonneg (by linarith only [ha800]) 6)
      have hnum : 10 ^ 5 * a ^ 6 ≤ (266 : ℝ) ^ 8 * (a / 3) ^ 6 / 87178291200 := by
        have : (266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200) ≥ 10 ^ 5 := by norm_num
        have he : (266 : ℝ) ^ 8 * (a / 3) ^ 6 / 87178291200 = ((266 : ℝ) ^ 8 / (3 ^ 6 * 87178291200)) * a ^ 6 := by ring
        rw [he]; exact mul_le_mul_of_nonneg_right this (pow_nonneg ha.le 6)
      have hdiv := div_le_div_of_nonneg_right ha6 (by norm_num : (0 : ℝ) ≤ 87178291200)
      exact (show 10 ^ 5 * a ^ 6 ≤ Real.exp (a / 3) by linarith only [hnum, hdiv, h14]).trans hDir.hPa.1
    calc Pr.μ ≤ 10 ^ 5 * a ^ 6 * Ps⁻¹ := h1.trans (mul_le_mul_of_nonneg_left hP_le (mul_nonneg (by norm_num) (pow_nonneg ha.le 6)))
      _ ≤ Ps * Ps⁻¹ := mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr hPs0.le)
      _ = 1 := mul_inv_cancel₀ hPs0.ne'
  -- Scale alignment `Ps ≤ (9 / 2) * Pstar a` via `scale_align_Ps_Pan_at`
  have hPst0 : 0 < Pstar a :=
    lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr ha) (Real.exp_pos _)) (Pstar_bounds ha1).1
  have hPs_le_Pst : Ps ≤ 9 / 2 * Pstar a := by
    have hPan_eq : asmP K K' β ν (mZero K K' β ν) ξm = asmP K K' β ν (mZero K K' β ν) ξm₂ :=
      asmP_congr hξm0 hξm₂0 hmaxm hmax₂
    have hPan1000 : 1000 ≤ √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) := by
      change 1000 ≤ asmP K K' β ν (mZero K K' β ν) ξm
      rw [hPan_eq]; exact hE1000.trans hH1_an.1
    have hCq_sm : Cq * a ^ 6 / Ps ≤ 1 / 12 := by
      rw [div_le_iff₀ hPs0]
      have h1 : 12 * Cq * a ^ 6 ≤ Ps := hCq_a6.trans hDir.hPa.1
      linarith only [h1]
    have hEw : ∀ x ≥ 0, Pr.E x = Real.exp (asmW K K' β ν (mZero K K' β ν) x) := fun x hx => by
      rw [hPE]; unfold profE; rw [max_eq_left hx]
    have hH2' : ∀ η, |η| ≤ 100 * Real.log (√(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν)) →
        |Real.exp (asmW K K' β ν (mZero K K' β ν) (1 + (η - innerC0) / √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν))) /
            (ν * √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) ^ 2) - innerQ η| +
          |asmF K K' β ν (mZero K K' β ν) (1 + (η - innerC0) / √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν)) - innerTheta η| ≤
          C_an * a ^ 6 / √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) * (1 + |η|) := by
      intro η hη
      have h := hH2_an η (by rwa [← hPan_eq])
      rw [← hPan_eq] at h
      exact h
    obtain ⟨_, hPs_3Pan, _⟩ := scale_align_Ps_Pan_at hDir hCq0.le hCan0.le hξm0 hmaxm hEw hPan1000 hCq_sm hH2'
    change Ps ≤ 3 * √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) at hPs_3Pan
    have hPst_ge_exp : Real.exp (a / 2) ≤ Pstar a := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha1
      calc Real.exp (a / 2) = 1 * Real.exp (a / 2) := (one_mul _).symm
        _ ≤ Real.sqrt a * Real.exp (a / 2) := mul_le_mul_of_nonneg_right hsq1 (Real.exp_pos _).le
        _ ≤ Pstar a := (Pstar_bounds ha1).1
    have hrat_half : |√(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) / Pstar a - 1| ≤ 1 / 2 := by
      have h1 : 10 ^ 32 * a ^ 3 / Pstar a ≤ 1 / 2 := by
        rw [div_le_iff₀ hPst0]; linarith only [hPst_poly, hPst_ge_exp]
      exact hP_rat_poly.trans h1
    have hPan_32 : √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) ≤ 3 / 2 * Pstar a := by
      have h2 := (abs_le.mp hrat_half).2
      have h3 : √(2 * Real.exp (asmW K K' β ν (mZero K K' β ν) ξm) / ν) / Pstar a ≤ 3 / 2 := by linarith only [h2]
      exact (div_le_iff₀ hPst0).mp h3
    linarith only [hPs_3Pan, hPan_32]
  -- Align dual functionals `(ψS, ψA)` from `hleft` with `(φS, φA)` from `hfor`!
  obtain ⟨R₀, HR₀, hR₀d, _, _⟩ := coupled_resolvent ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0)
  have hL_congr : ∀ {P : CoupledProfile}, P.E = profE K K' β ν (mZero K K' β ν) →
      P.μ = mMu K ν a (mZero K K' β ν).2.2.1 →
      (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) →
      coupledLin ha hν1 hν2.le P.Vm P.Bm (P.Cm hν0) (P.Rm hν0) = L₀ := fun hPE' hPμ' hPF' =>
    LinearMap.ext fun w => coupledOp_eq_of_eq_EFmu ha hν1 hν2.le
      (hPE'.trans hPE.symm) (fun x => (hPF' x).trans (hPF x).symm) (hPμ'.trans hPμ.symm) w
  have hL_l := hL_congr D_S_l.hPE D_S_l.hPμ D_S_l.hPF
  have hL_pk := hL_congr hPE_pk hPμ_pk hPF_pk
  have HR_pk' : IsResolventOn L₀ (nonEig L₀) R_pk := by rwa [hL_pk] at HR_pk
  let c_s : ℂ := pocketZ0 a ν
  let r_s : ℝ := 1 / 4 * ‖pocketZ0 a ν‖
  let r_a : ℝ := 2 * a * N₀ / kumG (a / 2)
  have hzs_ne : pocketZ0 a ν ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; unfold pocketZ0 at hre
    simp only [Complex.ofReal_re, Complex.zero_re] at hre
    have h1 : 0 < 2 * a / kumG (a / 2) := div_pos (mul_pos two_pos ha) (kumG_pos (half_pos ha))
    have h2 : 0 < 1 + a ^ 2 / (2 * (1 - ν)) := by
      have : 0 < a ^ 2 / (2 * (1 - ν)) := div_pos (sq_pos_of_pos ha) (mul_pos two_pos h1mν)
      linarith only [this]
    nlinarith only [hre, h1, h2]
  have hr_s : 0 < r_s := mul_pos (by norm_num) (norm_pos_iff.mpr hzs_ne)
  have hN₀_pos : 0 < N₀ := by linarith only [hN₀, four_le_pocketN0]
  have hr_a : 0 < r_a := div_pos (mul_pos (mul_pos two_pos ha) hN₀_pos) (kumG_pos (half_pos ha))
  have hSs : sphere c_s r_s ⊆ nonEig L₀ := by rwa [hL_pk] at hSs_pk
  have hSa : sphere (0 : ℂ) r_a ⊆ nonEig L₀ := by rwa [hL_pk] at hSa_pk
  have hranks_R0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ c_s r_s : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk' hr_s.le hSs]; exact hranks_pk
  have hranka_R0 : Module.finrank ℂ (LinearMap.range (rieszP R₀ 0 r_a : H₀ →ₗ[ℂ] H₀)) = 1 := by
    rw [rieszP_congr_res HR₀ HR_pk' hr_a.le hSa]; exact hranka_pk
  have hlamA_l_lt_ra : |lamA_l| < r_a := by
    rw [abs_of_pos hlamA_l_pos]; show lamA_l < 2 * a * N₀ / kumG (a / 2)
    rw [lt_div_iff₀ (kumG_pos (half_pos ha))]
    have hμ_up : Pr_l.μ ≤ 12 * a * Real.sqrt a * Real.exp (-(a / (2 * ν))) := by
      rw [D_S_l.hPμ]; exact hμ_up_core
    have hsq_le : Real.sqrt a ≤ a :=
      le_of_pow_le_pow_left₀ two_ne_zero ha.le ((Real.sq_sqrt ha.le).trans_le (le_self_pow₀ ha1 two_ne_zero))
    have hkg : kumG (a / 2) ≤ 2 * Real.exp (a / 2) := KummerFrame.kumG_le_two_exp (half_pos ha).le
    have hexp_mul : Real.exp (-(a / (2 * ν))) * Real.exp (a / 2) = Real.exp (-(a / 2 * (1 / ν - 1))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hν0.ne']; ring
    have hμl0 : 0 < Pr_l.μ := by rw [D_S_l.hPμ]; exact hμ_pos
    calc lamA_l * kumG (a / 2)
        ≤ (3 * Pr_l.μ) * (2 * Real.exp (a / 2)) :=
          mul_le_mul hlamA_l_3μ hkg (kumG_pos (half_pos ha)).le (mul_nonneg (by norm_num) hμl0.le)
      _ ≤ (3 * (12 * a * a * Real.exp (-(a / (2 * ν))))) * (2 * Real.exp (a / 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hμ_up.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (by norm_num) ha.le)) (Real.exp_pos _).le))
            (by norm_num)) (mul_nonneg zero_le_two (Real.exp_pos _).le)
      _ = 72 * a ^ 2 * Real.exp (-(a / 2 * (1 / ν - 1))) := by rw [← hexp_mul]; ring
      _ < 2 * a * N₀ := hmu_ra
  have hlamA_l_eq_pk : lamA_l = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA_l (lamA_l : ℂ) (by
      intro h0; have h1 := D_A_l.hφ0; have h01 : (φA_l : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φA_l = _
          rw [hL_pk, ← hL_l]; exact D_A_l.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_l_lt_ra))
  have hlamA_eq_pk : lamA = lamA_pk :=
    Complex.ofReal_injective (honlyA_pk φA (lamA : ℂ) (by
      intro h0; have h1 := hφA0; have h01 : (φA : H₀).1 = 0 := congrArg Prod.fst h0
      rw [h01, ouRep_zero ha le_rfl] at h1; exact zero_ne_one h1)
      (by change coupledLin ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φA = _
          rw [hL_pk]; exact hφA_eig)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hlamA_rad))
  have hlamA_pos : 0 < lamA := by rw [hlamA_eq_pk, ← hlamA_l_eq_pk]; exact hlamA_l_pos
  have hlamS_l_eq_pk : lamS_l = lamS_pk := by
    have hor := honly_both_pk φS_l (lamS_l : ℂ) (by
      intro h0; have := D_S_l.hφn; rw [h0, norm_zero] at this; norm_num at this)
      (by change coupledLin ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φS_l = _
          rw [hL_pk, ← hL_l]; exact D_S_l.hφe)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_l_le1, ha800])
    rcases hor with hs | ha_eq
    · exact Complex.ofReal_injective hs
    · exfalso; have h1 := Complex.ofReal_injective ha_eq; linarith only [h1, hlamS_l_neg, hlamA_l_pos, hlamA_l_eq_pk]
  have hlamS_eq_pk : lamS = lamS_pk := by
    have hor := honly_both_pk φS (lamS : ℂ) (by
      intro h0; have := hφS_norm; rw [h0, norm_zero] at this; norm_num at this)
      (by change coupledLin ha hν1 hν2.le P_pk.Vm P_pk.Bm (P_pk.Cm hν0) (P_pk.Rm hν0) φS = _
          rw [hL_pk]; exact hφS_eig)
      (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith only [hlamS_le1, ha800])
    rcases hor with hs | ha_eq
    · exact Complex.ofReal_injective hs
    · exfalso; have h1 := Complex.ofReal_injective ha_eq; linarith only [h1, hlamS_neg, hlamA_pos, hlamA_eq_pk]
  have hlamS_in_s : (lamS : ℂ) ∈ ball c_s r_s := by rw [hlamS_eq_pk]; exact mem_ball.mpr hdistS_pk
  have hlamA_in_a : (lamA : ℂ) ∈ ball (0 : ℂ) r_a := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, hlamA_eq_pk]; exact habsA_pk
  have hPis_rank1 : ∀ g : H₀, rieszP R₀ c_s r_s g = ψS_l g • (φS_l : H₀) :=
    rieszP_rank_one_align HR₀ (hR₀d.continuousOn.mono hSs) hr_s hSs hranks_R0
      (by rw [← hlamS_l_eq_pk] at hlamS_eq_pk; rw [hlamS_eq_pk] at hlamS_in_s; exact hlamS_in_s)
      (by change L₀ φS_l = _; rw [← hL_l]; exact D_S_l.hφe)
      (fun w => by change ψS_l (L₀ w) = _; rw [← hL_l]; exact D_S_l.hψe w) D_S_l.hψ1
  have hPia_rank1 : ∀ g : H₀, rieszP R₀ 0 r_a g = ψA_l g • (φA_l : H₀) :=
    rieszP_rank_one_align HR₀ (hR₀d.continuousOn.mono hSa) hr_a hSa hranka_R0
      (by rw [← hlamA_l_eq_pk] at hlamA_eq_pk; rw [hlamA_eq_pk] at hlamA_in_a; exact hlamA_in_a)
      (by change L₀ φA_l = _; rw [← hL_l]; exact D_A_l.hφe)
      (fun w => by change ψA_l (L₀ w) = _; rw [← hL_l]; exact D_A_l.hψe w) D_A_l.hψ1
  -- Show `φA = φA_l` and `φS = ±φS_l` via `rieszP` rank-1!
  have hfix_eigen : ∀ {c : ℂ} {r lam : ℝ} {φ : (ouDomain ha).prod (ouDomain ha)},
      0 < r → sphere c r ⊆ nonEig L₀ → (lam : ℂ) ∈ ball c r →
      L₀ φ = (lam : ℂ) • (φ : H₀) → rieszP R₀ c r (φ : H₀) = (φ : H₀) := by
    intro c r lam φ hr hS hlam hφ
    have hne : ∀ z ∈ sphere c r, z - (lam : ℂ) ≠ 0 := fun z hz h0 => by
      rw [sub_eq_zero] at h0; subst h0; rw [mem_sphere] at hz; rw [mem_ball] at hlam; linarith only [hz, hlam]
    have hpt : EqOn (fun z => R₀ z (φ : H₀)) (fun z => (z - (lam : ℂ))⁻¹ • (φ : H₀)) (sphere c r) :=
      fun z hz => (eq_inv_smul_iff₀ (hne z hz)).mpr (HR₀.apply_eigen (hS hz) φ hφ)
    have hRc := hR₀d.continuousOn.mono hS
    have hev : (∮ z in C(c, r), R₀ z) (φ : H₀) = ∮ z in C(c, r), R₀ z (φ : H₀) :=
      (clm_circleIntegral (ContinuousLinearMap.apply ℂ H₀ (φ : H₀)) (hRc.circleIntegrable hr.le)).symm
    unfold rieszP cInt; simp only [smul_apply, one_smul]
    rw [hev, circleIntegral.integral_congr hr.le hpt, circleIntegral.integral_smul_const,
      circleIntegral_sub_inv_in (mem_ball.mp hlam), smul_smul, inv_mul_cancel₀ two_pi_I_ne, one_smul]
  have hφA_eq_l : (φA : H₀) = φA_l := by
    have hfix := hfix_eigen hr_a hSa hlamA_in_a hφA_eig
    have hsm : (φA : H₀) = ψA_l (φA : H₀) • (φA_l : H₀) := hfix.symm.trans (hPia_rank1 _)
    have hfm1 : (φA : H₀).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨(φA : H₀).1, (Submodule.mem_prod.mp φA.2).1⟩
    have hfm1_l : (φA_l : H₀).1 ∈ formDomain ha := mem_formDomain_of_ouDomain ha ⟨(φA_l : H₀).1, (Submodule.mem_prod.mp φA_l.2).1⟩
    have hev0 : ouRep ha (φA : H₀).1 0 = ψA_l (φA : H₀) * ouRep ha (φA_l : H₀).1 0 := by
      have h1 : (φA : H₀).1 = ψA_l (φA : H₀) • (φA_l : H₀).1 := congrArg Prod.fst hsm
      rw [h1]; exact ouRep_smul_of_mem ha (ψA_l (φA : H₀)) hfm1_l (h1 ▸ hfm1) le_rfl
    rw [hφA0, D_A_l.hφ0, mul_one] at hev0
    rw [hsm, ← hev0, one_smul]
  have hφS_sign : (φS : H₀) = φS_l ∨ (φS : H₀) = -(φS_l : H₀) := by
    have hfix := hfix_eigen hr_s hSs hlamS_in_s hφS_eig
    have hsm : (φS : H₀) = ψS_l (φS : H₀) • (φS_l : H₀) := hfix.symm.trans (hPis_rank1 _)
    have hst : conj (ψS_l (φS : H₀)) = ψS_l (φS : H₀) :=
      (D_S_l.hreal (φS : H₀)).symm.trans (congrArg ψS_l hφS_star)
    have hre : ψS_l (φS : H₀) = ((ψS_l (φS : H₀)).re : ℂ) := (Complex.conj_eq_iff_re.mp hst).symm
    have habs : |(ψS_l (φS : H₀)).re| = 1 := by
      have h1 := congrArg norm hsm
      rw [hφS_norm, norm_smul, D_S_l.hφn, mul_one, hre, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases eq_or_eq_neg_of_abs_eq habs with hp | hn
    · left; rw [hsm, hre, hp, Complex.ofReal_one, one_smul]
    · right; rw [hsm, hre, hn, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul]
  -- Pick sign-aligned `ψS := ±ψS_l` and `ψA := ψA_l`
  have hψS_ex : ∃ ψS : H₀ →L[ℂ] ℂ, ψS (φS : H₀) = 1 ∧ ψS (φA : H₀) = 0 ∧
      (∀ g, ψS (star g) = conj (ψS g)) ∧ ‖ψS‖ ≤ C_left * (a + 1) ^ k_left := by
    have hψSl_A : ψS_l (φA : H₀) = 0 := by
      have h1 := D_S_l.hψe φA
      change ψS_l (coupledLin ha hν1 hν2.le Pr_l.Vm Pr_l.Bm (Pr_l.Cm hν0) (Pr_l.Rm hν0) φA) = _ at h1
      rw [hL_l] at h1; change ψS_l (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φA) = _ at h1
      rw [hφA_eig, map_smul, smul_eq_mul] at h1
      have hne : (lamA : ℂ) - (lamS_l : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamA_pos, hlamS_l_neg]))
      exact (mul_eq_zero.mp (show ((lamA : ℂ) - (lamS_l : ℂ)) * ψS_l (φA : H₀) = 0 by linear_combination h1)).resolve_left hne
    rcases hφS_sign with hpos | hneg
    · exact ⟨ψS_l, by rw [hpos]; exact D_S_l.hψ1, hψSl_A, D_S_l.hreal, hψSl_n⟩
    · refine ⟨-ψS_l, ?_, ?_, ?_, by rw [norm_neg]; exact hψSl_n⟩
      · simp only [neg_apply, hneg, map_neg, D_S_l.hψ1, neg_neg]
      · simp only [neg_apply, hψSl_A, neg_zero]
      · intro g; simp only [neg_apply, D_S_l.hreal, map_neg]
  obtain ⟨ψS, hψS_S, hψS_A, hψS_real, hψS_n⟩ := hψS_ex
  let ψA : H₀ →L[ℂ] ℂ := ψA_l
  have hψA_A : ψA (φA : H₀) = 1 := by simp only [ψA, hφA_eq_l, D_A_l.hψ1]
  have hψA_S : ψA (φS : H₀) = 0 := by
    have h1 := D_A_l.hψe φS
    change ψA_l (coupledLin ha hν1 hν2.le Pr_l.Vm Pr_l.Bm (Pr_l.Cm hν0) (Pr_l.Rm hν0) φS) = _ at h1
    rw [hL_l] at h1; change ψA_l (coupledOp ha hν1 hν2.le Pr.Vm Pr.Bm (Pr.Cm hν0) (Pr.Rm hν0) φS) = _ at h1
    rw [hφS_eig, map_smul, smul_eq_mul] at h1
    have hne : (lamS : ℂ) - (lamA_l : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (by linarith only [hlamS_neg, hlamA_l_pos]))
    exact (mul_eq_zero.mp (show ((lamS : ℂ) - (lamA_l : ℂ)) * ψA_l (φS : H₀) = 0 by linear_combination h1)).resolve_left hne
  have hψA_real : ∀ g, ψA (star g) = conj (ψA g) := D_A_l.hreal
  have hψA_n : ‖ψA‖ ≤ C_left * (a + 1) ^ k_left := hψAl_n
  -- Eigenvalue bounds `|lamS|, |lamA| ≤ C_lam (a + 1)^4 / Ps`
  have hlamS_P : |lamS| ≤ C_lam * (a + 1) ^ 4 / Ps := by
    have h1 := (abs_le.mp hlamS_asymp).1
    have h2 : |lamS| * ((1 - ν) * Ps / a ^ 4) ≤ 3 / 2 := by rw [abs_of_neg hlamS_neg]; linarith only [h1]
    have hpos : 0 < (1 - ν) * Ps / a ^ 4 := div_pos (mul_pos h1mν hPs0) (pow_pos ha 4)
    have h4 := (le_div_iff₀ hpos).mpr h2
    have h5 : (3 / 2) / ((1 - ν) * Ps / a ^ 4) = (3 / 2) / (1 - ν) * a ^ 4 / Ps := by
      field_simp [h1mν.ne', hPs0.ne', ha.ne']
    rw [h5] at h4
    have h3 : |lamS| ≤ 2 / (1 - ν) * a ^ 4 / Ps :=
      h4.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by norm_num) h1mν.le) (pow_nonneg ha.le 4)) hPs0.le)
    exact h3.trans (div_le_div_of_nonneg_right
      (mul_le_mul (by rw [hClam_eq]; exact le_max_left _ _) (pow_le_pow_left₀ ha.le (by linarith only) 4)
        (pow_nonneg ha.le 4) hClam0) hPs0.le)
  have hlamA_P : |lamA| ≤ C_lam * (a + 1) ^ 4 / Ps := by
    have h1 : |lamA| ≤ 12 * N₀ * a ^ 2 / Ps := hlamA_rad.le.trans hrad_le
    have ha24 : a ^ 2 ≤ (a + 1) ^ 4 :=
      (pow_le_pow_left₀ ha.le (by linarith only) 2).trans (pow_le_pow_right₀ hT1 (by norm_num))
    exact h1.trans (div_le_div_of_nonneg_right
      (mul_le_mul (by rw [hClam_eq]; exact le_max_right _ _) ha24 (sq_nonneg _) hClam0) hPs0.le)
  -- Norm, strip, dilation, compact-dilation, and hot envelopes for `φS` and `φA`
  have hφS_n : ‖(φS : H₀)‖ ≤ M_φ * (a + 1) ^ 2 := by
    rw [hφS_norm, hMφ_eq]; exact one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_pow₀ hT1)
  have hφA_n : ‖(φA : H₀)‖ ≤ M_φ * (a + 1) ^ 2 :=
    hφA_hi.trans (mul_le_mul_of_nonneg_right (by rw [hMφ_eq]; exact le_max_left _ _) (sq_nonneg _))
  have hH_le_H15 : H ≤ H₁ + 5 := by
    have : H + 5 ≤ H₂ := le_max_left _ _
    simp only [H₁]; linarith only [this]
  have hP_H15_H : Ps ^ (-(H₁ + 5)) ≤ Ps ^ (-H) :=
    Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH_le_H15])
  have hP_H_neg1 : Ps ^ (-H) ≤ Ps ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hPs1 (by linarith only [hH6])
  have hφ_h4_H : ∀ {lam : ℝ} {φ : (ouDomain ha).prod (ouDomain ha)},
      (∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
        ‖ouRep ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H₁ + 5)) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-(H₁ + 5)) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-(H₁ + 5))) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
        ‖ouRep ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ)) := by
    intro lam φ hh x hx
    have h1 := hh x hx
    have hx0 : 0 ≤ x := by linarith only [hP_s1, hx]
    have h1x0 : 0 ≤ 1 + x := by linarith only [hx0]
    refine ⟨h1.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) (Real.rpow_nonneg h1x0 _)),
      h1.2.1,
      h1.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_H15_H (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) (Real.rpow_nonneg h1x0 _)),
      h1.2.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hP_H15_H]) (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) (Real.rpow_nonneg h1x0 _))⟩
  have hS_h4' := hφ_h4_H hS_h4
  have hA_h4' := hφ_h4_H hA_h4
  have hfh_hot := directHyp_f_hot_le ha ha800 hν1 hν2 hDir hPs100 hμ0 hμ1 hKg100 hKg_50 hP_xh1 hP_xh32
  have hS_comp_raw := eigenmode_compact_dil_at Pr ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos
    hPs100 hKs100 hKs_le_Kg hH6 hμ0 hμ1 hlamS_le1 hMφ0 hNmode0 hCh0
    hP_drift hP_aT hP_xc_half hP_xc_1 hP_xh1 hP_xh32 hP_gap hlogPs_le hCq_strip hCq_cold hfh_hot
    φS hφS_eig hφS_star hφS_n hφS_m hS_h4'
  have hA_comp_raw := eigenmode_compact_dil_at Pr ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos
    hPs100 hKs100 hKs_le_Kg hH6 hμ0 hμ1 hlamA_le1 hMφ0 hNmode0 hCh0
    hP_drift hP_aT hP_xc_half hP_xc_1 hP_xh1 hP_xh32 hP_gap hlogPs_le hCq_strip hCq_cold hfh_hot
    φA hφA_eig hφA_star hφA_n hφA_m hA_h4'
  have hcomp_pack : 6000 * (a + 1) ^ 2 *
      ((M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22 +
        500 * (K_g + 100) * (a + 1) ^ 2 * ((M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22) +
        (M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22 + 1) ≤ C_φc * (a + 1) ^ 26 := by
    have h1_24 : (1 : ℝ) ≤ (a + 1) ^ 24 := one_le_pow₀ hT1
    have hp22 : (a + 1) ^ 22 ≤ (a + 1) ^ 24 := pow_le_pow_right₀ hT1 (by norm_num)
    have hinner : (M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22 +
        500 * (K_g + 100) * (a + 1) ^ 2 * ((M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22) +
        (M_φ + N_mode + 3 * C_h + 1) * (a + 1) ^ 22 + 1 ≤
        (2 * C_φv + 500 * (K_g + 100) * C_φv + 1) * (a + 1) ^ 24 := by
      have he1 : (a + 1) ^ 2 * (a + 1) ^ 22 = (a + 1) ^ 24 := by rw [← pow_add]
      have h2 := mul_le_mul_of_nonneg_left hp22 hCφv0
      rw [← hCφv_eq]
      have hrew : 500 * (K_g + 100) * (a + 1) ^ 2 * (C_φv * (a + 1) ^ 22) =
          500 * (K_g + 100) * C_φv * (a + 1) ^ 24 := by rw [← he1]; ring
      rw [hrew]; linarith only [h2, h1_24]
    have h26 : (a + 1) ^ 2 * (a + 1) ^ 24 = (a + 1) ^ 26 := by rw [← pow_add]
    calc _ ≤ 6000 * (a + 1) ^ 2 * ((2 * C_φv + 500 * (K_g + 100) * C_φv + 1) * (a + 1) ^ 24) :=
          mul_le_mul_of_nonneg_left hinner (mul_nonneg (by norm_num) (sq_nonneg _))
      _ = C_φc * ((a + 1) ^ 2 * (a + 1) ^ 24) := by rw [hCφc_eq]; ring
      _ = C_φc * (a + 1) ^ 26 := by rw [h26]
  have hφ_hot_pack : ∀ {lam : ℝ} {φ : (ouDomain ha).prod (ouDomain ha)},
      |lam| ≤ C_lam * (a + 1) ^ 4 / Ps →
      (∀ x ≥ xof Ps innerC0 (K_s * Real.log Ps),
        ‖ouRep ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      ∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
        ‖ouRep ha (φ : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (φ : H₀).1 x‖ ≤
          C_φh * (a + 1) ^ 26 * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha (φ : H₀).2 x‖ ≤ C_φh * (a + 1) ^ 26 * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha (φ : H₀).2 x‖ ≤ C_φh * (a + 1) ^ 26 * Ps ^ (-1 : ℝ) * (1 + x) := by
    intro lam φ hlamP hh x hx
    have hlogP1 : 1 ≤ Real.log Ps := by
      rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
    have hxs_le_xg : xof Ps innerC0 (K_s * Real.log Ps) ≤ xof Ps innerC0 (K_g * Real.log Ps) := by
      unfold xof
      have h1 := mul_le_mul_of_nonneg_right hKs_le_Kg (by linarith only [hlogP1] : 0 ≤ Real.log Ps)
      have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps - innerC0 ≤ K_g * Real.log Ps - innerC0 by
        linarith only [h1]) hPs0.le
      linarith only [h2]
    have h := hh x (hxs_le_xg.trans hx)
    have hx0 : 0 ≤ x := by linarith only [hP_xh1, hx]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have h1x0 : 0 < 1 + x := by linarith only [hx0]
    have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
      have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
      exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
    have hp22_26 : (a + 1) ^ 22 ≤ (a + 1) ^ 26 := pow_le_pow_right₀ hT1 (by norm_num)
    have h2Ch_le : 2 * C_h * (a + 1) ^ 22 ≤ C_φh * (a + 1) ^ 26 := by
      rw [hCφh_eq]
      calc 2 * C_h * (a + 1) ^ 22 = 2 * C_h * 1 * (a + 1) ^ 22 := by ring
        _ ≤ 2 * C_h * (C_lam + 1) * (a + 1) ^ 26 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hClam0]) (mul_nonneg zero_le_two hCh0))
              hp22_26 (pow_nonneg hT0.le 22) (mul_nonneg (mul_nonneg zero_le_two hCh0) (by linarith only [hClam0]))
    refine ⟨?_, ?_, ?_⟩
    · have hu1 : ‖ouRep ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
        h.1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num))
          (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) (Real.rpow_nonneg hPs0.le _)))
      have hu2 : ‖(x : ℂ) * ouRepD ha (φ : H₀).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        calc x * ‖ouRepD ha (φ : H₀).1 x‖
            ≤ x * (C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h.2.2.1 hx0
          _ = C_h * (a + 1) ^ 22 * Ps ^ (-H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
          _ ≤ C_h * (a + 1) ^ 22 * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)))
                (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) (Real.rpow_nonneg hPs0.le _))
      have htot := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Ch_le (Real.rpow_nonneg hPs0.le (-H)))
        (Real.rpow_nonneg h1x0.le (5 / 4 : ℝ))
      linarith only [hu1, hu2, htot]
    · have hv1 : ‖ouRep ha (φ : H₀).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) :=
        h.2.1.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
          (mul_nonneg hCh0 (pow_nonneg hT0.le 22)))
      exact hv1.trans (mul_le_mul_of_nonneg_right
        ((le_mul_of_one_le_left (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) one_le_two).trans_eq (by ring) |>.trans h2Ch_le) h1x0.le)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      have hlp : |lam| + Ps ^ (-H) ≤ (C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one] at hP_H_neg1 ⊢
        rw [← div_eq_mul_inv]
        have h1 : Ps⁻¹ ≤ (a + 1) ^ 4 / Ps := by
          rw [← one_div]
          exact div_le_div_of_nonneg_right (one_le_pow₀ hT1) hPs0.le
        have h2 : C_lam * (a + 1) ^ 4 / Ps + (a + 1) ^ 4 / Ps = (C_lam + 1) * (a + 1) ^ 4 / Ps := by ring
        linarith only [hlamP, hP_H_neg1, h1, h2]
      have h26 : (a + 1) ^ 22 * (a + 1) ^ 4 = (a + 1) ^ 26 := by rw [← pow_add]
      calc x * ‖ouRepD ha (φ : H₀).2 x‖
          ≤ x * (C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left h.2.2.2 hx0
        _ = C_h * (a + 1) ^ 22 * (|lam| + Ps ^ (-H)) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by ring
        _ ≤ (C_h * (a + 1) ^ 22 * ((C_lam + 1) * (a + 1) ^ 4 * Ps ^ (-1 : ℝ))) * (1 + x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlp (mul_nonneg hCh0 (pow_nonneg hT0.le 22)))
              (hx_rpow.trans ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
              (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _))
              (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
                (mul_nonneg (mul_nonneg (by linarith only [hClam0]) (pow_nonneg hT0.le 4)) (Real.rpow_nonneg hPs0.le _)))
        _ = (C_h * (C_lam + 1)) * (a + 1) ^ 26 * Ps ^ (-1 : ℝ) * (1 + x) := by rw [← h26]; ring
        _ ≤ C_φh * (a + 1) ^ 26 * Ps ^ (-1 : ℝ) * (1 + x) := by
            rw [hCφh_eq]
            have hnn : 0 ≤ C_h * (C_lam + 1) * (a + 1) ^ 26 * Ps ^ (-1 : ℝ) * (1 + x) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCh0 (by linarith only [hClam0])) (pow_nonneg hT0.le 26))
                (Real.rpow_nonneg hPs0.le _)) h1x0.le
            linarith only [hnn]
  -- Strip positivity on `|η| ≤ K_strip * log Ps` and pin denominator `≥ 1 / 2`
  have hstrip_x0 : ∀ η : ℝ, |η| ≤ K_strip * Real.log Ps → 0 ≤ xof Ps innerC0 η := fun η hη => by
    unfold xof
    have hc0 := innerC0_bounds
    have hnum : -(Ps) ≤ η - innerC0 := by
      have h1 : -η ≤ K_strip * Real.log Ps := by linarith only [(abs_le.mp hη).1]
      have h2 : K_strip * Real.log Ps ≤ K_strip * (a + 1) := mul_le_mul_of_nonneg_left hlogPs_le hK_strip
      have h3 : (K_strip + 3) * (a + 1) ≤ Ps := hKstrip_exp.trans hDir.hPa.1
      linarith only [h1, h2, h3, hc0.2, ha800]
    have hdiv : -(1 : ℝ) ≤ (η - innerC0) / Ps := by rw [le_div_iff₀ hPs0]; linarith only [hnum]
    linarith only [hdiv]
  have hpin_den : 1 / 2 ≤ |R10.pinNormDenom ω (Pstar a) (asmW' K K' β ν (mZero K K' β ν))| := by
    have h1 := (abs_le.mp hpin_den_hc).1
    have h2 : 1 / 2 ≤ R10.pinNormDenom ω (Pstar a) (asmW' K K' β ν (mZero K K' β ν)) := by
      change 1 / 2 ≤ pinRaw ω (Pstar a) (fun x => -(x * asmW' K K' β ν (mZero K K' β ν) x) - 2)
      linarith only [h1]
    exact h2.trans (le_abs_self _)
  -- Shared closure from `spatial_column_pack` output to all 7 conclusions via `comp_mode_transfer_at`
  have hφS_strip_v : ∀ η : ℝ, |η| ≤ max K_strip 100 * Real.log Ps →
      ‖ouRep ha (φS : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (φS : H₀).2 (xof Ps innerC0 η)‖ ≤ C_φv * (a + 1) ^ 22 := by
    intro η hη
    have hlogP1 : 1 ≤ Real.log Ps := by
      rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
    have hm := hφS_m η (hη.trans (mul_le_mul_of_nonneg_right (max_le hKs_strip hKs100) (by linarith only [hlogP1])))
    have hNm_le : N_mode * (a + 1) ^ 22 ≤ C_φv * (a + 1) ^ 22 :=
      mul_le_mul_of_nonneg_right (by rw [hCφv_eq]; linarith only [hMφ0, hCh0]) (pow_nonneg hT0.le 22)
    linarith only [hm, hNm_le, norm_nonneg (ouRepD ha (φS : H₀).1 (xof Ps innerC0 η) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φS : H₀).2 (xof Ps innerC0 η) / (Ps : ℂ))]
  have hφA_strip_v : ∀ η : ℝ, |η| ≤ max K_strip 100 * Real.log Ps →
      ‖ouRep ha (φA : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (φA : H₀).2 (xof Ps innerC0 η)‖ ≤ C_φv * (a + 1) ^ 22 := by
    intro η hη
    have hlogP1 : 1 ≤ Real.log Ps := by
      rw [Real.le_log_iff_exp_le hPs0]; have := Real.exp_one_lt_d9; linarith only [this, hPs100]
    have hm := hφA_m η (hη.trans (mul_le_mul_of_nonneg_right (max_le hKs_strip hKs100) (by linarith only [hlogP1])))
    have hNm_le : N_mode * (a + 1) ^ 22 ≤ C_φv * (a + 1) ^ 22 :=
      mul_le_mul_of_nonneg_right (by rw [hCφv_eq]; linarith only [hMφ0, hCh0]) (pow_nonneg hT0.le 22)
    linarith only [hm, hNm_le, norm_nonneg (ouRepD ha (φA : H₀).1 (xof Ps innerC0 η) / (Ps : ℂ)),
      norm_nonneg (ouRepD ha (φA : H₀).2 (xof Ps innerC0 η) / (Ps : ℂ))]
  have hφS_n_v : ‖(φS : H₀)‖ ≤ C_φv * (a + 1) ^ 22 :=
    hφS_n.trans (mul_le_mul (by rw [hCφv_eq]; linarith only [hNmode0, hCh0]) (pow_le_pow_right₀ hT1 (by norm_num))
      (pow_nonneg hT0.le 2) hCφv0)
  have hφA_n_v : ‖(φA : H₀)‖ ≤ C_φv * (a + 1) ^ 22 :=
    hφA_n.trans (mul_le_mul (by rw [hCφv_eq]; linarith only [hNmode0, hCh0]) (pow_le_pow_right₀ hT1 (by norm_num))
      (pow_nonneg hT0.le 2) hCφv0)
  have hφS_dil_p : ‖dilPair ha φS‖ ≤ M_dil * (a + 1) ^ 24 := by
    rw [Prod.norm_def, hMdil_eq]; exact max_le hS_dil.1 hS_dil.2
  have hφA_dil_p : ‖dilPair ha φA‖ ≤ M_dil * (a + 1) ^ 24 := by
    rw [Prod.norm_def, hMdil_eq]; exact max_le hA_dil.1 hA_dil.2
  have hφS_comp_p : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (φS : H₀).1 x).re| + |x * (ouRepD ha (φS : H₀).2 x).re| ≤ C_φc * (a + 1) ^ 26 * Ps :=
    fun x hx => (hS_comp_raw x hx).trans (mul_le_mul_of_nonneg_right hcomp_pack hPs0.le)
  have hφA_comp_p : ∀ x ∈ Icc (0 : ℝ) 3,
      |x * (ouRepD ha (φA : H₀).1 x).re| + |x * (ouRepD ha (φA : H₀).2 x).re| ≤ C_φc * (a + 1) ^ 26 * Ps :=
    fun x hx => (hA_comp_raw x hx).trans (mul_le_mul_of_nonneg_right hcomp_pack hPs0.le)
  have hφS_hot_p := hφ_hot_pack hlamS_P hS_h4'
  have hφA_hot_p := hφ_hot_pack hlamA_P hA_h4'
  have hNbase_le :
      max (C_W * (a + 1) ^ k_W + 2 * (C_left * (a + 1) ^ k_left) * (C_W * (a + 1) ^ k_W) * (C_φv * (a + 1) ^ 22))
        (max (C_sp * (a + 1) ^ k_sp + 2 * (C_left * (a + 1) ^ k_left) * (C_W * (a + 1) ^ k_W) * (M_dil * (a + 1) ^ 24))
          (max (C_sp * (a + 1) ^ k_sp + 2 * (C_left * (a + 1) ^ k_left) * (C_W * (a + 1) ^ k_W) * (C_φc * (a + 1) ^ 26))
            (C_H * (a + 1) ^ k_H + 2 * (C_left * (a + 1) ^ k_left) * (C_W * (a + 1) ^ k_W) * (C_φh * (a + 1) ^ 26)))) ≤
        C_top * (a + 1) ^ k_top := by
    have hpow_le : ∀ {m : ℕ}, m ≤ k_top → (a + 1) ^ m ≤ (a + 1) ^ k_top := fun hm => pow_le_pow_right₀ hT1 hm
    have hW_k : (a + 1) ^ k_W ≤ (a + 1) ^ k_top := hpow_le (by rw [hktop_eq]; omega)
    have hsp_k : (a + 1) ^ k_sp ≤ (a + 1) ^ k_top := hpow_le (by rw [hktop_eq]; omega)
    have hH_k : (a + 1) ^ k_H ≤ (a + 1) ^ k_top := hpow_le (by rw [hktop_eq]; omega)
    have h22_k : (a + 1) ^ k_left * (a + 1) ^ k_W * (a + 1) ^ 22 ≤ (a + 1) ^ k_top := by
      rw [← pow_add, ← pow_add]; exact hpow_le (by rw [hktop_eq]; omega)
    have h24_k : (a + 1) ^ k_left * (a + 1) ^ k_W * (a + 1) ^ 24 ≤ (a + 1) ^ k_top := by
      rw [← pow_add, ← pow_add]; exact hpow_le (by rw [hktop_eq]; omega)
    have h26_k : (a + 1) ^ k_left * (a + 1) ^ k_W * (a + 1) ^ 26 ≤ (a + 1) ^ k_top := by
      rw [← pow_add, ← pow_add]; exact hpow_le (by rw [hktop_eq]; omega)
    refine max_le ?_ (max_le ?_ (max_le ?_ ?_))
    · have t1 := mul_le_mul_of_nonneg_left hW_k hCW0
      have t2 := mul_le_mul_of_nonneg_left h22_k (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCleft0) hCW0) hCφv0)
      have hc : C_W + 2 * C_left * C_W * C_φv ≤ C_top := by rw [hCtop_eq]; exact le_max_left _ _
      have t3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hT0.le k_top)
      linarith only [t1, t2, t3]
    · have t1 := mul_le_mul_of_nonneg_left hsp_k hCsp0
      have t2 := mul_le_mul_of_nonneg_left h24_k (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCleft0) hCW0) hMdil0)
      have hc : C_sp + 2 * C_left * C_W * M_dil ≤ C_top := by rw [hCtop_eq]; exact (le_max_left _ _).trans (le_max_right _ _)
      have t3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hT0.le k_top)
      linarith only [t1, t2, t3]
    · have t1 := mul_le_mul_of_nonneg_left hsp_k hCsp0
      have t2 := mul_le_mul_of_nonneg_left h26_k (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCleft0) hCW0) hCφc0)
      have hc : C_sp + 2 * C_left * C_W * C_φc ≤ C_top := by
        rw [hCtop_eq]; exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have t3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hT0.le k_top)
      linarith only [t1, t2, t3]
    · have t1 := mul_le_mul_of_nonneg_left hH_k hCH0
      have t2 := mul_le_mul_of_nonneg_left h26_k (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hCleft0) hCW0) hCφh0)
      have hc : C_H + 2 * C_left * C_W * C_φh ≤ C_top := by
        rw [hCtop_eq]; exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      have t3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hT0.le k_top)
      linarith only [t1, t2, t3]
  have hfinish : ∀ (W : (ouDomain ha).prod (ouDomain ha)),
      star (W : H₀) = W →
      ‖(W : H₀)‖ ≤ C_W * (a + 1) ^ k_W →
      (∀ η : ℝ, |η| ≤ K_g * Real.log Ps →
        ‖ouRep ha (W : H₀).1 (xof Ps innerC0 η)‖ + ‖ouRep ha (W : H₀).2 (xof Ps innerC0 η)‖ ≤ C_W * (a + 1) ^ k_W) →
      ‖dilPair ha W‖ ≤ C_sp * (a + 1) ^ k_sp →
      (∀ x ∈ Icc (0 : ℝ) 3,
        |x * (ouRepD ha (W : H₀).1 x).re| + |x * (ouRepD ha (W : H₀).2 x).re| ≤ C_sp * (a + 1) ^ k_sp * Ps) →
      (∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
        |(ouRep ha (W : H₀).1 x).re| + |x * (ouRepD ha (W : H₀).1 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        |(ouRep ha (W : H₀).2 x).re| ≤ C_H * (a + 1) ^ k_H * (1 + x) ∧
        |x * (ouRepD ha (W : H₀).2 x).re| ≤ C_H * (a + 1) ^ k_H * Ps ^ (-1 : ℝ) * (1 + x)) →
      let M : (ouDomain ha).prod (ouDomain ha) := W - (ψS (W : H₀)) • φS - (ψA (W : H₀)) • φA
      let w' := asmW' K K' β ν (mZero K K' β ν)
      ψS (M : H₀) = 0 ∧ ψA (M : H₀) = 0 ∧ star (M : H₀) = M ∧
      preparedNorm Ps H J K_g (dilPair ha W)
          (fun x => (x : ℂ) * ouRepD ha (W : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (W : H₀).2 x) +
        preparedNorm Ps H J K_g (dilPair ha M)
          (fun x => (x : ℂ) * ouRepD ha (M : H₀).1 x) (fun x => (x : ℂ) * ouRepD ha (M : H₀).2 x) ≤
        C_pr * (a + 1) ^ k_top * Ps ∧
      R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_top * Ps) (dilPair ha W) ∧
      R10.PreparedLow Ps H J K_g (C_pr * (a + 1) ^ k_top * Ps) (dilPair ha M) ∧
      ‖(M : H₀)‖ ≤ C_pr * (a + 1) ^ k_top ∧
      (∀ η : ℝ, |η| ≤ K_strip * Real.log Ps →
        ‖ouRep ha (M : H₀).1 (xof Ps innerC0 η)‖ +
        ‖ouRep ha (M : H₀).2 (xof Ps innerC0 η)‖ ≤ C_pr * (a + 1) ^ k_top) ∧
      R10.stripSup ha Ps K_strip (M : H₀) ≤ C_pr * (a + 1) ^ k_top ∧
      ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_top / Pstar a ∧
      ‖R10.pinX ha ω (Pstar a) w' (M : H₀)‖ ≤ C_pr * (a + 1) ^ k_top / Ps ∧
      (∀ x ≥ xof Ps innerC0 (K_g * Real.log Ps),
        ‖ouRep ha (M : H₀).1 x‖ + ‖(x : ℂ) * ouRepD ha (M : H₀).1 x‖ ≤
          C_pr * (a + 1) ^ k_top * Ps ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_top * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha (M : H₀).2 x‖ ≤ C_pr * (a + 1) ^ k_top * Ps ^ (-1 : ℝ) * (1 + x)) := by
    intro W hWst hWn hWstr hWdil hWcomp hWhot
    have htr := comp_mode_transfer_at (K_strip := K_strip) (K_g := K_g) (H := H) (J := J)
      (N_W := C_W * (a + 1) ^ k_W) (N_φ := C_φv * (a + 1) ^ 22) (N_ψ := C_left * (a + 1) ^ k_left)
      (N_dilW := C_sp * (a + 1) ^ k_sp) (N_dilφ := M_dil * (a + 1) ^ 24)
      (N_compW := C_sp * (a + 1) ^ k_sp) (N_compφ := C_φc * (a + 1) ^ 26)
      (N_hotW := C_H * (a + 1) ^ k_H) (N_hotφ := C_φh * (a + 1) ^ 26) (K_ω := K_ω)
      (w' := asmW' K K' β ν (mZero K K' β ν)) ha hPs100 hPst0 hPs_le_Pst hK_strip hKg_strip hKg100
      hH6 hJ3 hP_xh1 hstrip_x0
      (mul_nonneg hCW0 (pow_nonneg hT0.le k_W)) (mul_nonneg hCφv0 (pow_nonneg hT0.le 22))
      (mul_nonneg hCleft0 (pow_nonneg hT0.le k_left)) (mul_nonneg hCsp0 (pow_nonneg hT0.le k_sp))
      (mul_nonneg hMdil0 (pow_nonneg hT0.le 24)) (mul_nonneg hCsp0 (pow_nonneg hT0.le k_sp))
      (mul_nonneg hCφc0 (pow_nonneg hT0.le 26)) (mul_nonneg hCH0 (pow_nonneg hT0.le k_H))
      (mul_nonneg hCφh0 (pow_nonneg hT0.le 26)) hω hωs (fun x hx => (hpin_pos_hc x hx).1) hpin_den hKω_eq
      φS φA W ψS ψA hψS_S hψS_A hψA_S hψA_A hψS_real hψA_real hψS_n hψA_n hφS_star hφA_star hWst
      hWn hφS_n_v hφA_n_v hWstr hφS_strip_v hφA_strip_v hWdil hφS_dil_p hφA_dil_p
      hWcomp hφS_comp_p hφA_comp_p hWhot hφS_hot_p hφA_hot_p
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := htr
    have h6_le : 6 * (C_top * (a + 1) ^ k_top) ≤ C_pr * (a + 1) ^ k_top := by
      rw [hCpr_eq]
      exact (mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ 9 * K_ω + 6 by linarith only [hKω0])
        (mul_nonneg hCtop0 (pow_nonneg hT0.le k_top))).trans_eq (by ring)
    have h1_le : C_top * (a + 1) ^ k_top ≤ C_pr * (a + 1) ^ k_top :=
      le_trans (le_mul_of_one_le_left (mul_nonneg hCtop0 (pow_nonneg hT0.le k_top)) (by norm_num : (1 : ℝ) ≤ 6)) h6_le
    have h2K_le : 2 * K_ω * (C_top * (a + 1) ^ k_top) ≤ C_pr * (a + 1) ^ k_top := by
      rw [hCpr_eq]; have : 2 * K_ω ≤ 9 * K_ω + 6 := by linarith only [hKω0]
      exact (mul_le_mul_of_nonneg_right this (mul_nonneg hCtop0 (pow_nonneg hT0.le k_top))).trans_eq (by ring)
    have h9K_le : 9 * K_ω * (C_top * (a + 1) ^ k_top) ≤ C_pr * (a + 1) ^ k_top := by
      rw [hCpr_eq]; have : 9 * K_ω ≤ 9 * K_ω + 6 := by linarith only [hKω0]
      exact (mul_le_mul_of_nonneg_right this (mul_nonneg hCtop0 (pow_nonneg hT0.le k_top))).trans_eq (by ring)
    have hPL_mono : ∀ {N₁ N₂ : ℝ} {g : H₀}, N₁ ≤ N₂ → R10.PreparedLow Ps H J K_g N₁ g → R10.PreparedLow Ps H J K_g N₂ g := by
      intro N₁ N₂ g hle hg
      obtain ⟨gu, gv, hgu_c, hgv_c, hgu_ae, hgv_ae, hcomp, hhot⟩ := hg.exists_rep
      refine ⟨⟨gu, gv, hgu_c, hgv_c, hgu_ae, hgv_ae,
        fun x hx => ⟨(hcomp x hx).1.trans hle, (hcomp x hx).2.trans hle⟩,
        fun x hx0 hxg => (hhot x hx0 hxg).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hPs0.le _)) (Real.rpow_nonneg (by linarith only [hx0]) _))⟩,
        hg.hnorm_fst.trans (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)),
        hg.hnorm_snd.trans (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _))⟩
    have hN_le_pr : _ * Ps ≤ C_pr * (a + 1) ^ k_top * Ps :=
      mul_le_mul_of_nonneg_right (hNbase_le.trans h1_le) hPs0.le
    refine ⟨h1, h2, h3,
      h4.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hNbase_le (by norm_num)).trans h6_le) hPs0.le),
      hPL_mono hN_le_pr h5, hPL_mono hN_le_pr h6,
      h7.trans (hNbase_le.trans h1_le),
      fun η hη => (h8 η hη).trans (hNbase_le.trans h1_le),
      h9.trans (hNbase_le.trans h1_le),
      h10.trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hNbase_le (mul_nonneg zero_le_two hKω0)).trans h2K_le) hPst0.le),
      h11.trans (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hNbase_le (mul_nonneg (by norm_num) hKω0)).trans h9K_le) hPs0.le),
      fun x hx => by
        have hx0 : 0 ≤ x := by linarith only [hP_xh1, hx]
        have hh := h12 x hx
        refine ⟨hh.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNbase_le.trans h1_le)
          (Real.rpow_nonneg hPs0.le _)) (Real.rpow_nonneg (by linarith only [hx0]) _)),
          hh.2.1.trans (mul_le_mul_of_nonneg_right (hNbase_le.trans h1_le) (by linarith only [hx0])),
          hh.2.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hNbase_le.trans h1_le)
            (Real.rpow_nonneg hPs0.le _)) (by linarith only [hx0]))⟩⟩
  refine ⟨ha, Pr, Ps, lamS, lamA, a', z', μ', φS, φA, ψS, ψA,
    hPE, hPμ, hPF, hPEc, hPFc, ha800, hPs100, ha_d, hz_d, hμ_d,
    hlamS_neg, hlamS_le1, hφS_eig, hφS_norm, hφS_star,
    hlamA_pos, hlamA_le1, hφA_eig, hφA0, hφA_star,
    hψS_S, hψS_A, hψS_real, hψA_S, hψA_A, hψA_real, hP_xh1, hP_xh32, ?_, ?_⟩
  · intro lamDotS W hlamDotS hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩ := hforS lamDotS hlamDotS
    have hpack := spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
      (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
      (C_H := C_H) (B := B) (C_sp := C_sp) (H := H)
      Pr rfl hCH_eq rfl hB_eq hCsp_eq rfl ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos hPs100 hμ0 hμ1 hlamS_le1 hlamS_P
      haDot_bd hμDot_bd hH6 hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
      hKs100 hKg_s hKg_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
      hP_aux hlogPs_le hCq_strip hCq_cold φS hφS_star hφS_n
      ⟨hS_dil.1.trans_eq (by rw [hMdil_eq]), hS_dil.2.trans_eq (by rw [hMdil_eq])⟩
      lamDotS hlamDotS W hstar heq hW_norm hW_strip
      ⟨hFuc, hFvc, hF1_ae, hF2_ae, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩
    refine hfinish W hstar hW_norm hW_strip ?_ (fun x hx => (hpack.2.2.1 x hx).2)
      (fun x hx => ⟨(hpack.2.2.2 x hx).1, (hpack.2.2.2 x hx).2.2.1, (hpack.2.2.2 x hx).2.2.2.1⟩)
    rw [Prod.norm_def]
    have hp1 : √(formNormSq ha (W : H₀).1) + √(formNormSq ha (W : H₀).2) +
        ‖(dilPair ha W).1‖ + ‖(dilPair ha W).2‖ + ‖Pr.SE.op ((W : H₀).1)‖ ≤
        C_sp * (a + 1) ^ k_sp := hpack.1
    refine max_le ?_ ?_
    · have h1 := Real.sqrt_nonneg (formNormSq ha (W : H₀).1)
      have h2 := Real.sqrt_nonneg (formNormSq ha (W : H₀).2)
      have h3 := norm_nonneg ((dilPair ha W).2)
      have h4 := norm_nonneg (Pr.SE.op ((W : H₀).1))
      linarith only [hp1, h1, h2, h3, h4]
    · have h1 := Real.sqrt_nonneg (formNormSq ha (W : H₀).1)
      have h2 := Real.sqrt_nonneg (formNormSq ha (W : H₀).2)
      have h3 := norm_nonneg ((dilPair ha W).1)
      have h4 := norm_nonneg (Pr.SE.op ((W : H₀).1))
      linarith only [hp1, h1, h2, h3, h4]
  · intro lamDotA W hlamDotA hstar heq hW_norm hW_strip
    obtain ⟨hFuc, hFvc, hF1_ae, hF2_ae, _, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩ := hforA lamDotA hlamDotA
    have hpack := spatial_column_pack (k_W := k_W) (k_F := k_F) (k_hot := k_hot) (k_ld := k_ld)
      (k_φ := 2) (k_dil := 24) (k_H := k_H) (k_m := k_m) (k_sp := k_sp)
      (C_H := C_H) (B := B) (C_sp := C_sp) (H := H)
      Pr rfl hCH_eq rfl hB_eq hCsp_eq rfl ha ha800 hν1 hν2 hDir rfl hPEc hPFc hE_pos hPs100 hμ0 hμ1 hlamA_le1 hlamA_P
      haDot_bd hμDot_bd hH6 hCW0 hCF0 hChot0 hCcold0 hCstr0 hCh0 hNmode0 hClam0 hCld0 hMφ0 hMdil0
      hKs100 hKg_s hKg_50 hP_drift hP_aT hP_xc_half hP_xc_1 hP_s1 hP_xh1 hP_xh32 hP_gap hP_exp3
      hP_aux hlogPs_le hCq_strip hCq_cold φA hφA_star hφA_n
      ⟨hA_dil.1.trans_eq (by rw [hMdil_eq]), hA_dil.2.trans_eq (by rw [hMdil_eq])⟩
      lamDotA hlamDotA W hstar heq hW_norm hW_strip
      ⟨hFuc, hFvc, hF1_ae, hF2_ae, hF_norm, hF_hot, hF_cold, hF_strip, hJ_strip⟩
    refine hfinish W hstar hW_norm hW_strip ?_ (fun x hx => (hpack.2.2.1 x hx).2)
      (fun x hx => ⟨(hpack.2.2.2 x hx).1, (hpack.2.2.2 x hx).2.2.1, (hpack.2.2.2 x hx).2.2.2.1⟩)
    rw [Prod.norm_def]
    have hp1 : √(formNormSq ha (W : H₀).1) + √(formNormSq ha (W : H₀).2) +
        ‖(dilPair ha W).1‖ + ‖(dilPair ha W).2‖ + ‖Pr.SE.op ((W : H₀).1)‖ ≤
        C_sp * (a + 1) ^ k_sp := hpack.1
    refine max_le ?_ ?_
    · have h1 := Real.sqrt_nonneg (formNormSq ha (W : H₀).1)
      have h2 := Real.sqrt_nonneg (formNormSq ha (W : H₀).2)
      have h3 := norm_nonneg ((dilPair ha W).2)
      have h4 := norm_nonneg (Pr.SE.op ((W : H₀).1))
      linarith only [hp1, h1, h2, h3, h4]
    · have h1 := Real.sqrt_nonneg (formNormSq ha (W : H₀).1)
      have h2 := Real.sqrt_nonneg (formNormSq ha (W : H₀).2)
      have h3 := norm_nonneg ((dilPair ha W).1)
      have h4 := norm_nonneg (Pr.SE.op ((W : H₀).1))
      linarith only [hp1, h1, h2, h3, h4]

end PreparedFamily

end ThermoBlowup.CentralSp
