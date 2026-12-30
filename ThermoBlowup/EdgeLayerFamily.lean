/-
Copyright (c) 2026. All rights reserved.

# Lemma `rc9:layer` for the constructed family: the cold edge layer

The edge layer of the reference profile (paper lines 29176–29254), with explicit polynomials
`N₂ = 2 + 4a²` (`layerN2`), `N_e = 12(1 + a)N₂⁵` (`layerNe`), `N = 4(1 + a)N_e` (`layerN`):

* `mu_compare`: `m_ν(1) ≤ μ ≤ 2a²m_ν(1)`; `Pstar_compare`: `1 ≤ Pe^{−a/2} ≤ a` (the scales (H1));
* **`rc9_layer_family`**: (a), (b), (c) for every cut `K ≥ 1000` and all large `β`, uniformly in
  `½ ≤ ν < 1`, from `layer_shape`, `layer_fuel_growth_f`, `layer_depth` (`EdgeLayer.lean`,
  `EdgeLayerShape.lean`) and the profile facts of the family;
* **`rc9_layer_statement_holds`**: the statement `rc9_layer_statement` of the statement layer.
-/
import ThermoBlowup.FastRemainder
import ThermoBlowup.DynColdDepth
import ThermoBlowup.EdgeLayerShape
import ThermoBlowup.FuelValueDeriv
import ThermoBlowup.DynStmt5

open MeasureTheory Set Filter Topology Metric
open scoped Real

namespace ThermoBlowup.EdgeFam

open ThermoBlowup.Dyn ThermoBlowup.FastCol

/-! ### The polynomials -/

/-- `N₂(a) = 2 + 4a²`. -/
def layerN2 : PosPoly where
  deg := 2
  coeff := fun k => if k = 0 then 2 else if k = 2 then 4 else 0
  nonneg := fun k => by split_ifs <;> norm_num
  pos_zero := by norm_num
  vanish := fun k hk => by
    have h0 : k ≠ 0 := by omega
    have h2 : k ≠ 2 := by omega
    simp [h0, h2]

/-- `N_e(a) = 12(1 + a)N₂(a)⁵`. -/
def layerNe : PosPoly :=
  PosPoly.smulPos 12 (by norm_num) ((PosPoly.linear 1 1 one_pos zero_le_one).mul (layerN2.pow 5))

/-- `N(a) = 4(1 + a)N_e(a)`. -/
def layerN : PosPoly :=
  PosPoly.smulPos 4 (by norm_num) ((PosPoly.linear 1 1 one_pos zero_le_one).mul layerNe)

lemma layerN2_eval (a : ℝ) : layerN2.eval a = 2 + 4 * a ^ 2 := by
  unfold PosPoly.eval layerN2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num

lemma posPoly_pow_eval (p : PosPoly) (n : ℕ) (a : ℝ) : (p.pow n).eval a = p.eval a ^ n := by
  exact PosPoly.eval_pow p n a

lemma layerNe_eval (a : ℝ) : layerNe.eval a = 12 * ((1 + a) * (2 + 4 * a ^ 2) ^ 5) := by
  unfold layerNe
  rw [PosPoly.eval_smulPos, PosPoly.eval_mul, posPoly_pow_eval, layerN2_eval, PosPoly.eval_linear,
    one_mul]

lemma layerN_eval (a : ℝ) :
    layerN.eval a = 48 * ((1 + a) ^ 2 * (2 + 4 * a ^ 2) ^ 5) := by
  unfold layerN
  rw [PosPoly.eval_smulPos, PosPoly.eval_mul, layerNe_eval, PosPoly.eval_linear, one_mul]
  ring

lemma posPoly_eval_zero (p : PosPoly) : p.eval 0 = p.coeff 0 := by
  unfold PosPoly.eval
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk; rw [zero_pow hk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

/-! ### The scales of (H1) -/

/-- `m_ν(1) ≤ μ ≤ 2a²m_ν(1)`. -/
lemma mu_compare {a μ ν : ℝ} (ha : 50000 ≤ a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hμ : |μ - a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν)))| ≤
      5 / a * (a * √(2 * a / (π * ν)) * Real.exp (-(a / (2 * ν))))) :
    Real.exp (-(a / (2 * ν))) ≤ μ ∧ μ ≤ 2 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
  have hν0 : 0 < ν := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(a / (2 * ν))) := ⟨_, rfl⟩
  rw [← hE] at hμ ⊢
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hs1 : 1 ≤ √(2 * a / (π * ν)) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by positivity)]
    have h1 : π * ν ≤ 4 * 1 := mul_le_mul Real.pi_le_four hν2 hν0.le (by norm_num)
    linarith
  have hs2 : √(2 * a / (π * ν)) ≤ a := by
    rw [show a = √(a ^ 2) from (Real.sqrt_sq ha0.le).symm]
    refine Real.sqrt_le_sqrt ?_
    rw [Real.sqrt_sq ha0.le, div_le_iff₀ (by positivity)]
    have h1 : 3 * (1 / 2) ≤ π * ν :=
      mul_le_mul Real.pi_gt_three.le hν1 (by norm_num) Real.pi_pos.le
    have h2 : a ^ 2 * (3 * (1 / 2)) ≤ a ^ 2 * (π * ν) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 50000 * a ≤ a * a := mul_le_mul_of_nonneg_right ha ha0.le
    have h4 : a ^ 2 = a * a := by ring
    linarith
  obtain ⟨A, hA⟩ : ∃ A, A = a * √(2 * a / (π * ν)) * E := ⟨_, rfl⟩
  rw [← hA] at hμ
  have hA1 : a * E ≤ A := by
    rw [hA]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right ha0.le hs1) hE0.le
  have hA2 : A ≤ a * a * E := by
    rw [hA]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 ha0.le) hE0.le
  have hA0 : 0 ≤ A := le_trans (by positivity) hA1
  have h5 : 5 / a ≤ 1 / 2 := by rw [div_le_div_iff₀ ha0 (by norm_num)]; linarith
  have h6 := mul_le_mul_of_nonneg_right h5 hA0
  obtain ⟨h7, h8⟩ := abs_le.mp hμ
  constructor
  · have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ a) hE0.le
    linarith
  · have h9 : 2 * a ^ 2 * E = 2 * (a * a * E) := by ring
    linarith

/-- `1 ≤ P_*(a)e^{−a/2} ≤ a` for `a ≥ 16`. -/
lemma Pstar_compare {a : ℝ} (ha : 16 ≤ a) :
    1 ≤ Pstar a * Real.exp (-(a / 2)) ∧ Pstar a * Real.exp (-(a / 2)) ≤ a := by
  obtain ⟨h1, h2⟩ := Pstar_bounds (a := a) (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hs : 4 ≤ √a := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ha
  have hsq : √a * √a = a := Real.mul_self_sqrt ha0
  have e : ∀ c : ℝ, c * Real.exp (a / 2) * Real.exp (-(a / 2)) = c := by
    intro c; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hE := (Real.exp_pos (-(a / 2))).le
  have h3 := mul_le_mul_of_nonneg_right h1 hE
  have h4 := mul_le_mul_of_nonneg_right h2 hE
  rw [e] at h3 h4
  have h5 : 4 * √a ≤ √a * √a := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  constructor <;> linarith

/-- `log(2 + 4a²) ≤ 6√a` for `a ≥ 2`. -/
lemma log_N2_le {a : ℝ} (ha : 50000 ≤ a) : Real.log (2 + 4 * a ^ 2) ≤ 6 * √a := by
  have ha0 : 0 < a := by linarith
  have h1 : 2 + 4 * a ^ 2 ≤ a ^ 3 := by
    have h2 : 50000 * a ^ 2 ≤ a * a ^ 2 := mul_le_mul_of_nonneg_right ha (by positivity)
    have h3 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ (by linarith)
    have h4 : a * a ^ 2 = a ^ 3 := by ring
    linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have h3 : Real.log a = 2 * Real.log √a := by
    rw [Real.log_sqrt ha0.le]; ring
  have h4 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ha0)
  push_cast at h2
  rw [h3] at h2
  linarith

/-! ### Lemma `rc9:layer` for the constructed family -/

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- **Lemma `rc9:layer` (Edge layer of the reference profile) for the constructed family.** For every
cut `K ≥ 1000` and all large `β`, uniformly in `½ ≤ ν < 1`, with `P = P_b`, `x_c = x(−K log P)`,
`ℓ_e = 4(aL)⁻¹ log N₂(a)`, `x_e = x_c − ℓ_e`, `U₀ = Lf/β`, `d = w_f − w₀` and the explicit polynomials
`N₂ = 2 + 4a²`, `N_e = 12(1 + a)N₂⁵`, `N = 4(1 + a)N_e`:

* `E ≤ μ/2` on `[0, x_c]` and `0 < ½ ≤ x_e < x_c ≤ 1`;
* (a) `U₀` is strictly decreasing on `[0, x_c]`, `½ ≤ U₀ ≤ 1` on `[0, x_e]`, `m_ν|U₀'| ≤ Nμ` on
  `[0, x_c]`;
* (b) `|U₀'| ≥ 1/N_e` and `f(x) ≥ f(x_c) + (x_c − x)P/N` on `[x_e, x_c]`; `f(x_c) ≥ 1`; `f ≥ P/N` on
  `[0, x_e]`;
* (c) `d(x) ≥ (x_c − x)P/N − 13` on `[x_e, x_c]`, `d ≥ P/N` on `[0, x_e]`, `d ≤ NP` on `[0, x_c]`. -/
theorem rc9_layer_family {K : ℝ} (hK : 1000 ≤ K) :
    ∃ β₀ : ℝ, 1 < β₀ ∧ ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ a P μ xc xe : ℝ, a = refA ν β → P = Dyn.refP ν β → μ = refMu ν β →
        xc = cutPoint (-K) P → xe = xc - 4 * (a * ν⁻¹)⁻¹ * Real.log (layerN2.eval a) →
        (1 / 2 ≤ xe ∧ xe < xc ∧ xc ≤ 1) ∧
        (∀ x ∈ Icc 0 xc, Real.exp (Dyn.profW ν β x) ≤ μ / 2) ∧
        -- (a)
        StrictAntiOn (refU0 ν β) (Icc 0 xc) ∧
        (∀ x ∈ Icc 0 xe, 1 / 2 ≤ refU0 ν β x ∧ refU0 ν β x ≤ 1) ∧
        (∀ x ∈ Icc 0 xc, DifferentiableAt ℝ (refU0 ν β) x ∧
          gwNu a ν x * |deriv (refU0 ν β) x| ≤ layerN.eval a * μ) ∧
        -- (b)
        (∀ x ∈ Icc xe xc, (layerNe.eval a)⁻¹ ≤ |deriv (refU0 ν β) x| ∧
          Dyn.profF ν β xc + (xc - x) * P / layerN.eval a ≤ Dyn.profF ν β x) ∧
        1 ≤ Dyn.profF ν β xc ∧
        (∀ x ∈ Icc 0 xe, P / layerN.eval a ≤ Dyn.profF ν β x) ∧
        -- (c)
        (∀ x ∈ Icc xe xc, (xc - x) * P / layerN.eval a - 13 ≤ refDepth ν β x) ∧
        (∀ x ∈ Icc 0 xe, P / layerN.eval a ≤ refDepth ν β x) ∧
        (∀ x ∈ Icc 0 xc, refDepth ν β x ≤ layerN.eval a * P) := by
  have hK0 : 0 < K := by linarith
  obtain ⟨βR, hR⟩ := faRegional_at (H := 0) (K := K) le_rfl (by linarith)
  obtain ⟨βF, hF⟩ := fastProfile_family (H₁ := 4) (Kc := K) (by norm_num) (by linarith)
  obtain ⟨βC, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨βS, hS⟩ := steady_profile_family canonColdFamily
  obtain ⟨βM, hM⟩ := assembled_mu canonColdFamily
  obtain ⟨βZ, hZ⟩ := mZero_spec canonColdFamily
  obtain ⟨β0, h0⟩ := mZero_f0 canonColdFamily
  obtain ⟨P₂, -, hP₂⟩ := exists_log_pow_le (4 * (3 * K + 6)) 2
  obtain ⟨P₃, -, hP₃⟩ := exists_log_pow_le (13 * (1492992 * 3 ^ 12)) 12
  refine ⟨max (max (max βR βF) (max βC βS)) (max (max βM βZ) (max β0 (max (max P₂ P₃)
    (max (Real.exp 100) 2)))), ?_, fun β hβ ν hν1 hν2 a P μ xc xe haeq hPeq hμeq hxceq hxeeq => ?_⟩
  · exact lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨⟨hβR, hβF⟩, hβC, hβS⟩, ⟨hβM, hβZ⟩, hβ0, ⟨hβ2, hβ3⟩, hβe, hβ22⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  have FR := hR β hβR ν hν1 hν2
  have FP := hF β hβF ν hν1 hν2
  have F0 := hC β hβC ν hνI
  have hSt := hS β hβS ν hνI
  obtain ⟨hy, -⟩ := hZ β hβZ ν hνI
  have hmu := hM β hβM ν hνI _ hy
  have hf00 := h0 β hβ0 ν hνI
  have haa : (mZero canonK canonK' β ν).2.2.2.1 = a := by rw [haeq]; rfl
  have hmm : mMu canonK ν a (mZero canonK canonK' β ν).2.2.1 = μ := by
    rw [hμeq, haeq]; rfl
  rw [haa] at hmu
  rw [hmm] at hmu
  rw [← haeq, ← hPeq, ← hμeq] at FR FP
  have hSt' : SteadyProfile a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) := by
    rw [haeq, hμeq]; exact hSt
  -- scales
  have ha : 50000 ≤ a := by rw [haeq]; exact F0.ha
  have ha0 : 0 < a := by linarith
  have hβ1 : 1 < β := by linarith
  have hβp : 0 < β := by linarith
  have hPβ : β ≤ P := by rw [hPeq]; exact F0.hPβ
  have hPβa : P ≤ 2 * β * a := by rw [hPeq, haeq]; exact F0.hPβa
  have hP0 : 0 < P := by linarith
  have hP2 : 2 ≤ P := by linarith
  have halog : a ≤ 3 * Real.log P := by
    have h1 : a ≤ 3 * Real.log β := by rw [haeq]; exact F0.halog
    have h2 := Real.log_le_log hβp hPβ
    linarith
  have hlog : 100 ≤ Real.log P := by
    rw [← Real.log_exp 100]
    exact Real.log_le_log (Real.exp_pos _) (hβe.trans hPβ)
  obtain ⟨c1, c2⟩ := innerC0_bounds
  obtain ⟨hμ1, hμ2⟩ := mu_compare ha hν1 hν2.le hmu
  have hPst : Pstar a = P := by rw [hPeq, haeq]; rfl
  obtain ⟨hp1, hp2⟩ := Pstar_compare (a := a) (by linarith)
  rw [hPst] at hp1 hp2
  have hμ0 : 0 < μ := lt_of_lt_of_le (Real.exp_pos _) hμ1
  -- `L = 1/ν`
  obtain ⟨L, hLeq⟩ : ∃ L, L = ν⁻¹ := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hLeq]; exact (one_le_inv₀ hν0).mpr hν2.le
  have hL2 : L ≤ 2 := by rw [hLeq, inv_le_comm₀ hν0 (by norm_num)]; linarith
  have hL0 : 0 < L := by linarith
  have hLν : L * ν = 1 := by rw [hLeq]; exact inv_mul_cancel₀ hν0.ne'
  have hL' : 1 / L = ν := by rw [hLeq]; simp
  -- the constants
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = 1 + 2 * a ^ 2 := ⟨_, rfl⟩
  have hN₁1 : 1 ≤ N₁ := by rw [hN₁]; linarith [sq_nonneg a]
  have hN2 : 2 * N₁ = 2 + 4 * a ^ 2 := by rw [hN₁]; ring
  have hNe : layerNe.eval a = 24 * N₁ * (2 * N₁) ^ 4 * (1 + a) := by
    rw [layerNe_eval, ← hN2]; ring
  have hNN : layerN.eval a = 96 * N₁ * (2 * N₁) ^ 4 * (1 + a) ^ 2 := by
    rw [layerN_eval, ← hN2]; ring
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = Real.log (2 * N₁) := ⟨_, rfl⟩
  have hΛ1 : 1 / 2 ≤ Λ := by
    have h1 := Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * N₁)
    rw [hΛ]; linarith [Real.log_two_gt_d9]
  have hΛ2 : Λ ≤ 6 * √a := by rw [hΛ, hN2]; exact log_N2_le ha
  have hxe' : xe = xc - 4 * Real.log (2 * N₁) / (a * L) := by
    rw [hxeeq, layerN2_eval, ← hN2, ← hLeq]; ring
  -- the cut
  have hcm : xc = 1 + (-(K * Real.log P) - innerC0) / P := by
    rw [hxceq]; unfold cutPoint; rw [neg_mul]
  have hKl : 100000 ≤ K * Real.log P := by
    have := mul_le_mul hK hlog (by norm_num) hK0.le
    linarith
  have hthr : a * ((K * Real.log P + innerC0) / P) ≤ 1 / 4 := by
    rw [mul_div_assoc', div_le_iff₀ hP0]
    have h1 := hP₂ P (hβ2.trans hPβ)
    have h2 : a * (K * Real.log P + innerC0) ≤ 3 * Real.log P * (K * Real.log P + 2 * Real.log P) :=
      mul_le_mul halog (by linarith) (by linarith) (by linarith)
    have h3 : 3 * Real.log P * (K * Real.log P + 2 * Real.log P) =
        (3 * K + 6) * Real.log P ^ 2 := by ring
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (K * Real.log P + innerC0) / P := ⟨_, rfl⟩
  have hxcδ : xc = 1 - δ := by rw [hcm, hδ]; ring
  rw [← hδ] at hthr
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact div_nonneg (by linarith) hP0.le
  have hδ1 : δ ≤ 1 / 100 := by
    have := mul_le_mul_of_nonneg_right ha hδ0
    linarith
  have hxc1 : xc ≤ 1 := by linarith
  have hsa : 223 ≤ √a := by
    rw [show (223 : ℝ) = √(223 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hsq : √a * √a = a := Real.mul_self_sqrt ha0.le
  have hsa1 : √a ≤ a := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ √a) (Real.sqrt_nonneg a)
    linarith
  have hℓ : 4 * Real.log (2 * N₁) / (a * L) ≤ 1 / 8 := by
    rw [← hΛ, div_le_iff₀ (by positivity)]
    have h1 : 223 * √a ≤ √a * √a := mul_le_mul_of_nonneg_right hsa (Real.sqrt_nonneg a)
    have h2 : a * 1 ≤ a * L := mul_le_mul_of_nonneg_left hL1 ha0.le
    linarith
  have hℓ0 : 1 / a ≤ 4 * Real.log (2 * N₁) / (a * L) := by
    rw [← hΛ, div_le_div_iff₀ ha0 (by positivity)]
    have h1 : a * L ≤ a * 2 := mul_le_mul_of_nonneg_left hL2 ha0.le
    have h2 : 4 * (1 / 2) * a ≤ 4 * Λ * a :=
      mul_le_mul_of_nonneg_right (by linarith) ha0.le
    linarith
  have hxe1 : 1 / 2 ≤ xe := by rw [hxe']; linarith
  have h1a : 0 < 1 / a := by positivity
  have hxexc : xe < xc := by rw [hxe']; linarith
  have hsai : 1 / √a ≤ 1 / 223 := one_div_le_one_div_of_le (by norm_num) hsa
  -- the profile on the line
  have hfe : ∀ x, HasDerivAt (Dyn.profF ν β) (Dyn.profF' ν β x) x := fun x =>
    (steady_even hSt' hν0 x).1
  have hfe2 : ∀ x, HasDerivAt (Dyn.profF' ν β) (steadyF2 a μ ν
      (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) |x|) x := fun x =>
    (steady_even hSt' hν0 x).2.1
  have hwe : ∀ x, HasDerivAt (Dyn.profW ν β) (Dyn.profW' ν β x) x := fun x =>
    (steady_even hSt' hν0 x).2.2.1
  have heq : ∀ x, ν * steadyF2 a μ ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
      (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) |x| - a * x * Dyn.profF' ν β x =
      (Real.exp (Dyn.profW ν β x) - μ) * Dyn.profF ν β x := fun x =>
    (steady_even hSt' hν0 x).2.2.2.2.1
  have hfc : Continuous (Dyn.profF ν β) := continuous_iff_continuousAt.mpr fun x =>
    (hfe x).continuousAt
  have hwc : Continuous (Dyn.profW ν β) := continuous_iff_continuousAt.mpr fun x =>
    (hwe x).continuousAt
  have hfpos : ∀ x, 0 < Dyn.profF ν β x := fun x => (FP.hf |x| (abs_nonneg x)).1
  -- `E ≤ μ/2` on the cold side
  have hE : ∀ x ∈ Icc 0 xc, Real.exp (Dyn.profW ν β x) ≤ μ / 2 := by
    intro x hx
    have h1 := (FP.hcold x (by rw [← hcm]; exact hx)).1
    have h2 : profE canonK canonK' β ν (mZero canonK canonK' β ν) x =
        Real.exp (Dyn.profW ν β x) := by
      unfold profE Dyn.profW; rw [max_eq_left hx.1, abs_of_nonneg hx.1]
    rw [h2] at h1
    refine h1.trans ?_
    have h3 : P ^ (-(4 : ℝ)) = P ^ (-3 : ℝ) / P := by
      rw [show (-(4 : ℝ)) = -3 - 1 by norm_num, Real.rpow_sub_one hP0.ne']
    rw [h3, div_le_iff₀ hP0]
    have h4 := FR.hμ
    have h5 : μ / 2 * 2 ≤ μ / 2 * P := mul_le_mul_of_nonneg_left hP2 (by linarith)
    linarith
  -- the normalized fuel
  obtain ⟨U', hU'⟩ : ∃ U' : ℝ → ℝ, U' = fun x => L / β * Dyn.profF' ν β x := ⟨_, rfl⟩
  have hUeq : ∀ x, refU0 ν β x = L / β * Dyn.profF ν β x := by
    intro x; unfold refU0; rw [hLeq]; ring
  have hUd : ∀ x, HasDerivAt (refU0 ν β) (U' x) x := by
    intro x
    have h1 := (hfe x).const_mul (L / β)
    rw [hU']
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    exact hUeq t
  have hLβ : 0 < L / β := by positivity
  have hUpos : ∀ x, 0 < refU0 ν β x := fun x => by rw [hUeq]; exact mul_pos hLβ (hfpos x)
  have hU0 : refU0 ν β 0 = 1 := by
    rw [hUeq]
    have h1 : Dyn.profF ν β 0 = β * ν := by unfold Dyn.profF; rw [abs_zero]; exact hf00
    rw [h1]
    calc L / β * (β * ν) = L * ν * (β / β) := by ring
      _ = 1 := by rw [hLν, div_self hβp.ne', one_mul]
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun x => μ - Real.exp (Dyn.profW ν β x) := ⟨_, rfl⟩
  have hkc : Continuous k := by rw [hk]; exact continuous_const.sub hwc.rexp
  have hkb : ∀ x ∈ Icc 0 xc, μ / 2 ≤ k x ∧ k x ≤ μ := by
    intro x hx
    have h1 := hE x hx
    have h2 := Real.exp_pos (Dyn.profW ν β x)
    rw [hk]
    beta_reduce
    constructor <;> linarith
  have hUc : Continuous (refU0 ν β) := continuous_iff_continuousAt.mpr fun x =>
    (hUd x).continuousAt
  -- the flux identity
  have hf'0 : Dyn.profF' ν β 0 = 0 := by
    unfold Dyn.profF'; simp only [le_refl, ↓reduceIte]; exact hSt'.nf
  have hflux : ∀ x ∈ Icc 0 xc, (1 / L) * gmL a L x * U' x =
      -∫ t in (0)..x, k t * gmL a L t * refU0 ν β t := by
    intro x _
    have hd : ∀ t, HasDerivAt (fun t => gmL a L t * (1 / β * Dyn.profF' ν β t))
        (-(k t * gmL a L t * refU0 ν β t)) t := by
      intro t
      have h1 : HasDerivAt (gmL a L) (gmL a L t * (-(a * L * t))) t := by
        have h2 : HasDerivAt (fun t : ℝ => -(a * L * t ^ 2 / 2)) (-(a * L * t)) t := by
          have := (((hasDerivAt_pow 2 t).const_mul (a * L)).div_const 2).neg
          refine this.congr_deriv ?_
          push_cast; ring
        exact h2.exp
      have h3 := h1.mul ((hfe2 t).const_mul (1 / β))
      refine h3.congr_deriv ?_
      have h4 := heq t
      obtain ⟨F2, hF2⟩ : ∃ F2, F2 = steadyF2 a μ ν
          (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) |t| := ⟨_, rfl⟩
      rw [← hF2] at h4 ⊢
      have h5 : F2 = L * (a * t * Dyn.profF' ν β t +
          (Real.exp (Dyn.profW ν β t) - μ) * Dyn.profF ν β t) := by
        have h6 : L * (ν * F2) = F2 := by rw [← mul_assoc, hLν, one_mul]
        rw [← h6, show ν * F2 = a * t * Dyn.profF' ν β t +
          (Real.exp (Dyn.profW ν β t) - μ) * Dyn.profF ν β t by linarith]
      rw [h5, hUeq, hk]
      ring
    have hcont : Continuous fun t => -(k t * gmL a L t * refU0 ν β t) :=
      ((hkc.mul (continuous_gmL a L)).mul hUc).neg
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun t _ => hd t) (hcont.intervalIntegrable _ _)
    rw [intervalIntegral.integral_neg] at h1
    rw [h1, hf'0, hU']
    field_simp
    ring
  -- monotonicity on the cold side
  have hneg : ∀ x ∈ Ioc 0 xc, U' x < 0 := by
    intro x hx
    have hxI : x ∈ Icc 0 xc := Ioc_subset_Icc_self hx
    have hpos : 0 < ∫ t in (0)..x, k t * gmL a L t * refU0 ν β t := by
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (((hkc.mul (continuous_gmL a L)).mul hUc).intervalIntegrable _ _) (fun t ht => ?_) hx.1
      have htI : t ∈ Icc 0 xc := ⟨ht.1.le, ht.2.le.trans hx.2⟩
      exact mul_pos (mul_pos (by linarith [(hkb t htI).1]) (gmL_pos a L t)) (hUpos t)
    have h := hflux x hxI
    have h2 : 0 < 1 / L * gmL a L x := mul_pos (by positivity) (gmL_pos a L x)
    by_contra hcon
    have := mul_nonneg h2.le (not_lt.mp hcon)
    linarith
  have hanti : StrictAntiOn (refU0 ν β) (Icc 0 xc) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hUc.continuousOn fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hUd x).deriv]
    exact hneg x ⟨hx.1, hx.2.le⟩
  have hU1 : ∀ x ∈ Icc 0 xc, refU0 ν β x ≤ 1 := by
    intro x hx
    rw [← hU0]
    exact hanti.antitoneOn ⟨le_rfl, hx.1.trans hx.2⟩ hx hx.1
  -- (H1)
  have hm1 : gmL a L 1 = Real.exp (-(a / (2 * ν))) := by
    unfold gmL; congr 1
    rw [hLeq]; field_simp
  have hH1 : μ ≤ N₁ * gmL a L 1 ∧ gmL a L 1 ≤ N₁ * μ := by
    rw [hm1]
    have hE0 := Real.exp_pos (-(a / (2 * ν)))
    constructor
    · refine hμ2.trans (mul_le_mul_of_nonneg_right ?_ hE0.le)
      rw [hN₁]; linarith
    · exact hμ1.trans (le_mul_of_one_le_left hμ0.le hN₁1)
  have hmxc : gmL a L xc ≤ 2 * gmL a L 1 := by
    rw [gmL_ratio a L 1 xc, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (gmL_pos a L 1).le
    have h1 : a * L * (1 ^ 2 - xc ^ 2) / 2 ≤ 1 / 2 := by
      have h2 : 1 ^ 2 - xc ^ 2 ≤ 2 * δ := by rw [hxcδ]; linarith [sq_nonneg δ]
      have h3 : a * L * (1 ^ 2 - xc ^ 2) ≤ a * L * (2 * δ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : a * L * (2 * δ) = 2 * L * (a * δ) := by ring
      have h5 : 2 * L * (a * δ) ≤ 2 * L * (1 / 4) :=
        mul_le_mul_of_nonneg_left hthr (by positivity)
      linarith
    refine (Real.exp_le_exp.mpr h1).trans ?_
    have h2 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    by_contra hcon
    have h3 := mul_lt_mul'' (not_le.mp hcon) (not_le.mp hcon) (by norm_num) (by norm_num)
    linarith [Real.exp_one_lt_d9]
  obtain ⟨S1, S2, S3⟩ := layer_shape (a := a) (L := L) (μ := μ) (N₁ := N₁) (xc := xc) (k := k)
    (U := refU0 ν β) (U' := U') (by linarith) hL1 hμ0 hN₁1 hxc1 (by linarith) hkc.continuousOn
    (fun x _ => hUd x) hkb hU0 (fun x _ => hUpos x) hU1 hflux hH1 hmxc
    (by rw [← hxe']; linarith)
  rw [← hxe'] at S2 S3
  have hgw : ∀ x, gwNu a ν x = gmL a L x := by
    intro x; unfold gwNu gmL; congr 1; rw [hLeq]; ring
  -- the polynomial comparisons
  have hN2p : 0 < (2 * N₁) ^ 4 := by positivity
  have hB1 : 1 ≤ N₁ * (2 * N₁) ^ 4 := one_le_mul_of_one_le_of_one_le hN₁1
    (one_le_pow₀ (by linarith))
  obtain ⟨B, hB⟩ : ∃ B, B = N₁ * (2 * N₁) ^ 4 := ⟨_, rfl⟩
  rw [← hB] at hB1
  have hNe' : layerNe.eval a = 24 * B * (1 + a) := by rw [hNe, hB]; ring
  have hNN' : layerN.eval a = 96 * B * (1 + a) ^ 2 := by rw [hNN, hB]; ring
  have hNe0 : 0 < layerNe.eval a := by rw [hNe']; positivity
  have hNN0 : 0 < layerN.eval a := by rw [hNN']; positivity
  have h1a2 : 1 ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
  have hNN4 : layerN.eval a = 4 * (1 + a) * layerNe.eval a := by rw [hNN', hNe']; ring
  -- the slope on the edge layer
  have hslope : ∀ x ∈ Icc xe xc, U' x ≤ -(1 / layerNe.eval a) := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 := S3 x hx
    have h2 := hneg x ⟨hx0, hx.2⟩
    rw [abs_of_neg h2] at h1
    have h3 : 1 / layerNe.eval a ≤ 1 / (8 * N₁ * (2 * N₁) ^ 4 * Real.exp (L / 2) * √a / L) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [hNe', div_le_iff₀ hL0]
      have h4 : Real.exp (L / 2) ≤ 3 := by
        have h5 := Real.exp_le_exp.mpr (by linarith : L / 2 ≤ 1)
        linarith [Real.exp_one_lt_d9]
      have h6 : Real.exp (L / 2) * √a ≤ 3 * (1 + a) :=
        mul_le_mul h4 (by linarith) (Real.sqrt_nonneg a) (by norm_num)
      have hB0 : 0 ≤ 8 * B := by linarith
      calc 8 * N₁ * (2 * N₁) ^ 4 * Real.exp (L / 2) * √a
          = 8 * B * (Real.exp (L / 2) * √a) := by rw [hB]; ring
        _ ≤ 8 * B * (3 * (1 + a)) := mul_le_mul_of_nonneg_left h6 hB0
        _ = 24 * B * (1 + a) * 1 := by ring
        _ ≤ 24 * B * (1 + a) * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
    linarith
  -- the fuel
  have hfU : ∀ x, Dyn.profF ν β x = β / L * refU0 ν β x := by
    intro x; rw [hUeq]
    calc Dyn.profF ν β x = (β / β) * (L / L) * Dyn.profF ν β x := by
          rw [div_self hβp.ne', div_self hL0.ne', one_mul, one_mul]
      _ = β / L * (L / β * Dyn.profF ν β x) := by ring
  have hgrow := layer_fuel_growth_f (xe := xe) (xc := xc) (Ne := layerNe.eval a) (β := β) (L := L)
    (U := refU0 ν β) (U' := U') (f := Dyn.profF ν β) (by positivity) (fun x _ => hUd x) hslope
    (fun x _ => hfU x)
  have hβLNe : P / layerN.eval a ≤ β / (L * layerNe.eval a) := by
    rw [hNN4, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : P * L ≤ 2 * β * a * 2 := mul_le_mul hPβa hL2 hL0.le (by positivity)
    have h2 : P * L ≤ β * (4 * (1 + a)) := by
      have : β * (4 * (1 + a)) = 2 * β * a * 2 + 4 * β := by ring
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hNe0.le
    calc P * (L * layerNe.eval a) = P * L * layerNe.eval a := by ring
      _ ≤ β * (4 * (1 + a)) * layerNe.eval a := h3
      _ = β * (4 * (1 + a) * layerNe.eval a) := by ring
  -- the depth
  have hdep : ∀ x ∈ Icc (0 : ℝ) 1, |refDepth ν β x - ∫ t in x..1, thermalV a t| ≤ 13 := by
    intro x hx
    have h1 := F0.hshape x (by rw [abs_of_nonneg hx.1]; exact hx.2)
    rw [abs_of_nonneg hx.1, depth_one_eq_integral] at h1
    rw [DynCold.refDepth_eq]
    have h2 : famA canonK canonK' ν β = a := by rw [haeq]; rfl
    rw [h2] at h1
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  have hN₁a : a ≤ N₁ := by
    rw [hN₁]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ a) ha0.le
    have h2 : a ^ 2 = a * a := by ring
    linarith [sq_nonneg a]
  have hHP : P * Real.exp (-(a / 2)) ≤ N₁ ∧ 1 ≤ N₁ * (P * Real.exp (-(a / 2))) :=
    ⟨hp2.trans hN₁a, one_le_mul_of_one_le_of_one_le hN₁1 hp1⟩
  have hK' : a * (1 - xe) ≤ 1 + 4 * Λ := by
    have h1 : a * (1 - xe) = a * δ + 4 * Λ / L := by
      rw [hxe', hxcδ, ← hΛ]; field_simp; ring
    have h2 : 4 * Λ / L ≤ 4 * Λ := div_le_self (by linarith) hL1
    linarith
  obtain ⟨D1, D2, D3⟩ := layer_depth (a := a) (P := P) (N₁ := N₁) (K := 1 + 4 * Λ) (C := 13)
    (xe := xe) (xc := xc) (d := refDepth ν β) ha0 hP0 (by linarith) hHP (by linarith)
    hxexc.le hxc1 hK' hdep
  have hexpK : Real.exp (1 + 4 * Λ) ≤ 3 * (2 * N₁) ^ 4 := by
    have h1 : Real.exp (4 * Λ) = (2 * N₁) ^ 4 := by
      rw [show 4 * Λ = ((4 : ℕ) : ℝ) * Λ by norm_num, Real.exp_nat_mul, hΛ,
        Real.exp_log (by linarith)]
    rw [Real.exp_add, h1]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_one_lt_d9]) hN2p.le
  have hrate : P / (3 * B) ≤ √a * P / (N₁ * Real.exp (1 + 4 * Λ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : N₁ * Real.exp (1 + 4 * Λ) ≤ 3 * B := by
      have := mul_le_mul_of_nonneg_left hexpK (by linarith : 0 ≤ N₁)
      calc N₁ * Real.exp (1 + 4 * Λ) ≤ N₁ * (3 * (2 * N₁) ^ 4) := this
        _ = 3 * B := by rw [hB]; ring
    have h2 := mul_le_mul_of_nonneg_left h1 hP0.le
    have h3 : P * (3 * B) * 1 ≤ P * (3 * B) * √a :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc P * (N₁ * Real.exp (1 + 4 * Λ)) ≤ P * (3 * B) := h2
      _ ≤ P * (3 * B) * √a := by linarith
      _ = √a * P * (3 * B) := by ring
  have hrate2 : P / layerN.eval a ≤ P / (3 * B) := by
    refine div_le_div_of_nonneg_left hP0.le (by positivity) ?_
    rw [hNN']
    have := mul_le_mul_of_nonneg_left h1a2 (by linarith : (0 : ℝ) ≤ 96 * B)
    linarith
  -- `13N(a) ≤ P`
  have h13 : 13 * layerN.eval a ≤ P := by
    have h1 := hP₃ P (hβ3.trans hPβ)
    have h2 : layerN.eval a ≤ 1492992 * a ^ 12 := by
      rw [layerN_eval]
      have h3 : (1 + a) ^ 2 ≤ (2 * a) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      have h4 : 2 + 4 * a ^ 2 ≤ 6 * a ^ 2 := by
        have : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ (by linarith)
        linarith
      have h5 : (2 + 4 * a ^ 2) ^ 5 ≤ (6 * a ^ 2) ^ 5 := pow_le_pow_left₀ (by positivity) h4 5
      have h6 := mul_le_mul h3 h5 (by positivity) (by positivity)
      calc 48 * ((1 + a) ^ 2 * (2 + 4 * a ^ 2) ^ 5) ≤ 48 * ((2 * a) ^ 2 * (6 * a ^ 2) ^ 5) := by
            linarith
        _ = 1492992 * a ^ 12 := by ring
    have h3 : a ^ 12 ≤ (3 * Real.log P) ^ 12 := pow_le_pow_left₀ ha0.le halog 12
    have h4 : 13 * (1492992 * 3 ^ 12) * Real.log P ^ 12 =
        13 * (1492992 * (3 * Real.log P) ^ 12) := by ring
    linarith
  refine ⟨⟨hxe1, hxexc, hxc1⟩, hE, hanti, S2, fun x hx => ⟨(hUd x).differentiableAt, ?_⟩,
    fun x hx => ⟨?_, ?_⟩, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(hUd x).deriv, hgw]
    refine (S1 x hx).trans (mul_le_mul_of_nonneg_right ?_ hμ0.le)
    rw [hNN']
    have h1 := mul_le_mul_of_nonneg_left h1a2 (by linarith : (0 : ℝ) ≤ 96 * B)
    linarith
  · have h1 := hslope x hx
    rw [(hUd x).deriv, ← one_div]
    have h2 := neg_le_abs (U' x)
    linarith
  · have h1 := hgrow x hx
    have h2 := mul_le_mul_of_nonneg_right hβLNe (by linarith [hx.2] : 0 ≤ xc - x)
    have h3 : P / layerN.eval a * (xc - x) = (xc - x) * P / layerN.eval a := by ring
    linarith
  · have hx0 : 0 ≤ xc := by linarith
    have h1 := (FR.cold xc ⟨hx0, by rw [hxceq]⟩).1
    unfold Dyn.profF
    rw [abs_of_nonneg hx0]
    exact h1
  · have h1 := (S2 x hx).1
    rw [hfU]
    have h2 : β / L * (1 / 2) ≤ β / L * refU0 ν β x :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    refine le_trans ?_ h2
    have h3 : β / 4 ≤ β / L * (1 / 2) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left hL2 hβp.le
      linarith
    refine le_trans ?_ h3
    rw [div_le_div_iff₀ hNN0 (by norm_num)]
    have h4 : 8 * a ≤ layerN.eval a := by
      rw [hNN']
      have h5 : 1 * (1 + a) ≤ (1 + a) * (1 + a) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h6 : 96 * 1 * (1 + a) ^ 2 ≤ 96 * B * (1 + a) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h7 : (1 + a) ^ 2 = (1 + a) * (1 + a) := by ring
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hβp.le
    linarith
  · have h1 := D1 x hx
    have h2 := mul_le_mul_of_nonneg_left (hrate2.trans hrate) (by linarith [hx.2] : 0 ≤ xc - x)
    have h3 : (xc - x) * (P / layerN.eval a) = (xc - x) * P / layerN.eval a := by ring
    linarith
  · have h1 := D2 x hx
    have h2 : 1 / a ≤ xc - xe := by rw [hxe']; linarith
    have h3 := mul_le_mul h2 hrate (by positivity) (by linarith)
    have h4 : 2 * (P / layerN.eval a) ≤ 1 / a * (P / (3 * B)) := by
      rw [hNN', div_mul_div_comm, one_mul, ← mul_div_assoc,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : a ≤ (1 + a) ^ 2 := by linarith [sq_nonneg a, (by ring : (1 + a) ^ 2 = 1 + 2 * a + a ^ 2)]
      have h6 : 6 * a ≤ 96 * (1 + a) ^ 2 := by linarith
      have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ P * B)
      calc 2 * P * (a * (3 * B)) = P * B * (6 * a) := by ring
        _ ≤ P * B * (96 * (1 + a) ^ 2) := h7
        _ = P * (96 * B * (1 + a) ^ 2) := by ring
    have h5 : 13 ≤ P / layerN.eval a := by rw [le_div_iff₀ hNN0]; exact h13
    linarith
  · have h1 := D3 x ⟨hx.1, hx.2.trans hxc1⟩
    refine h1.trans ?_
    have h2 : 2 * a * N₁ + 13 ≤ layerN.eval a := by
      rw [hNN']
      have h3 : N₁ ≤ B := by
        rw [hB]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith))
      have h4 : a * N₁ ≤ a * B := mul_le_mul_of_nonneg_left h3 ha0.le
      have h5 : 1 + a ≤ (1 + a) ^ 2 := by linarith [sq_nonneg a, (by ring : (1 + a) ^ 2 = 1 + 2 * a + a ^ 2)]
      have h6 : 96 * B * (1 + a) ≤ 96 * B * (1 + a) ^ 2 :=
        mul_le_mul_of_nonneg_left h5 (by linarith)
      have h7 : 96 * B * (1 + a) = 96 * B + 96 * (a * B) := by ring
      have h8 : 0 ≤ a * B := by positivity
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hP0.le
    have h4 : (2 * a * N₁ + 13) * P = 2 * a * N₁ * P + 13 * P := by ring
    linarith

/-- **Lemma `rc9:layer` in the statement layer** (`rc9_layer_statement`): it holds for every
`½ ≤ ν < 1` and every admissible cut data (whose analysis cut satisfies `K ≥ 1178`). -/
theorem rc9_layer_statement_holds (ν : ℝ) (C : CutsData) : rc9_layer_statement ν C := by
  intro hν1 hν2
  have hK : 1000 ≤ C.K := by
    have h1 := C.hKin_gt_prof
    have h2 := C.hKout_eq
    have h3 := C.hK_ge_out
    have h4 := C.hH
    have h5 := abs_nonneg innerC0
    linarith
  obtain ⟨β₀, hβ₀, h⟩ := rc9_layer_family hK
  refine ⟨layerN2, layerNe, layerN, 13, β₀, ?_, ?_, by norm_num, hβ₀, fun β hβ => ?_⟩
  · rw [← posPoly_eval_zero, layerN2_eval]; norm_num
  · rw [← posPoly_eval_zero, layerNe_eval]; norm_num
  · obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      h β hβ ν hν1 hν2 _ _ _ _ _ rfl rfl rfl rfl rfl
    exact ⟨h1.antitoneOn, h2, fun x hx => (h3 x hx).2, h4, h5, h6, h7, h8, h9⟩

end ThermoBlowup.EdgeFam
