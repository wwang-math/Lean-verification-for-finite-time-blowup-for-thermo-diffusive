import ThermoBlowup.ColdExistence
import ThermoBlowup.ExtTails
import ThermoBlowup.ExtExplicit
import ThermoBlowup.AssemblyScales
import ThermoBlowup.EigenRowFamily
import ThermoBlowup.DirectRowsFamily

/-!
# Further results in the form of the paper

The assertions of these results are proved in several theorems of other modules. Here they are put together in one statement each.

* `coldv3_asymptotics_stated`: Lemma `coldv3:asymptotics`;
* `coldv3_matching_stated`: Corollary `coldv3:matching`;
* `extcutv4_tails_family`: Lemma `extcutv4:tails`, for every fixed `K > max{10, N + 3, √2(N + 1)}`;
* `directv4_lem_adj_family`: Lemma `directv4:lem:adj`, for every row with Hypotheses `directv4:hyp:E`.
-/

open Real Set Filter Topology MeasureTheory Asymptotics
open scoped ComplexConjugate

namespace ThermoBlowup.Stated

variable {K K' : ℝ → ℝ → ℝ}

/-! ### Lemma `coldv3:asymptotics` and Corollary `coldv3:matching` -/

/-- **Lemma `coldv3:asymptotics`, as stated**: as `b → ∞`, with `σ(b)` the inverse of the first zero and `k(b) = −K′_{σ(b)}(b)`:
`σ(b) = √(2/π)be^{−b²/2}(1 − b^{−2} + O(b^{−4}))`, `k(b) = b − b^{−1} + O(b^{−3})`, `σ′(b)/σ(b) = −b + b^{−1} + O(b^{−3})` and
`d/db log(k(b)/b) = O(b^{−3})`. -/
theorem coldv3_asymptotics_stated (hF : ColdFamily K K') :
    let σ := ColdFamily.sigmaOf K
    let k := fun b => -K' (σ b) b
    (fun b => σ b / (√(2 / π) * b * exp (-b ^ 2 / 2)) - (1 - (b ^ 2)⁻¹)) =O[atTop] (fun b => (b ^ 4)⁻¹) ∧
    (fun b => k b - (b - b⁻¹)) =O[atTop] (fun b => (b ^ 3)⁻¹) ∧
    (fun b => deriv σ b / σ b - (-b + b⁻¹)) =O[atTop] (fun b => (b ^ 3)⁻¹) ∧
    (∀ᶠ b in atTop, DifferentiableAt ℝ (fun b => log (k b / b)) b) ∧
    (fun b => deriv (fun b => log (k b / b)) b) =O[atTop] (fun b => (b ^ 3)⁻¹) := by
  intro σ k
  have h1 := hF.cold_asymptotics
  have h2 := hF.cold_log_k_deriv'
  have hc : 0 < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  refine ⟨?_, ?_, ?_, h2.mono fun b hb => hb.1, ?_⟩
  · refine IsBigO.of_bound (40 / √(2 / π)) ?_
    filter_upwards [h1, eventually_gt_atTop 0] with b hb hb0
    have hD : 0 < √(2 / π) * b * exp (-b ^ 2 / 2) := by positivity
    have e : σ b / (√(2 / π) * b * exp (-b ^ 2 / 2)) - (1 - (b ^ 2)⁻¹) =
        (σ b - √(2 / π) * b * exp (-b ^ 2 / 2) * (1 - 1 / b ^ 2)) / (√(2 / π) * b * exp (-b ^ 2 / 2)) := by
      rw [sub_div, mul_div_cancel_left₀ _ hD.ne', one_div]
    rw [e, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hD, abs_of_pos (by positivity : 0 < (b ^ 4)⁻¹),
      div_le_iff₀ hD]
    refine hb.1.trans (le_of_eq ?_)
    field_simp
  · refine IsBigO.of_bound 18 ?_
    filter_upwards [h1, eventually_gt_atTop 0] with b hb hb0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (b ^ 3)⁻¹), ← div_eq_mul_inv]
    have := hb.2.1
    rwa [one_div] at this
  · refine IsBigO.of_bound 19 ?_
    filter_upwards [h1, eventually_gt_atTop 0] with b hb hb0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (b ^ 3)⁻¹), ← div_eq_mul_inv]
    have := hb.2.2
    rwa [one_div] at this
  · refine IsBigO.of_bound 20 ?_
    filter_upwards [h2, eventually_gt_atTop 0] with b hb hb0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (b ^ 3)⁻¹), ← div_eq_mul_inv]
    exact hb.2

/-- **Corollary `coldv3:matching`, as stated** (`P_* = Pstar`, `Λ = LambdaM`, `μ_K = muK`), with constants that are uniform in
`ν ∈ [1/2, 1]` and `c₀`: the four derivative estimates for `a ≥ A₁`, `|z − c₀| ≤ 1`; for `β > β₀` exactly one root
`a_c(β) ≥ A` of `Λ(a, c₀) = 0`, with `a_c = 2log β + O(log log β)`, `βa_c′ = 2 + O(a_c^{−1})`,
`P_*(a_c) = βa_c(1 + O(a_c^{−1}))`; and `μ_K ≤ Ca/β`, `μ_K/(νP_*²) ≤ C/(β³a)` for `|a − a_c| ≤ 1`, `|z − c₀| ≤ 1`. -/
theorem coldv3_matching_stated (hF : ColdFamily K K') : ∃ C A₁ A β₀ : ℝ, 0 < C ∧ 2 ≤ A₁ ∧ 100 ≤ A ∧ 1 < β₀ ∧
    ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ c₀ β : ℝ,
    (∀ a z, A₁ ≤ a → |z - c₀| ≤ 1 →
      (∃ L, HasDerivAt (fun a => LambdaM K K' β ν c₀ a z) L a ∧
        |L - (-1 / 2 + 1 / (2 * a))| ≤ C * (1 / a ^ 2 + 1 / Pstar a)) ∧
      (∃ L, HasDerivAt (fun z => LambdaM K K' β ν c₀ a z) L z ∧ |L| ≤ C / Pstar a) ∧
      (∃ M, HasDerivAt (fun a => muK K ν c₀ a z) M a ∧
        |M / muK K ν c₀ a z - (-1 / (2 * ν) + 3 / (2 * a))| ≤ C * (1 / a ^ 2 + a / Pstar a)) ∧
      ∃ M, HasDerivAt (fun z => muK K ν c₀ a z) M z ∧ |M| / muK K ν c₀ a z ≤ C * a / Pstar a) ∧
    (β₀ < β →
      (∃! a, A ≤ a ∧ LambdaM K K' β ν c₀ a c₀ = 0) ∧
      let ac := acRoot K K' ν c₀ A β
      A ≤ ac ∧ LambdaM K K' β ν c₀ ac c₀ = 0 ∧ |ac - 2 * log β| ≤ log (log β) + C ∧
      (∃ D, HasDerivAt (acRoot K K' ν c₀ A) D β ∧ |β * D - 2| ≤ C / ac) ∧ |Pstar ac / (β * ac) - 1| ≤ C / ac ∧
      ∀ a z, |a - ac| ≤ 1 → |z - c₀| ≤ 1 →
        muK K ν c₀ a z ≤ C * a / β ∧ muK K ν c₀ a z / (ν * Pstar a ^ 2) ≤ C / (β ^ 3 * a)) := by
  obtain ⟨A₁, hA₁, h1⟩ := hF.matching_derivatives'
  obtain ⟨A, β₀, hA, hβ₀, h2⟩ := hF.matching_root'
  refine ⟨400000, A₁, A, β₀, by norm_num, hA₁, hA, hβ₀, fun ν hν c₀ β => ⟨fun a z ha hz => ?_, fun hβ => ?_⟩⟩
  · obtain ⟨⟨L1, a1, a2⟩, ⟨L2, b1, b2⟩, ⟨M1, c1, c2⟩, M2, d1, d2⟩ := h1 ν hν c₀ β z a ha hz
    have ha0 : 0 < a := by linarith
    have hP : 0 < Pstar a := Pstar_pos ha0
    refine ⟨⟨L1, a1, a2.trans ?_⟩, ⟨L2, b1, b2.trans ?_⟩, ⟨M1, c1, c2.trans ?_⟩, M2, d1, d2.trans ?_⟩
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · exact div_le_div_of_nonneg_right (by norm_num) hP.le
    · exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ha0.le) hP.le
  · obtain ⟨r1, r2, r3, r4, r5, ⟨D, r6, r7⟩, r8⟩ := h2 ν hν c₀ β hβ
    have hβ0 : 0 < β := by linarith
    refine ⟨r1, by linarith, r3, r4.trans (by linarith), ⟨D, r6, r7.trans ?_⟩, ?_, fun a z ha hz => ?_⟩
    · exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
    · have hac : 0 < acRoot K K' ν c₀ A β := by linarith
      have e : Pstar (acRoot K K' ν c₀ A β) / (β * acRoot K K' ν c₀ A β) - 1 =
          (Pstar (acRoot K K' ν c₀ A β) - β * acRoot K K' ν c₀ A β) / (β * acRoot K K' ν c₀ A β) := by
        rw [sub_div, div_self (by positivity)]
      rw [e, abs_div, abs_of_pos (by positivity : 0 < β * acRoot K K' ν c₀ A β), div_le_div_iff₀ (by positivity) hac]
      nlinarith
    · obtain ⟨s1, s2⟩ := r8 a z ha hz
      have ha0 : 0 < a := by linarith [(abs_le.mp ha).1]
      refine ⟨s1.trans ?_, s2⟩
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ha0.le) hβ0.le

/-! ### Lemma `directv4:lem:adj` -/

/-- **Lemma `directv4:lem:adj` (the adjoint system) for the constructed family**: for all large `β`, every row `ψ` with
Hypotheses `directv4:hyp:E` has real Riesz densities `ψ_u = Re ŵ_u`, `ψ_v = Re ŵ_v` that are twice differentiable on `(0, ∞)`,
satisfy `ψ_u′(0) = ψ_v′(0) = 0` and, with `L = ν^{−1}`, `ς = −ψ_u + Lψ_v`, `V₁ = a(L − 1)(aξ² − 1) + L(λ − μ)`, solve
`ψ_u″ + (L − 2)aξψ_u′ − V₁ψ_u + LEς = 0` and `ψ_v″ − aξψ_v′ − λψ_v + Efς = 0` on `(0, ∞)`. -/
theorem directv4_lem_adj_family (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr : CoupledProfile) (lam : ℝ)
      (ψ : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
      HypERow K K' ν β hν1 hν2 ha Pr lam ψ →
      let a := (mZero K K' β ν).2.2.2.1
      let μ := famMu K K' ν β
      let L := ν⁻¹
      ∃ wu wv : ouDomain ha, RowDensities ha ψ wu wv ∧
        ContinuousOn (rowRe ha wu) (Ici 0) ∧ ContinuousOn (rowRe ha wv) (Ici 0) ∧
        ContinuousOn (rowReD ha wu) (Ici 0) ∧ ContinuousOn (rowReD ha wv) (Ici 0) ∧
        rowReD ha wu 0 = 0 ∧ rowReD ha wv 0 = 0 ∧
        ∀ ξ : ℝ, 0 < ξ → HasDerivAt (rowRe ha wu) (rowReD ha wu ξ) ξ ∧ HasDerivAt (rowRe ha wv) (rowReD ha wv ξ) ξ ∧
          let ς := -rowRe ha wu ξ + L * rowRe ha wv ξ
          let V₁ := a * (L - 1) * (a * ξ ^ 2 - 1) + L * (lam - μ)
          (∃ u'' : ℝ, HasDerivAt (rowReD ha wu) u'' ξ ∧
            u'' + (L - 2) * a * ξ * rowReD ha wu ξ - V₁ * rowRe ha wu ξ + L * rowE K K' ν β ξ * ς = 0) ∧
          ∃ v'' : ℝ, HasDerivAt (rowReD ha wv) v'' ξ ∧
            v'' - a * ξ * rowReD ha wv ξ - lam * rowRe ha wv ξ + rowEf K K' ν β ξ * ς = 0 := by
  have hν0 : ν ≠ 0 := by linarith
  obtain ⟨β₀, h1⟩ := eigenRowData_of_hypE hF hν1 hν2
  refine ⟨β₀, fun β hβ ha Pr lam ψ hrow => ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hrow
  obtain ⟨wu, wv, D⟩ := h1 β hβ ha Pr lam ψ e1 e2 e3 e4 e5 e6
  have R := rowODE_of_eigen D
  refine ⟨wu, wv, D.hrep, R.cu, R.cv, R.cu', R.cv', R.u'0, R.v'0, fun ξ hξ => ⟨R.du ξ hξ, R.dv ξ hξ, ⟨_, R.du' ξ hξ, ?_⟩,
    _, R.dv' ξ hξ, ?_⟩⟩
  · rw [e1, e2]
    show _ = _
    unfold rowRe rowReD rowE
    have hμ : famMu K K' ν β = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 := rfl
    rw [hμ]
    field_simp
    ring
  · rw [e3]
    unfold rowRe rowReD rowEf
    ring

/-! ### Lemma `extcutv4:tails` -/

/-- `P ≥ B` for all large `β`, for the maximum-defined scale `P` at the matching zero. -/
lemma asmP_ge (hF : ColdFamily K K') (B : ℝ) : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
    ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
    ∀ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) → B ≤ asmP K K' β ν y ξm := by
  obtain ⟨β₁, h1⟩ := assembled_scales hF
  obtain ⟨β₂, h2⟩ := ext_coefficients hF
  obtain ⟨T, hT⟩ : ∃ T, T = max 20 (3 * log (max B 1)) := ⟨_, rfl⟩
  refine ⟨max (max β₁ β₂) (exp T), fun β hβ ν hν y hy hG ξm hξ0 hmax => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3⟩ := hβ
  have hβ0 : 0 < β := lt_of_lt_of_le (exp_pos _) b3
  have hl : T ≤ log β := by rw [Real.le_log_iff_exp_le hβ0]; exact b3
  have hT20 : 20 ≤ T := by rw [hT]; exact le_max_left _ _
  have hTB : 3 * log (max B 1) ≤ T := by rw [hT]; exact le_max_right _ _
  obtain ⟨ha, -, -⟩ := h1 β b1 ν hν y hy hG
  obtain ⟨ξ', hξ', hmax', -, -, -, -, h3⟩ := h2 β b2 ν hν y hy hG
  have hP : asmP K K' β ν y ξm = asmP K K' β ν y ξ' := by
    unfold asmP; rw [le_antisymm (hmax' ξm hξ0) (hmax ξ' hξ')]
  have hP0 : 0 < asmP K K' β ν y ξ' := Real.sqrt_pos.mpr (by have := hν.1; positivity)
  have hll : log (log β) ≤ log β / 2 := by
    have h4 := Real.log_le_sub_one_of_pos (x := log β / 4) (by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h4
    have h5 : log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (x := (4 : ℝ)) (by norm_num); linarith
    linarith
  have h6 := (abs_le.mp ha).1
  have h7 : log (max B 1) ≤ log (asmP K K' β ν y ξ') := by linarith
  have h8 := (Real.log_le_log_iff (lt_of_lt_of_le one_pos (le_max_right _ _)) hP0).mp h7
  rw [hP]
  exact (le_max_left _ _).trans h8

set_option maxHeartbeats 1600000 in
/-- **Lemma `extcutv4:tails` for the constructed family, as stated.** `P = (2max E/ν)^{1/2}` is the maximum-defined scale,
`V_β = q_βf_β` on `η ≥ c₀ − P` (`x ≥ 0`).
(i) For every `N > 0` and every fixed `K > max{10, N + 3, √2(N + 1)}`, for all large `β`, uniformly in `ν ∈ [1/2, 1]`:
`∫_{η < −K log P}V_β + ∫_{η > K log P}V_β ≤ P^{−N}`, `∫V_β ≤ 2` and `sup_{0 ≤ x ≤ x(−K log P)}e^w ≤ P^{−N}`.
(ii) For every fixed `K ≥ 10`: `∫_{η < −K log P}V_β ≤ CP^{2−K}`, `∫_{η > K log P}V_β ≤ CP^{−K/√2}`,
`sup_{x ≤ x(−K log P)}e^w ≤ CP^{2−K}`.
(iii) `0 ≤ E ≤ CP²/(1 + x)²`, `q_β ≥ c_h > 0` for `η_h ≤ η ≤ η(2)`, `μ ≤ 1` and `log P/2 ≤ a ≤ 3log P`. -/
theorem extcutv4_tails_family (hF : ColdFamily K K') :
    (∀ N Kx : ℝ, 0 < N → 10 < Kx → N + 3 < Kx → √2 * (N + 1) < Kx →
      ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        let P := asmP K K' β ν y ξm
        let V := fun η => momQ K K' β ν y P η * momF K K' β ν y P η
        (∫ η in (innerC0 - P)..(-(Kx * log P)), V η) + (∫ η in Ioi (Kx * log P), V η) ≤ P ^ (-N) ∧
        (∫ η in Ioi (innerC0 - P), V η) ≤ 2 ∧
        ∀ ξ ∈ Icc 0 (1 + (-(Kx * log P) - innerC0) / P), exp (asmW K K' β ν y ξ) ≤ P ^ (-N)) ∧
    (∀ Kx : ℝ, 10 ≤ Kx → ∃ C : ℝ, 0 < C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        let P := asmP K K' β ν y ξm
        let V := fun η => momQ K K' β ν y P η * momF K K' β ν y P η
        (∫ η in (innerC0 - P)..(-(Kx * log P)), V η) ≤ C * P ^ (2 - Kx) ∧
        (∫ η in Ioi (Kx * log P), V η) ≤ C * P ^ (-(Kx / √2)) ∧
        ∀ ξ ∈ Icc 0 (1 + (-(Kx * log P) - innerC0) / P), exp (asmW K K' β ν y ξ) ≤ C * P ^ (2 - Kx)) ∧
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ y ∈ (matchData K K' β ν).box, (matchData K K' β ν).Gt y = 0 →
      ∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν y ξ ≤ asmW K K' β ν y ξm) ∧
        let P := asmP K K' β ν y ξm
        (∀ ξ ≥ 0, 0 < exp (asmW K K' β ν y ξ) ∧ exp (asmW K K' β ν y ξ) ≤ 25 * P ^ 2 / (1 + ξ) ^ 2) ∧
        (∀ ξ, 20 ≤ innerC0 + P * (ξ - 1) → ξ ≤ 2 → 1 / 400 ≤ exp (asmW K K' β ν y ξ) / (ν * P ^ 2)) ∧
        mMu K ν y.2.2.2.1 y.2.2.1 ≤ 1 ∧ log P / 2 ≤ y.2.2.2.1 ∧ y.2.2.2.1 ≤ 3 * log P := by
  refine ⟨fun N Kx hN hK1 hK2 hK3 => ?_, fun Kx hKx => ?_, ext_coefficients hF⟩
  · obtain ⟨C, hC, β₁, h1⟩ := ext_explicit_tails hF (Kx := Kx) hK1.le
    obtain ⟨KN, -, β₂, h2⟩ := ext_tails hF hN
    obtain ⟨β₃, h3⟩ := asmP_ge hF (max (2 * C) 1)
    refine ⟨max (max β₁ β₂) β₃, fun β hβ ν hν y hy hG => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hβ
    obtain ⟨⟨b1, b2⟩, b3⟩ := hβ
    obtain ⟨ξm, hξ0, hmax, k1, k2, k3⟩ := h1 β b1 ν hν y hy hG
    obtain ⟨ξ', hξ', hmax', -, -, k4, -⟩ := h2 β b2 ν hν y hy hG
    have hPP : asmP K K' β ν y ξ' = asmP K K' β ν y ξm := by
      unfold asmP; rw [le_antisymm (hmax ξ' hξ') (hmax' ξm hξ0)]
    rw [hPP] at k4
    have hPB := h3 β b3 ν hν y hy hG ξm hξ0 hmax
    refine ⟨ξm, hξ0, hmax, ?_⟩
    obtain ⟨P, hP⟩ : ∃ P, P = asmP K K' β ν y ξm := ⟨_, rfl⟩
    rw [← hP] at k1 k2 k3 k4 hPB ⊢
    have hP1 : 1 ≤ P := (le_max_right _ _).trans hPB
    have hPC : 2 * C ≤ P := (le_max_left _ _).trans hPB
    have hP0 : 0 < P := by linarith
    have hs2 : (0 : ℝ) < √2 := by positivity
    -- `CP^{−N−1} ≤ P^{−N}/2`
    have hhalf : C * P ^ (-N - 1) ≤ P ^ (-N) / 2 := by
      rw [show (-N - 1 : ℝ) = -N + (-1) by ring, Real.rpow_add hP0, Real.rpow_neg_one]
      have h4 : C * P⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hP0]; linarith
      have h5 := Real.rpow_nonneg hP0.le (-N)
      nlinarith
    have hl : C * P ^ (2 - Kx) ≤ P ^ (-N) / 2 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)) hC.le) hhalf
    have hr : C * P ^ (-(Kx / √2)) ≤ P ^ (-N) / 2 := by
      refine le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 ?_) hC.le) hhalf
      have h6 : N + 1 ≤ Kx / √2 := by rw [le_div_iff₀ hs2]; linarith
      linarith
    have hpos := Real.rpow_nonneg hP0.le (-N)
    exact ⟨by linarith, k4, fun ξ hξ => (k1 ξ hξ).trans (by linarith)⟩
  · obtain ⟨C, hC, β₁, h1⟩ := ext_explicit_tails hF hKx
    refine ⟨C, hC, β₁, fun β hβ ν hν y hy hG => ?_⟩
    obtain ⟨ξm, hξ0, hmax, k1, k2, k3⟩ := h1 β hβ ν hν y hy hG
    exact ⟨ξm, hξ0, hmax, k2, k3, k1⟩

end ThermoBlowup.Stated
