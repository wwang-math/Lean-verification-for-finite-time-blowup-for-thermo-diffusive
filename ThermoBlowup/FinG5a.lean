/-
Copyright (c) 2026. All rights reserved.

# Round 12 Track G (Part 5a): Adjoint `D*` Continuity, 1D IBP, and `init_phase_eq_at_zero`

For `Φ : FinalData ν wPin` (`PF := Φ.PF`), this module proves the exact chart phase equation at
`s = 0` under ONLY `ChartCtx + IsChartTrajOn'` (NO `IsFullPhysicalSol` needed!):
1. **`mem_ouDomain_of_free_pert`**: perturbed free adjoint graph theorem for
   `freeOp ha hν1 hν2 - δa • dilOp ha` with `|δa| ≤ a / 14` (works for both signs of `δa`, and
   also for `ouGen ha = freeOp ha (1/2 ≤ 1) (1 ≤ 1)`!).
2. **`central_Dstar_tendsto_pack` / `central_Dstar_tendsto_final`**: for every `i : ModeIdx` and
   every `β₀ > β_adj`, the canonical Riesz representers `(wu β, wv β)` of `Φ.modes.Ψ i β₀ h₀ β`
   lie in `ouDomain ha₀` near `β₀` and satisfy `wu β → wu β₀`, `wv β → wv β₀`,
   `DstarOp ha₀ (wu β) → DstarOp ha₀ (wu β₀)`, `DstarOp ha₀ (wv β) → DstarOp ha₀ (wv β₀)` in
   `Lp ℂ 2 (ouMeasure a₀)` as `β → β₀`.
3. **Two 1D IBP identities** (`inner_dynDilOp_eq_DstarOp` and `inner_deriv_eq_DstarOp_sub`):
   eliminate spatial derivatives `deriv u` and `deriv g` in favor of `DstarOp` so right-limits
   `t → 0⁺` of `σ(DV)` and `σ(-2 d λ χ' Z_x)` only require joint continuity of `(F, T)` up to
   `τ = 0` (`IsClassicalSolution.cont_F/cont_T`), NOT continuity of `dSpace F, dSpace T`!
4. **`init_phase_eq_at_zero_pack` / `init_phase_eq_at_zero_final`**: under `ChartCtx` +
   `IsChartTrajOn'` on `Icc 0 s₁` + `C¹` initial data `(F₀, T₀)` on `Ioi 0` with bounded
   `dilOp (cutV 0)` on `Ioo 0 X₀`, proves the exact identity
   `derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG = chartPhaseRhsH0 ... (Icc 0 s₁) 0 hβ`.
-/
import ThermoBlowup.FinG2
import ThermoBlowup.FreeGraph
import ThermoBlowup.AdjointRow

open Real Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff ComplexConjugate Classical

namespace ThermoBlowup.Dyn.Final.G

open ThermoBlowup ThermoBlowup.Dyn ThermoBlowup.Dyn.Final ThermoBlowup.Dyn.Final.M
open ThermoBlowup.Exact ThermoBlowup.Reg ThermoBlowup.Modes
open ThermoBlowup.Wave2 ThermoBlowup.CentralCol

/-! ### 1. Perturbed Free Adjoint Graph & `DstarOp` Continuity in `β` -/

private lemma freeOp_one_eq_ouGen {a : ℝ} (ha : 0 < a) (u : ouDomain ha) :
    freeOp ha (by norm_num : (1 / 2 : ℝ) ≤ 1) le_rfl u = ouGen ha u := by
  rw [freeOp_eq]
  simp

private lemma dilOp_zero' {a : ℝ} (ha : 0 < a) :
    ThermoBlowup.dilOp ha (0 : ouDomain ha) = 0 := by
  apply (hermiteBasis ha).repr.injective
  apply lp.ext
  funext n
  rw [repr_dilOp, Submodule.coe_zero, map_zero]
  simp [dilCoeff]

private lemma ouGen_zero'' {a : ℝ} (ha : 0 < a) :
    ouGen ha (0 : ouDomain ha) = 0 := by
  apply (hermiteBasis ha).repr.injective
  apply lp.ext
  funext n
  rw [repr_ouGen, Submodule.coe_zero, map_zero]
  simp

private lemma DstarOp_sub {a : ℝ} (ha : 0 < a) (u v : ouDomain ha) :
    DstarOp ha (u - v) = DstarOp ha u - DstarOp ha v := by
  apply (hermiteBasis ha).repr.injective
  apply lp.ext
  funext n
  rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_DstarOp, repr_DstarOp, repr_DstarOp]
  have hsub : ((hermiteBasis ha).repr ((u - v : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) =
      fun k => ((hermiteBasis ha).repr (u : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k -
        ((hermiteBasis ha).repr (v : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) k := by
    funext k
    change ((hermiteBasis ha).repr ((u : Lp ℂ 2 (ouMeasure a)) - (v : Lp ℂ 2 (ouMeasure a))) : ℕ → ℂ) k = _
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply]
  rw [hsub]
  cases n with
  | zero => simp [DCoeff]
  | succ m => simp only [DCoeff]; ring

/-- Perturbed free adjoint graph theorem: for `ν ∈ [1/2, 1]` and `|δa| ≤ a / 14`, if
`⟨(𝒜_ν - δa · x∂) u, w⟩ = ⟨u, f⟩` for all `u ∈ ouDomain ha`, then `w ∈ ouDomain ha` and
`‖D* w‖ ≤ 16 ‖w‖ + (14 / a) ‖f‖`. -/
theorem mem_ouDomain_of_free_pert {a ν δa : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hδa : |δa| ≤ a / 14) (w f : Lp ℂ 2 (ouMeasure a))
    (h : ∀ u : ouDomain ha,
      inner ℂ (freeOp ha hν1 hν2 u - (δa : ℂ) • ThermoBlowup.dilOp ha u) w =
        inner ℂ (u : Lp ℂ 2 (ouMeasure a)) f) :
    ∃ hw : w ∈ ouDomain ha,
      ‖DstarOp ha ⟨w, hw⟩‖ ≤ 16 * ‖w‖ + 14 / a * ‖f‖ := by
  set c := ((hermiteBasis ha).repr w : ℕ → ℂ) with hc
  set d := ((hermiteBasis ha).repr f : ℕ → ℂ) with hd
  -- Step 1: exact Hermite recursion for `n + 1`
  have hrec : ∀ n : ℕ,
      d (n + 1) = -((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1) -
        ((((1 - ν) * a + δa) * sH n : ℝ) : ℂ) * c n := by
    intro n
    let e1 : ouDomain ha := ⟨hermiteBasis ha (n + 1), hermiteBasis_mem_ouDomain ha (n + 1)⟩
    have hn := h e1
    -- Express `freeOp e1` and `dilOp e1` in terms of `hermiteBasis ha (n+1)` and `hermiteBasis ha n`
    have hT : freeOp ha hν1 hν2 e1 - (δa : ℂ) • ThermoBlowup.dilOp ha e1 =
        (-((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ)) • hermiteBasis ha (n + 1) +
        (-((((1 - ν) * a + δa) * sH n : ℝ) : ℂ)) • hermiteBasis ha n := by
      apply (hermiteBasis ha).repr.injective
      apply lp.ext
      funext k
      rw [map_sub, map_smul, map_add, map_smul, map_smul,
        lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_add, lp.coeFn_smul, lp.coeFn_smul,
        Pi.sub_apply, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, repr_freeOp, repr_dilOp]
      have hre : ∀ m, ((hermiteBasis ha).repr (hermiteBasis ha m) : ℕ → ℂ) k = if k = m then 1 else 0 := fun m => by
        rw [HilbertBasis.repr_apply_apply]
        exact orthonormal_iff_ite.mp (hermiteBasis ha).orthonormal k m
      have hre1 : ∀ m, ((hermiteBasis ha).repr (e1 : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) m =
          if m = n + 1 then 1 else 0 := fun m => by
        change ((hermiteBasis ha).repr (hermiteBasis ha (n + 1)) : ℕ → ℂ) m = _
        rw [HilbertBasis.repr_apply_apply]
        exact orthonormal_iff_ite.mp (hermiteBasis ha).orthonormal m (n + 1)
      simp only [dilCoeff, hre, hre1]
      by_cases hk1 : k = n + 1
      · subst hk1
        have hne1 : ¬(n + 1 = n) := by omega
        have hne2 : ¬(n + 1 + 1 = n + 1) := by omega
        simp only [↓reduceIte, hne1, hne2]
        push_cast; ring
      · by_cases hk0 : k = n
        · subst hk0
          simp only [hk1, ↓reduceIte]
          have hsH_eq : √(2 + (k : ℝ) * 6 + (k : ℝ) ^ 2 * 4) = sH k := by
            unfold sH; congr 1; ring
          push_cast; ring_nf
          rw [hsH_eq]; ring
        · have hne2 : ¬(k + 1 = n + 1) := by omega
          simp only [hk1, hk0, hne2, ↓reduceIte]
          ring
    rw [hT, inner_add_left, inner_smul_left, inner_smul_left] at hn
    have hconj1 : conj (-((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ)) =
        -((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
      rw [map_neg, Complex.conj_ofReal]
    have hconj2 : conj (-((((1 - ν) * a + δa) * sH n : ℝ) : ℂ)) =
        -((((1 - ν) * a + δa) * sH n : ℝ) : ℂ) := by
      rw [map_neg, Complex.conj_ofReal]
    rw [hconj1, hconj2] at hn
    have hinner : ∀ m, inner ℂ (hermiteBasis ha m) w = c m := fun m => by
      rw [hc]; exact (HilbertBasis.repr_apply_apply (hermiteBasis ha) w m).symm
    have hinnerf : inner ℂ (e1 : Lp ℂ 2 (ouMeasure a)) f = d (n + 1) := by
      rw [hd]; exact (HilbertBasis.repr_apply_apply (hermiteBasis ha) f (n + 1)).symm
    rw [hinner (n + 1), hinner n, hinnerf] at hn
    linear_combination -hn
  -- Step 2: one-step squared recursion
  have hstep : ∀ n : ℕ,
      ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 ≤
        5 * (‖d (n + 1)‖ ^ 2 / a ^ 2) + 4 * ‖c n‖ ^ 2 + (3 / 4 : ℝ) * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    intro n
    have e := hrec n
    have e2 : ((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1) =
        -(d (n + 1)) - ((((1 - ν) * a + δa) * sH n : ℝ) : ℂ) * c n := by
      rw [e]; ring
    have hδb := abs_le.mp hδa
    have ha_pert : (13 / 7 : ℝ) * a ≤ 2 * (a + δa) := by linarith
    have hs0 := sH_nonneg n
    have hcoef_le : |(1 - ν) * a + δa| ≤ (4 / 7 : ℝ) * a := by
      rw [abs_le]; constructor <;> nlinarith
    have h1 : ‖((2 * (a + δa) * ((n : ℝ) + 1) : ℝ) : ℂ) * c (n + 1)‖ =
        2 * (a + δa) * ((n : ℝ) + 1) * ‖c (n + 1)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
    have h2 : ‖((((1 - ν) * a + δa) * sH n : ℝ) : ℂ) * c n‖ ≤
        (8 / 7 : ℝ) * a * ((n : ℝ) + 1) * ‖c n‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs0]
      have hs := sH_le n
      have h3 : |(1 - ν) * a + δa| * sH n ≤ ((4 / 7 : ℝ) * a) * (2 * ((n : ℝ) + 1)) :=
        mul_le_mul hcoef_le hs hs0 (by positivity)
      calc |(1 - ν) * a + δa| * sH n * ‖c n‖
          ≤ ((4 / 7 : ℝ) * a * (2 * ((n : ℝ) + 1))) * ‖c n‖ :=
            mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = (8 / 7 : ℝ) * a * ((n : ℝ) + 1) * ‖c n‖ := by ring
    have htri := (norm_sub_le (-(d (n + 1))) (((((1 - ν) * a + δa) * sH n : ℝ) : ℂ) * c n)).trans
      (add_le_add (by rw [norm_neg]) h2)
    rw [← e2, h1] at htri
    have hdiv : ((n : ℝ) + 1) * ‖c (n + 1)‖ ≤
        ‖d (n + 1)‖ / a + (2 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖) := by
      have hpos : 0 < (13 / 7 : ℝ) * a := by positivity
      have hmul : (13 / 7 : ℝ) * a * (((n : ℝ) + 1) * ‖c (n + 1)‖) ≤
          (13 / 7 : ℝ) * a * (‖d (n + 1)‖ / a + (2 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖)) := by
        have hLHS : (13 / 7 : ℝ) * a * (((n : ℝ) + 1) * ‖c (n + 1)‖) ≤
            2 * (a + δa) * ((n : ℝ) + 1) * ‖c (n + 1)‖ := by
          have := mul_le_mul_of_nonneg_right ha_pert (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + 1) (norm_nonneg (c (n + 1))))
          linarith
        have hRHS : (13 / 7 : ℝ) * a * (‖d (n + 1)‖ / a + (2 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖)) =
            (13 / 7 : ℝ) * ‖d (n + 1)‖ + (26 / 21 : ℝ) * a * ((n : ℝ) + 1) * ‖c n‖ := by
          field_simp; ring
        rw [hRHS]
        have hd0 : 0 ≤ ‖d (n + 1)‖ := norm_nonneg _
        have hc0 : 0 ≤ a * ((n : ℝ) + 1) * ‖c n‖ := by positivity
        linarith
      exact le_of_mul_le_mul_left hmul hpos
    have hsq : (((n : ℝ) + 1) * ‖c (n + 1)‖) ^ 2 ≤
        (‖d (n + 1)‖ / a + (2 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv 2
    have hsplit : (‖d (n + 1)‖ / a + (2 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖)) ^ 2 ≤
        5 * (‖d (n + 1)‖ / a) ^ 2 + (5 / 9 : ℝ) * (((n : ℝ) + 1) * ‖c n‖) ^ 2 := by
      nlinarith [sq_nonneg (2 * (‖d (n + 1)‖ / a) - (1 / 3 : ℝ) * (((n : ℝ) + 1) * ‖c n‖))]
    have hpoly : (5 / 9 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ 4 + (3 / 4 : ℝ) * (n : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((n : ℝ) - 20 / 7)]
    have hpoly' : (5 / 9 : ℝ) * (((n : ℝ) + 1) * ‖c n‖) ^ 2 ≤
        4 * ‖c n‖ ^ 2 + (3 / 4 : ℝ) * (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hpoly (sq_nonneg ‖c n‖)
      linarith
    have hdiv_sq : (‖d (n + 1)‖ / a) ^ 2 = ‖d (n + 1)‖ ^ 2 / a ^ 2 := div_pow _ _ 2
    rw [hdiv_sq] at hsplit
    have hlhs : (((n : ℝ) + 1) * ‖c (n + 1)‖) ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := mul_pow _ _ 2
    linarith
  -- Step 3: sum `n = 0 .. N - 1` to get `Summable` and `w ∈ ouDomain ha`
  have hW : ‖w‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := norm_sq_eq_tsum_repr ha w
  have hF : ‖f‖ ^ 2 = ∑' n, ‖d n‖ ^ 2 := norm_sq_eq_tsum_repr ha f
  have hcs : Summable fun n => ‖c n‖ ^ 2 := summable_repr_sq ha w
  have hds : Summable fun n => ‖d n‖ ^ 2 := summable_repr_sq ha f
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 ≤
      20 * (‖f‖ ^ 2 / a ^ 2) + 16 * ‖w‖ ^ 2 := by
    intro N
    have hsum := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => hstep n
    simp only [mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum
    have hsh : ∑ n ∈ Finset.range N, (n : ℝ) ^ 2 * ‖c n‖ ^ 2 ≤
        ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 := by
      cases N with
      | zero => simp
      | succ M =>
        rw [Finset.sum_range_succ' (fun n => (n : ℝ) ^ 2 * ‖c n‖ ^ 2) M]
        simp only [Nat.cast_zero, zero_pow two_ne_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
        rw [Finset.sum_range_succ (fun n => ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2) M]
        linarith [mul_nonneg (sq_nonneg ((M : ℝ) + 1)) (sq_nonneg ‖c (M + 1)‖)]
    have hc_le : ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      rw [hW]; exact hcs.sum_le_tsum (Finset.range N) fun n _ => sq_nonneg _
    have hd_le : ∑ n ∈ Finset.range N, ‖d (n + 1)‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hds1 : Summable fun n => ‖d (n + 1)‖ ^ 2 := (summable_nat_add_iff 1).mpr hds
      have h1 := hds1.sum_le_tsum (Finset.range N) fun n _ => sq_nonneg _
      have h2 : ∑' n, ‖d (n + 1)‖ ^ 2 ≤ ∑' n, ‖d n‖ ^ 2 := by
        rw [hds.tsum_eq_zero_add]; linarith [sq_nonneg ‖d 0‖]
      rw [hF]; exact h1.trans h2
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hdiv_le : (∑ n ∈ Finset.range N, ‖d (n + 1)‖ ^ 2) / a ^ 2 ≤ ‖f‖ ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_right hd_le ha2.le
    linarith
  have hsum_succ : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 2 * ‖c (n + 1)‖ ^ 2 :=
    summable_of_sum_range_le (fun n => by positivity) hpart
  have hsum_n : Summable fun n : ℕ => (n : ℝ) ^ 2 * ‖c n‖ ^ 2 := by
    rw [← summable_nat_add_iff 1]
    exact hsum_succ.congr fun n => by push_cast; rfl
  have hw : w ∈ ouDomain ha := mem_ouDomain_of_summable ha w hsum_n
  -- Step 4: apply `FreeGraph.free_adjoint_graph` to `(w, f - (δa : ℂ) • DstarOp ⟨w, hw⟩)`
  have hadj : ∀ u : ouDomain ha, inner ℂ (freeOp ha hν1 hν2 u) w =
      inner ℂ (u : Lp ℂ 2 (ouMeasure a)) (f - (δa : ℂ) • DstarOp ha ⟨w, hw⟩) := by
    intro u
    have hu := h u
    have hD := DstarOp_adjoint ha u ⟨w, hw⟩
    rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hu
    rw [inner_neg_left] at hD
    rw [inner_sub_right, inner_smul_right]
    linear_combination hu - (δa : ℂ) * hD
  obtain ⟨_, _, hDstar_le, _⟩ := free_adjoint_graph ha hν1 hν2 w (f - (δa : ℂ) • DstarOp ha ⟨w, hw⟩) hadj
  have hnorm_rhs : ‖f - (δa : ℂ) • DstarOp ha ⟨w, hw⟩‖ ≤ ‖f‖ + |δa| * ‖DstarOp ha ⟨w, hw⟩‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have h7 : 7 / a * |δa| ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hδa (by positivity : 0 ≤ 7 / a)
    calc 7 / a * |δa| ≤ 7 / a * (a / 14) := this
      _ = 1 / 2 := by field_simp; ring
  have h7D : 7 / a * (|δa| * ‖DstarOp ha ⟨w, hw⟩‖) ≤ (1 / 2 : ℝ) * ‖DstarOp ha ⟨w, hw⟩‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
  have hcomb : ‖DstarOp ha ⟨w, hw⟩‖ ≤ 8 * ‖w‖ + 7 / a * ‖f‖ + (1 / 2 : ℝ) * ‖DstarOp ha ⟨w, hw⟩‖ := by
    have hm := mul_le_mul_of_nonneg_left hnorm_rhs (by positivity : 0 ≤ 7 / a)
    linarith
  have h14 : 2 * (7 / a * ‖f‖) = 14 / a * ‖f‖ := by ring
  exact ⟨hw, by linarith⟩

set_option maxHeartbeats 1600000 in
/-- Core `SmoothPack` `DstarOp` continuity theorem: for every `i : ModeIdx` and every `β₀ > β_adj`,
the canonical Riesz representers `(wu β, wv β)` of `Φ.modes.Ψ i β₀ h₀ β` lie in `ouDomain ha₀`
near `β₀` and satisfy `wu β → wu β₀`, `wv β → wv β₀`,
`DstarOp ha₀ (wu β) → DstarOp ha₀ (wu β₀)`, `DstarOp ha₀ (wv β) → DstarOp ha₀ (wv β₀)` as `β → β₀`. -/
theorem central_Dstar_tendsto_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ∃ β_adj : ℝ, max βmin 1 ≤ β_adj ∧ Φ.modes.βs ≤ β_adj ∧
      ∀ β₀ (h₀ : βmin ≤ β₀), β_adj < β₀ → ∀ i : ModeIdx,
        let D₀ := Φ.PF.coupled β₀ h₀
        let a₀ := refA ν β₀
        let ha₀ := D₀.ha
        let H₀ := Lp ℂ 2 (ouMeasure a₀)
        let wu : ℝ → H₀ := fun β =>
          (InnerProductSpace.toDual ℂ H₀).symm
            ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inl ℂ H₀ H₀))
        let wv : ℝ → H₀ := fun β =>
          (InnerProductSpace.toDual ℂ H₀).symm
            ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inr ℂ H₀ H₀))
        (∀ β (U : H₀ × H₀), Φ.modes.Ψ i β₀ h₀ β U = inner ℂ (wu β) U.1 + inner ℂ (wv β) U.2) ∧
        (∀ᶠ β in 𝓝 β₀, wu β ∈ ouDomain ha₀ ∧ wv β ∈ ouDomain ha₀) ∧
        ∃ (hwu₀ : wu β₀ ∈ ouDomain ha₀) (hwv₀ : wv β₀ ∈ ouDomain ha₀),
          Tendsto wu (𝓝 β₀) (𝓝 (wu β₀)) ∧
          Tendsto wv (𝓝 β₀) (𝓝 (wv β₀)) ∧
          Tendsto (fun β => if h : wu β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wu β, h⟩ else 0)
            (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wu β₀, hwu₀⟩)) ∧
          Tendsto (fun β => if h : wv β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wv β, h⟩ else 0)
            (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wv β₀, hwv₀⟩)) := by
  have hνI' : ν ∈ Icc (1 / 2 : ℝ) 1 := hνI Φ
  obtain ⟨β₁, h1⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨hA_c1, hMu_c1, -, hE_c1, hR_c1, -⟩ := h1 ν hνI'
  let β_adj : ℝ := max (max βmin 1) (max Φ.modes.βs β₁)
  refine ⟨β_adj, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), fun β₀ h₀ hβ₀ i => ?_⟩
  have hbs : Φ.modes.βs < β₀ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hβ₀
  have hb1 : β₁ < β₀ := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ₀
  let D₀ := Φ.PF.coupled β₀ h₀
  let a₀ := refA ν β₀
  let ha₀ := D₀.ha
  let H₀ := Lp ℂ 2 (ouMeasure a₀)
  let wu : ℝ → H₀ := fun β =>
    (InnerProductSpace.toDual ℂ H₀).symm
      ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inl ℂ H₀ H₀))
  let wv : ℝ → H₀ := fun β =>
    (InnerProductSpace.toDual ℂ H₀).symm
      ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inr ℂ H₀ H₀))
  -- (1) Exact Riesz representation formula
  have hrep : ∀ β (U : H₀ × H₀), Φ.modes.Ψ i β₀ h₀ β U = inner ℂ (wu β) U.1 + inner ℂ (wv β) U.2 := by
    intro β U
    dsimp only [wu, wv]
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
    congr 1; ext <;> simp
  -- (2) Continuity of `wu`, `wv`, `lam`, `δa`, and `physMultPert` at `β₀`
  have hΨ_cont : ContinuousAt (Φ.modes.Ψ i β₀ h₀) β₀ := (Φ.modes.Ψ_C1 i β₀ h₀ hbs).continuousAt
  have hwu_cont : ContinuousAt wu β₀ := by
    have hcomp : ContinuousAt (fun β => (Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inl ℂ H₀ H₀)) β₀ :=
      ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) ℂ).flip (ContinuousLinearMap.inl ℂ H₀ H₀)).continuous.continuousAt.comp hΨ_cont
    exact (InnerProductSpace.toDual ℂ H₀).symm.continuous.continuousAt.comp hcomp
  have hwv_cont : ContinuousAt wv β₀ := by
    have hcomp : ContinuousAt (fun β => (Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inr ℂ H₀ H₀)) β₀ :=
      ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) ℂ).flip (ContinuousLinearMap.inr ℂ H₀ H₀)).continuous.continuousAt.comp hΨ_cont
    exact (InnerProductSpace.toDual ℂ H₀).symm.continuous.continuousAt.comp hcomp
  have hlam_cont : ContinuousAt (Φ.lam i) β₀ := (Φ.modes.lam_C1 i β₀ hbs).continuousAt
  let δa : ℝ → ℝ := fun β => ProfileC1.refA canonK canonK' ν β - a₀
  have hδa_cont : ContinuousAt δa β₀ :=
    ((hA_c1.contDiffAt (Ici_mem_nhds hb1)).continuousAt).sub continuousAt_const
  have hδa0 : δa β₀ = 0 := sub_self _
  let M : ℝ → (H₀ × H₀) →L[ℂ] (H₀ × H₀) := physMultPert canonK canonK' ν β₀ ha₀
  have hM_c1 := physMultPert_C1 (K := canonK) (K' := canonK') (ν := ν) (β₁ := β₁) (β₀ := β₀)
    ha₀ hMu_c1 hE_c1 hR_c1
  have hM_cont : ContinuousAt M β₀ := (hM_c1.1.contDiffAt (Ioi_mem_nhds hb1)).continuousAt
  have hM0 : M β₀ = 0 := physMultPert_self canonK canonK' ν β₀ ha₀
  -- Block components of `M β` as operators `H₀ →L[ℂ] H₀`
  let M11 : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    ((ContinuousLinearMap.fst ℂ H₀ H₀).comp (M β)).comp (ContinuousLinearMap.inl ℂ H₀ H₀)
  let M12 : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    ((ContinuousLinearMap.fst ℂ H₀ H₀).comp (M β)).comp (ContinuousLinearMap.inr ℂ H₀ H₀)
  let M21 : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    ((ContinuousLinearMap.snd ℂ H₀ H₀).comp (M β)).comp (ContinuousLinearMap.inl ℂ H₀ H₀)
  let M22 : ℝ → H₀ →L[ℂ] H₀ := fun β =>
    ((ContinuousLinearMap.snd ℂ H₀ H₀).comp (M β)).comp (ContinuousLinearMap.inr ℂ H₀ H₀)
  have hM11_c : ContinuousAt M11 β₀ := by
    have h1 := ((ContinuousLinearMap.compL ℂ (H₀ × H₀) (H₀ × H₀) H₀) (ContinuousLinearMap.fst ℂ H₀ H₀)).continuous.continuousAt.comp hM_cont
    exact ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) H₀).flip (ContinuousLinearMap.inl ℂ H₀ H₀)).continuous.continuousAt.comp h1
  have hM12_c : ContinuousAt M12 β₀ := by
    have h1 := ((ContinuousLinearMap.compL ℂ (H₀ × H₀) (H₀ × H₀) H₀) (ContinuousLinearMap.fst ℂ H₀ H₀)).continuous.continuousAt.comp hM_cont
    exact ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) H₀).flip (ContinuousLinearMap.inr ℂ H₀ H₀)).continuous.continuousAt.comp h1
  have hM21_c : ContinuousAt M21 β₀ := by
    have h1 := ((ContinuousLinearMap.compL ℂ (H₀ × H₀) (H₀ × H₀) H₀) (ContinuousLinearMap.snd ℂ H₀ H₀)).continuous.continuousAt.comp hM_cont
    exact ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) H₀).flip (ContinuousLinearMap.inl ℂ H₀ H₀)).continuous.continuousAt.comp h1
  have hM22_c : ContinuousAt M22 β₀ := by
    have h1 := ((ContinuousLinearMap.compL ℂ (H₀ × H₀) (H₀ × H₀) H₀) (ContinuousLinearMap.snd ℂ H₀ H₀)).continuous.continuousAt.comp hM_cont
    exact ((ContinuousLinearMap.compL ℂ H₀ (H₀ × H₀) H₀).flip (ContinuousLinearMap.inr ℂ H₀ H₀)).continuous.continuousAt.comp h1
  -- Adjoint RHS `fu β`, `fv β` (continuous at `β₀`!)
  let Vop : H₀ →L[ℂ] H₀ := D₀.prof.Vm.op
  let Bop : H₀ →L[ℂ] H₀ := D₀.prof.Bm.op
  let Cop : H₀ →L[ℂ] H₀ := (D₀.prof.Cm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1)).op
  let Rop : H₀ →L[ℂ] H₀ := (D₀.prof.Rm (ν := ν) (lt_of_lt_of_le (by norm_num) D₀.hν1)).op
  let fu : ℝ → H₀ := fun β =>
    ((Φ.lam i β : ℝ) : ℂ) • wu β - Vop.adjoint (wu β) - Cop.adjoint (wv β) -
      (M11 β).adjoint (wu β) - (M21 β).adjoint (wv β)
  let fv : ℝ → H₀ := fun β =>
    ((Φ.lam i β : ℝ) : ℂ) • wv β - Bop.adjoint (wu β) - Rop.adjoint (wv β) -
      (M12 β).adjoint (wu β) - (M22 β).adjoint (wv β)
  have hfu_cont : ContinuousAt fu β₀ := by
    have ha1 := (Complex.continuous_ofReal.continuousAt.comp hlam_cont).smul hwu_cont
    have ha2 := Vop.adjoint.continuous.continuousAt.comp hwu_cont
    have ha3 := Cop.adjoint.continuous.continuousAt.comp hwv_cont
    have ha4 := ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp hM11_c).clm_apply hwu_cont)
    have ha5 := ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp hM21_c).clm_apply hwv_cont)
    exact (((ha1.sub ha2).sub ha3).sub ha4).sub ha5
  have hfv_cont : ContinuousAt fv β₀ := by
    have ha1 := (Complex.continuous_ofReal.continuousAt.comp hlam_cont).smul hwv_cont
    have ha2 := Bop.adjoint.continuous.continuousAt.comp hwu_cont
    have ha3 := Rop.adjoint.continuous.continuousAt.comp hwv_cont
    have ha4 := ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp hM12_c).clm_apply hwu_cont)
    have ha5 := ((ContinuousLinearMap.adjoint.continuous.continuousAt.comp hM22_c).clm_apply hwv_cont)
    exact (((ha1.sub ha2).sub ha3).sub ha4).sub ha5
  -- (3) Exact weak adjoint identities whenever `Ψ_eig` holds
  have hweak_of_eig : ∀ β,
      (∀ w : dom0Submodule ha₀, Φ.modes.Ψ i β₀ h₀ β (opDom D₀ β w) =
        (Φ.lam i β : ℂ) * Φ.modes.Ψ i β₀ h₀ β (dom0Incl ha₀ w)) →
      (∀ u : ouDomain ha₀,
        inner ℂ (freeOp ha₀ D₀.hν1 D₀.hν2 u - (δa β : ℂ) • ThermoBlowup.dilOp ha₀ u) (wu β) =
          inner ℂ (u : H₀) (fu β)) ∧
      (∀ v : ouDomain ha₀,
        inner ℂ (freeOp ha₀ (by norm_num) le_rfl v - (δa β : ℂ) • ThermoBlowup.dilOp ha₀ v) (wv β) =
          inner ℂ (v : H₀) (fv β)) := by
    intro β heig
    constructor
    · intro u
      let U1 : (ouDomain ha₀).prod (ouDomain ha₀) :=
        ⟨(u.1, 0), Submodule.mem_prod.mpr ⟨u.2, Submodule.zero_mem _⟩⟩
      let w1 : dom0Submodule ha₀ := dom0OfDom ha₀ U1
      have h1 := heig w1
      rw [hrep β, hrep β] at h1
      have hinc : dom0Incl ha₀ w1 = (u.1, 0) := rfl
      have hop1 : (opDom D₀ β w1).1 =
          (freeOp ha₀ D₀.hν1 D₀.hν2 u - (δa β : ℂ) • ThermoBlowup.dilOp ha₀ u) +
            Vop u.1 + M11 β u.1 := by
        change (((ν : ℂ) • (dom0Gen ha₀ w1).1 -
            (((1 - ν) * a₀ : ℝ) : ℂ) • (dom0Dil ha₀ w1).1 + Vop (dom0Incl ha₀ w1).1 +
            Bop (dom0Incl ha₀ w1).2) - (δa β • dom0Dil ha₀ w1).1 + (M β (dom0Incl ha₀ w1)).1) = _
        have hg1 : (dom0Gen ha₀ w1).1 = ouGen ha₀ u := rfl
        have hd1 : (dom0Dil ha₀ w1).1 = ThermoBlowup.dilOp ha₀ u := rfl
        have hi1 : (dom0Incl ha₀ w1).1 = u.1 := rfl
        have hi2 : (dom0Incl ha₀ w1).2 = 0 := rfl
        have hm1 : (M β (dom0Incl ha₀ w1)).1 = M11 β u.1 := rfl
        have hsm : (δa β • dom0Dil ha₀ w1).1 = (δa β : ℂ) • ThermoBlowup.dilOp ha₀ u := by
          change δa β • ThermoBlowup.dilOp ha₀ u = _; exact real_smul_hspace _ _
        rw [hg1, hd1, hi1, hi2, map_zero, add_zero, hm1, hsm, freeOp_eq]
        abel
      have hop2 : (opDom D₀ β w1).2 = Cop u.1 + M21 β u.1 := by
        change ((dom0Gen ha₀ w1).2 + Cop (dom0Incl ha₀ w1).1 + Rop (dom0Incl ha₀ w1).2) -
          (δa β • dom0Dil ha₀ w1).2 + (M β (dom0Incl ha₀ w1)).2 = _
        have hg2 : (dom0Gen ha₀ w1).2 = ouGen ha₀ 0 := rfl
        have hd2 : (dom0Dil ha₀ w1).2 = ThermoBlowup.dilOp ha₀ 0 := rfl
        have hi1 : (dom0Incl ha₀ w1).1 = u.1 := rfl
        have hi2 : (dom0Incl ha₀ w1).2 = 0 := rfl
        have hm2 : (M β (dom0Incl ha₀ w1)).2 = M21 β u.1 := rfl
        have hsm : (δa β • dom0Dil ha₀ w1).2 = 0 := by
          change δa β • ThermoBlowup.dilOp ha₀ 0 = 0; rw [dilOp_zero', smul_zero]
        rw [hg2, ouGen_zero'', zero_add, hi1, hi2, map_zero, add_zero, hsm, sub_zero, hm2]
      rw [hop1, hop2, hinc, inner_zero_right, add_zero] at h1
      have hconj := congrArg conj h1
      simp only [map_add, map_mul, inner_conj_symm, Complex.conj_ofReal] at hconj
      simp only [inner_add_left] at hconj
      rw [← ContinuousLinearMap.adjoint_inner_right Vop,
        ← ContinuousLinearMap.adjoint_inner_right (M11 β),
        ← ContinuousLinearMap.adjoint_inner_right Cop,
        ← ContinuousLinearMap.adjoint_inner_right (M21 β)] at hconj
      dsimp only [fu]
      simp only [inner_sub_right, inner_smul_right]
      linear_combination hconj
    · intro v
      let U2 : (ouDomain ha₀).prod (ouDomain ha₀) :=
        ⟨(0, v.1), Submodule.mem_prod.mpr ⟨Submodule.zero_mem _, v.2⟩⟩
      let w2 : dom0Submodule ha₀ := dom0OfDom ha₀ U2
      have h1 := heig w2
      rw [hrep β, hrep β] at h1
      have hinc : dom0Incl ha₀ w2 = (0, v.1) := rfl
      have hop1 : (opDom D₀ β w2).1 = Bop v.1 + M12 β v.1 := by
        change ((ν : ℂ) • (dom0Gen ha₀ w2).1 - (((1 - ν) * a₀ : ℝ) : ℂ) • (dom0Dil ha₀ w2).1 +
          Vop (dom0Incl ha₀ w2).1 + Bop (dom0Incl ha₀ w2).2) -
          (δa β • dom0Dil ha₀ w2).1 + (M β (dom0Incl ha₀ w2)).1 = _
        have hg1 : (dom0Gen ha₀ w2).1 = ouGen ha₀ 0 := rfl
        have hd1 : (dom0Dil ha₀ w2).1 = ThermoBlowup.dilOp ha₀ 0 := rfl
        have hi1 : (dom0Incl ha₀ w2).1 = 0 := rfl
        have hi2 : (dom0Incl ha₀ w2).2 = v.1 := rfl
        have hm1 : (M β (dom0Incl ha₀ w2)).1 = M12 β v.1 := rfl
        have hsm : (δa β • dom0Dil ha₀ w2).1 = 0 := by
          change δa β • ThermoBlowup.dilOp ha₀ 0 = 0; rw [dilOp_zero', smul_zero]
        rw [hg1, ouGen_zero'', smul_zero, hd1, dilOp_zero', smul_zero, sub_zero,
          hi1, map_zero, zero_add, zero_add, hi2, hsm, sub_zero, hm1]
      have hop2 : (opDom D₀ β w2).2 =
          (freeOp ha₀ (by norm_num) le_rfl v - (δa β : ℂ) • ThermoBlowup.dilOp ha₀ v) +
            Rop v.1 + M22 β v.1 := by
        change ((dom0Gen ha₀ w2).2 + Cop (dom0Incl ha₀ w2).1 + Rop (dom0Incl ha₀ w2).2) -
          (δa β • dom0Dil ha₀ w2).2 + (M β (dom0Incl ha₀ w2)).2 = _
        have hg2 : (dom0Gen ha₀ w2).2 = ouGen ha₀ v := rfl
        have hi1 : (dom0Incl ha₀ w2).1 = 0 := rfl
        have hi2 : (dom0Incl ha₀ w2).2 = v.1 := rfl
        have hm2 : (M β (dom0Incl ha₀ w2)).2 = M22 β v.1 := rfl
        have hsm : (δa β • dom0Dil ha₀ w2).2 = (δa β : ℂ) • ThermoBlowup.dilOp ha₀ v := by
          change δa β • ThermoBlowup.dilOp ha₀ v = _; exact real_smul_hspace _ _
        rw [hg2, hi1, map_zero, add_zero, hi2, hsm, hm2, freeOp_one_eq_ouGen]
        abel
      rw [hop1, hop2, hinc, inner_zero_right, zero_add] at h1
      have hconj := congrArg conj h1
      simp only [map_add, map_mul, inner_conj_symm, Complex.conj_ofReal] at hconj
      simp only [inner_add_left] at hconj
      rw [← ContinuousLinearMap.adjoint_inner_right Bop,
        ← ContinuousLinearMap.adjoint_inner_right (M12 β),
        ← ContinuousLinearMap.adjoint_inner_right Rop,
        ← ContinuousLinearMap.adjoint_inner_right (M22 β)] at hconj
      dsimp only [fv]
      simp only [inner_sub_right, inner_smul_right]
      linear_combination hconj
  -- (4) Membership in `ouDomain ha₀` near `β₀` + uniform `DstarOp` bound
  have hδa_small : ∀ᶠ β in 𝓝 β₀, |δa β| ≤ a₀ / 14 :=
    (continuous_abs.continuousAt.comp hδa_cont).eventually
      (ge_mem_nhds (show (abs ∘ δa) β₀ < a₀ / 14 by dsimp; rw [hδa0, abs_zero]; positivity))
  have hev_dom : ∀ᶠ β in 𝓝 β₀,
      (∃ hwu : wu β ∈ ouDomain ha₀, ‖DstarOp ha₀ ⟨wu β, hwu⟩‖ ≤ 16 * ‖wu β‖ + 14 / a₀ * ‖fu β‖) ∧
      (∃ hwv : wv β ∈ ouDomain ha₀, ‖DstarOp ha₀ ⟨wv β, hwv⟩‖ ≤ 16 * ‖wv β‖ + 14 / a₀ * ‖fv β‖) := by
    filter_upwards [Φ.modes.Ψ_eig i β₀ h₀ hbs, hδa_small] with β heig hδ
    obtain ⟨hw1, hw2⟩ := hweak_of_eig β heig
    exact ⟨mem_ouDomain_of_free_pert ha₀ D₀.hν1 D₀.hν2 hδ (wu β) (fu β) hw1,
      mem_ouDomain_of_free_pert ha₀ (by norm_num) le_rfl hδ (wv β) (fv β) hw2⟩
  have hev_mem : ∀ᶠ β in 𝓝 β₀, wu β ∈ ouDomain ha₀ ∧ wv β ∈ ouDomain ha₀ :=
    hev_dom.mono fun β ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => ⟨h1, h2⟩
  obtain ⟨⟨hwu₀, _⟩, ⟨hwv₀, _⟩⟩ := hev_dom.self_of_nhds
  obtain ⟨hweak0u, hweak0v⟩ := hweak_of_eig β₀ (Φ.modes.Ψ_eig i β₀ h₀ hbs).self_of_nhds
  -- (5) Difference estimate via `free_adjoint_graph` for `DstarOp (wu β) - DstarOp (wu β₀)`
  have hDu_tend : Tendsto (fun β => if h : wu β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wu β, h⟩ else 0)
      (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wu β₀, hwu₀⟩)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd_ev : ∀ᶠ β in 𝓝 β₀, ‖wu β‖ ≤ ‖wu β₀‖ + 1 ∧ ‖fu β‖ ≤ ‖fu β₀‖ + 1 :=
      (hwu_cont.norm.eventually (ge_mem_nhds (by linarith))).and
        (hfu_cont.norm.eventually (ge_mem_nhds (by linarith)))
    let K : ℝ := 16 * (‖wu β₀‖ + 1) + 14 / a₀ * (‖fu β₀‖ + 1)
    have hK_pos : 0 < K + 1 := by positivity
    have h1 : ∀ᶠ β in 𝓝 β₀, ‖wu β - wu β₀‖ < ε / 24 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hwu_cont).eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ β in 𝓝 β₀, ‖fu β - fu β₀‖ < a₀ * ε / 21 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hfu_cont).eventually (gt_mem_nhds (by positivity))
    have h3 : ∀ᶠ β in 𝓝 β₀, |δa β| < a₀ * ε / (21 * (K + 1)) :=
      (continuous_abs.continuousAt.comp hδa_cont).eventually
        (gt_mem_nhds (show (abs ∘ δa) β₀ < a₀ * ε / (21 * (K + 1)) by dsimp; rw [hδa0, abs_zero]; positivity))
    filter_upwards [hev_dom, Φ.modes.Ψ_eig i β₀ h₀ hbs, hbd_ev, h1, h2, h3] with
      β ⟨⟨hwuβ, hDβ⟩, _⟩ heig ⟨hwb, hfb⟩ hu_sm hf_sm hδ_sm
    rw [dite_eq_left hwuβ, dist_eq_norm, ← DstarOp_sub]
    have hdiff_adj : ∀ u : ouDomain ha₀,
        inner ℂ (freeOp ha₀ D₀.hν1 D₀.hν2 u) (wu β - wu β₀) =
          inner ℂ (u : H₀) ((fu β - fu β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wu β, hwuβ⟩) := by
      intro u
      have huβ := (hweak_of_eig β heig).1 u
      have hu0 := hweak0u u
      rw [hδa0, Complex.ofReal_zero, zero_smul, sub_zero] at hu0
      have hD := DstarOp_adjoint ha₀ u ⟨wu β, hwuβ⟩
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at huβ
      rw [inner_neg_left] at hD
      rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right]
      linear_combination huβ - hu0 - (δa β : ℂ) * hD
    obtain ⟨hwsub, _, hDsub, _⟩ :=
      free_adjoint_graph ha₀ D₀.hν1 D₀.hν2 (wu β - wu β₀)
        ((fu β - fu β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wu β, hwuβ⟩) hdiff_adj
    have heq_sub : (⟨wu β, hwuβ⟩ : ouDomain ha₀) - ⟨wu β₀, hwu₀⟩ = ⟨wu β - wu β₀, hwsub⟩ := rfl
    rw [heq_sub]
    have hDK : ‖DstarOp ha₀ ⟨wu β, hwuβ⟩‖ ≤ K := by
      dsimp only [K]
      have h1' := mul_le_mul_of_nonneg_left hfb (by positivity : 0 ≤ 14 / a₀)
      linarith
    have hnrhs : ‖(fu β - fu β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wu β, hwuβ⟩‖ ≤
        ‖fu β - fu β₀‖ + |δa β| * K := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDK (abs_nonneg _))
    have ht1 : 8 * ‖wu β - wu β₀‖ < ε / 3 := by linarith
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have ht2 : 7 / a₀ * ‖fu β - fu β₀‖ < ε / 3 := by
      have := mul_lt_mul_of_pos_left hf_sm (by positivity : 0 < 7 / a₀)
      calc 7 / a₀ * ‖fu β - fu β₀‖ < 7 / a₀ * (a₀ * ε / 21) := this
        _ = ε / 3 := by field_simp [ha₀_ne]; ring
    have ht3 : 7 / a₀ * (|δa β| * K) < ε / 3 := by
      have hK_le : K ≤ K + 1 := by linarith
      have hK_nn : 0 ≤ K := by positivity
      have h1' : |δa β| * K < a₀ * ε / 21 := by
        calc |δa β| * K ≤ |δa β| * (K + 1) := mul_le_mul_of_nonneg_left hK_le (abs_nonneg _)
          _ < (a₀ * ε / (21 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_right hδ_sm hK_pos
          _ = a₀ * ε / 21 := by field_simp [hK_pos.ne']
      have := mul_lt_mul_of_pos_left h1' (by positivity : 0 < 7 / a₀)
      calc 7 / a₀ * (|δa β| * K) < 7 / a₀ * (a₀ * ε / 21) := this
        _ = ε / 3 := by field_simp [ha₀_ne]; ring
    have hm := mul_le_mul_of_nonneg_left hnrhs (by positivity : 0 ≤ 7 / a₀)
    linarith
  have hDv_tend : Tendsto (fun β => if h : wv β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wv β, h⟩ else 0)
      (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wv β₀, hwv₀⟩)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbd_ev : ∀ᶠ β in 𝓝 β₀, ‖wv β‖ ≤ ‖wv β₀‖ + 1 ∧ ‖fv β‖ ≤ ‖fv β₀‖ + 1 :=
      (hwv_cont.norm.eventually (ge_mem_nhds (by linarith))).and
        (hfv_cont.norm.eventually (ge_mem_nhds (by linarith)))
    let K : ℝ := 16 * (‖wv β₀‖ + 1) + 14 / a₀ * (‖fv β₀‖ + 1)
    have hK_pos : 0 < K + 1 := by positivity
    have h1 : ∀ᶠ β in 𝓝 β₀, ‖wv β - wv β₀‖ < ε / 24 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hwv_cont).eventually (gt_mem_nhds (by positivity))
    have h2 : ∀ᶠ β in 𝓝 β₀, ‖fv β - fv β₀‖ < a₀ * ε / 21 :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hfv_cont).eventually (gt_mem_nhds (by positivity))
    have h3 : ∀ᶠ β in 𝓝 β₀, |δa β| < a₀ * ε / (21 * (K + 1)) :=
      (continuous_abs.continuousAt.comp hδa_cont).eventually
        (gt_mem_nhds (show (abs ∘ δa) β₀ < a₀ * ε / (21 * (K + 1)) by dsimp; rw [hδa0, abs_zero]; positivity))
    filter_upwards [hev_dom, Φ.modes.Ψ_eig i β₀ h₀ hbs, hbd_ev, h1, h2, h3] with
      β ⟨_, ⟨hwvβ, hDβ⟩⟩ heig ⟨hwb, hfb⟩ hv_sm hf_sm hδ_sm
    rw [dite_eq_left hwvβ, dist_eq_norm, ← DstarOp_sub]
    have hdiff_adj : ∀ v : ouDomain ha₀,
        inner ℂ (freeOp ha₀ (by norm_num) le_rfl v) (wv β - wv β₀) =
          inner ℂ (v : H₀) ((fv β - fv β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wv β, hwvβ⟩) := by
      intro v
      have hvβ := (hweak_of_eig β heig).2 v
      have hv0 := hweak0v v
      rw [hδa0, Complex.ofReal_zero, zero_smul, sub_zero] at hv0
      have hD := DstarOp_adjoint ha₀ v ⟨wv β, hwvβ⟩
      rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hvβ
      rw [inner_neg_left] at hD
      rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_smul_right]
      linear_combination hvβ - hv0 - (δa β : ℂ) * hD
    obtain ⟨hwsub, _, hDsub, _⟩ :=
      free_adjoint_graph ha₀ (by norm_num) le_rfl (wv β - wv β₀)
        ((fv β - fv β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wv β, hwvβ⟩) hdiff_adj
    have heq_sub : (⟨wv β, hwvβ⟩ : ouDomain ha₀) - ⟨wv β₀, hwv₀⟩ = ⟨wv β - wv β₀, hwsub⟩ := rfl
    rw [heq_sub]
    have hDK : ‖DstarOp ha₀ ⟨wv β, hwvβ⟩‖ ≤ K := by
      dsimp only [K]
      have h1' := mul_le_mul_of_nonneg_left hfb (by positivity : 0 ≤ 14 / a₀)
      linarith
    have hnrhs : ‖(fv β - fv β₀) - (δa β : ℂ) • DstarOp ha₀ ⟨wv β, hwvβ⟩‖ ≤
        ‖fv β - fv β₀‖ + |δa β| * K := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hDK (abs_nonneg _))
    have ht1 : 8 * ‖wv β - wv β₀‖ < ε / 3 := by linarith
    have ha₀_ne : a₀ ≠ 0 := ha₀.ne'
    have ht2 : 7 / a₀ * ‖fv β - fv β₀‖ < ε / 3 := by
      have := mul_lt_mul_of_pos_left hf_sm (by positivity : 0 < 7 / a₀)
      calc 7 / a₀ * ‖fv β - fv β₀‖ < 7 / a₀ * (a₀ * ε / 21) := this
        _ = ε / 3 := by field_simp [ha₀_ne]; ring
    have ht3 : 7 / a₀ * (|δa β| * K) < ε / 3 := by
      have hK_le : K ≤ K + 1 := by linarith
      have h1' : |δa β| * K < a₀ * ε / 21 := by
        calc |δa β| * K ≤ |δa β| * (K + 1) := mul_le_mul_of_nonneg_left hK_le (abs_nonneg _)
          _ < (a₀ * ε / (21 * (K + 1))) * (K + 1) := mul_lt_mul_of_pos_right hδ_sm hK_pos
          _ = a₀ * ε / 21 := by field_simp [hK_pos.ne']
      have := mul_lt_mul_of_pos_left h1' (by positivity : 0 < 7 / a₀)
      calc 7 / a₀ * (|δa β| * K) < 7 / a₀ * (a₀ * ε / 21) := this
        _ = ε / 3 := by field_simp [ha₀_ne]; ring
    have hm := mul_le_mul_of_nonneg_left hnrhs (by positivity : 0 ≤ 7 / a₀)
    linarith
  exact ⟨hrep, hev_mem, hwu₀, hwv₀, hwu_cont, hwv_cont, hDu_tend, hDv_tend⟩

/-! ### 2. Two 1D Integration-by-Parts Identities & `sigmaFn` Right-Limit Continuity -/

private lemma integrableOn_ouW {a : ℝ} (ha : 0 < a) :
    IntegrableOn (ouW a) (Ioi (0 : ℝ)) volume := by
  have h1 : Integrable (fun x : ℝ => Real.exp (-(a / 2) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by linarith)
  have h2 : ouW a = fun x : ℝ => Real.exp (-(a / 2) * x ^ 2) := by
    funext x; unfold ouW; ring_nf
  rw [h2]; exact h1.integrableOn

private lemma memLp_of_bdd_Ioi {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_m : AEStronglyMeasurable (fun x => (f x : ℂ)) (ouMeasure a))
    (hf_b : ∀ x > 0, |f x| ≤ M) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  have hfin : IsFiniteMeasure (ouMeasure a) := by
    constructor
    unfold ouMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint := integrableOn_ouW ha
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (ouW_pos a x).le)).mp
      hint.hasFiniteIntegral
  have hM : 0 ≤ max M 0 := le_max_right _ _
  refine MemLp.of_bound hf_m (max M 0) ?_
  have hae : ∀ᵐ x ∂(ouMeasure a), 0 < x :=
    ouMeasure_ac' a (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [hae] with x hx
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact (hf_b x hx).trans (le_max_left _ _)

/-- 1D IBP Identity 1: for any `w ∈ ouDomain ha` and any `u` continuous on `[0, ∞)`, `C¹` on
`(0, ∞)`, vanishing on `(X₀, ∞)` with `Dyn.dilOp u` bounded on `(0, X₀)`,
`⟨w, Dyn.dilOp u⟩ = ⟨D* w, u⟩` in `Lp ℂ 2 (ouMeasure a)`. -/
theorem inner_dynDilOp_eq_DstarOp {a : ℝ} (ha : 0 < a) (w : ouDomain ha)
    {u : ℝ → ℝ} {X₀ M : ℝ} (hX₀ : 0 < X₀)
    (hu_cont : ContinuousOn u (Ici 0))
    (hu_cd : ContDiffOn ℝ 1 u (Ioi 0))
    (hu_van : ∀ x, X₀ < x → u x = 0)
    (hDu_bdd : ∀ x ∈ Ioo 0 X₀, |Dyn.dilOp u x| ≤ M) :
    inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => (Dyn.dilOp u x : ℂ))) =
      inner ℂ (DstarOp ha w) (R10.toLpOU a (fun x => (u x : ℂ))) := by
  -- Boundary value `u X₀ = 0` by continuity
  have huX₀ : u X₀ = 0 := by
    have h1 : Tendsto u (𝓝[>] X₀) (𝓝 (u X₀)) :=
      (hu_cont X₀ hX₀.le).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset self_mem_nhdsWithin fun x hx =>
          le_of_lt (lt_trans hX₀ hx))))
    have h2 : Tendsto u (𝓝[>] X₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun x hx => (hu_van x hx).symm)
    exact tendsto_nhds_unique h1 h2
  have hDu_van : ∀ x, X₀ < x → Dyn.dilOp u x = 0 := fun x hx => by
    have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hx) fun t ht => hu_van t ht
    unfold Dyn.dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
  have hDu_cont : ContinuousOn (Dyn.dilOp u) (Ioi 0) := by
    have hd : ContinuousOn (deriv u) (Ioi 0) := by
      refine ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hu_cd).2.congr fun x hx => ?_
      exact (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
    exact (continuousOn_id.mul hd).neg
  have hDu_bdd_all : ∀ x > 0, |Dyn.dilOp u x| ≤ max (max M |Dyn.dilOp u X₀|) 0 := fun x hx => by
    rcases lt_trichotomy x X₀ with hlt | rfl | hgt
    · exact (hDu_bdd x ⟨hx, hlt⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [hDu_van x hgt, abs_zero]; exact le_max_right _ _
  have hu_bdd_all : ∃ Mu : ℝ, ∀ x > 0, |u x| ≤ Mu := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hX₀.le⟩
      (hu_cont.mono Icc_subset_Ici_self).abs
    refine ⟨|u x₀|, fun x hx => ?_⟩
    rcases le_or_gt x X₀ with hle | hgt
    · exact hx₀ ⟨hx.le, hle⟩
    · rw [hu_van x hgt, abs_zero]; exact abs_nonneg _
  obtain ⟨Mu, hMu⟩ := hu_bdd_all
  have hm_u : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) :=
    memLp_of_bdd_Ioi ha
      ((Complex.continuous_ofReal.comp_continuousOn (hu_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a)) hMu
  have hm_Du : MemLp (fun x => (Dyn.dilOp u x : ℂ)) 2 (ouMeasure a) :=
    memLp_of_bdd_Ioi ha
      ((Complex.continuous_ofReal.comp_continuousOn hDu_cont).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a)) hDu_bdd_all
  -- Rewrite both inner products as `∫ x in Ioc 0 X₀, ...`
  let lhs_f : ℝ → ℂ := fun x => (ouW a x : ℂ) * (conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * (Dyn.dilOp u x : ℂ))
  let rhs_f : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    (conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x + (x : ℂ) * ouRepD ha w x -
      ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * (u x : ℂ))
  have hlhs_eq : inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => (Dyn.dilOp u x : ℂ))) =
      ∫ x in Ioc 0 X₀, lhs_f x := by
    rw [L2.inner_def, integral_ouMeasure]
    have hae1 : (fun x => ouW a x • inner ℂ ((w : Lp ℂ 2 (ouMeasure a)) x)
        ((R10.toLpOU a (fun x => (Dyn.dilOp u x : ℂ))) x)) =ᵐ[volume.restrict (Ioi 0)] lhs_f := by
      have hw_ae := ouMeasure_ac a (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1
      have hDu_ae := ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_Du)
      filter_upwards [hw_ae, hDu_ae] with x h1 h2
      rw [h1, h2, RCLike.inner_apply', Complex.real_smul]
    rw [integral_congr_ae hae1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => hx.1 : Ioc 0 X₀ ⊆ Ioi 0) fun x hx => ?_
    have hgt : X₀ < x := not_le.mp fun hle => hx.2 ⟨hx.1, hle⟩
    dsimp only [lhs_f]; rw [hDu_van x hgt, Complex.ofReal_zero, mul_zero, mul_zero]
  have hrhs_eq : inner ℂ (DstarOp ha w) (R10.toLpOU a (fun x => (u x : ℂ))) =
      ∫ x in Ioc 0 X₀, rhs_f x := by
    rw [L2.inner_def, integral_ouMeasure]
    have hae2 : (fun x => ouW a x • inner ℂ ((DstarOp ha w : Lp ℂ 2 (ouMeasure a)) x)
        ((R10.toLpOU a (fun x => (u x : ℂ))) x)) =ᵐ[volume.restrict (Ioi 0)] rhs_f := by
      have hD_ae := ouMeasure_ac a (DstarOp_ae ha w)
      have hu_ae := ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_u)
      filter_upwards [hD_ae, hu_ae] with x h1 h2
      rw [h1, h2, RCLike.inner_apply', Complex.real_smul]
    rw [integral_congr_ae hae2]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun x hx => hx.1 : Ioc 0 X₀ ⊆ Ioi 0) fun x hx => ?_
    have hgt : X₀ < x := not_le.mp fun hle => hx.2 ⟨hx.1, hle⟩
    dsimp only [rhs_f]; rw [hu_van x hgt, Complex.ofReal_zero, mul_zero, mul_zero]
  -- Integrability of `lhs_f` and `rhs_f` on `Ioc 0 X₀`
  have hint_lhs : IntegrableOn lhs_f (Ioc 0 X₀) volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀
      (f := fun x => Real.toNNReal (ouW a x))
      (continuous_ouW a).measurable.real_toNNReal.aemeasurable).mp
      (L2.integrable_inner (𝕜 := ℂ) (w : Lp ℂ 2 (ouMeasure a))
        (R10.toLpOU a (fun x => (Dyn.dilOp u x : ℂ))))
    have hae : (fun x => Real.toNNReal (ouW a x) •
        inner ℂ ((w : Lp ℂ 2 (ouMeasure a)) x) ((R10.toLpOU a (fun x => (Dyn.dilOp u x : ℂ))) x))
        =ᵐ[volume.restrict (Ioi 0)] lhs_f := by
      have hw_ae := ouMeasure_ac a (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1
      have hDu_ae := ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_Du)
      filter_upwards [hw_ae, hDu_ae] with x h1' h2'
      rw [NNReal.smul_def, Real.coe_toNNReal _ (ouW_pos a x).le, h1', h2',
        RCLike.inner_apply', Complex.real_smul]
    exact IntegrableOn.mono_set (h1.congr hae) (fun x hx => hx.1)
  have hint_rhs : IntegrableOn rhs_f (Ioc 0 X₀) volume := by
    have h1 := (integrable_withDensity_iff_integrable_smul₀
      (f := fun x => Real.toNNReal (ouW a x))
      (continuous_ouW a).measurable.real_toNNReal.aemeasurable).mp
      (L2.integrable_inner (𝕜 := ℂ) (DstarOp ha w) (R10.toLpOU a (fun x => (u x : ℂ))))
    have hae : (fun x => Real.toNNReal (ouW a x) •
        inner ℂ ((DstarOp ha w : Lp ℂ 2 (ouMeasure a)) x) ((R10.toLpOU a (fun x => (u x : ℂ))) x))
        =ᵐ[volume.restrict (Ioi 0)] rhs_f := by
      have hD_ae := ouMeasure_ac a (DstarOp_ae ha w)
      have hu_ae := ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_u)
      filter_upwards [hD_ae, hu_ae] with x h1' h2'
      rw [NNReal.smul_def, Real.coe_toNNReal _ (ouW_pos a x).le, h1', h2',
        RCLike.inner_apply', Complex.real_smul]
    exact IntegrableOn.mono_set (h1.congr hae) (fun x hx => hx.1)
  -- Primitive `F(x) = -x * conj(w(x)) * ouW(a, x) * u(x)` on `[ε, X₀]`
  let F : ℝ → ℂ := fun x =>
    (-(x : ℂ)) * conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * (ouW a x : ℂ) * (u x : ℂ)
  have hw_cont : ContinuousOn (ouRep ha (w : Lp ℂ 2 (ouMeasure a))) (Ici 0) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).1
  have hF_cont : ContinuousOn F (Ici 0) :=
    (((Complex.continuous_ofReal.neg.continuousOn).mul
      (Complex.continuous_conj.comp_continuousOn hw_cont)).mul
      (Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      (Complex.continuous_ofReal.comp_continuousOn hu_cont)
  have hF_X₀ : F X₀ = 0 := by dsimp only [F]; rw [huX₀, Complex.ofReal_zero, mul_zero]
  have hF_0 : F 0 = 0 := by dsimp only [F]; simp
  have hF_deriv : ∀ x > 0, HasDerivAt F (lhs_f x - rhs_f x) x := by
    intro x hx
    have hd_x : HasDerivAt (fun t : ℝ => -(t : ℂ)) (-1) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).fun_neg
    have hd_w : HasDerivAt (fun t : ℝ => conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) t))
        (conj (ouRepD ha w x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha w).2.2.1 x hx)
    have hd_m : HasDerivAt (fun t : ℝ => (ouW a t : ℂ)) ((-(a * x) * ouW a x : ℝ) : ℂ) x :=
      (hasDerivAt_ouW a x).ofReal_comp
    have hd_u : HasDerivAt (fun t : ℝ => (u t : ℂ)) ((deriv u x : ℝ) : ℂ) x :=
      (((hu_cd.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt).ofReal_comp
    have hprod := ((hd_x.fun_mul hd_w).fun_mul hd_m).fun_mul hd_u
    refine hprod.congr_deriv ?_
    dsimp only [lhs_f, rhs_f, Dyn.dilOp]
    simp only [map_sub, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  -- FTC on `[ε, X₀]` for every `ε ∈ Ioo 0 X₀`
  have hftc : ∀ ε ∈ Ioo 0 X₀, ∫ x in Ioc ε X₀, (lhs_f x - rhs_f x) = -F ε := by
    intro ε hε
    have hint_ep : IntervalIntegrable (fun x => lhs_f x - rhs_f x) volume ε X₀ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le]
      exact (hint_lhs.sub hint_rhs).mono_set (Ioc_subset_Ioc_left hε.1.le)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hF_deriv x (lt_of_lt_of_le hε.1 (by rw [uIcc_of_le hε.2.le] at hx; exact hx.1)))
      hint_ep
    rw [intervalIntegral.integral_of_le hε.2.le, hF_X₀, zero_sub] at h1
    exact h1
  -- Take `ε → 0⁺` via dominated convergence on `Ioc 0 X₀`
  have hlim_rhs : Tendsto (fun ε => -F ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
      (hF_cont 0 (mem_Ici.mpr le_rfl)).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset self_mem_nhdsWithin fun x hx =>
          le_of_lt (mem_Ioi.mp hx))))
    simpa [hF_0] using h1.neg
  have hlim_lhs : Tendsto (fun ε => ∫ x in Ioc ε X₀, (lhs_f x - rhs_f x)) (𝓝[>] 0)
      (𝓝 (∫ x in Ioc 0 X₀, (lhs_f x - rhs_f x))) := by
    have hdom : Integrable (fun x => ‖lhs_f x - rhs_f x‖) (volume.restrict (Ioc 0 X₀)) :=
      (hint_lhs.sub hint_rhs).norm
    have hIoo : Ioo (0 : ℝ) X₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hX₀
    have htd : Tendsto (fun ε => ∫ x in Ioc 0 X₀, (Ioc ε X₀).indicator (fun t => lhs_f t - rhs_f t) x)
        (𝓝[>] 0) (𝓝 (∫ x in Ioc 0 X₀, (lhs_f x - rhs_f x))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖lhs_f x - rhs_f x‖) ?_ ?_ hdom ?_
      · filter_upwards [hIoo] with ε _
        exact ((hint_lhs.sub hint_rhs).aestronglyMeasurable.indicator measurableSet_Ioc)
      · filter_upwards [hIoo] with ε _
        exact Eventually.of_forall fun x => by
          by_cases hx : x ∈ Ioc ε X₀
          · simp [hx]
          · simp [hx]
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hx.1] with ε hε
        exact (Set.indicator_of_mem (⟨hε.2, hx.2⟩ : x ∈ Ioc ε X₀) (fun t => lhs_f t - rhs_f t)).symm
    refine htd.congr' ?_
    filter_upwards [hIoo] with ε hε
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr (Ioc_subset_Ioc_left hε.1.le)]
  have hzero : ∫ x in Ioc 0 X₀, (lhs_f x - rhs_f x) = 0 :=
    tendsto_nhds_unique (hlim_lhs.congr' (Filter.mem_of_superset (Ioo_mem_nhdsGT hX₀) hftc)) hlim_rhs
  rw [hlhs_eq, hrhs_eq]
  rw [integral_sub hint_lhs hint_rhs] at hzero
  exact sub_eq_zero.mp hzero

set_option maxHeartbeats 600000 in
/-- 1D IBP Identity 2: for any `w ∈ ouDomain ha` and any `g` which is `C¹` on `(0, ∞)` and vanishes
outside `[X_min, X₀]` (`0 < X_min < X₀`),
`⟨w, g'⟩ = -(⟨D* w, g(x) / x⟩ - ⟨w, g(x) / x⟩)` in `Lp ℂ 2 (ouMeasure a)`. -/
theorem inner_deriv_eq_DstarOp_sub {a : ℝ} (ha : 0 < a) (w : ouDomain ha)
    {g : ℝ → ℝ} {X_min X₀ : ℝ} (hXmin : 0 < X_min) (hXX : X_min < X₀)
    (hg_cd : ContDiffOn ℝ 1 g (Ioi 0))
    (hg_lo : ∀ x, 0 < x → x < X_min → g x = 0)
    (hg_hi : ∀ x, X₀ < x → g x = 0) :
    inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => ((deriv g x : ℝ) : ℂ))) =
      -(inner ℂ (DstarOp ha w) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) -
        inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ)))) := by
  have hg_cont : ContinuousOn g (Ioi 0) := hg_cd.continuousOn
  have hdg_cont : ContinuousOn (deriv g) (Ioi 0) := by
    refine ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hg_cd).2.congr fun x hx => ?_
    exact (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
  have hg_Xmin : g X_min = 0 := by
    have h1 : Tendsto g (𝓝[<] X_min) (𝓝 (g X_min)) :=
      (hg_cont X_min hXmin).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hXmin) fun x hx => hx.1)))
    have h2 : Tendsto g (𝓝[<] X_min) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hXmin) fun x hx => (hg_lo x hx.1 hx.2).symm)
    exact tendsto_nhds_unique h1 h2
  have hg_X₀ : g X₀ = 0 := by
    have h1 : Tendsto g (𝓝[>] X₀) (𝓝 (g X₀)) :=
      (hg_cont X₀ (lt_trans hXmin hXX)).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset self_mem_nhdsWithin fun x hx =>
          lt_trans (lt_trans hXmin hXX) hx)))
    have h2 : Tendsto g (𝓝[>] X₀) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset self_mem_nhdsWithin fun x hx => (hg_hi x hx).symm)
    exact tendsto_nhds_unique h1 h2
  have hdg_lo : ∀ x, 0 < x → x < X_min → deriv g x = 0 := fun x hx hlt => by
    have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) fun t ht => hg_lo t ht.1 ht.2
    rw [hev.deriv_eq, deriv_const]
  have hdg_Xmin : deriv g X_min = 0 := by
    have h1 : Tendsto (deriv g) (𝓝[<] X_min) (𝓝 (deriv g X_min)) :=
      (hdg_cont X_min hXmin).mono_left (le_inf nhdsWithin_le_nhds
        (le_principal_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hXmin) fun x hx => hx.1)))
    have h2 : Tendsto (deriv g) (𝓝[<] X_min) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hXmin) fun x hx => (hdg_lo x hx.1 hx.2).symm)
    exact tendsto_nhds_unique h1 h2
  have hdg_hi : ∀ x, X₀ < x → deriv g x = 0 := fun x hgt => by
    have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt) fun t ht => hg_hi t ht
    rw [hev.deriv_eq, deriv_const]
  have hsub : Icc X_min X₀ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hXmin hx.1
  have hne : (Icc X_min X₀).Nonempty := ⟨X_min, le_rfl, hXX.le⟩
  obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn hne (hdg_cont.mono hsub).abs
  have hgx_real : ContinuousOn (fun x => g x / x) (Ioi 0) :=
    hg_cont.div continuousOn_id fun x hx => (mem_Ioi.mp hx).ne'
  obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn hne (hgx_real.mono hsub).abs
  have hm_dg : MemLp (fun x => ((deriv g x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_of_bdd_Ioi (M := |deriv g x1|) ha
      ((Complex.continuous_ofReal.comp_continuousOn hdg_cont).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a))
      fun x hx => by
        rcases lt_or_ge x X_min with hlt | hge
        · rw [hdg_lo x hx hlt, abs_zero]; exact abs_nonneg _
        · rcases le_or_gt x X₀ with hle | hgt
          · exact hx1 ⟨hge, hle⟩
          · rw [hdg_hi x hgt, abs_zero]; exact abs_nonneg _
  have hm_gx : MemLp (fun x => ((g x / x : ℝ) : ℂ)) 2 (ouMeasure a) :=
    memLp_of_bdd_Ioi (M := |g x2 / x2|) ha
      ((Complex.continuous_ofReal.comp_continuousOn hgx_real).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a))
      fun x hx => by
        rcases lt_or_ge x X_min with hlt | hge
        · rw [hg_lo x hx hlt, zero_div, abs_zero]; exact abs_nonneg _
        · rcases le_or_gt x X₀ with hle | hgt
          · exact hx2 ⟨hge, hle⟩
          · rw [hg_hi x hgt, zero_div, abs_zero]; exact abs_nonneg _
  let lhs_f : ℝ → ℂ := fun x => (ouW a x : ℂ) * (conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * ((deriv g x : ℝ) : ℂ))
  let rhs_f : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    (conj ((x : ℂ) * ouRepD ha w x - ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) *
      ((g x / x : ℝ) : ℂ))
  have hsub_Ioc : Ioc X_min X₀ ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hXmin hx.1
  have hlhs_eq : inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => ((deriv g x : ℝ) : ℂ))) =
      ∫ x in Ioc X_min X₀, lhs_f x := by
    rw [L2.inner_def, integral_ouMeasure]
    have hae : (fun x => ouW a x • inner ℂ ((w : Lp ℂ 2 (ouMeasure a)) x)
        ((R10.toLpOU a (fun x => ((deriv g x : ℝ) : ℂ))) x)) =ᵐ[volume.restrict (Ioi 0)] lhs_f := by
      filter_upwards [ouMeasure_ac a (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1,
        ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_dg)] with x h1 h2
      rw [h1, h2, RCLike.inner_apply', Complex.real_smul]
    rw [integral_congr_ae hae]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      hsub_Ioc fun x hx => ?_
    rcases lt_or_ge x X_min with hlt | hge
    · dsimp only [lhs_f]; rw [hdg_lo x hx.1 hlt, Complex.ofReal_zero, mul_zero, mul_zero]
    · rcases eq_or_lt_of_le hge with rfl | hgt'
      · dsimp only [lhs_f]; rw [hdg_Xmin, Complex.ofReal_zero, mul_zero, mul_zero]
      · have hgt : X₀ < x := not_le.mp fun hle => hx.2 ⟨hgt', hle⟩
        dsimp only [lhs_f]; rw [hdg_hi x hgt, Complex.ofReal_zero, mul_zero, mul_zero]
  let rhs1_f : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    (conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x + (x : ℂ) * ouRepD ha w x -
        ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) *
      ((g x / x : ℝ) : ℂ))
  let rhs2_f : ℝ → ℂ := fun x => (ouW a x : ℂ) *
    (conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * ((g x / x : ℝ) : ℂ))
  have hw_cont : ContinuousOn (ouRep ha (w : Lp ℂ 2 (ouMeasure a))) (Icc X_min X₀) :=
    (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).1.mono fun x hx => le_of_lt (mem_Ioi.mp (hsub hx))
  have hwd_cont : ContinuousOn (ouRepD ha w) (Icc X_min X₀) :=
    (ouRep_domain ha w).1.mono fun x hx => le_of_lt (mem_Ioi.mp (hsub hx))
  have hgx_cont : ContinuousOn (fun x : ℝ => ((g x / x : ℝ) : ℂ)) (Icc X_min X₀) :=
    Complex.continuous_ofReal.comp_continuousOn (hgx_real.mono hsub)
  have hax2_cont : ContinuousOn (fun x : ℝ => ((a * x ^ 2 : ℝ) : ℂ)) (Icc X_min X₀) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul (continuous_pow 2))).continuousOn
  have hrhs1_c : ContinuousOn rhs1_f (Icc X_min X₀) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((Complex.continuous_conj.comp_continuousOn
        ((hw_cont.add (Complex.continuous_ofReal.continuousOn.mul hwd_cont)).sub (hax2_cont.mul hw_cont))).mul
        hgx_cont)
  have hrhs2_c : ContinuousOn rhs2_f (Icc X_min X₀) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((Complex.continuous_conj.comp_continuousOn hw_cont).mul hgx_cont)
  have hrhs1_eq : inner ℂ (DstarOp ha w) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) =
      ∫ x in Ioc X_min X₀, rhs1_f x := by
    rw [L2.inner_def, integral_ouMeasure]
    have hae : (fun x => ouW a x • inner ℂ ((DstarOp ha w : Lp ℂ 2 (ouMeasure a)) x)
        ((R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) x)) =ᵐ[volume.restrict (Ioi 0)] rhs1_f := by
      filter_upwards [ouMeasure_ac a (DstarOp_ae ha w),
        ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_gx)] with x h1 h3
      rw [h1, h3, RCLike.inner_apply', Complex.real_smul]
    rw [integral_congr_ae hae]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      hsub_Ioc fun x hx => ?_
    rcases lt_or_ge x X_min with hlt | hge
    · dsimp only [rhs1_f]; rw [hg_lo x hx.1 hlt, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
    · rcases eq_or_lt_of_le hge with rfl | hgt'
      · dsimp only [rhs1_f]; rw [hg_Xmin, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
      · have hgt : X₀ < x := not_le.mp fun hle => hx.2 ⟨hgt', hle⟩
        dsimp only [rhs1_f]; rw [hg_hi x hgt, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
  have hrhs2_eq : inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) =
      ∫ x in Ioc X_min X₀, rhs2_f x := by
    rw [L2.inner_def, integral_ouMeasure]
    have hae : (fun x => ouW a x • inner ℂ ((w : Lp ℂ 2 (ouMeasure a)) x)
        ((R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) x)) =ᵐ[volume.restrict (Ioi 0)] rhs2_f := by
      filter_upwards [ouMeasure_ac a (ouRep_spec ha (mem_formDomain_of_ouDomain ha w)).2.1,
        ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm_gx)] with x h2 h3
      rw [h2, h3, RCLike.inner_apply', Complex.real_smul]
    rw [integral_congr_ae hae]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      hsub_Ioc fun x hx => ?_
    rcases lt_or_ge x X_min with hlt | hge
    · dsimp only [rhs2_f]; rw [hg_lo x hx.1 hlt, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
    · rcases eq_or_lt_of_le hge with rfl | hgt'
      · dsimp only [rhs2_f]; rw [hg_Xmin, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
      · have hgt : X₀ < x := not_le.mp fun hle => hx.2 ⟨hgt', hle⟩
        dsimp only [rhs2_f]; rw [hg_hi x hgt, zero_div, Complex.ofReal_zero, mul_zero, mul_zero]
  have hrhs_eq : inner ℂ (DstarOp ha w) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) -
      inner ℂ (w : Lp ℂ 2 (ouMeasure a)) (R10.toLpOU a (fun x => ((g x / x : ℝ) : ℂ))) =
      ∫ x in Ioc X_min X₀, rhs_f x := by
    rw [hrhs1_eq, hrhs2_eq, ← integral_sub (hrhs1_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (hrhs2_c.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    dsimp only [rhs1_f, rhs2_f, rhs_f]
    simp only [map_sub, map_add]
    ring
  -- FTC on `[X_min, X₀]` for `F(x) = conj(w(x)) * ouW(a, x) * g(x)`
  let F : ℝ → ℂ := fun x => conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x) * (ouW a x : ℂ) * (g x : ℂ)
  have hF_deriv : ∀ x ∈ uIcc X_min X₀, HasDerivAt F (lhs_f x + rhs_f x) x := by
    intro x hx
    rw [uIcc_of_le hXX.le] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hXmin hx.1
    have hd_w : HasDerivAt (fun t : ℝ => conj (ouRep ha (w : Lp ℂ 2 (ouMeasure a)) t))
        (conj (ouRepD ha w x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x ((ouRep_domain ha w).2.2.1 x hxpos)
    have hd_m : HasDerivAt (fun t : ℝ => (ouW a t : ℂ)) ((-(a * x) * ouW a x : ℝ) : ℂ) x :=
      (hasDerivAt_ouW a x).ofReal_comp
    have hd_g : HasDerivAt (fun t : ℝ => (g t : ℂ)) ((deriv g x : ℝ) : ℂ) x :=
      (((hg_cd.differentiableOn one_ne_zero x hxpos).differentiableAt (isOpen_Ioi.mem_nhds hxpos)).hasDerivAt).ofReal_comp
    refine ((hd_w.fun_mul hd_m).fun_mul hd_g).congr_deriv ?_
    dsimp only [lhs_f, rhs_f]
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
    simp only [map_sub, map_mul, map_pow, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_mul, Complex.ofReal_pow]
    field_simp [hxne]; ring
  have hlhs_c : ContinuousOn lhs_f (Icc X_min X₀) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul
      ((Complex.continuous_conj.comp_continuousOn hw_cont).mul
        (Complex.continuous_ofReal.comp_continuousOn (hdg_cont.mono hsub)))
  have hrhs_c : ContinuousOn rhs_f (Icc X_min X₀) := by
    have hconj : ContinuousOn (fun x : ℝ => conj ((x : ℂ) * ouRepD ha w x -
        ((a * x ^ 2 : ℝ) : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a)) x)) (Icc X_min X₀) :=
      Complex.continuous_conj.comp_continuousOn
        ((Complex.continuous_ofReal.continuousOn.mul hwd_cont).sub (hax2_cont.mul hw_cont))
    exact ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul (hconj.mul hgx_cont)
  have hint_sum : IntervalIntegrable (fun x => lhs_f x + rhs_f x) volume X_min X₀ :=
    (hlhs_c.add hrhs_c).intervalIntegrable_of_Icc hXX.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_sum
  rw [intervalIntegral.integral_of_le hXX.le] at hftc
  have hFX0 : F X₀ = 0 := by dsimp only [F]; rw [hg_X₀, Complex.ofReal_zero, mul_zero]
  have hFXm : F X_min = 0 := by dsimp only [F]; rw [hg_Xmin, Complex.ofReal_zero, mul_zero]
  rw [hFX0, hFXm, sub_self] at hftc
  have hint1 : IntegrableOn lhs_f (Ioc X_min X₀) volume :=
    (hlhs_c.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hint2 : IntegrableOn rhs_f (Ioc X_min X₀) volume :=
    (hrhs_c.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [integral_add hint1 hint2] at hftc
  rw [hlhs_eq, hrhs_eq]
  exact eq_neg_of_add_eq_zero_left hftc

/-- Dominated convergence in `Lp ℂ 2 (ouMeasure a)` as `t → 0⁺` for uniformly bounded measurable
functions converging pointwise on `(0, ∞)`. -/
lemma tendsto_toLpOU_of_bdd_right {a s_hi M : ℝ} (ha : 0 < a) (hs_hi : 0 < s_hi)
    {f : ℝ → ℝ → ℝ}
    (hf_m : ∀ t ∈ Icc 0 s_hi, AEStronglyMeasurable (fun x => (f t x : ℂ)) (ouMeasure a))
    (hf_pt : ∀ x > 0, Tendsto (fun t => f t x) (𝓝[>] 0) (𝓝 (f 0 x)))
    (hf_b : ∀ t ∈ Icc 0 s_hi, ∀ x > 0, |f t x| ≤ M) :
    Tendsto (fun t => R10.toLpOU a (fun x => (f t x : ℂ))) (𝓝[>] 0)
      (𝓝 (R10.toLpOU a (fun x => (f 0 x : ℂ)))) := by
  have hIoo : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi
  have hmem : ∀ t ∈ Icc 0 s_hi, MemLp (fun x => (f t x : ℂ)) 2 (ouMeasure a) :=
    fun t ht => memLp_of_bdd_Ioi ha (hf_m t ht) (hf_b t ht)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun t => ‖R10.toLpOU a (fun x => (f t x : ℂ)) -
      R10.toLpOU a (fun x => (f 0 x : ℂ))‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hdom : IntegrableOn (fun x => (2 * max M 0) ^ 2 * ouW a x) (Ioi 0) volume :=
      (integrableOn_ouW ha).const_mul _
    have hint_tend : Tendsto (fun t => ∫ x in Ioi (0 : ℝ), (f t x - f 0 x) ^ 2 * ouW a x)
        (𝓝[>] 0) (𝓝 (∫ x in Ioi (0 : ℝ), (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun x => (2 * max M 0) ^ 2 * ouW a x) ?_ ?_ hdom ?_
      · filter_upwards [hIoo] with t ht
        have hm1 : AEStronglyMeasurable (f t) (volume.restrict (Ioi 0)) :=
          (Complex.continuous_re.comp_aestronglyMeasurable (hf_m t (Ioo_subset_Icc_self ht))).mono_ac (ouMeasure_ac a)
        have hm0 : AEStronglyMeasurable (f 0) (volume.restrict (Ioi 0)) :=
          (Complex.continuous_re.comp_aestronglyMeasurable (hf_m 0 ⟨le_rfl, hs_hi.le⟩)).mono_ac (ouMeasure_ac a)
        exact ((hm1.sub hm0).pow 2).mul (continuous_ouW a).aestronglyMeasurable
      · filter_upwards [hIoo] with t ht
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (ouW_pos a x).le)]
        have h1 : |f t x - f 0 x| ≤ 2 * max M 0 := by
          have hb1 := (hf_b t (Ioo_subset_Icc_self ht) x hx).trans (le_max_left M 0)
          have hb0 := (hf_b 0 ⟨le_rfl, hs_hi.le⟩ x hx).trans (le_max_left M 0)
          linarith [abs_sub (f t x) (f 0 x)]
        have h2 : (f t x - f 0 x) ^ 2 ≤ (2 * max M 0) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        exact mul_le_mul_of_nonneg_right h2 (ouW_pos a x).le
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have h1 := ((hf_pt x hx).sub (tendsto_const_nhds (x := f 0 x))).pow 2 |>.mul_const (ouW a x)
        simpa using h1
    rw [integral_zero] at hint_tend
    refine hint_tend.congr' ?_
    filter_upwards [hIoo] with t ht
    have hmt := hmem t (Ioo_subset_Icc_self ht)
    have hm0 := hmem 0 ⟨le_rfl, hs_hi.le⟩
    have hre : ‖R10.toLpOU a (fun x => (f t x : ℂ)) - R10.toLpOU a (fun x => (f 0 x : ℂ))‖ ^ 2 =
        (inner ℂ (R10.toLpOU a (fun x => (f t x : ℂ)) - R10.toLpOU a (fun x => (f 0 x : ℂ)))
          (R10.toLpOU a (fun x => (f t x : ℂ)) - R10.toLpOU a (fun x => (f 0 x : ℂ)))).re := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hre, L2.inner_def, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (L2.integrable_inner _ _),
      integral_ouMeasure]
    refine integral_congr_ae ?_
    filter_upwards [ouMeasure_ac a (Lp.coeFn_sub (R10.toLpOU a (fun x => (f t x : ℂ)))
        (R10.toLpOU a (fun x => (f 0 x : ℂ)))),
      ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hmt),
      ouMeasure_ac a (R10.toLpOU_coeFn_of_memLp hm0)] with x h0 h1 h2
    rw [Complex.reCLM_apply, h0, Pi.sub_apply, h1, h2, ← Complex.ofReal_sub,
      RCLike.inner_apply', Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re,
      smul_eq_mul, sq, mul_comm]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)

/-- Right-limit continuity of `σ(Dyn.dilOp (u t), Dyn.dilOp (v t))` as `t → 0⁺` WITHOUT needing
continuity of `deriv (u t)` or `deriv (v t)` in `t`! -/
theorem sigmaFn_dilOp_right_tendsto_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ∃ βM : ℝ, max βmin 1 ≤ βM ∧
      ∀ {s_hi X₀ M : ℝ} {β : ℝ → ℝ} {u v : ℝ → ℝ → ℝ},
        0 < s_hi → 0 < X₀ → ContinuousOn β (Icc 0 s_hi) → βM < β 0 →
        (∀ t ∈ Icc 0 s_hi, ContinuousOn (u t) (Ici 0) ∧ ContinuousOn (v t) (Ici 0) ∧
          ContDiffOn ℝ 1 (u t) (Ioi 0) ∧ ContDiffOn ℝ 1 (v t) (Ioi 0) ∧
          (∀ x, X₀ < x → u t x = 0 ∧ v t x = 0) ∧
          (∃ Mt : ℝ, ∀ x ∈ Ioo 0 X₀, |Dyn.dilOp (u t) x| ≤ Mt ∧ |Dyn.dilOp (v t) x| ≤ Mt)) →
        (∀ x > 0, Tendsto (fun t => u t x) (𝓝[>] 0) (𝓝 (u 0 x)) ∧
          Tendsto (fun t => v t x) (𝓝[>] 0) (𝓝 (v 0 x))) →
        (∀ t ∈ Icc 0 s_hi, ∀ x > 0, |u t x| ≤ M ∧ |v t x| ≤ M) →
        ∀ hβ₀ : βmin ≤ β 0,
          Tendsto (fun t => if ht : βmin ≤ β t then
              (Φ.PF.five (β t) ht).sigmaFn (Dyn.dilOp (u t)) (Dyn.dilOp (v t)) else 0)
            (𝓝[>] 0)
            (𝓝 ((Φ.PF.five (β 0) hβ₀).sigmaFn (Dyn.dilOp (u 0)) (Dyn.dilOp (v 0)))) := by
  obtain ⟨β₁, hβ₁, hβ₁s, hDstar⟩ := central_Dstar_tendsto_pack Φ
  obtain ⟨β₂, _, hpc⟩ := pinCoeff_contDiffOn Φ
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro s_hi X₀ M β u v hs_hi hX₀ hβ_cont hβ₀_gt huv_reg huv_pt huv_bdd hβ₀
  have hβ1 : β₁ < β 0 := lt_of_le_of_lt (le_max_left _ _) hβ₀_gt
  have hβ2 : β₂ < β 0 := lt_of_le_of_lt (le_max_right _ _) hβ₀_gt
  have hbs : Φ.modes.βs < β 0 := hβ₁s.trans_lt hβ1
  let a₀ := refA ν (β 0)
  have ha₀ : 0 < a₀ := (Φ.PF.coupled (β 0) hβ₀).ha
  have hIoo : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi
  have hβ_right : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) :=
    (hβ_cont 0 ⟨le_rfl, hs_hi.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset hIoo fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  -- Convergence of `toLpOU a₀ (u t)` and `toLpOU a₀ (v t)` in `Lp ℂ 2 (ouMeasure a₀)`
  have hu_Lp : Tendsto (fun t => R10.toLpOU a₀ (fun x => (u t x : ℂ))) (𝓝[>] 0)
      (𝓝 (R10.toLpOU a₀ (fun x => (u 0 x : ℂ)))) :=
    tendsto_toLpOU_of_bdd_right ha₀ hs_hi
      (fun t ht => (Complex.continuous_ofReal.comp_continuousOn
        ((huv_reg t ht).1.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀))
      (fun x hx => (huv_pt x hx).1) (fun t ht x hx => (huv_bdd t ht x hx).1)
  have hv_Lp : Tendsto (fun t => R10.toLpOU a₀ (fun x => (v t x : ℂ))) (𝓝[>] 0)
      (𝓝 (R10.toLpOU a₀ (fun x => (v 0 x : ℂ)))) :=
    tendsto_toLpOU_of_bdd_right ha₀ hs_hi
      (fun t ht => (Complex.continuous_ofReal.comp_continuousOn
        ((huv_reg t ht).2.1.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀))
      (fun x hx => (huv_pt x hx).2) (fun t ht x hx => (huv_bdd t ht x hx).2)
  -- Per-mode convergence of `psiFn i (dilOp (u t)) (dilOp (v t))`
  have hpsi_mode : ∀ i : ModeIdx,
      Tendsto (fun t => if ht : βmin ≤ β t then
          (Φ.PF.five (β t) ht).psiFn i (Dyn.dilOp (u t)) (Dyn.dilOp (v t)) else 0)
        (𝓝[>] 0)
        (𝓝 ((Φ.PF.five (β 0) hβ₀).psiFn i (Dyn.dilOp (u 0)) (Dyn.dilOp (v 0)))) := by
    intro i
    obtain ⟨hrep, hev_mem, hwu₀, hwv₀, _, _, hDu_t, hDv_t⟩ := hDstar (β 0) hβ₀ hβ1 i
    let H₀ := Lp ℂ 2 (ouMeasure a₀)
    let wu : ℝ → H₀ := fun b =>
      (InnerProductSpace.toDual ℂ H₀).symm ((Φ.modes.Ψ i (β 0) hβ₀ b).comp (ContinuousLinearMap.inl ℂ H₀ H₀))
    let wv : ℝ → H₀ := fun b =>
      (InnerProductSpace.toDual ℂ H₀).symm ((Φ.modes.Ψ i (β 0) hβ₀ b).comp (ContinuousLinearMap.inr ℂ H₀ H₀))
    have hlim_in : Tendsto (fun t =>
        (inner ℂ (if h : wu (β t) ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wu (β t), h⟩ else 0)
            (R10.toLpOU a₀ (fun x => (u t x : ℂ))) +
         inner ℂ (if h : wv (β t) ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wv (β t), h⟩ else 0)
            (R10.toLpOU a₀ (fun x => (v t x : ℂ)))).re)
        (𝓝[>] 0)
        (𝓝 ((inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) (R10.toLpOU a₀ (fun x => (u 0 x : ℂ))) +
          inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) (R10.toLpOU a₀ (fun x => (v 0 x : ℂ)))).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        (((hDu_t.comp hβ_right).inner hu_Lp).add ((hDv_t.comp hβ_right).inner hv_Lp))
    -- Identify limit value at `t = 0` via IBP + `Ψ_rep`
    have hval0 : (inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) (R10.toLpOU a₀ (fun x => (u 0 x : ℂ))) +
        inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) (R10.toLpOU a₀ (fun x => (v 0 x : ℂ)))).re =
        (Φ.PF.five (β 0) hβ₀).psiFn i (Dyn.dilOp (u 0)) (Dyn.dilOp (v 0)) := by
      obtain ⟨hu0c, hv0c, hu0d, hv0d, h0van, M0, hM0⟩ := huv_reg 0 ⟨le_rfl, hs_hi.le⟩
      rw [← inner_dynDilOp_eq_DstarOp ha₀ ⟨wu (β 0), hwu₀⟩ hX₀ hu0c hu0d (fun x hx => (h0van x hx).1)
            (fun x hx => (hM0 x hx).1),
          ← inner_dynDilOp_eq_DstarOp ha₀ ⟨wv (β 0), hwv₀⟩ hX₀ hv0c hv0d (fun x hx => (h0van x hx).2)
            (fun x hx => (hM0 x hx).2),
          ← hrep (β 0) (R10.toLpOU a₀ (fun x => (Dyn.dilOp (u 0) x : ℂ)),
            R10.toLpOU a₀ (fun x => (Dyn.dilOp (v 0) x : ℂ)))]
      have hrep0 := (Φ.modes.Ψ_rep i (β 0) hβ₀ hbs).self_of_nhds hβ₀
        (R10.toLpOU a₀ (fun x => (Dyn.dilOp (u 0) x : ℂ)),
         R10.toLpOU a₀ (fun x => (Dyn.dilOp (v 0) x : ℂ)))
        (R10.toLpOU a₀ (fun x => (Dyn.dilOp (u 0) x : ℂ)),
         R10.toLpOU a₀ (fun x => (Dyn.dilOp (v 0) x : ℂ)))
        ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
      rw [hrep0, Φ.modes_g i (β 0), Complex.ofReal_one, inv_one, one_mul]
      rfl
    rw [hval0] at hlim_in
    refine hlim_in.congr' ?_
    filter_upwards [hIoo, hβ_right.eventually hev_mem, hβ_right.eventually (Φ.modes.Ψ_rep i (β 0) hβ₀ hbs),
      hβ_right.eventually (Ioi_mem_nhds hbs)] with t ht ⟨hwut, hwvt⟩ hΨt hgt
    have htβ : βmin ≤ β t := Φ.modes.hβs.trans hgt.le
    rw [dite_eq_left hwut, dite_eq_left hwvt, dite_eq_left htβ]
    obtain ⟨huc, hvc, hud, hvd, hvan, Mt, hMt⟩ := huv_reg t (Ioo_subset_Icc_self ht)
    rw [← inner_dynDilOp_eq_DstarOp ha₀ ⟨wu (β t), hwut⟩ hX₀ huc hud (fun x hx => (hvan x hx).1)
          (fun x hx => (hMt x hx).1),
        ← inner_dynDilOp_eq_DstarOp ha₀ ⟨wv (β t), hwvt⟩ hX₀ hvc hvd (fun x hx => (hvan x hx).2)
          (fun x hx => (hMt x hx).2),
        ← hrep (β t) (R10.toLpOU a₀ (fun x => (Dyn.dilOp (u t) x : ℂ)),
          R10.toLpOU a₀ (fun x => (Dyn.dilOp (v t) x : ℂ)))]
    -- `SameFn` between `toLpOU a₀ (dilOp ...)` and `toLpOU (refA ν (β t)) (dilOp ...)`
    have hat : 0 < refA ν (β t) := (Φ.PF.coupled (β t) htβ).ha
    have hDu_cont_t : ContinuousOn (Dyn.dilOp (u t)) (Ioi 0) :=
      (continuousOn_id.mul (((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hud).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm)).neg
    have hDv_cont_t : ContinuousOn (Dyn.dilOp (v t)) (Ioi 0) :=
      (continuousOn_id.mul (((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hvd).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm)).neg
    have hDu_b : ∀ x > 0, |Dyn.dilOp (u t) x| ≤ max (max Mt |Dyn.dilOp (u t) X₀|) 0 := fun x hx => by
      rcases lt_trichotomy x X₀ with hlt | rfl | hgt'
      · exact (hMt x ⟨hx, hlt⟩).1.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · have hev : u t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt') fun r hr => (hvan r hr).1
        unfold Dyn.dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, abs_zero]; exact le_max_right _ _
    have hDv_b : ∀ x > 0, |Dyn.dilOp (v t) x| ≤ max (max Mt |Dyn.dilOp (v t) X₀|) 0 := fun x hx => by
      rcases lt_trichotomy x X₀ with hlt | rfl | hgt'
      · exact (hMt x ⟨hx, hlt⟩).2.trans ((le_max_left _ _).trans (le_max_left _ _))
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · have hev : v t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt') fun r hr => (hvan r hr).2
        unfold Dyn.dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero, abs_zero]; exact le_max_right _ _
    have hmu0 := memLp_of_bdd_Ioi ha₀ ((Complex.continuous_ofReal.comp_continuousOn hDu_cont_t).aestronglyMeasurable
      measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀)) hDu_b
    have hmv0 := memLp_of_bdd_Ioi ha₀ ((Complex.continuous_ofReal.comp_continuousOn hDv_cont_t).aestronglyMeasurable
      measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀)) hDv_b
    have hmut := memLp_of_bdd_Ioi hat ((Complex.continuous_ofReal.comp_continuousOn hDu_cont_t).aestronglyMeasurable
      measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) hDu_b
    have hmvt := memLp_of_bdd_Ioi hat ((Complex.continuous_ofReal.comp_continuousOn hDv_cont_t).aestronglyMeasurable
      measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) hDv_b
    have hsame := sameFn_toX2 hmu0 hmv0 hmut hmvt
    have hrept := hΨt htβ _ _ hsame
    change ((Φ.modes.Ψ i (β 0) hβ₀ (β t)) (toX2 a₀ (Dyn.dilOp (u t)) (Dyn.dilOp (v t)))).re = _
    rw [hrept, Φ.modes_g i (β t), Complex.ofReal_one, inv_one, one_mul]
    rfl
  -- Combine `.weak` and `.amp` with `pinCoeff` continuity
  have hc_tend : ∀ i : ModeIdx,
      Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).pinCoeff i else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (β 0) hβ₀).pinCoeff i)) := fun i => by
    have h1 := ((hpc i).continuousOn (β 0) hβ2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_right (hβ_right.eventually (Ioi_mem_nhds hβ2)))
    simpa only [Function.comp_def, dite_eq_left hβ₀] using h1
  have hsum := ((hc_tend .weak).mul (hpsi_mode .weak)).add ((hc_tend .amp).mul (hpsi_mode .amp))
  refine hsum.congr' ?_
  filter_upwards [hβ_right.eventually (Ioi_mem_nhds hbs)] with t hgt
  have htβ : βmin ≤ β t := Φ.modes.hβs.trans hgt.le
  simp only [dite_eq_left htβ, FiveModeData.sigmaFn]

set_option maxHeartbeats 1200000 in
/-- Right-limit continuity of `σ(deriv (gu t), deriv (gv t))` as `t → 0⁺` for functions supported
inside `[X_min, X₀]` (`0 < X_min < X₀`), WITHOUT needing continuity of `deriv gu, deriv gv` in `t`! -/
theorem sigmaFn_deriv_right_tendsto_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin) :
    ∃ βM : ℝ, max βmin 1 ≤ βM ∧
      ∀ {s_hi X_min X₀ M : ℝ} {β : ℝ → ℝ} {gu gv : ℝ → ℝ → ℝ},
        0 < s_hi → 0 < X_min → X_min < X₀ → ContinuousOn β (Icc 0 s_hi) → βM < β 0 →
        (∀ t ∈ Icc 0 s_hi, ContDiffOn ℝ 1 (gu t) (Ioi 0) ∧ ContDiffOn ℝ 1 (gv t) (Ioi 0) ∧
          (∀ x, 0 < x → x < X_min → gu t x = 0 ∧ gv t x = 0) ∧
          (∀ x, X₀ < x → gu t x = 0 ∧ gv t x = 0)) →
        (∀ x > 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
          Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
        (∀ t ∈ Icc 0 s_hi, ∀ x > 0, |gu t x| ≤ M ∧ |gv t x| ≤ M) →
        ∀ hβ₀ : βmin ≤ β 0,
          Tendsto (fun t => if ht : βmin ≤ β t then
              (Φ.PF.five (β t) ht).sigmaFn (deriv (gu t)) (deriv (gv t)) else 0)
            (𝓝[>] 0)
            (𝓝 ((Φ.PF.five (β 0) hβ₀).sigmaFn (deriv (gu 0)) (deriv (gv 0)))) := by
  obtain ⟨β₁, hβ₁, hβ₁s, hDstar⟩ := central_Dstar_tendsto_pack Φ
  obtain ⟨β₂, _, hpc⟩ := pinCoeff_contDiffOn Φ
  refine ⟨max β₁ β₂, hβ₁.trans (le_max_left _ _), ?_⟩
  intro s_hi X_min X₀ M β gu gv hs_hi hXmin hXX hβ_cont hβ₀_gt hgv_reg hgv_pt hgv_bdd hβ₀
  have hβ1 : β₁ < β 0 := lt_of_le_of_lt (le_max_left _ _) hβ₀_gt
  have hβ2 : β₂ < β 0 := lt_of_le_of_lt (le_max_right _ _) hβ₀_gt
  have hbs : Φ.modes.βs < β 0 := hβ₁s.trans_lt hβ1
  let a₀ := refA ν (β 0)
  have ha₀ : 0 < a₀ := (Φ.PF.coupled (β 0) hβ₀).ha
  have hIoo : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi
  have hβ_right : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) :=
    (hβ_cont 0 ⟨le_rfl, hs_hi.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset hIoo fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  -- Uniform bound on `gu t x / x` and `gv t x / x` for `x > 0`
  have hdiv_bdd : ∀ t ∈ Icc 0 s_hi, ∀ x > 0,
      |gu t x / x| ≤ max M 0 / X_min ∧ |gv t x / x| ≤ max M 0 / X_min := by
    intro t ht x hx
    rcases lt_or_ge x X_min with hlt | hge
    · obtain ⟨h1, h2⟩ := (hgv_reg t ht).2.2.1 x hx hlt
      rw [h1, h2, zero_div, abs_zero]
      exact ⟨by positivity, by positivity⟩
    · rw [abs_div, abs_div, abs_of_pos hx]
      exact ⟨div_le_div₀ (le_max_right _ _) ((hgv_bdd t ht x hx).1.trans (le_max_left _ _)) hXmin hge,
        div_le_div₀ (le_max_right _ _) ((hgv_bdd t ht x hx).2.trans (le_max_left _ _)) hXmin hge⟩
  have hgu_Lp : Tendsto (fun t => R10.toLpOU a₀ (fun x => ((gu t x / x : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ)))) :=
    tendsto_toLpOU_of_bdd_right ha₀ hs_hi
      (fun t ht => (Complex.continuous_ofReal.comp_continuousOn
        (show ContinuousOn (fun x => gu t x / x) (Ioi 0) from
          (hgv_reg t ht).1.continuousOn.div continuousOn_id fun x hx => (mem_Ioi.mp hx).ne')).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀))
      (fun x hx => ((hgv_pt x hx).1.div_const x))
      (fun t ht x hx => (hdiv_bdd t ht x hx).1)
  have hgv_Lp : Tendsto (fun t => R10.toLpOU a₀ (fun x => ((gv t x / x : ℝ) : ℂ))) (𝓝[>] 0)
      (𝓝 (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ)))) :=
    tendsto_toLpOU_of_bdd_right ha₀ hs_hi
      (fun t ht => (Complex.continuous_ofReal.comp_continuousOn
        (show ContinuousOn (fun x => gv t x / x) (Ioi 0) from
          (hgv_reg t ht).2.1.continuousOn.div continuousOn_id fun x hx => (mem_Ioi.mp hx).ne')).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀))
      (fun x hx => ((hgv_pt x hx).2.div_const x))
      (fun t ht x hx => (hdiv_bdd t ht x hx).2)
  have hpsi_mode : ∀ i : ModeIdx,
      Tendsto (fun t => if ht : βmin ≤ β t then
          (Φ.PF.five (β t) ht).psiFn i (deriv (gu t)) (deriv (gv t)) else 0)
        (𝓝[>] 0)
        (𝓝 ((Φ.PF.five (β 0) hβ₀).psiFn i (deriv (gu 0)) (deriv (gv 0)))) := by
    intro i
    obtain ⟨hrep, hev_mem, hwu₀, hwv₀, hwu_t, hwv_t, hDu_t, hDv_t⟩ := hDstar (β 0) hβ₀ hβ1 i
    let H₀ := Lp ℂ 2 (ouMeasure a₀)
    let wu : ℝ → H₀ := fun b =>
      (InnerProductSpace.toDual ℂ H₀).symm ((Φ.modes.Ψ i (β 0) hβ₀ b).comp (ContinuousLinearMap.inl ℂ H₀ H₀))
    let wv : ℝ → H₀ := fun b =>
      (InnerProductSpace.toDual ℂ H₀).symm ((Φ.modes.Ψ i (β 0) hβ₀ b).comp (ContinuousLinearMap.inr ℂ H₀ H₀))
    have hlim_1 := ((hDu_t.comp hβ_right).inner (𝕜 := ℂ) hgu_Lp).sub
      ((hwu_t.comp hβ_right).inner (𝕜 := ℂ) hgu_Lp)
    have hlim_2 := ((hDv_t.comp hβ_right).inner (𝕜 := ℂ) hgv_Lp).sub
      ((hwv_t.comp hβ_right).inner (𝕜 := ℂ) hgv_Lp)
    have hlim_in : Tendsto (fun t =>
        (-((inner ℂ (if h : wu (β t) ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wu (β t), h⟩ else 0)
              (R10.toLpOU a₀ (fun x => ((gu t x / x : ℝ) : ℂ))) -
            inner ℂ (wu (β t)) (R10.toLpOU a₀ (fun x => ((gu t x / x : ℝ) : ℂ)))) +
           (inner ℂ (if h : wv (β t) ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wv (β t), h⟩ else 0)
              (R10.toLpOU a₀ (fun x => ((gv t x / x : ℝ) : ℂ))) -
            inner ℂ (wv (β t)) (R10.toLpOU a₀ (fun x => ((gv t x / x : ℝ) : ℂ)))))).re)
        (𝓝[>] 0)
        (𝓝 ((-((inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wu (β 0)) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ)))) +
          (inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wv (β 0)) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ)))))).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp (hlim_1.add hlim_2).neg
    have hval0 : (-((inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wu (β 0)) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ)))) +
          (inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wv (β 0)) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ)))))).re =
        (Φ.PF.five (β 0) hβ₀).psiFn i (deriv (gu 0)) (deriv (gv 0)) := by
      obtain ⟨hu0d, hv0d, h0lo, h0hi⟩ := hgv_reg 0 ⟨le_rfl, hs_hi.le⟩
      have e1 := inner_deriv_eq_DstarOp_sub ha₀ ⟨wu (β 0), hwu₀⟩ hXmin hXX hu0d
        (fun x hx hlt => (h0lo x hx hlt).1) (fun x hgt => (h0hi x hgt).1)
      have e2 := inner_deriv_eq_DstarOp_sub ha₀ ⟨wv (β 0), hwv₀⟩ hXmin hXX hv0d
        (fun x hx hlt => (h0lo x hx hlt).2) (fun x hgt => (h0hi x hgt).2)
      have hsum_e : -((inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wu (β 0)) (R10.toLpOU a₀ (fun x => ((gu 0 x / x : ℝ) : ℂ)))) +
          (inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ))) -
            inner ℂ (wv (β 0)) (R10.toLpOU a₀ (fun x => ((gv 0 x / x : ℝ) : ℂ))))) =
          (Φ.modes.Ψ i (β 0) hβ₀ (β 0)) (toX2 a₀ (deriv (gu 0)) (deriv (gv 0))) := by
        rw [neg_add]
        change (-(inner ℂ (DstarOp ha₀ ⟨wu (β 0), hwu₀⟩) _ - inner ℂ ((⟨wu (β 0), hwu₀⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) _)) +
          (-(inner ℂ (DstarOp ha₀ ⟨wv (β 0), hwv₀⟩) _ - inner ℂ ((⟨wv (β 0), hwv₀⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) _)) = _
        rw [← e1, ← e2, hrep (β 0) (toX2 a₀ (deriv (gu 0)) (deriv (gv 0)))]
        rfl
      rw [hsum_e]
      have hrep0 := (Φ.modes.Ψ_rep i (β 0) hβ₀ hbs).self_of_nhds hβ₀
        (toX2 a₀ (deriv (gu 0)) (deriv (gv 0))) (toX2 a₀ (deriv (gu 0)) (deriv (gv 0)))
        ⟨EventuallyEq.rfl, EventuallyEq.rfl⟩
      rw [hrep0, Φ.modes_g i (β 0), Complex.ofReal_one, inv_one, one_mul]; rfl
    rw [hval0] at hlim_in
    refine hlim_in.congr' ?_
    filter_upwards [hIoo, hβ_right.eventually hev_mem, hβ_right.eventually (Φ.modes.Ψ_rep i (β 0) hβ₀ hbs),
      hβ_right.eventually (Ioi_mem_nhds hbs)] with t ht ⟨hwut, hwvt⟩ hΨt hgt
    have htβ : βmin ≤ β t := Φ.modes.hβs.trans hgt.le
    rw [dite_eq_left hwut, dite_eq_left hwvt, dite_eq_left htβ]
    obtain ⟨hud, hvd, hlo, hhi⟩ := hgv_reg t (Ioo_subset_Icc_self ht)
    have e1 := inner_deriv_eq_DstarOp_sub ha₀ ⟨wu (β t), hwut⟩ hXmin hXX hud
      (fun x hx hlt => (hlo x hx hlt).1) (fun x hgt' => (hhi x hgt').1)
    have e2 := inner_deriv_eq_DstarOp_sub ha₀ ⟨wv (β t), hwvt⟩ hXmin hXX hvd
      (fun x hx hlt => (hlo x hx hlt).2) (fun x hgt' => (hhi x hgt').2)
    have hsum_et : -((inner ℂ (DstarOp ha₀ ⟨wu (β t), hwut⟩) (R10.toLpOU a₀ (fun x => ((gu t x / x : ℝ) : ℂ))) -
            inner ℂ (wu (β t)) (R10.toLpOU a₀ (fun x => ((gu t x / x : ℝ) : ℂ)))) +
          (inner ℂ (DstarOp ha₀ ⟨wv (β t), hwvt⟩) (R10.toLpOU a₀ (fun x => ((gv t x / x : ℝ) : ℂ))) -
            inner ℂ (wv (β t)) (R10.toLpOU a₀ (fun x => ((gv t x / x : ℝ) : ℂ))))) =
        (Φ.modes.Ψ i (β 0) hβ₀ (β t)) (toX2 a₀ (deriv (gu t)) (deriv (gv t))) := by
      rw [neg_add]
      change (-(inner ℂ (DstarOp ha₀ ⟨wu (β t), hwut⟩) _ - inner ℂ ((⟨wu (β t), hwut⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) _)) +
        (-(inner ℂ (DstarOp ha₀ ⟨wv (β t), hwvt⟩) _ - inner ℂ ((⟨wv (β t), hwvt⟩ : ouDomain ha₀) : Lp ℂ 2 (ouMeasure a₀)) _)) = _
      rw [← e1, ← e2, hrep (β t) (toX2 a₀ (deriv (gu t)) (deriv (gv t)))]
      rfl
    rw [hsum_et]
    have hat : 0 < refA ν (β t) := (Φ.PF.coupled (β t) htβ).ha
    have hdu_c : ContinuousOn (deriv (gu t)) (Ioi 0) :=
      ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hud).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
    have hdv_c : ContinuousOn (deriv (gv t)) (Ioi 0) :=
      ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hvd).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
    have hsub : Icc X_min X₀ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hXmin hx.1
    obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨X_min, le_rfl, hXX.le⟩ (hdu_c.mono hsub).abs
    obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn ⟨X_min, le_rfl, hXX.le⟩ (hdv_c.mono hsub).abs
    have hdu_b : ∀ x > 0, |deriv (gu t) x| ≤ |deriv (gu t) x1| := fun x hx => by
      rcases lt_or_ge x X_min with hlt | hge
      · have hev : gu t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) fun r hr => (hlo r hr.1 hr.2).1
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
      · rcases le_or_gt x X₀ with hle | hgt'
        · exact hx1 ⟨hge, hle⟩
        · have hev : gu t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt') fun r hr => (hhi r hr).1
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
    have hdv_b : ∀ x > 0, |deriv (gv t) x| ≤ |deriv (gv t) x2| := fun x hx => by
      rcases lt_or_ge x X_min with hlt | hge
      · have hev : gv t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) fun r hr => (hlo r hr.1 hr.2).2
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
      · rcases le_or_gt x X₀ with hle | hgt'
        · exact hx2 ⟨hge, hle⟩
        · have hev : gv t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt') fun r hr => (hhi r hr).2
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
    have hmu0 := memLp_of_bdd_Ioi (M := |deriv (gu t) x1|) ha₀
      ((Complex.continuous_ofReal.comp_continuousOn hdu_c).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀)) hdu_b
    have hmv0 := memLp_of_bdd_Ioi (M := |deriv (gv t) x2|) ha₀
      ((Complex.continuous_ofReal.comp_continuousOn hdv_c).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' a₀)) hdv_b
    have hmut := memLp_of_bdd_Ioi (M := |deriv (gu t) x1|) hat
      ((Complex.continuous_ofReal.comp_continuousOn hdu_c).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) hdu_b
    have hmvt := memLp_of_bdd_Ioi (M := |deriv (gv t) x2|) hat
      ((Complex.continuous_ofReal.comp_continuousOn hdv_c).aestronglyMeasurable
        measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) hdv_b
    have hrept := hΨt htβ _ _ (sameFn_toX2 hmu0 hmv0 hmut hmvt)
    rw [hrept, Φ.modes_g i (β t), Complex.ofReal_one, inv_one, one_mul]; rfl
  have hc_tend : ∀ i : ModeIdx,
      Tendsto (fun t => if ht : βmin ≤ β t then (Φ.PF.five (β t) ht).pinCoeff i else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (β 0) hβ₀).pinCoeff i)) := fun i => by
    have h1 := ((hpc i).continuousOn (β 0) hβ2).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_right (hβ_right.eventually (Ioi_mem_nhds hβ2)))
    simpa only [Function.comp_def, dite_eq_left hβ₀] using h1
  have hsum := ((hc_tend .weak).mul (hpsi_mode .weak)).add ((hc_tend .amp).mul (hpsi_mode .amp))
  refine hsum.congr' ?_
  filter_upwards [hβ_right.eventually (Ioi_mem_nhds hbs)] with t hgt
  have htβ : βmin ≤ β t := Φ.modes.hβs.trans hgt.le
  simp only [dite_eq_left htβ, FiveModeData.sigmaFn]

/-! ### 3. Exact Chart Phase Equation at `s = 0` under `ChartCtx + IsChartTrajOn'` -/

private lemma bulkNoDeriv_split_u {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {t x : ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hZu : DifferentiableAt ℝ ((y.state t).rawZu ν ρ F) x) :
    let ys := y.state t
    let lam := ys.lam ρ
    bulkPhaseU ν ρ χ F T y I t x =
      (nonlinExpU ν ρ χ F T ys x - ys.mu ν * ys.cutVu ν ρ χ F x +
        ν * lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
        ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
        (1 - χ (lam * x)) * (2 * ys.mu ν * ys.b * refF0U ν (y.β t) x +
          ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))) +
      deriv (fun r => -2 * ν * lam * deriv χ (lam * r) * ys.rawZu ν ρ F r) x := by
  intro ys lam
  have h1 : HasDerivAt (fun r => deriv χ (lam * r)) (deriv (deriv χ) (lam * x) * lam) x := by
    have hd1 : DifferentiableAt ℝ (deriv χ) (lam * x) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (hχ.of_le (by simp))).2.2.differentiable one_ne_zero _
    exact hd1.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul lam)
  have h2 : HasDerivAt (fun r => -2 * ν * lam * deriv χ (lam * r) * ys.rawZu ν ρ F r)
      (-2 * ν * lam * (deriv (deriv χ) (lam * x) * lam) * ys.rawZu ν ρ F x +
        (-2 * ν * lam * deriv χ (lam * x)) * deriv (ys.rawZu ν ρ F) x) x :=
    (h1.const_mul (-2 * ν * lam)).mul hZu.hasDerivAt
  rw [h2.deriv]
  unfold bulkPhaseU
  rw [ChartTraj.cutRes0U'_eq]
  have hnl := chi_mul_nonlin_eq_nonlinExpU ν ρ χ F T ys x
  dsimp only [ys, lam] at hnl ⊢
  have hβeq : (y.state t).β = y.β t := rfl
  rw [hβeq] at hnl
  linear_combination hnl

private lemma bulkNoDeriv_split_v {ν : ℝ} {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {y : ChartTraj} {I : Set ℝ} {t x : ℝ}
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hZv : DifferentiableAt ℝ ((y.state t).rawZv ν ρ T) x) :
    let ys := y.state t
    let lam := ys.lam ρ
    bulkPhaseV ν ρ χ F T y I t x =
      (nonlinExpV ν ρ χ F T ys x +
        lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
        ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x -
        (1 - χ (lam * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x)) +
      deriv (fun r => -2 * lam * deriv χ (lam * r) * ys.rawZv ν ρ T r) x := by
  intro ys lam
  have h1 : HasDerivAt (fun r => deriv χ (lam * r)) (deriv (deriv χ) (lam * x) * lam) x := by
    have hd1 : DifferentiableAt ℝ (deriv χ) (lam * x) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp (hχ.of_le (by simp))).2.2.differentiable one_ne_zero _
    exact hd1.hasDerivAt.comp x (by simpa using (hasDerivAt_id x).const_mul lam)
  have h2 : HasDerivAt (fun r => -2 * lam * deriv χ (lam * r) * ys.rawZv ν ρ T r)
      (-2 * lam * (deriv (deriv χ) (lam * x) * lam) * ys.rawZv ν ρ T x +
        (-2 * lam * deriv χ (lam * x)) * deriv (ys.rawZv ν ρ T) x) x :=
    (h1.const_mul (-2 * lam)).mul hZv.hasDerivAt
  rw [h2.deriv]
  unfold bulkPhaseV
  rw [ChartTraj.cutRes0V'_eq]
  have hnl := chi_mul_nonlin_eq_nonlinExpV ν ρ χ F T ys x
  dsimp only [ys, lam] at hnl ⊢
  have hβeq : (y.state t).β = y.β t := rfl
  rw [hβeq] at hnl
  linear_combination hnl

private lemma sigmaFn_add_ae_Ioi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u1 v1 u2 v2 u v : ℝ → ℝ}
    (h1u : MemLp (fun x => (u1 x : ℂ)) 2 (ouMeasure a))
    (h1v : MemLp (fun x => (v1 x : ℂ)) 2 (ouMeasure a))
    (h2u : MemLp (fun x => (u2 x : ℂ)) 2 (ouMeasure a))
    (h2v : MemLp (fun x => (v2 x : ℂ)) 2 (ouMeasure a))
    (heu : ∀ x > 0, u x = u1 x + u2 x) (hev : ∀ x > 0, v x = v1 x + v2 x) :
    S.sigmaFn u v = S.sigmaFn u1 v1 + S.sigmaFn u2 v2 := by
  have hpsi_add : ∀ i : ModeIdx, S.psiFn i u v = S.psiFn i u1 v1 + S.psiFn i u2 v2 := by
    intro i
    have hsumU : R10.toLpOU a (fun x => (u x : ℂ)) =
        R10.toLpOU a (fun x => (u1 x : ℂ)) + R10.toLpOU a (fun x => (u2 x : ℂ)) := by
      have hae : (fun x => (u x : ℂ)) =ᵐ[ouMeasure a] fun x => (u1 x : ℂ) + (u2 x : ℂ) := by
        filter_upwards [ouMeasure_ac' a (ae_restrict_mem measurableSet_Ioi)] with x hx
        rw [heu x hx, Complex.ofReal_add]
      have hmu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) := (h1u.add h2u).ae_eq hae.symm
      apply Lp.ext
      filter_upwards [R10.toLpOU_coeFn_of_memLp hmu, Lp.coeFn_add (R10.toLpOU a (fun x => (u1 x : ℂ)))
        (R10.toLpOU a (fun x => (u2 x : ℂ))), R10.toLpOU_coeFn_of_memLp h1u,
        R10.toLpOU_coeFn_of_memLp h2u, hae] with x c0 c1 c2 c3 c4
      rw [c0, c1, Pi.add_apply, c2, c3, c4]
    have hsumV : R10.toLpOU a (fun x => (v x : ℂ)) =
        R10.toLpOU a (fun x => (v1 x : ℂ)) + R10.toLpOU a (fun x => (v2 x : ℂ)) := by
      have hae : (fun x => (v x : ℂ)) =ᵐ[ouMeasure a] fun x => (v1 x : ℂ) + (v2 x : ℂ) := by
        filter_upwards [ouMeasure_ac' a (ae_restrict_mem measurableSet_Ioi)] with x hx
        rw [hev x hx, Complex.ofReal_add]
      have hmv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) := (h1v.add h2v).ae_eq hae.symm
      apply Lp.ext
      filter_upwards [R10.toLpOU_coeFn_of_memLp hmv, Lp.coeFn_add (R10.toLpOU a (fun x => (v1 x : ℂ)))
        (R10.toLpOU a (fun x => (v2 x : ℂ))), R10.toLpOU_coeFn_of_memLp h1v,
        R10.toLpOU_coeFn_of_memLp h2v, hae] with x c0 c1 c2 c3 c4
      rw [c0, c1, Pi.add_apply, c2, c3, c4]
    unfold FiveModeData.psiFn
    rw [hsumU, hsumV, show (R10.toLpOU a (fun x => (u1 x : ℂ)) + R10.toLpOU a (fun x => (u2 x : ℂ)),
        R10.toLpOU a (fun x => (v1 x : ℂ)) + R10.toLpOU a (fun x => (v2 x : ℂ))) =
        (R10.toLpOU a (fun x => (u1 x : ℂ)), R10.toLpOU a (fun x => (v1 x : ℂ))) +
        (R10.toLpOU a (fun x => (u2 x : ℂ)), R10.toLpOU a (fun x => (v2 x : ℂ))) from rfl,
      map_add, Complex.add_re]
  unfold FiveModeData.sigmaFn
  rw [hpsi_add .weak, hpsi_add .amp]; ring

private lemma tendsto_rhs_comb {f1 f2w f2a f2ab f3a f3b f4a f4b fb fe fε f5 f6 f7 : ℝ → ℝ}
    {l1 l2w l2a l2ab l3a l3b l4a l4b lb le lε l5 l6 l7 : ℝ}
    (h1 : Tendsto f1 (𝓝[>] 0) (𝓝 l1)) (h2w : Tendsto f2w (𝓝[>] 0) (𝓝 l2w))
    (h2a : Tendsto f2a (𝓝[>] 0) (𝓝 l2a)) (h2ab : Tendsto f2ab (𝓝[>] 0) (𝓝 l2ab))
    (h3a : Tendsto f3a (𝓝[>] 0) (𝓝 l3a)) (h3b : Tendsto f3b (𝓝[>] 0) (𝓝 l3b))
    (h4a : Tendsto f4a (𝓝[>] 0) (𝓝 l4a)) (h4b : Tendsto f4b (𝓝[>] 0) (𝓝 l4b))
    (hb : Tendsto fb (𝓝[>] 0) (𝓝 lb)) (he : Tendsto fe (𝓝[>] 0) (𝓝 le))
    (hε : Tendsto fε (𝓝[>] 0) (𝓝 lε)) (h5 : Tendsto f5 (𝓝[>] 0) (𝓝 l5))
    (h6 : Tendsto f6 (𝓝[>] 0) (𝓝 l6)) (h7 : Tendsto f7 (𝓝[>] 0) (𝓝 l7))
    {g : ℝ → ℝ} {L : ℝ}
    (hL : l1 + l2w + l2a + l2ab * (l3a - l3b) + (l4a + l4b) + lb * le * l5 - lb * lε * l6 + le * l7 = L)
    (hg : ∀ᶠ t in 𝓝[>] 0,
      f1 t + f2w t + f2a t + f2ab t * (f3a t - f3b t) + (f4a t + f4b t) + fb t * fe t * f5 t -
        fb t * fε t * f6 t + fe t * f7 t = g t) :
    Tendsto g (𝓝[>] 0) (𝓝 L) := by
  rw [← hL]
  exact (((((((h1.add h2w).add h2a).add (h2ab.mul (h3a.sub h3b))).add (h4a.add h4b)).add
    ((hb.mul he).mul h5)).sub ((hb.mul hε).mul h6)).add (he.mul h7)).congr' hg

set_option maxHeartbeats 2400000 in
/-- **Exact chart phase equation at `s = 0` under `ChartCtx + IsChartTrajOn'` alone**
(NO `IsFullPhysicalSol` needed!): for any `SmoothPack`, above a threshold `βM ≥ max βmin 1`,
for any trajectory satisfying `ChartCtx` and `IsChartTrajOn'` on `Icc 0 s₁` with `βM < y.β 0`,
`2 * calWdot (y.β 0) < pExp ρ * chartB ρ (y.β 0) (y.K 0)`, `ContDiffOn ℝ 1 F₀ (Ioi 0)`,
`ContDiffOn ℝ 1 T₀ (Ioi 0)`, and bounded `dilOp (cutV 0)` on `Ioo 0 X₀`,
`derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG = chartPhaseRhsH0 ... (Icc 0 s₁) 0 hβ`. -/
theorem init_phase_eq_at_zero_pack {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (Φ : SmoothPack ν wPin βmin)
    {ρ : ℕ} (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max βmin 1 ≤ βM ∧
      ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
        {y : ChartTraj} {s₁ K₀ : ℝ},
        IsPhysCutoff R χ → 0 < R →
        Dyn.ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁ →
        y.IsChartTrajOn' Φ.PF ρ χ βmin K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
        βM < y.β 0 → y.τ 0 = 0 →
        2 * calWdot (y.β 0) < pExp ρ * chartB ρ (y.β 0) (y.K 0) →
        ContDiffOn ℝ 1 F₀ (Ioi 0) → ContDiffOn ℝ 1 T₀ (Ioi 0) →
        (∃ M₀ : ℝ, ∀ x ∈ Ioo 0 (max (2 * R) 1 / (y.state 0).lam ρ + 1),
          |Dyn.dilOp ((y.state 0).cutVu ν ρ χ F) x| ≤ M₀ ∧
          |Dyn.dilOp ((y.state 0).cutVv ν ρ χ T) x| ≤ M₀) →
        ∀ hβ : βmin ≤ y.β 0,
          derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG Φ.PF ρ χ F T hβ =
            chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ := by
  have hνI' : ν ∈ Icc (1 / 2 : ℝ) 1 := hνI Φ
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  obtain ⟨β₁, hβ₁, hphase_ok⟩ := chart_phase_eq_of_ChartOK_pack Φ hρ
  obtain ⟨β₂, hβ₂, hdil_lim⟩ := sigmaFn_dilOp_right_tendsto_pack Φ
  obtain ⟨β₃, hβ₃, hder_lim⟩ := sigmaFn_deriv_right_tendsto_pack Φ
  obtain ⟨β₄, hβ₄s, _, _, hcl3⟩ := curve_lemma Φ
  obtain ⟨β₅, hβ₅s, hpc⟩ := pinCoeff_contDiffOn Φ
  obtain ⟨β₆, hβ₆s, hsigDot⟩ := sigmaDotFn_eq_of_memLp_lt_pack Φ
  obtain ⟨β₇, hA_c1, hM_c1, hP_c1, -⟩ := scalars_C1 hνI'
  obtain ⟨_, β₈, _, _, _, _, hM4_env⟩ := centralgraphv4_rows_final_pack Φ hν1 hν2
  obtain ⟨β₉, hSdot_m⟩ := measurable_refSdot hνI'
  obtain ⟨β₁₀, hF_jc1, hF'_jc1, hW_jc1, hW'_jc1⟩ := profile_joint hνI'
  obtain ⟨_, β₁₁, _, hsc_c1⟩ := scaling_column_C1 hνI'
  obtain ⟨β₁₂, _, hode⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β₁₃, Lpin, hLpin_c1, _, _, hLpin_eq⟩ := pin_family_C1 hνI' Φ.PF.hwPin
  let βM : ℝ := max (max (max (max βmin 1) (max β₁ β₂)) (max (max β₃ β₄) (max β₅ β₆)))
    (max (max (max β₇ β₈) (max β₉ β₁₀)) (max (max β₁₁ β₁₂) (max β₁₃ (Φ.modes.βs + 1))))
  refine ⟨βM, ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro R χ F₀ T₀ τmax F T y s₁ K₀ hχ hR0 hctx hTraj hβ₀_gt hτ0 h2W₀ hF₀_cd hT₀_cd hDV₀_bdd hβ
  have hML : max (max (max βmin 1) (max β₁ β₂)) (max (max β₃ β₄) (max β₅ β₆)) ≤ βM := le_max_left _ _
  have hMR : max (max (max β₇ β₈) (max β₉ β₁₀)) (max (max β₁₁ β₁₂) (max β₁₃ (Φ.modes.βs + 1))) ≤ βM :=
    le_max_right _ _
  have hβM_1 : 1 ≤ βM := ((le_max_right βmin 1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hML
  have hβM_1' : 1 < y.β 0 := lt_of_le_of_lt hβM_1 hβ₀_gt
  have hβM_β1 : β₁ ≤ βM := ((le_max_left β₁ β₂).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hML
  have hβM_β2 : β₂ ≤ βM := ((le_max_right β₁ β₂).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hML
  have hβM_β3 : β₃ ≤ βM := ((le_max_left β₃ β₄).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hML
  have hβM_β4 : β₄ ≤ βM := ((le_max_right β₃ β₄).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hML
  have hβM_β5 : β₅ ≤ βM := ((le_max_left β₅ β₆).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hML
  have hβM_β6 : β₆ ≤ βM := ((le_max_right β₅ β₆).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hML
  have hβM_β7 : β₇ ≤ βM := ((le_max_left β₇ β₈).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMR
  have hβM_β8 : β₈ ≤ βM := ((le_max_right β₇ β₈).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hMR
  have hβM_β9 : β₉ ≤ βM := ((le_max_left β₉ β₁₀).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMR
  have hβM_β10 : β₁₀ ≤ βM := ((le_max_right β₉ β₁₀).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hMR
  have hβM_β11 : β₁₁ ≤ βM := ((le_max_left β₁₁ β₁₂).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hMR
  have hβM_β12 : β₁₂ ≤ βM := ((le_max_right β₁₁ β₁₂).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hMR
  have hβM_β13 : β₁₃ ≤ βM := ((le_max_left β₁₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMR
  have hβM_modes : Φ.modes.βs < βM := by
    have : Φ.modes.βs + 1 ≤ βM := ((le_max_right β₁₃ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hMR
    linarith
  -- Step 1: Shrink to a subinterval `[0, s_hi] ⊆ [0, s₁]` where `y.β t > βM`, `2 calWdot ≤ p B`,
  -- and `lam(0) / 2 ≤ lam(t) ≤ 2 * lam(0)` so `X₀` works for `hDV₀_bdd`!
  have hs₁_pos : 0 < s₁ := hctx.s₀_lt_s₁
  have hβ_c0 : ContinuousWithinAt y.β (Icc 0 s₁) 0 := hctx.cont_β 0 ⟨le_rfl, hs₁_pos.le⟩
  have hK_c0 : ContinuousWithinAt y.K (Icc 0 s₁) 0 := hctx.cont_K 0 ⟨le_rfl, hs₁_pos.le⟩
  have hh_c0 : ContinuousWithinAt y.h (Icc 0 s₁) 0 := hctx.cont_h 0 ⟨le_rfl, hs₁_pos.le⟩
  have hlam_c0 : ContinuousWithinAt (fun t => (y.state t).lam ρ) (Icc 0 s₁) 0 := by
    have hlog0 : ContinuousWithinAt (fun t => Real.log (y.β t)) (Icc 0 s₁) 0 :=
      (Real.continuousAt_log (by linarith)).comp_continuousWithinAt hβ_c0
    have hloglog0 : ContinuousWithinAt (fun t => Real.log (Real.log (y.β t))) (Icc 0 s₁) 0 :=
      hlog0.log (Real.log_pos hβM_1').ne'
    have hW0 : ContinuousWithinAt (fun t => calW (y.β t)) (Icc 0 s₁) 0 :=
      ((continuousWithinAt_const (b := (2 : ℝ))).mul hlog0).add
        ((continuousWithinAt_const (b := (2 : ℝ))).mul hloglog0)
    have hK0_pos : 0 < y.K 0 := hctx.K_pos 0 ⟨le_rfl, hs₁_pos.le⟩
    have hB0 : ContinuousWithinAt (fun t => (y.state t).B ρ) (Icc 0 s₁) 0 := by
      have hdiv : ContinuousWithinAt (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s₁) 0 :=
        hβ_c0.div ((continuousWithinAt_const (b := (ρ : ℝ))).mul hK_c0) (mul_pos hρ0 hK0_pos).ne'
      exact hdiv.rpow_const (Or.inl (div_pos (by linarith) (mul_pos hρ0 hK0_pos)).ne')
    exact Real.continuous_exp.continuousAt.comp_continuousWithinAt (((hW0.sub hB0).div_const 2).add hh_c0)
  have h2W_c0 : ContinuousWithinAt (fun t => pExp ρ * chartB ρ (y.β t) (y.K t) - 2 * calWdot (y.β t))
      (Icc 0 s₁) 0 := by
    have hK0_pos : 0 < y.K 0 := hctx.K_pos 0 ⟨le_rfl, hs₁_pos.le⟩
    have hB0 : ContinuousWithinAt (fun t => chartB ρ (y.β t) (y.K t)) (Icc 0 s₁) 0 := by
      have hdiv : ContinuousWithinAt (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s₁) 0 :=
        hβ_c0.div ((continuousWithinAt_const (b := (ρ : ℝ))).mul hK_c0) (mul_pos hρ0 hK0_pos).ne'
      exact hdiv.rpow_const (Or.inl (div_pos (by linarith) (mul_pos hρ0 hK0_pos)).ne')
    have hlog0 : ContinuousWithinAt (fun t => Real.log (y.β t)) (Icc 0 s₁) 0 :=
      (Real.continuousAt_log (by linarith)).comp_continuousWithinAt hβ_c0
    have hWd0 : ContinuousWithinAt (fun t => calWdot (y.β t)) (Icc 0 s₁) 0 :=
      (continuousWithinAt_const (b := (2 : ℝ))).add
        ((continuousWithinAt_const (b := (2 : ℝ))).div hlog0 (Real.log_pos hβM_1').ne')
    exact ((continuousWithinAt_const (b := pExp ρ)).mul hB0).sub ((continuousWithinAt_const (b := (2 : ℝ))).mul hWd0)
  have hlam0_pos : 0 < (y.state 0).lam ρ := Real.exp_pos _
  have hcond_ev : ∀ᶠ t in 𝓝[Icc 0 s₁] 0,
      βM < y.β t ∧ 2 * calWdot (y.β t) < pExp ρ * chartB ρ (y.β t) (y.K t) ∧
      (y.state 0).lam ρ * (max (2 * R) 1 / ((y.state 0).lam ρ) / (max (2 * R) 1 / (y.state 0).lam ρ + 1)) <
        (y.state t).lam ρ := by
    have h1 := hβ_c0.eventually (lt_mem_nhds hβ₀_gt)
    have h2 := h2W_c0.eventually (lt_mem_nhds (sub_pos.mpr h2W₀))
    have hfrac : (y.state 0).lam ρ * (max (2 * R) 1 / (y.state 0).lam ρ /
        (max (2 * R) 1 / (y.state 0).lam ρ + 1)) < (y.state 0).lam ρ := by
      have hA_pos : 0 < max (2 * R) 1 / (y.state 0).lam ρ := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam0_pos
      have hlt1 : max (2 * R) 1 / (y.state 0).lam ρ / (max (2 * R) 1 / (y.state 0).lam ρ + 1) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    have h3 := hlam_c0.eventually (lt_mem_nhds hfrac)
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    exact ⟨ht1, sub_pos.mp ht2, ht3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcond_ev
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := hcond_ev
  set s_hi : ℝ := min (δ_s / 2) s₁
  have hs_hi_pos : 0 < s_hi := lt_min (by linarith) hs₁_pos
  have hs_hi_le : s_hi ≤ s₁ := min_le_right _ _
  have hIcc_sub : Icc 0 s_hi ⊆ Icc 0 s₁ := Icc_subset_Icc_right hs_hi_le
  have hIoo_sub : Ioo 0 s_hi ⊆ Icc 0 s₁ := Ioo_subset_Icc_self.trans hIcc_sub
  have hIoo_mem : Ioo (0 : ℝ) s_hi ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hs_hi_pos
  have hcond_Icc : ∀ t ∈ Icc 0 s_hi,
      βM < y.β t ∧ 2 * calWdot (y.β t) < pExp ρ * chartB ρ (y.β t) (y.K t) ∧
      (y.state 0).lam ρ * (max (2 * R) 1 / (y.state 0).lam ρ /
        (max (2 * R) 1 / (y.state 0).lam ρ + 1)) < (y.state t).lam ρ := fun t ht =>
    hδ_s (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (δ_s / 2) s₁])
      (hIcc_sub ht)
  -- Step 2: Build `ChartOK` on `[0, s_hi]` and get the interior phase identity on `Ioo 0 s_hi`!
  have hChartOK : ChartOK ν ρ β₁ R χ F₀ T₀ τmax F T y 0 s_hi := by
    refine ⟨hχ, ?_, ?_, ?_⟩
    · refine ⟨hctx.sol, hctx.even_F, hctx.even_T, hctx.nonneg_T,
        fun t ht => hctx.τ_mem t (hIcc_sub ht),
        hctx.cont_β.mono hIcc_sub, hctx.cont_K.mono hIcc_sub, hctx.cont_h.mono hIcc_sub,
        hctx.cont_τ.mono hIcc_sub,
        fun t ht => ((hctx.deriv_β t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((hctx.deriv_K t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((hctx.deriv_τ t (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht),
        fun t ht => ((hctx.contDiff_h.mono hIoo_sub).differentiableOn one_ne_zero t ht).differentiableAt
          (isOpen_Ioo.mem_nhds ht)⟩
    · refine (hctx.continuousOn_hDeriv.mono hIoo_sub).congr fun t ht => ?_
      have h1 := ((hctx.hasDerivWithinAt_h (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht)
      exact h1.deriv
    · intro t ht
      exact ⟨lt_of_le_of_lt hβM_β1 (hcond_Icc t ht).1, hctx.K_pos t (hIcc_sub ht), (hcond_Icc t ht).2.1.le⟩
  have hinterior : ∀ t ∈ Ioo 0 s_hi, ∀ htβ : βmin ≤ y.β t,
      derivWithin y.h (Icc 0 s₁) t * (y.state t).dPhaseG Φ.PF ρ χ F T htβ =
        chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) t htβ := by
    intro t ht htβ
    have hdh_eq : derivWithin y.h (Icc 0 s₁) t = deriv y.h t :=
      (((hctx.hasDerivWithinAt_h (hIoo_sub ht)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds ht)).deriv.symm
    rw [hdh_eq]
    exact hphase_ok (Icc 0 s₁) hChartOK
      (fun r hr hrβ => hTraj.1.2.2.2.2.2.2.2.2.2.2.2.2.1 r (hIoo_sub hr) hrβ)
      (fun r hr hrβ => ((hTraj.1.2.2.2.2.2.2.2.2.2.2.1 r (hIoo_sub hr) hrβ).mono hIoo_sub).hasDerivAt
        (isOpen_Ioo.mem_nhds hr))
      t ht htβ
  -- Step 3: Continuity of scalar chart quantities on `Icc 0 s_hi`
  have hβ_cont : ContinuousOn y.β (Icc 0 s_hi) := hctx.cont_β.mono hIcc_sub
  have hK_cont : ContinuousOn y.K (Icc 0 s_hi) := hctx.cont_K.mono hIcc_sub
  have hh_cont : ContinuousOn y.h (Icc 0 s_hi) := hctx.cont_h.mono hIcc_sub
  have hk_cont : ContinuousOn y.k (Icc 0 s_hi) := hTraj.1.2.2.2.2.2.1.mono hIcc_sub
  have hτ_cont : ContinuousOn y.τ (Icc 0 s_hi) := hctx.cont_τ.mono hIcc_sub
  have hβ_gt_all : ∀ t ∈ Icc 0 s_hi, βM < y.β t := fun t ht => (hcond_Icc t ht).1
  have hβ_min_all : ∀ t ∈ Icc 0 s_hi, βmin ≤ y.β t := fun t ht =>
    (((le_max_left βmin 1).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hML).trans (hβ_gt_all t ht).le
  have hK_pos_all : ∀ t ∈ Icc 0 s_hi, 0 < y.K t := fun t ht => hctx.K_pos t (hIcc_sub ht)
  have to_right : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun hf =>
    (hf 0 ⟨le_rfl, hs_hi_pos.le⟩).mono_left
      (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (Filter.mem_of_superset hIoo_mem fun t ht => ⟨ht.1.le, ht.2.le⟩)))
  have on_fst : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 s_hi) →
      ContinuousOn (fun p : ℝ × ℝ => f p.1) (Icc 0 s_hi ×ˢ Ici 0) :=
    fun hf => hf.comp continuousOn_fst fun p hp => hp.1
  have ha_cont : ContinuousOn (fun t => refA ν (y.β t)) (Icc 0 s_hi) :=
    hA_c1.continuousOn.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β7 (hβ_gt_all t ht)
  have hμ_cont : ContinuousOn (fun t => refMu ν (y.β t)) (Icc 0 s_hi) :=
    hM_c1.continuousOn.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β7 (hβ_gt_all t ht)
  have hP_cont : ContinuousOn (fun t => refP ν (y.β t)) (Icc 0 s_hi) :=
    hP_c1.continuousOn.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β7 (hβ_gt_all t ht)
  have hA_t_cont : ContinuousOn (fun t => (y.state t).A) (Icc 0 s_hi) :=
    Real.continuous_exp.comp_continuousOn ((continuousOn_const (c := (2 : ℝ))).mul hh_cont)
  have hb_t_cont : ContinuousOn (fun t => (y.state t).b) (Icc 0 s_hi) :=
    (hA_t_cont.sub (continuousOn_const (c := (1 : ℝ)))).div_const 2
  have hB_t_cont : ContinuousOn (fun t => (y.state t).B ρ) (Icc 0 s_hi) := by
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s_hi) :=
      hβ_cont.div ((continuousOn_const (c := (ρ : ℝ))).mul hK_cont) fun t ht =>
        (mul_pos hρ0 (hK_pos_all t ht)).ne'
    exact hdiv.rpow_const fun t ht => Or.inl (div_pos (lt_trans (by linarith) (hβ_gt_all t ht))
      (mul_pos hρ0 (hK_pos_all t ht))).ne'
  have hlogβ_cont : ContinuousOn (fun t => Real.log (y.β t)) (Icc 0 s_hi) :=
    hβ_cont.log fun t ht => (lt_trans (by linarith) (hβ_gt_all t ht)).ne'
  have hW_cont : ContinuousOn (fun t => calW (y.β t)) (Icc 0 s_hi) :=
    ((continuousOn_const (c := (2 : ℝ))).mul hlogβ_cont).add
      ((continuousOn_const (c := (2 : ℝ))).mul (hlogβ_cont.log fun t ht =>
        (Real.log_pos (lt_of_le_of_lt hβM_1 (hβ_gt_all t ht))).ne'))
  have hWdot_cont : ContinuousOn (fun t => calWdot (y.β t)) (Icc 0 s_hi) :=
    (continuousOn_const (c := (2 : ℝ))).add
      ((continuousOn_const (c := (2 : ℝ))).div hlogβ_cont fun t ht =>
        (Real.log_pos (lt_of_le_of_lt hβM_1 (hβ_gt_all t ht))).ne')
  have he_cont : ContinuousOn (fun t => (y.state t).speedE ν ρ) (Icc 0 s_hi) := by
    have hnum : ContinuousOn (fun t => (y.state t).A * (2 * refA ν (y.β t) -
        pExp ρ * (y.state t).B ρ * refMu ν (y.β t))) (Icc 0 s_hi) :=
      hA_t_cont.mul (((continuousOn_const (c := (2 : ℝ))).mul ha_cont).sub
        (((continuousOn_const (c := pExp ρ)).mul hB_t_cont).mul hμ_cont))
    have hden : ContinuousOn (fun t => pExp ρ * (y.state t).B ρ - calWdot (y.β t)) (Icc 0 s_hi) :=
      ((continuousOn_const (c := pExp ρ)).mul hB_t_cont).sub hWdot_cont
    exact hnum.div hden fun t ht => by
      have h2 := (hcond_Icc t ht).2.1
      have hWpos : 0 < calWdot (y.β t) := by
        unfold calWdot
        have hlogpos : 0 < Real.log (y.β t) := Real.log_pos (lt_of_le_of_lt hβM_1 (hβ_gt_all t ht))
        positivity
      change pExp ρ * chartB ρ (y.β t) (y.K t) - calWdot (y.β t) ≠ 0
      exact (sub_pos.mpr (by linarith [h2, hWpos])).ne'
  have hε_cont : ContinuousOn (fun t => (y.state t).eps ν ρ) (Icc 0 s_hi) :=
    he_cont.add (hA_t_cont.mul hμ_cont)
  have hlam_cont : ContinuousOn (fun t => (y.state t).lam ρ) (Icc 0 s_hi) :=
    Real.continuous_exp.comp_continuousOn (((hW_cont.sub hB_t_cont).div_const 2).add hh_cont)
  have hq_cont : ContinuousOn (fun t => (y.state t).q) (Icc 0 s_hi) :=
    hβ_cont.div hK_cont fun t ht => (hK_pos_all t ht).ne'
  have hTh_cont : ContinuousOn (fun t => (y.state t).Theta ρ) (Icc 0 s_hi) := by
    have hdiv : ContinuousOn (fun t => y.β t / ((ρ : ℝ) * y.K t)) (Icc 0 s_hi) :=
      hβ_cont.div ((continuousOn_const (c := (ρ : ℝ))).mul hK_cont) fun t ht =>
        (mul_pos hρ0 (hK_pos_all t ht)).ne'
    exact hdiv.rpow_const fun t ht => Or.inl (div_pos (lt_trans (by linarith) (hβ_gt_all t ht))
      (mul_pos hρ0 (hK_pos_all t ht))).ne'
  have hWh_cont : ContinuousOn (fun t => (y.state t).Wh) (Icc 0 s_hi) :=
    hW_cont.add ((continuousOn_const (c := (2 : ℝ))).mul hh_cont)
  -- Compact range `[β_lo, β_hi]` and cutoff support `[X_min, X₀]`
  obtain ⟨t_blo, ht_blo_mem, ht_blo⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hs_hi_pos.le⟩ hβ_cont
  obtain ⟨t_bhi, ht_bhi_mem, ht_bhi⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_hi_pos.le⟩ hβ_cont
  let β_lo := y.β t_blo
  let β_hi := y.β t_bhi
  have hβ_lo_gt : βM < β_lo := hβ_gt_all t_blo ht_blo_mem
  have hβ_in_Icc : ∀ t ∈ Icc 0 s_hi, y.β t ∈ Icc β_lo β_hi := fun t ht => ⟨ht_blo ht, ht_bhi ht⟩
  obtain ⟨hM4_cont, M_prof, hM_prof_nn, hM_prof⟩ :=
    hM4_env β_lo β_hi (lt_of_le_of_lt hβM_β8 hβ_lo_gt).le (ht_blo ht_bhi_mem)
  obtain ⟨t_lmax, _, ht_lmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hs_hi_pos.le⟩ hlam_cont
  have hlam_max_pos : 0 < (y.state t_lmax).lam ρ := Real.exp_pos _
  set X₀ : ℝ := max (2 * R) 1 / (y.state 0).lam ρ + 1
  have hX₀_pos : 0 < X₀ := by
    have : 0 < max (2 * R) 1 / (y.state 0).lam ρ := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam0_pos
    linarith
  set X_min : ℝ := min (R / (2 * (y.state t_lmax).lam ρ)) (X₀ / 2)
  have hXmin_pos : 0 < X_min := lt_min (div_pos hR0 (by linarith)) (by linarith)
  have hXmin_lt_X₀ : X_min < X₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hχ_van_X₀ : ∀ t ∈ Icc 0 s_hi, ∀ x > X₀,
      χ ((y.state t).lam ρ * x) = 0 ∧ deriv χ ((y.state t).lam ρ * x) = 0 ∧
      deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by
    intro t ht x hx
    have hA_pos : 0 < max (2 * R) 1 / (y.state 0).lam ρ := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam0_pos
    have hlam_lo := (hcond_Icc t ht).2.2
    have hlt : 2 * R < (y.state t).lam ρ * x := by
      have h1 : (y.state 0).lam ρ * (max (2 * R) 1 / (y.state 0).lam ρ / X₀) * X₀ = max (2 * R) 1 := by
        field_simp [hlam0_pos.ne', hX₀_pos.ne']
      have h2 : (y.state 0).lam ρ * (max (2 * R) 1 / (y.state 0).lam ρ / X₀) * X₀ < (y.state t).lam ρ * x := by
        have hpos : 0 < (y.state 0).lam ρ * (max (2 * R) 1 / (y.state 0).lam ρ / X₀) := by positivity
        nlinarith [hlam_lo, hx]
      linarith [le_max_left (2 * R) 1]
    have hlam_pos : 0 < (y.state t).lam ρ := Real.exp_pos _
    have hopen : {u : ℝ | 2 * R < |u|} ∈ 𝓝 ((y.state t).lam ρ * x) :=
      (isOpen_lt continuous_const continuous_abs).mem_nhds
        (by show 2 * R < |(y.state t).lam ρ * x|; rw [abs_of_nonneg (mul_nonneg hlam_pos.le (lt_trans hX₀_pos hx).le)]; exact hlt)
    have hev0 : χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset hopen fun u hu => hχ.2.2.2.2 u (le_of_lt hu)
    have hd1 : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (eventually_eventually_nhds.mpr hev0) fun u hu =>
        (Filter.EventuallyEq.deriv_eq (show χ =ᶠ[𝓝 u] fun _ => (0 : ℝ) from hu)).trans (deriv_const _ _)
    exact ⟨hev0.self_of_nhds, hev0.deriv_eq.trans (deriv_const _ _), hd1.deriv_eq.trans (deriv_const _ _)⟩
  have hdχ_van_lo : ∀ t ∈ Icc 0 s_hi, ∀ x, 0 < x → x < X_min →
      deriv χ ((y.state t).lam ρ * x) = 0 ∧ deriv (deriv χ) ((y.state t).lam ρ * x) = 0 := by
    intro t ht x hx hlt
    have hlam_pos : 0 < (y.state t).lam ρ := Real.exp_pos _
    have hltR : (y.state t).lam ρ * x < R := by
      have h1 : x < R / (2 * (y.state t_lmax).lam ρ) := lt_of_lt_of_le hlt (min_le_left _ _)
      have h2 : (y.state t).lam ρ ≤ (y.state t_lmax).lam ρ := ht_lmax ht
      have h3 : (y.state t_lmax).lam ρ * x < R / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (y.state t_lmax).lam ρ)).mp h1
        linarith
      nlinarith
    have hopen : {u : ℝ | |u| < R} ∈ 𝓝 ((y.state t).lam ρ * x) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds
        (by show |(y.state t).lam ρ * x| < R; rw [abs_of_nonneg (mul_nonneg hlam_pos.le hx.le)]; exact hltR)
    have hev1 : χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (1 : ℝ) :=
      Filter.mem_of_superset hopen fun u hu => hχ.2.2.2.1 u (le_of_lt hu)
    have hd1 : deriv χ =ᶠ[𝓝 ((y.state t).lam ρ * x)] fun _ => (0 : ℝ) :=
      Filter.mem_of_superset (eventually_eventually_nhds.mpr hev1) fun u hu =>
        (Filter.EventuallyEq.deriv_eq (show χ =ᶠ[𝓝 u] fun _ => (1 : ℝ) from hu)).trans (deriv_const _ _)
    exact ⟨hev1.deriv_eq.trans (deriv_const _ _), hd1.deriv_eq.trans (deriv_const _ _)⟩
  -- Joint continuity of `(F, T)` composed with `(y.τ p.1, lam p.1 * p.2)` on `Icc 0 s_hi ×ˢ Ici 0`
  have hτ_map : MapsTo (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) (Ico 0 τmax ×ˢ univ) := fun p hp =>
    ⟨hctx.τ_mem p.1 (hIcc_sub hp.1), trivial⟩
  have hτx_cont : ContinuousOn (fun p : ℝ × ℝ => (y.τ p.1, (y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) :=
    (on_fst hτ_cont).prodMk ((on_fst hlam_cont).mul continuousOn_snd)
  have hF_jcont : ContinuousOn (fun p : ℝ × ℝ => F (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hctx.sol.cont_F.comp hτx_cont hτ_map; exact h
  have hT_jcont : ContinuousOn (fun p : ℝ × ℝ => T (y.τ p.1) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hctx.sol.cont_T.comp hτx_cont hτ_map; exact h
  have hβx_cont : ContinuousOn (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    (on_fst hβ_cont).prodMk continuousOn_snd
  have hβx_map : MapsTo (fun p : ℝ × ℝ => (y.β p.1, p.2)) (Icc 0 s_hi ×ˢ Ici 0) (Ioi β₁₀ ×ˢ Ici 0) :=
    fun p hp => ⟨lt_of_le_of_lt hβM_β10 (hβ_gt_all p.1 hp.1), hp.2⟩
  have hprofF_jcont : ContinuousOn (fun p : ℝ × ℝ => profF ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hF_jc1.1.comp hβx_cont hβx_map; exact h
  have hprofW_jcont : ContinuousOn (fun p : ℝ × ℝ => profW ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have h := hW_jc1.1.comp hβx_cont hβx_map; exact h
  have hχc : ContinuousOn (fun p : ℝ × ℝ => χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    hχ.1.continuous.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hdχc : ContinuousOn (fun p : ℝ × ℝ => deriv χ ((y.state p.1).lam ρ * p.2)) (Icc 0 s_hi ×ˢ Ici 0) :=
    (hχ.1.continuous_deriv (by norm_num)).comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hddχ_cont : Continuous (deriv (deriv χ)) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (hχ.1.of_le (by simp))).2.2.continuous_deriv (by norm_num)
  have hddχc : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv χ) ((y.state p.1).lam ρ * p.2))
      (Icc 0 s_hi ×ˢ Ici 0) :=
    hddχ_cont.comp_continuousOn ((on_fst hlam_cont).mul continuousOn_snd)
  have hZu_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZu ν ρ F p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul (continuousOn_const (c := ν))).mul hF_jcont).sub hprofF_jcont
  have hZv_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).rawZv ν ρ T p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    (((on_fst hq_cont).mul (hT_jcont.sub (on_fst hTh_cont))).sub hprofW_jcont).add (on_fst hWh_cont)
  have hVu_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVu ν ρ χ F p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    hχc.mul hZu_jc
  have hVv_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).cutVv ν ρ χ T p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    hχc.mul hZv_jc
  have slice_fst : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      ∀ x ≥ 0, ContinuousOn (fun t => g t x) (Icc 0 s_hi) := fun hg x hx =>
    hg.comp (f := fun t : ℝ => (t, x)) (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, hx⟩
  have hbd_cpt_supp : ∀ {g : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) →
      (∀ t ∈ Icc 0 s_hi, ∀ x > X₀, g t x = 0) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |g t x| ≤ M := by
    intro g hcg hvg
    have hK : IsCompact (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀) := isCompact_Icc.prod isCompact_Icc
    have hne : (Icc (0 : ℝ) s_hi ×ˢ Icc (0 : ℝ) X₀).Nonempty := ⟨(0, 0), ⟨le_rfl, hs_hi_pos.le⟩, ⟨le_rfl, hX₀_pos.le⟩⟩
    obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn hne (hcg.mono (Set.prod_mono Subset.rfl fun x (hx : x ∈ Icc (0 : ℝ) X₀) => hx.1)).abs
    refine ⟨|g p₀.1 p₀.2|, abs_nonneg _, fun t ht x hx => ?_⟩
    rcases le_or_gt x X₀ with hle | hgt
    · exact hp₀ (show (t, x) ∈ Icc 0 s_hi ×ˢ Icc 0 X₀ from ⟨ht, hx, hle⟩)
    · rw [hvg t ht x hgt, abs_zero]; exact abs_nonneg _
  -- `ContDiffOn ℝ 1` of `F (y.τ t) (lam * ·)` and `T (y.τ t) (lam * ·)` on `Ioi 0` for EVERY `t ∈ Icc 0 s_hi`!
  have hτ_pos_Ioo : ∀ t ∈ Ioo 0 s_hi, 0 < y.τ t := fun t ht => by
    have hmono : StrictMonoOn y.τ (Icc 0 s_hi) := strictMonoOn_of_deriv_pos (convex_Icc 0 s_hi) hτ_cont fun r hr => by
      rw [interior_Icc] at hr
      have hd := ((hctx.deriv_τ r (hIoo_sub hr)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds hr)
      rw [hd.deriv]; unfold ChartState.phiTau; exact pow_pos (Real.exp_pos _) 2
    rw [← hτ0]; exact hmono ⟨le_rfl, hs_hi_pos.le⟩ (Ioo_subset_Icc_self ht) ht.1
  have hFT_cd_Ioi : ∀ t ∈ Icc 0 s_hi,
      ContDiffOn ℝ 1 (fun x => F (y.τ t) ((y.state t).lam ρ * x)) (Ioi 0) ∧
      ContDiffOn ℝ 1 (fun x => T (y.τ t) ((y.state t).lam ρ * x)) (Ioi 0) := by
    intro t ht
    have hlam_pos : 0 < (y.state t).lam ρ := Real.exp_pos _
    rcases eq_or_lt_of_le ht.1 with rfl | htpos
    · have hFeq : (fun x => F (y.τ 0) ((y.state 0).lam ρ * x)) = fun x => F₀ ((y.state 0).lam ρ * x) :=
        funext fun x => by rw [hτ0, hctx.sol.initial_F]
      have hTeq : (fun x => T (y.τ 0) ((y.state 0).lam ρ * x)) = fun x => T₀ ((y.state 0).lam ρ * x) :=
        funext fun x => by rw [hτ0, hctx.sol.initial_T]
      rw [hFeq, hTeq]
      exact ⟨hF₀_cd.comp (contDiffOn_const.mul contDiffOn_id) fun x hx => mul_pos hlam_pos hx,
        hT₀_cd.comp (contDiffOn_const.mul contDiffOn_id) fun x hx => mul_pos hlam_pos hx⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | htlt
      · have hτ_pos : 0 < y.τ s_hi := by
          have h1 := hτ_pos_Ioo (s_hi / 2) ⟨by linarith, by linarith⟩
          have hmono : StrictMonoOn y.τ (Icc 0 s_hi) := strictMonoOn_of_deriv_pos (convex_Icc 0 s_hi) hτ_cont fun r hr => by
            rw [interior_Icc] at hr
            have hd := ((hctx.deriv_τ r (hIoo_sub hr)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds hr)
            rw [hd.deriv]; unfold ChartState.phiTau; exact pow_pos (Real.exp_pos _) 2
          exact lt_trans h1 (hmono ⟨by linarith, by linarith⟩ ⟨hs_hi_pos.le, le_rfl⟩ (by linarith))
        have hτ_oo : y.τ s_hi ∈ Ioo 0 τmax := ⟨hτ_pos, (hctx.τ_mem s_hi (hIcc_sub ht)).2⟩
        exact ⟨(((hctx.sol.contDiffSpace_F _ hτ_oo).of_le (by norm_num)).comp
            (contDiff_const.mul contDiff_id)).contDiffOn,
          (((hctx.sol.contDiffSpace_T _ hτ_oo).of_le (by norm_num)).comp
            (contDiff_const.mul contDiff_id)).contDiffOn⟩
      · have hτ_oo : y.τ t ∈ Ioo 0 τmax := ⟨hτ_pos_Ioo t ⟨htpos, htlt⟩, (hctx.τ_mem t (hIcc_sub ht)).2⟩
        exact ⟨(((hctx.sol.contDiffSpace_F _ hτ_oo).of_le (by norm_num)).comp
            (contDiff_const.mul contDiff_id)).contDiffOn,
          (((hctx.sol.contDiffSpace_T _ hτ_oo).of_le (by norm_num)).comp
            (contDiff_const.mul contDiff_id)).contDiffOn⟩
  have hZ_cd_Ioi : ∀ t ∈ Icc 0 s_hi,
      ContDiffOn ℝ 1 ((y.state t).rawZu ν ρ F) (Ioi 0) ∧
      ContDiffOn ℝ 1 ((y.state t).rawZv ν ρ T) (Ioi 0) := by
    intro t ht
    have hode_t := hode ν hνI' (y.β t) (lt_of_le_of_lt hβM_β12 (hβ_gt_all t ht)).le
    have hcd := hFT_cd_Ioi t ht
    exact ⟨(contDiffOn_const.mul hcd.1).sub (hode_t.2.1.of_le (by norm_num)).contDiffOn,
      ((contDiffOn_const.mul (hcd.2.sub contDiffOn_const)).sub
        (hode_t.2.2.of_le (by norm_num)).contDiffOn).add contDiffOn_const⟩
  -- Helper `hsig_right` for smooth/non-derivative `sigmaFn` terms
  have hsig_right : ∀ {gu gv : ℝ → ℝ → ℝ},
      (∀ t ∈ Icc 0 s_hi, Measurable (gu t) ∧ Measurable (gv t)) →
      (∀ x ≥ 0, Tendsto (fun t => gu t x) (𝓝[>] 0) (𝓝 (gu 0 x)) ∧
        Tendsto (fun t => gv t x) (𝓝[>] 0) (𝓝 (gv 0 x))) →
      (∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0, |gu t x| + |gv t x| ≤ M * (1 + x) ^ k) →
      Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).sigmaFn (gu t) (gv t) else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (gu 0) (gv 0))) := by
    intro gu gv hm hpt ⟨M, k, henv⟩
    have hβ_r : Tendsto y.β (𝓝[>] 0) (𝓝 (y.β 0)) := to_right hβ_cont
    have hpsi_t : ∀ i : ModeIdx,
        Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).psiFn i (gu t) (gv t) else 0)
          (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).psiFn i (gu 0) (gv 0))) := fun i =>
      (hcl3 0 s_hi y.β hs_hi_pos hβ_cont (fun t ht => lt_of_le_of_lt hβM_β4 (hβ_gt_all t ht))
        gu gv hm hpt ⟨s_hi, M, k, hs_hi_pos, by linarith, fun t ht x hx => henv t (by simpa using ht) x hx⟩ hβ i).1
    have hpc_t : ∀ i : ModeIdx,
        Tendsto (fun t => if ht : βmin ≤ y.β t then (Φ.PF.five (y.β t) ht).pinCoeff i else 0)
          (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).pinCoeff i)) := fun i => by
      have h1 := ((hpc i).continuousOn (y.β 0) (lt_of_le_of_lt hβM_β5 hβ₀_gt)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_r
          (hβ_r.eventually (Ioi_mem_nhds (lt_of_le_of_lt hβM_β5 hβ₀_gt))))
      simpa only [Function.comp_def, dite_eq_left hβ] using h1
    have hsum := ((hpc_t .weak).mul (hpsi_t .weak)).add ((hpc_t .amp).mul (hpsi_t .amp))
    refine hsum.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ, FiveModeData.sigmaFn]
  -- Profile measurability & compact scalar bounds
  have hprof_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (refFaU ν (y.β t)) ∧ Measurable (refFaV ν (y.β t)) ∧
      Measurable (refFaDotU ν (y.β t)) ∧ Measurable (refFaDotV ν (y.β t)) ∧
      Measurable (refSdotU ν (y.β t)) ∧ Measurable (refSdotV ν (y.β t)) ∧
      Measurable (profF ν (y.β t)) ∧ Measurable (profW ν (y.β t)) := by
    intro t ht
    have hgt11 : β₁₁ < y.β t := lt_of_le_of_lt hβM_β11 (hβ_gt_all t ht)
    have hgt9 : β₉ < y.β t := lt_of_le_of_lt hβM_β9 (hβ_gt_all t ht)
    have hode_t := hode ν hνI' (y.β t) (lt_of_le_of_lt hβM_β12 (hβ_gt_all t ht)).le
    have hf'c : Continuous (profF' ν (y.β t)) := by
      have : profF' ν (y.β t) = deriv (profF ν (y.β t)) := funext fun x => (hode_t.1 x).1.deriv.symm
      rw [this]; exact hode_t.2.1.continuous_deriv (by norm_num)
    have hw'c : Continuous (profW' ν (y.β t)) := by
      have : profW' ν (y.β t) = deriv (profW ν (y.β t)) := funext fun x => (hode_t.1 x).2.2.1.deriv.symm
      rw [this]; exact hode_t.2.2.continuous_deriv (by norm_num)
    have hfaU_c : Continuous (refFaU ν (y.β t)) := (continuous_id.mul hf'c).neg
    have hfaV_c : Continuous (refFaV ν (y.β t)) := (continuous_id.mul hw'c).neg.sub continuous_const
    have hfadU_c : Continuous (refFaDotU ν (y.β t)) := by
      have h1 : ContinuousOn (fun x => deriv (fun b => refFaU ν b x) (y.β t)) (Ici 0) :=
        hsc_c1.2.1.2.2.comp (f := fun x : ℝ => (y.β t, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hgt11, hx⟩
      have h2 : Continuous (fun x => y.β t * deriv (fun b => refFaU ν b |x|) (y.β t)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotU refDot; congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun b => refFaU ν b (-x)) = fun b => refFaU ν b x := funext fun b => by
          unfold refFaU profF'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    have hfadV_c : Continuous (refFaDotV ν (y.β t)) := by
      have h1 : ContinuousOn (fun x => deriv (fun b => refFaV ν b x) (y.β t)) (Ici 0) :=
        hsc_c1.2.2.1.2.2.comp (f := fun x : ℝ => (y.β t, x))
          (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hgt11, hx⟩
      have h2 : Continuous (fun x => y.β t * deriv (fun b => refFaV ν b |x|) (y.β t)) :=
        continuous_const.mul (h1.comp_continuous continuous_abs fun x => abs_nonneg x)
      refine h2.congr fun x => ?_
      unfold refFaDotV refDot; congr 1
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx]
        have heq : (fun b => refFaV ν b (-x)) = fun b => refFaV ν b x := funext fun b => by
          unfold refFaV profW'; simp [show ¬(0 ≤ x) by linarith, show 0 ≤ -x by linarith]
        rw [heq]
    exact ⟨hfaU_c.measurable, hfaV_c.measurable, hfadU_c.measurable, hfadV_c.measurable,
      (hSdot_m (y.β t) hgt9).1, (hSdot_m (y.β t) hgt9).2,
      hode_t.2.1.continuous.measurable, hode_t.2.2.continuous.measurable⟩
  have hFT_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable (fun x => F (y.τ t) ((y.state t).lam ρ * x)) ∧
      Measurable (fun x => T (y.τ t) ((y.state t).lam ρ * x)) := by
    intro t ht
    have hτm := hctx.τ_mem t (hIcc_sub ht)
    have hcF : Continuous (fun x => F (y.τ t) ((y.state t).lam ρ * x)) := by
      have h1 : ContinuousOn (fun x : ℝ => Function.uncurry F (y.τ t, (y.state t).lam ρ * x)) univ :=
        hctx.sol.cont_F.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
          fun _ _ => ⟨hτm, trivial⟩
      exact continuousOn_univ.mp h1
    have hcT : Continuous (fun x => T (y.τ t) ((y.state t).lam ρ * x)) := by
      have h1 : ContinuousOn (fun x : ℝ => Function.uncurry T (y.τ t, (y.state t).lam ρ * x)) univ :=
        hctx.sol.cont_T.comp (continuousOn_const.prodMk (continuousOn_const.mul continuousOn_id))
          fun _ _ => ⟨hτm, trivial⟩
      exact continuousOn_univ.mp h1
    exact ⟨hcF.measurable, hcT.measurable⟩
  obtain ⟨Cs, hCs1, hCs⟩ : ∃ Cs : ℝ, 1 ≤ Cs ∧ ∀ t ∈ Icc 0 s_hi,
      |(y.state t).speedE ν ρ| ≤ Cs ∧ |(y.state t).eps ν ρ| ≤ Cs ∧
      |(y.state t).mu ν| ≤ Cs ∧ |(y.state t).b| ≤ Cs ∧ |(y.state t).Wh| ≤ Cs := by
    have hne : (Icc (0 : ℝ) s_hi).Nonempty := ⟨0, le_rfl, hs_hi_pos.le⟩
    obtain ⟨t1, _, ht1⟩ := isCompact_Icc.exists_isMaxOn hne he_cont.abs
    obtain ⟨t2, _, ht2⟩ := isCompact_Icc.exists_isMaxOn hne hε_cont.abs
    obtain ⟨t3, _, ht3⟩ := isCompact_Icc.exists_isMaxOn hne hμ_cont.abs
    obtain ⟨t4, _, ht4⟩ := isCompact_Icc.exists_isMaxOn hne hb_t_cont.abs
    obtain ⟨t5, _, ht5⟩ := isCompact_Icc.exists_isMaxOn hne hWh_cont.abs
    refine ⟨max 1 (max (max |(y.state t1).speedE ν ρ| |(y.state t2).eps ν ρ|)
      (max |(y.state t3).mu ν| (max |(y.state t4).b| |(y.state t5).Wh|))), le_max_left _ _,
      fun t ht => ⟨(ht1 ht).trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
        (ht2 ht).trans (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)),
        (ht3 ht).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
        (ht4 ht).trans ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)),
        (ht5 ht).trans ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _))⟩⟩
  -- Step 4: Right-limits of all terms (using `sigmaFn_dilOp_right_tendsto_pack` and `sigmaFn_deriv_right_tendsto_pack`!)
  -- (A) `σ(dilOp Vu, dilOp Vv)` via `hdil_lim`!
  obtain ⟨MVu, _, hMVu⟩ := hbd_cpt_supp (g := fun t x => (y.state t).cutVu ν ρ χ F x) hVu_jc fun t ht x hx => by
    unfold ChartState.cutVu; rw [(hχ_van_X₀ t ht x hx).1, zero_mul]
  obtain ⟨MVv, _, hMVv⟩ := hbd_cpt_supp (g := fun t x => (y.state t).cutVv ν ρ χ T x) hVv_jc fun t ht x hx => by
    unfold ChartState.cutVv; rw [(hχ_van_X₀ t ht x hx).1, zero_mul]
  have hT3a : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (Dyn.dilOp ((y.state t).cutVu ν ρ χ F))
        (Dyn.dilOp ((y.state t).cutVv ν ρ χ T)) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (Dyn.dilOp ((y.state 0).cutVu ν ρ χ F))
        (Dyn.dilOp ((y.state 0).cutVv ν ρ χ T)))) := by
    refine hdil_lim (M := max MVu MVv) hs_hi_pos hX₀_pos hβ_cont (lt_of_le_of_lt hβM_β2 hβ₀_gt)
      (fun t ht => ?_) (fun x hx => ?_) (fun t ht x hx => ?_) hβ
    · have hχ_t : ContDiffOn ℝ 1 (fun x => χ ((y.state t).lam ρ * x)) (Ioi 0) :=
        ((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn
      have hVu_c : ContinuousOn ((y.state t).cutVu ν ρ χ F) (Ici 0) :=
        hVu_jc.comp (f := fun x => (t, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩
      have hVv_c : ContinuousOn ((y.state t).cutVv ν ρ χ T) (Ici 0) :=
        hVv_jc.comp (f := fun x => (t, x)) (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨ht, hx⟩
      have hVu_cd : ContDiffOn ℝ 1 ((y.state t).cutVu ν ρ χ F) (Ioi 0) := hχ_t.mul (hZ_cd_Ioi t ht).1
      have hVv_cd : ContDiffOn ℝ 1 ((y.state t).cutVv ν ρ χ T) (Ioi 0) := hχ_t.mul (hZ_cd_Ioi t ht).2
      refine ⟨hVu_c, hVv_c, hVu_cd, hVv_cd, fun x hx => by
        unfold ChartState.cutVu ChartState.cutVv; rw [(hχ_van_X₀ t ht x hx).1, zero_mul, zero_mul]; exact ⟨rfl, rfl⟩, ?_⟩
      rcases eq_or_lt_of_le ht.1 with rfl | htpos
      · exact hDV₀_bdd
      · -- For `t > 0`, `y.τ t ∈ Ioo 0 τmax`, so `F (y.τ t)` and `T (y.τ t)` are `C²` on `ℝ`, so `dilOp V` is continuous on `Icc 0 X₀`!
        have hτ_pos : 0 < y.τ t := by
          rcases eq_or_lt_of_le ht.2 with rfl | htlt
          · have h1 := hτ_pos_Ioo (s_hi / 2) ⟨by linarith, by linarith⟩
            have hmono : StrictMonoOn y.τ (Icc 0 s_hi) := strictMonoOn_of_deriv_pos (convex_Icc 0 s_hi) hτ_cont fun r hr => by
              rw [interior_Icc] at hr
              have hd := ((hctx.deriv_τ r (hIoo_sub hr)).mono hIoo_sub).hasDerivAt (isOpen_Ioo.mem_nhds hr)
              rw [hd.deriv]; unfold ChartState.phiTau; exact pow_pos (Real.exp_pos _) 2
            exact lt_trans h1 (hmono ⟨by linarith, by linarith⟩ ⟨hs_hi_pos.le, le_rfl⟩ (by linarith))
          · exact hτ_pos_Ioo t ⟨htpos, htlt⟩
        have hτ_oo : y.τ t ∈ Ioo 0 τmax := ⟨hτ_pos, (hctx.τ_mem t (hIcc_sub ht)).2⟩
        have hode_t := hode ν hνI' (y.β t) (lt_of_le_of_lt hβM_β12 (hβ_gt_all t ht)).le
        have hVu_C1 : ContDiff ℝ 1 ((y.state t).cutVu ν ρ χ F) :=
          ((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).mul
            ((contDiff_const.mul (((hctx.sol.contDiffSpace_F _ hτ_oo).of_le (by norm_num)).comp
              (contDiff_const.mul contDiff_id))).sub (hode_t.2.1.of_le (by norm_num)))
        have hVv_C1 : ContDiff ℝ 1 ((y.state t).cutVv ν ρ χ T) :=
          ((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).mul
            (((contDiff_const.mul ((((hctx.sol.contDiffSpace_T _ hτ_oo).of_le (by norm_num)).comp
              (contDiff_const.mul contDiff_id)).sub contDiff_const)).sub (hode_t.2.2.of_le (by norm_num))).add contDiff_const)
        have hDu_c : Continuous (Dyn.dilOp ((y.state t).cutVu ν ρ χ F)) :=
          (continuous_id.mul (hVu_C1.continuous_deriv le_rfl)).neg
        have hDv_c : Continuous (Dyn.dilOp ((y.state t).cutVv ν ρ χ T)) :=
          (continuous_id.mul (hVv_C1.continuous_deriv le_rfl)).neg
        obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hX₀_pos.le⟩ hDu_c.continuousOn.abs
        obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hX₀_pos.le⟩ hDv_c.continuousOn.abs
        exact ⟨max |Dyn.dilOp ((y.state t).cutVu ν ρ χ F) x1| |Dyn.dilOp ((y.state t).cutVv ν ρ χ T) x2|,
          fun x hx => ⟨(hx1 (Ioo_subset_Icc_self hx)).trans (le_max_left _ _),
            (hx2 (Ioo_subset_Icc_self hx)).trans (le_max_right _ _)⟩⟩
    · exact ⟨to_right (slice_fst (g := fun t x => (y.state t).cutVu ν ρ χ F x) hVu_jc x hx.le),
        to_right (slice_fst (g := fun t x => (y.state t).cutVv ν ρ χ T x) hVv_jc x hx.le)⟩
    · exact ⟨(hMVu t ht x hx.le).trans (le_max_left _ _), (hMVv t ht x hx.le).trans (le_max_right _ _)⟩
  -- (B) `σ(F_a)` (`1 - δ_G`) and `σ((1 - χ) F_a)`
  have hT3b : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn
        (fun x => (1 - χ ((y.state t).lam ρ * x)) * refFaU ν (y.β t) x)
        (fun x => (1 - χ ((y.state t).lam ρ * x)) * refFaV ν (y.β t) x) else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
        (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x))) := by
    refine hsig_right (fun t ht => ?_) (fun x hx => ?_) ⟨M_prof, 4, fun t ht x hx => ?_⟩
    · have hmχ : Measurable (fun x => 1 - χ ((y.state t).lam ρ * x)) :=
        measurable_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      exact ⟨hmχ.mul (hprof_meas t ht).1, hmχ.mul (hprof_meas t ht).2.1⟩
    · have h1χc : ContinuousOn (fun t => 1 - χ ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
        (continuousOn_const (c := (1 : ℝ))).sub
          (hχ.1.continuous.comp_continuousOn (hlam_cont.mul (continuousOn_const (c := x))))
      exact ⟨to_right (h1χc.mul ((hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc)),
        to_right (h1χc.mul ((hM4_cont x hx).2.2.2.1.comp hβ_cont hβ_in_Icc))⟩
    · have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
        have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
      have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
      rw [abs_mul, abs_mul]
      calc |1 - χ ((y.state t).lam ρ * x)| * |refFaU ν (y.β t) x| +
            |1 - χ ((y.state t).lam ρ * x)| * |refFaV ν (y.β t) x|
          ≤ 1 * |refFaU ν (y.β t) x| + 1 * |refFaV ν (y.β t) x| :=
            add_le_add (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _)) (mul_le_mul_of_nonneg_right h1χ (abs_nonneg _))
        _ ≤ M_prof * (1 + x) ^ 4 := by
            linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
              abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
              abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
              abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
  have hT6 : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      1 - (Φ.PF.five (y.β t) htβ).deltaG else 0)
      (𝓝[>] 0) (𝓝 (1 - (Φ.PF.five (y.β 0) hβ).deltaG)) := by
    have h1 := hsig_right (fun t ht => ⟨(hprof_meas t ht).1, (hprof_meas t ht).2.1⟩)
      (fun x hx => ⟨to_right ((hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc),
        to_right ((hM4_cont x hx).2.2.2.1.comp hβ_cont hβ_in_Icc)⟩)
      ⟨M_prof, 4, fun t ht x hx => by
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]⟩
    have hdg : ∀ (t : ℝ) (htβ : βmin ≤ y.β t),
        1 - (Φ.PF.five (y.β t) htβ).deltaG =
          (Φ.PF.five (y.β t) htβ).sigmaFn (refFaU ν (y.β t)) (refFaV ν (y.β t)) := fun t htβ => by
      unfold FiveModeData.deltaG; ring
    rw [hdg 0 hβ]
    refine h1.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ, hdg t htβ]
  -- (C) Right-limit of LHS: `derivWithin y.h (Icc 0 s₁) t * (y.state t).dPhaseG`!
  have hLHS_tend : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      derivWithin y.h (Icc 0 s₁) t * (y.state t).dPhaseG Φ.PF ρ χ F T htβ else 0)
      (𝓝[>] 0) (𝓝 (derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG Φ.PF ρ χ F T hβ)) := by
    have hdh_t : Tendsto (derivWithin y.h (Icc 0 s₁)) (𝓝[>] 0) (𝓝 (derivWithin y.h (Icc 0 s₁) 0)) :=
      to_right (hctx.continuousOn_hDeriv.mono hIcc_sub)
    have hdG_t : Tendsto (fun t => if htβ : βmin ≤ y.β t then (y.state t).dPhaseG Φ.PF ρ χ F T htβ else 0)
        (𝓝[>] 0) (𝓝 ((y.state 0).dPhaseG Φ.PF ρ χ F T hβ)) := by
      have h1 := ((((to_right hA_t_cont).sub (((tendsto_const_nhds (x := (2 : ℝ))).mul (to_right hb_t_cont)).mul hT6)).sub
        hT3b).add hT3a)
      have hlim0 : (y.state 0).A - 2 * (y.state 0).b * (1 - (Φ.PF.five (y.β 0) hβ).deltaG) -
          (Φ.PF.five (y.β 0) hβ).sigmaFn (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaU ν (y.β 0) x)
            (fun x => (1 - χ ((y.state 0).lam ρ * x)) * refFaV ν (y.β 0) x) +
          (Φ.PF.five (y.β 0) hβ).sigmaFn (Dyn.dilOp ((y.state 0).cutVu ν ρ χ F))
            (Dyn.dilOp ((y.state 0).cutVv ν ρ χ T)) =
          (y.state 0).dPhaseG Φ.PF ρ χ F T hβ := by
        dsimp only [ChartState.dPhaseG, FiveModeData.deltaG, ChartTraj.state]; ring
      rw [hlim0] at h1
      refine h1.congr' ?_
      filter_upwards [hIoo_mem] with t ht
      have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
      simp only [dite_eq_left htβ]
      dsimp only [ChartState.dPhaseG, FiveModeData.deltaG, ChartTraj.state]; ring
    have hmul := hdh_t.mul hdG_t
    refine hmul.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ]
  -- (D) `augU` right-limit + `modeQ` right-limit + `T7` (`sigmaDotFn`)
  have haug_meas : ∀ t ∈ Icc 0 s_hi,
      Measurable ((y.state t).augUu ν ρ χ F) ∧ Measurable ((y.state t).augUv ν ρ χ T) := by
    intro t ht
    have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
    obtain ⟨hmF, hmT⟩ := hFT_meas t ht
    have pm := hprof_meas t ht
    unfold ChartState.augUu ChartState.augUv ChartState.cutVu ChartState.cutVv ChartState.rawZu ChartState.rawZv
    exact ⟨(hmχ.mul ((measurable_const.mul hmF).sub pm.2.2.2.2.2.2.1)).add (measurable_const.mul pm.1),
      (hmχ.mul (((measurable_const.mul (hmT.sub measurable_const)).sub pm.2.2.2.2.2.2.2).add measurable_const)).add
        (measurable_const.mul pm.2.1)⟩
  have haug_pt : ∀ x ≥ 0,
      Tendsto (fun t => (y.state t).augUu ν ρ χ F x) (𝓝[>] 0) (𝓝 ((y.state 0).augUu ν ρ χ F x)) ∧
      Tendsto (fun t => (y.state t).augUv ν ρ χ T x) (𝓝[>] 0) (𝓝 ((y.state 0).augUv ν ρ χ T x)) := by
    intro x hx
    have hVu_t := slice_fst (g := fun t x => (y.state t).cutVu ν ρ χ F x) hVu_jc x hx
    have hVv_t := slice_fst (g := fun t x => (y.state t).cutVv ν ρ χ T x) hVv_jc x hx
    have hfaU := (hM4_cont x hx).2.2.1.comp hβ_cont hβ_in_Icc
    have hfaV := (hM4_cont x hx).2.2.2.1.comp hβ_cont hβ_in_Icc
    unfold ChartState.augUu ChartState.augUv
    exact ⟨(to_right hVu_t).add ((to_right hb_t_cont).mul (to_right hfaU)),
      (to_right hVv_t).add ((to_right hb_t_cont).mul (to_right hfaV))⟩
  have haug_env : ∃ (M : ℝ) (k : ℕ), ∀ t ∈ Icc 0 s_hi, ∀ x ≥ 0,
      |(y.state t).augUu ν ρ χ F x| + |(y.state t).augUv ν ρ χ T x| ≤ M * (1 + x) ^ k := by
    refine ⟨MVu + MVv + Cs * M_prof, 4, fun t ht x hx => ?_⟩
    have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
    have hfa : |refFaU ν (y.β t) x| + |refFaV ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
      have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
      linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
        abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
        abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
        abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
    have hb_b := (hCs t ht).2.2.2.1
    have h1 := abs_add_le ((y.state t).cutVu ν ρ χ F x) ((y.state t).b * refFaU ν (y.β t) x)
    have h2 := abs_add_le ((y.state t).cutVv ν ρ χ T x) ((y.state t).b * refFaV ν (y.β t) x)
    rw [abs_mul] at h1 h2
    have h3 : |(y.state t).b| * |refFaU ν (y.β t) x| + |(y.state t).b| * |refFaV ν (y.β t) x| ≤
        Cs * M_prof * (1 + x) ^ 4 := by
      have := mul_le_mul hb_b hfa (by positivity) (by linarith); linarith only [this]
    have h4 : MVu + MVv ≤ (MVu + MVv) * (1 + x) ^ 4 := by
      have hnn : 0 ≤ MVu + MVv := by
        linarith [hMVu t ht x hx, hMVv t ht x hx,
          abs_nonneg ((y.state t).cutVu ν ρ χ F x), abs_nonneg ((y.state t).cutVv ν ρ χ T x)]
      exact le_mul_of_one_le_right hnn h1x4
    have h1' := hMVu t ht x hx; have h2' := hMVv t ht x hx
    have hfac : (MVu + MVv + Cs * M_prof) * (1 + x) ^ 4 =
        (MVu + MVv) * (1 + x) ^ 4 + Cs * M_prof * (1 + x) ^ 4 := by ring
    have hβeq : (y.state t).β = y.β t := rfl
    unfold ChartState.augUu ChartState.augUv
    rw [hβeq]; linarith only [h1, h2, h3, h4, h1', h2', hfac]
  have hmodeQ_tend : ∀ i ∈ centralModes,
      Tendsto (fun t => if htβ : βmin ≤ y.β t then (y.state t).modeQ Φ.PF ρ χ F T htβ i else 0)
        (𝓝[>] 0) (𝓝 ((y.state 0).modeQ Φ.PF ρ χ F T hβ i)) := by
    intro i _
    obtain ⟨M, k, henv⟩ := haug_env
    exact (hcl3 0 s_hi y.β hs_hi_pos hβ_cont (fun t ht => lt_of_le_of_lt hβM_β4 (hβ_gt_all t ht))
      (fun t => (y.state t).augUu ν ρ χ F) (fun t => (y.state t).augUv ν ρ χ T)
      haug_meas haug_pt ⟨s_hi, M, k, hs_hi_pos, by linarith, fun t ht x hx => henv t (by simpa using ht) x hx⟩ hβ i).1
  -- (E) `T1` (`ys.phik`): via `pinFnAt (remR) = Lpin (resK (augUv)) - c_w q_w - c_a q_a`!
  have hT1 : Tendsto (fun t => if htβ : βmin ≤ y.β t then (y.state t).phik Φ.PF ρ χ F T htβ else 0)
      (𝓝[>] 0) (𝓝 ((y.state 0).phik Φ.PF ρ χ F T hβ)) := by
    have hβ_right : Tendsto y.β (𝓝[>] 0) (𝓝 (y.β 0)) := to_right hβ_cont
    have hL_tend : Tendsto (fun t => Lpin (y.β t)) (𝓝[>] 0) (𝓝 (Lpin (y.β 0))) :=
      ((hLpin_c1.continuousOn (y.β 0) (lt_of_le_of_lt hβM_β13 hβ₀_gt)).tendsto).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_right
          (hβ_right.eventually (Ioi_mem_nhds (lt_of_le_of_lt hβM_β13 hβ₀_gt))))
    have hK_sub : Icc (1 / 2 : ℝ) 2 ⊆ Ici (0 : ℝ) := fun x hx => le_trans (by norm_num) hx.1
    have hprofW'_jc : ContinuousOn (fun p : ℝ × ℝ => profW' ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
      have h := hW'_jc1.1.comp hβx_cont hβx_map; exact h
    have haugV_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).augUv ν ρ χ T p.2)
        (Icc 0 s_hi ×ˢ Icc (1 / 2) 2) := by
      have hfaV_jc : ContinuousOn (fun p : ℝ × ℝ => refFaV ν (y.β p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
        ((continuousOn_snd.mul hprofW'_jc).neg.sub (continuousOn_const (c := (2 : ℝ)))).congr fun p _ => by
          simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; unfold refFaV; ring
      exact (hVv_jc.add ((on_fst hb_t_cont).mul hfaV_jc)).mono (Set.prod_mono Subset.rfl hK_sub)
    have hres_augV : Tendsto (fun t => resK (1 / 2) 2 ((y.state t).augUv ν ρ χ T))
        (𝓝[>] 0) (𝓝 (resK (1 / 2) 2 ((y.state 0).augUv ν ρ χ T))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hunif : UniformContinuousOn (fun p : ℝ × ℝ => (y.state p.1).augUv ν ρ χ T p.2)
          (Icc 0 s_hi ×ˢ Icc (1 / 2) 2) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous haugV_jc
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / 2) (by linarith)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos hs_hi_pos)] with t ht
      have htIcc : t ∈ Icc 0 s_hi := ⟨ht.1.le, ht.2.le.trans (min_le_right _ _)⟩
      rw [dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
      intro ⟨x, hx⟩
      have hc_t : ContinuousOn ((y.state t).augUv ν ρ χ T) (Icc (1 / 2) 2) :=
        haugV_jc.comp (f := fun r => (t, r)) (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨htIcc, hr⟩
      have hc_0 : ContinuousOn ((y.state 0).augUv ν ρ χ T) (Icc (1 / 2) 2) :=
        haugV_jc.comp (f := fun r => (0, r)) (continuousOn_const.prodMk continuousOn_id)
          fun r hr => ⟨⟨le_rfl, hs_hi_pos.le⟩, hr⟩
      show ‖resK (1 / 2) 2 ((y.state t).augUv ν ρ χ T) ⟨x, hx⟩ -
          resK (1 / 2) 2 ((y.state 0).augUv ν ρ χ T) ⟨x, hx⟩‖ < ε
      rw [resK_apply hc_t ⟨x, hx⟩, resK_apply hc_0 ⟨x, hx⟩, Real.norm_eq_abs, ← Real.dist_eq]
      have hdist : dist ((t, x) : ℝ × ℝ) (0, x) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero, abs_of_pos ht.1, dist_self]
        exact max_lt (lt_of_lt_of_le ht.2 (min_le_left _ _)) hδ_pos
      exact (hδ (t, x) ⟨htIcc, hx⟩ (0, x) ⟨⟨le_rfl, hs_hi_pos.le⟩, hx⟩ hdist).trans (by linarith)
    have hpin_aug : Tendsto (fun t => Lpin (y.β t) (resK (1 / 2) 2 ((y.state t).augUv ν ρ χ T)))
        (𝓝[>] 0) (𝓝 (Lpin (y.β 0) (resK (1 / 2) 2 ((y.state 0).augUv ν ρ χ T)))) :=
      (isBoundedBilinearMap_apply.continuous.tendsto
        (Lpin (y.β 0), resK (1 / 2) 2 ((y.state 0).augUv ν ρ χ T))).comp
        (hL_tend.prodMk_nhds hres_augV)
    have hc_tend : ∀ i : ModeIdx,
        Tendsto (fun t => if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).pinCoeff i else 0)
          (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).pinCoeff i)) := fun i => by
      have h1 := ((hpc i).continuousOn (y.β 0) (lt_of_le_of_lt hβM_β5 hβ₀_gt)).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβ_right
          (hβ_right.eventually (Ioi_mem_nhds (lt_of_le_of_lt hβM_β5 hβ₀_gt))))
      simpa only [Function.comp_def, dite_eq_left hβ] using h1
    have hpin_rem_eq : ∀ t ∈ Icc 0 s_hi, ∀ htβ : βmin ≤ y.β t,
        pinFnAt wPin ν (y.β t) ((y.state t).remRu Φ.PF ρ χ F T htβ) ((y.state t).remRv Φ.PF ρ χ F T htβ) =
          Lpin (y.β t) (resK (1 / 2) 2 ((y.state t).augUv ν ρ χ T)) -
          (y.state t).modeQ Φ.PF ρ χ F T htβ .weak * (Φ.PF.five (y.β t) htβ).pinCoeff .weak -
          (y.state t).modeQ Φ.PF ρ χ F T htβ .amp * (Φ.PF.five (y.β t) htβ).pinCoeff .amp := by
      intro t ht htβ
      have hgt13 : β₁₃ < y.β t := lt_of_le_of_lt hβM_β13 (hβ_gt_all t ht)
      have hc_aug : ContinuousOn ((y.state t).augUv ν ρ χ T) (Icc (1 / 2) 2) :=
        haugV_jc.comp (f := fun r => (t, r)) (continuousOn_const.prodMk continuousOn_id) fun r hr => ⟨ht, hr⟩
      -- Continuity of `phiV .weak` and `phiV .amp` on `Icc (1/2) 2` from `ouRep_spec`!
      have hc_phi : ∀ i : ModeIdx, ContinuousOn ((Φ.PF.five (y.β t) htβ).phiV i) (Icc (1 / 2) 2) := by
        intro i
        have h1 : ContinuousOn (fun x => (ouRep (Φ.PF.coupled (y.β t) htβ).ha
            ((Φ.PF.five (y.β t) htβ).phi i : H2Space (refA ν (y.β t))).2 x).re) (Ici 0) :=
          Complex.continuous_re.comp_continuousOn
            (ouRep_spec (Φ.PF.coupled (y.β t) htβ).ha
              (mem_formDomain_of_ouDomain _ ⟨_, (Submodule.mem_prod.mp ((Φ.PF.five (y.β t) htβ).phi i).2).2⟩)).1
        refine (h1.mono hK_sub).congr fun x hx => ?_
        unfold FiveModeData.phiV; rw [abs_of_nonneg (hK_sub hx)]
      have hc_rem : ContinuousOn ((y.state t).remRv Φ.PF ρ χ F T htβ) (Icc (1 / 2) 2) :=
        (hc_aug.sub (continuousOn_const.mul (hc_phi .weak))).sub (continuousOn_const.mul (hc_phi .amp))
      rw [hLpin_eq (y.β t) hgt13 _ _ hc_rem]
      have hres_eq : resK (1 / 2) 2 ((y.state t).remRv Φ.PF ρ χ F T htβ) =
          resK (1 / 2) 2 ((y.state t).augUv ν ρ χ T) -
          (y.state t).modeQ Φ.PF ρ χ F T htβ .weak • resK (1 / 2) 2 ((Φ.PF.five (y.β t) htβ).phiV .weak) -
          (y.state t).modeQ Φ.PF ρ χ F T htβ .amp • resK (1 / 2) 2 ((Φ.PF.five (y.β t) htβ).phiV .amp) := by
        ext ⟨x, hx⟩
        simp only [ContinuousMap.coe_sub, ContinuousMap.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          resK_apply hc_rem ⟨x, hx⟩, resK_apply hc_aug ⟨x, hx⟩, resK_apply (hc_phi .weak) ⟨x, hx⟩,
          resK_apply (hc_phi .amp) ⟨x, hx⟩]
        rfl
      rw [hres_eq, map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← hLpin_eq (y.β t) hgt13 ((Φ.PF.five (y.β t) htβ).phiU .weak) _ (hc_phi .weak),
        ← hLpin_eq (y.β t) hgt13 ((Φ.PF.five (y.β t) htβ).phiU .amp) _ (hc_phi .amp)]
      have hpc_eq : ∀ i : ModeIdx, pinFnAt wPin ν (y.β t) ((Φ.PF.five (y.β t) htβ).phiU i)
          ((Φ.PF.five (y.β t) htβ).phiV i) = (Φ.PF.five (y.β t) htβ).pinCoeff i := fun i => by
        unfold pinFnAt FiveModeData.pinCoeff R10.pinX
        let hS := Φ.PF.five (y.β t) htβ
        let hD := Φ.PF.coupled (y.β t) htβ
        have hraw : R10.pinRawX hD.ha wPin (refP ν (y.β t)) (hS.phi i : H2Space (refA ν (y.β t))) =
            (pinRaw wPin (refP ν (y.β t)) (hS.phiV i) : ℂ) := by
          rw [← R10.pinRawC_ofReal]
          exact pinRawC_congr fun x hx => by
            have hre := hS.hphi_real i x hx.le
            unfold FiveModeData.phiV
            rw [abs_of_nonneg hx.le]
            exact Complex.ext rfl hre.2
        rw [hraw, ← Complex.ofReal_div, Complex.ofReal_re]
      rw [hpc_eq .weak, hpc_eq .amp]
    have hphik_comb := (to_right hP_cont).mul
      (((hpin_aug.sub ((hmodeQ_tend .weak (by simp [centralModes])).mul (hc_tend .weak))).sub
        ((hmodeQ_tend .amp (by simp [centralModes])).mul (hc_tend .amp))).sub (to_right hk_cont))
    have hlim0 : refP ν (y.β 0) *
        (Lpin (y.β 0) (resK (1 / 2) 2 ((y.state 0).augUv ν ρ χ T)) -
          (y.state 0).modeQ Φ.PF ρ χ F T hβ .weak * (Φ.PF.five (y.β 0) hβ).pinCoeff .weak -
          (y.state 0).modeQ Φ.PF ρ χ F T hβ .amp * (Φ.PF.five (y.β 0) hβ).pinCoeff .amp - y.k 0) =
        (y.state 0).phik Φ.PF ρ χ F T hβ := by
      rw [← hpin_rem_eq 0 ⟨le_rfl, hs_hi_pos.le⟩ hβ]; rfl
    rw [hlim0] at hphik_comb
    refine hphik_comb.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ]
    rw [← hpin_rem_eq t (Ioo_subset_Icc_self ht) htβ]; rfl
  -- (F) `T2`: `c_i * (λ_i + ε) * q_i`
  have hT2 : ∀ i ∈ centralModes,
      Tendsto (fun t => if htβ : βmin ≤ y.β t then
        (Φ.PF.five (y.β t) htβ).pinCoeff i * ((Φ.PF.five (y.β t) htβ).eig i + (y.state t).eps ν ρ) *
          (y.state t).modeQ Φ.PF ρ χ F T htβ i else 0)
      (𝓝[>] 0)
      (𝓝 ((Φ.PF.five (y.β 0) hβ).pinCoeff i * ((Φ.PF.five (y.β 0) hβ).eig i + (y.state 0).eps ν ρ) *
        (y.state 0).modeQ Φ.PF ρ χ F T hβ i)) := by
    intro i hi
    have hc_c : ContinuousOn (fun t => if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).pinCoeff i else 0)
        (Icc 0 s_hi) := (hpc i).continuousOn.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β5 (hβ_gt_all t ht)
    have hl_c : ContinuousOn (fun t => Φ.lam i (y.β t)) (Icc 0 s_hi) := by
      have hl1 : ContinuousOn (Φ.lam i) (Ioi Φ.modes.βs) := fun b hb =>
        (Φ.modes.lam_C1 i b hb).continuousAt.continuousWithinAt
      exact hl1.comp hβ_cont fun t ht => lt_trans hβM_modes (hβ_gt_all t ht)
    have hprod := ((to_right hc_c).mul ((to_right hl_c).add (to_right hε_cont))).mul (hmodeQ_tend i hi)
    have hval0 : (if htβ : βmin ≤ y.β 0 then (Φ.PF.five (y.β 0) htβ).pinCoeff i else 0) *
        (Φ.lam i (y.β 0) + (y.state 0).eps ν ρ) * (y.state 0).modeQ Φ.PF ρ χ F T hβ i =
        (Φ.PF.five (y.β 0) hβ).pinCoeff i * ((Φ.PF.five (y.β 0) hβ).eig i + (y.state 0).eps ν ρ) *
          (y.state 0).modeQ Φ.PF ρ χ F T hβ i := by
      simp only [dite_eq_left hβ, Φ.isNamed.eig_eq (y.β 0) hβ i]
    rw [hval0] at hprod
    refine hprod.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ, Φ.isNamed.eig_eq (y.β t) htβ i]
  -- (G) Split `(bulkPhaseU, bulkPhaseV) = (BndU, BndV) + (deriv gu, deriv gv)` (`T4a` + `T4b`)!
  let BndU : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    let lam := ys.lam ρ
    nonlinExpU ν ρ χ F T ys x - ys.mu ν * ys.cutVu ν ρ χ F x +
      ν * lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x +
      ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
      (1 - χ (lam * x)) * (2 * ys.mu ν * ys.b * refF0U ν (y.β t) x +
        ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
  let BndV : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    let lam := ys.lam ρ
    nonlinExpV ν ρ χ F T ys x +
      lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x +
      ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x -
      (1 - χ (lam * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x)
  let gu : ℝ → ℝ → ℝ := fun t x =>
    -2 * ν * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZu ν ρ F x
  let gv : ℝ → ℝ → ℝ := fun t x =>
    -2 * (y.state t).lam ρ * deriv χ ((y.state t).lam ρ * x) * (y.state t).rawZv ν ρ T x
  -- `T4a`: `σ(BndU t, BndV t)` via `hsig_right`
  let Ku : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t; let lam := ys.lam ρ
    nonlinExpU ν ρ χ F T ys x - ys.mu ν * ys.cutVu ν ρ χ F x +
      ν * lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZu ν ρ F x
  let Kv : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t; let lam := ys.lam ρ
    nonlinExpV ν ρ χ F T ys x + lam ^ 2 * deriv (deriv χ) (lam * x) * ys.rawZv ν ρ T x
  let Pu : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x) -
      (1 - χ (ys.lam ρ * x)) * (2 * ys.mu ν * ys.b * refF0U ν (y.β t) x +
        ys.speedE ν ρ * (refF0U ν (y.β t) x - refSdotU ν (y.β t) x))
  let Pv : ℝ → ℝ → ℝ := fun t x =>
    let ys := y.state t
    ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x -
      (1 - χ (ys.lam ρ * x)) * (ys.eps ν ρ * ys.yh ν x - ys.speedE ν ρ * refSdotV ν (y.β t) x)
  have hsqrtE_jc : ContinuousOn (fun p : ℝ × ℝ => √(Real.exp (profW ν (y.β p.1) p.2))) (Icc 0 s_hi ×ˢ Ici 0) :=
    Real.continuous_sqrt.comp_continuousOn (Real.continuous_exp.comp_continuousOn hprofW_jcont)
  have hburn_jc : ContinuousOn (fun p : ℝ × ℝ => burnDensity ν ρ χ F T (y.state p.1) p.2) (Icc 0 s_hi ×ˢ Ici 0) := by
    have hB_jc := on_fst hB_t_cont
    have hz_jc : ContinuousOn (fun p : ℝ × ℝ => (y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2)
        (Icc 0 s_hi ×ˢ Ici 0) := (hprofW_jcont.sub (on_fst hWh_cont)).add hZv_jc
    have hQB_jc : ContinuousOn (fun p : ℝ × ℝ =>
        lawQB ρ ((y.state p.1).B ρ) ((y.state p.1).yh ν p.2 + (y.state p.1).rawZv ν ρ T p.2))
        (Icc 0 s_hi ×ˢ Ici 0) :=
      ((hB_jc.mul (((continuousOn_const.add (hz_jc.div (continuousOn_const.mul hB_jc) fun p hp =>
        (mul_pos hρ0 (Real.rpow_pos_of_pos (div_pos (lt_trans (by linarith) (hβ_gt_all p.1 hp.1))
          (mul_pos hρ0 (hK_pos_all p.1 hp.1))) _)).ne')).pow ρ).sub continuousOn_const)).sub hz_jc)
    exact (hχc.mul hsqrtE_jc).mul
      ((((hprofF_jcont.add hZu_jc).mul (Real.continuous_exp.comp_continuousOn (hZv_jc.add hQB_jc))).sub
        hprofF_jcont).sub hZu_jc |>.sub (hprofF_jcont.mul hZv_jc))
  have hKu_jc : ContinuousOn (fun p : ℝ × ℝ => Ku p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    ((((hsqrtE_jc.mul hburn_jc).neg).sub ((on_fst hμ_cont).mul hVu_jc)).add
      (((((continuousOn_const (c := ν)).mul ((on_fst hlam_cont).pow 2)).mul hddχc).mul hZu_jc)))
  have hKv_jc : ContinuousOn (fun p : ℝ × ℝ => Kv p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    ((((continuousOn_const (c := ν⁻¹)).mul hsqrtE_jc).mul hburn_jc).add
      ((((on_fst hlam_cont).pow 2).mul hddχc).mul hZv_jc))
  obtain ⟨MKu, _, hMKu⟩ := hbd_cpt_supp (g := Ku) hKu_jc fun t ht x hx => by
    obtain ⟨h0, _, h2⟩ := hχ_van_X₀ t ht x hx
    dsimp only [Ku]; unfold nonlinExpU burnDensity ChartState.cutVu; rw [h0, h2]; ring
  obtain ⟨MKv, _, hMKv⟩ := hbd_cpt_supp (g := Kv) hKv_jc fun t ht x hx => by
    obtain ⟨h0, _, h2⟩ := hχ_van_X₀ t ht x hx
    dsimp only [Kv]; unfold nonlinExpV burnDensity; rw [h0, h2]; ring
  have hT4a : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (BndU t) (BndV t) else 0)
      (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (BndU 0) (BndV 0))) := by
    have hsplit_u : ∀ t x, BndU t x = Ku t x + Pu t x := fun t x => by dsimp only [BndU, Ku, Pu]; ring
    have hsplit_v : ∀ t x, BndV t x = Kv t x + Pv t x := fun t x => by dsimp only [BndV, Kv, Pv]; ring
    refine hsig_right (fun t ht => ?_) (fun x hx => ?_)
      ⟨MKu + MKv + 12 * Cs ^ 2 * (M_prof + Cs), 4, fun t ht x hx => ?_⟩
    · obtain ⟨hmF, hmT⟩ := hFT_meas t ht
      have pm := hprof_meas t ht
      have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
        (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      have hmddχ : Measurable (fun x => deriv (deriv χ) ((y.state t).lam ρ * x)) :=
        (hddχ_cont.comp (continuous_const.mul continuous_id)).measurable
      have hmKu : Measurable (Ku t) := by
        have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub pm.2.2.2.2.2.2.1
        have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
          ((measurable_const.mul (hmT.sub measurable_const)).sub pm.2.2.2.2.2.2.2).add measurable_const
        have hmsE : Measurable (fun x => √(Real.exp (profW ν (y.β t) x))) :=
          Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp pm.2.2.2.2.2.2.2)
        have hmz : Measurable (fun x => (y.state t).yh ν x + (y.state t).rawZv ν ρ T x) :=
          (pm.2.2.2.2.2.2.2.sub measurable_const).add hmZv
        have hmQB : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) :=
          ((measurable_const.mul (((measurable_const.add (hmz.div measurable_const)).pow_const ρ).sub measurable_const)).sub hmz)
        have hmburn : Measurable (burnDensity ν ρ χ F T (y.state t)) :=
          (hmχ.mul hmsE).mul (((((pm.2.2.2.2.2.2.1.add hmZu).mul (Real.continuous_exp.measurable.comp (hmZv.add hmQB))).sub
            pm.2.2.2.2.2.2.1).sub hmZu).sub (pm.2.2.2.2.2.2.1.mul hmZv))
        exact ((hmsE.mul hmburn).neg.sub (measurable_const.mul (hmχ.mul hmZu))).add
          ((measurable_const.mul hmddχ).mul hmZu)
      have hmKv : Measurable (Kv t) := by
        have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub pm.2.2.2.2.2.2.1
        have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
          ((measurable_const.mul (hmT.sub measurable_const)).sub pm.2.2.2.2.2.2.2).add measurable_const
        have hmsE : Measurable (fun x => √(Real.exp (profW ν (y.β t) x))) :=
          Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp pm.2.2.2.2.2.2.2)
        have hmz : Measurable (fun x => (y.state t).yh ν x + (y.state t).rawZv ν ρ T x) :=
          (pm.2.2.2.2.2.2.2.sub measurable_const).add hmZv
        have hmQB : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) :=
          ((measurable_const.mul (((measurable_const.add (hmz.div measurable_const)).pow_const ρ).sub measurable_const)).sub hmz)
        have hmburn : Measurable (burnDensity ν ρ χ F T (y.state t)) :=
          (hmχ.mul hmsE).mul (((((pm.2.2.2.2.2.2.1.add hmZu).mul (Real.continuous_exp.measurable.comp (hmZv.add hmQB))).sub
            pm.2.2.2.2.2.2.1).sub hmZu).sub (pm.2.2.2.2.2.2.1.mul hmZv))
        exact ((measurable_const.mul hmsE).mul hmburn).add ((measurable_const.mul hmddχ).mul hmZv)
      have hmPu : Measurable (Pu t) :=
        (measurable_const.mul (pm.2.2.2.2.2.2.1.sub pm.2.2.2.2.1)).sub
          ((measurable_const.sub hmχ).mul ((measurable_const.mul pm.2.2.2.2.2.2.1).add
            (measurable_const.mul (pm.2.2.2.2.2.2.1.sub pm.2.2.2.2.1))))
      have hmPv : Measurable (Pv t) :=
        ((measurable_const.mul (pm.2.2.2.2.2.2.2.sub measurable_const)).sub (measurable_const.mul pm.2.2.2.2.2.1)).sub
          ((measurable_const.sub hmχ).mul ((measurable_const.mul (pm.2.2.2.2.2.2.2.sub measurable_const)).sub
            (measurable_const.mul pm.2.2.2.2.2.1)))
      exact ⟨by rw [show BndU t = fun x => Ku t x + Pu t x from funext (hsplit_u t)]; exact hmKu.add hmPu,
        by rw [show BndV t = fun x => Kv t x + Pv t x from funext (hsplit_v t)]; exact hmKv.add hmPv⟩
    · have h1χc : ContinuousOn (fun t => 1 - χ ((y.state t).lam ρ * x)) (Icc 0 s_hi) :=
        (continuousOn_const (c := (1 : ℝ))).sub
          (hχ.1.continuous.comp_continuousOn (hlam_cont.mul (continuousOn_const (c := x))))
      have hFc := (hM4_cont x hx).1.comp hβ_cont hβ_in_Icc
      have hWc := (hM4_cont x hx).2.1.comp hβ_cont hβ_in_Icc
      have hSduc := (hM4_cont x hx).2.2.2.2.1.comp hβ_cont hβ_in_Icc
      have hSdvc := (hM4_cont x hx).2.2.2.2.2.1.comp hβ_cont hβ_in_Icc
      have hPu_c : ContinuousOn (fun t => Pu t x) (Icc 0 s_hi) :=
        (he_cont.mul (hFc.sub hSduc)).sub
          (h1χc.mul (((((continuousOn_const (c := (2 : ℝ))).mul hμ_cont).mul hb_t_cont).mul hFc).add
            (he_cont.mul (hFc.sub hSduc))))
      have hPv_c : ContinuousOn (fun t => Pv t x) (Icc 0 s_hi) :=
        ((hε_cont.mul (hWc.sub hWh_cont)).sub (he_cont.mul hSdvc)).sub
          (h1χc.mul ((hε_cont.mul (hWc.sub hWh_cont)).sub (he_cont.mul hSdvc)))
      have hKu_c := slice_fst (g := Ku) hKu_jc x hx
      have hKv_c := slice_fst (g := Kv) hKv_jc x hx
      exact ⟨by simpa only [hsplit_u] using (to_right hKu_c).add (to_right hPu_c),
        by simpa only [hsplit_v] using (to_right hKv_c).add (to_right hPv_c)⟩
    · rw [hsplit_u t x, hsplit_v t x]
      obtain ⟨he_b, hε_b, hμ_b, hb_b, hWh_b⟩ := hCs t ht
      have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
      have hf_b : |profF ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
        linarith only [hm, abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      have hw_b : |profW ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
          abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      have hsdu_b : |refSdotU ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      have hsdv_b : |refSdotV ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
          abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
          abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
      have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
      have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
        have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
      have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
      have hpos : 0 ≤ (1 + x) ^ 4 := by positivity
      have hPu_b : |Pu t x| ≤ 6 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
        dsimp only [Pu]; unfold refF0U
        have h1 : |(y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
            2 * Cs * M_prof * (1 + x) ^ 4 := by
          rw [abs_mul]; exact (mul_le_mul he_b ((abs_sub _ _).trans (add_le_add hf_b hsdu_b))
            (abs_nonneg _) (by linarith)).trans_eq (by ring)
        have h2 : |2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x| ≤
            2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
          rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
          have hmb := mul_le_mul hμ_b hb_b (abs_nonneg _) (by linarith)
          have h3 := mul_le_mul (show 2 * (|(y.state t).mu ν| * |(y.state t).b|) ≤ 2 * (Cs * Cs) by linarith)
            hf_b (abs_nonneg _) (by positivity)
          linarith only [h3]
        have h2' : |(1 - χ ((y.state t).lam ρ * x)) * (2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x +
              (y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x))| ≤
            2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 + 2 * Cs * M_prof * (1 + x) ^ 4 := by
          rw [abs_mul]
          exact (mul_le_mul h1χ ((abs_add_le _ _).trans (add_le_add h2 h1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h3 := (abs_sub _ _).trans (add_le_add h1 h2')
        have hM4 : 0 ≤ M_prof * (1 + x) ^ 4 := by positivity
        nlinarith only [h3, hCs_sq, hM4]
      have hPv_b : |Pv t x| ≤ 6 * Cs ^ 2 * (M_prof + Cs) * (1 + x) ^ 4 := by
        dsimp only [Pv]; unfold ChartState.yh
        have hyh_b : |profW ν (y.β t) x - (y.state t).Wh| ≤ (M_prof + Cs) * (1 + x) ^ 4 := by
          have h1 := (abs_sub _ _).trans (add_le_add hw_b hWh_b)
          have h2 := le_mul_of_one_le_right (show 0 ≤ Cs by linarith) h1x4
          linarith only [h1, h2]
        have h1 : |(y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
            (y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
          have ha := (abs_mul _ _).trans_le (mul_le_mul hε_b hyh_b (abs_nonneg _) (by linarith))
          have hb := (abs_mul _ _).trans_le (mul_le_mul he_b hsdv_b (abs_nonneg _) (by linarith))
          linarith only [(abs_sub _ _).trans (add_le_add ha hb)]
        have h2' : |(1 - χ ((y.state t).lam ρ * x)) * ((y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
              (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤ Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
          rw [abs_mul]; exact (mul_le_mul h1χ h1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
        have h2 := (abs_sub _ _).trans (add_le_add h1 h2')
        have hβeq : (y.state t).β = y.β t := rfl
        rw [hβeq]
        have hcoef : 2 * Cs * (2 * M_prof + Cs) ≤ 6 * Cs ^ 2 * (M_prof + Cs) := by
          have ha1 := mul_le_mul_of_nonneg_right hCs_sq hM_prof_nn
          have ha2 := le_mul_of_one_le_right (sq_nonneg Cs) hCs1
          have ha3 : 0 ≤ Cs ^ 2 * M_prof := mul_nonneg (sq_nonneg Cs) hM_prof_nn
          have ha4 : 0 ≤ Cs ^ 2 * Cs := mul_nonneg (sq_nonneg Cs) (by linarith only [hCs1])
          linarith only [ha1, ha2, ha3, ha4]
        linarith only [h2, mul_le_mul_of_nonneg_right hcoef hpos]
      have hK_le : |Ku t x| + |Kv t x| ≤ (MKu + MKv) * (1 + x) ^ 4 :=
        (add_le_add (hMKu t ht x hx) (hMKv t ht x hx)).trans (le_mul_of_one_le_right
          (by linarith [abs_nonneg (Ku t x), abs_nonneg (Kv t x), hMKu t ht x hx, hMKv t ht x hx]) h1x4)
      have htri := add_le_add (abs_add_le (Ku t x) (Pu t x)) (abs_add_le (Kv t x) (Pv t x))
      have h6 : 6 * Cs ^ 2 * M_prof + 6 * Cs ^ 2 * (M_prof + Cs) ≤ 12 * Cs ^ 2 * (M_prof + Cs) := by
        have : 0 ≤ Cs ^ 2 * Cs := by positivity
        linarith only [this]
      linarith only [htri, hK_le, hPu_b, hPv_b, mul_le_mul_of_nonneg_right h6 hpos]
  -- `T4b`: `σ(deriv (gu t), deriv (gv t))` via `hder_lim` (`sigmaFn_deriv_right_tendsto_pack`)!
  have hgu_jc : ContinuousOn (fun p : ℝ × ℝ => gu p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    ((((continuousOn_const (c := -2 * ν)).mul (on_fst hlam_cont)).mul hdχc).mul hZu_jc)
  have hgv_jc : ContinuousOn (fun p : ℝ × ℝ => gv p.1 p.2) (Icc 0 s_hi ×ˢ Ici 0) :=
    ((((continuousOn_const (c := (-2 : ℝ))).mul (on_fst hlam_cont)).mul hdχc).mul hZv_jc)
  obtain ⟨Mgu, _, hMgu⟩ := hbd_cpt_supp (g := gu) hgu_jc fun t ht x hx => by
    dsimp only [gu]; rw [(hχ_van_X₀ t ht x hx).2.1]; ring
  obtain ⟨Mgv, _, hMgv⟩ := hbd_cpt_supp (g := gv) hgv_jc fun t ht x hx => by
    dsimp only [gv]; rw [(hχ_van_X₀ t ht x hx).2.1]; ring
  have hT4b : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (deriv (gu t)) (deriv (gv t)) else 0)
      (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (deriv (gu 0)) (deriv (gv 0)))) := by
    refine hder_lim (M := max Mgu Mgv) hs_hi_pos hXmin_pos hXmin_lt_X₀ hβ_cont (lt_of_le_of_lt hβM_β3 hβ₀_gt)
      (fun t ht => ?_) (fun x hx => ?_) (fun t ht x hx => ?_) hβ
    · have hdχ_cd : ContDiffOn ℝ 1 (fun x => deriv χ ((y.state t).lam ρ * x)) (Ioi 0) :=
        ((((contDiff_succ_iff_deriv (n := 1)).mp (hχ.1.of_le (by simp))).2.2.of_le (by simp)).comp
          (contDiff_const.mul contDiff_id)).contDiffOn
      refine ⟨(contDiffOn_const.mul hdχ_cd).mul (hZ_cd_Ioi t ht).1,
        (contDiffOn_const.mul hdχ_cd).mul (hZ_cd_Ioi t ht).2,
        fun x hx hlt => by dsimp only [gu, gv]; rw [(hdχ_van_lo t ht x hx hlt).1]; exact ⟨by ring, by ring⟩,
        fun x hgt => by dsimp only [gu, gv]; rw [(hχ_van_X₀ t ht x hgt).2.1]; exact ⟨by ring, by ring⟩⟩
    · exact ⟨to_right (slice_fst (g := gu) hgu_jc x hx.le), to_right (slice_fst (g := gv) hgv_jc x hx.le)⟩
    · exact ⟨(hMgu t ht x hx.le).trans (le_max_left _ _), (hMgv t ht x hx.le).trans (le_max_right _ _)⟩
  -- `T5`: `σ(refFaDotU, refFaDotV)`
  have hT5 : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      (Φ.PF.five (y.β t) htβ).sigmaFn (refFaDotU ν (y.β t)) (refFaDotV ν (y.β t)) else 0)
      (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).sigmaFn (refFaDotU ν (y.β 0)) (refFaDotV ν (y.β 0)))) :=
    hsig_right (fun t ht => ⟨(hprof_meas t ht).2.2.1, (hprof_meas t ht).2.2.2.1⟩)
      (fun x hx => ⟨to_right ((hM4_cont x hx).2.2.2.2.2.2.1.comp hβ_cont hβ_in_Icc),
        to_right ((hM4_cont x hx).2.2.2.2.2.2.2.1.comp hβ_cont hβ_in_Icc)⟩)
      ⟨M_prof, 4, fun t ht x hx => by
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
          abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x),
          abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
          abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x)]⟩
  -- `T7`: `sigmaDotFn Φ.PF (y.β t) (augUu t) (augUv t)`
  have hT7 : Tendsto (fun t => sigmaDotFn Φ.PF (y.β t) ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
      (𝓝[>] 0) (𝓝 (sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) := by
    obtain ⟨M, k, henv⟩ := haug_env
    have haug_lt : ∀ t ∈ Icc 0 s_hi, ∀ htβ : βmin ≤ y.β t,
        ∃ b : ℝ, 0 < b ∧ b < refA ν (y.β t) ∧
          MemLp (fun x => ((y.state t).augUu ν ρ χ F x : ℂ)) 2 (ouMeasure b) ∧
          MemLp (fun x => ((y.state t).augUv ν ρ χ T x : ℂ)) 2 (ouMeasure b) := by
      intro t ht htβ
      have ha : 0 < refA ν (y.β t) := (Φ.PF.coupled (y.β t) htβ).ha
      refine ⟨refA ν (y.β t) / 2, by linarith, by linarith,
        memLp_of_poly_meas (M := M) (by linarith) k (haug_meas t ht).1
          (fun x hx => (le_add_of_nonneg_right (abs_nonneg _)).trans (henv t ht x hx)),
        memLp_of_poly_meas (M := M) (by linarith) k (haug_meas t ht).2
          (fun x hx => (le_add_of_nonneg_left (abs_nonneg _)).trans (henv t ht x hx))⟩
    let cFn : ModeIdx → ℝ → ℝ := fun i b => if hb : βmin ≤ b then (Φ.PF.five b hb).pinCoeff i else 0
    have hc_c : ∀ i : ModeIdx, ContinuousOn (fun t => cFn i (y.β t)) (Icc 0 s_hi) := fun i =>
      (hpc i).continuousOn.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β5 (hβ_gt_all t ht)
    have hcd_c : ∀ i : ModeIdx, ContinuousOn (fun t => refDot (cFn i) (y.β t)) (Icc 0 s_hi) := fun i => by
      have hdc : ContinuousOn (deriv (cFn i)) (Ioi β₅) :=
        ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp (hpc i)).2.congr
          fun b hb => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hb)).symm
      exact hβ_cont.mul (hdc.comp hβ_cont fun t ht => lt_of_le_of_lt hβM_β5 (hβ_gt_all t ht))
    have hpsi_t : ∀ i : ModeIdx,
        Tendsto (fun t => if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).psiFn i
          ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) else 0)
        (𝓝[>] 0) (𝓝 ((Φ.PF.five (y.β 0) hβ).psiFn i ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) :=
      fun i => (hcl3 0 s_hi y.β hs_hi_pos hβ_cont (fun t ht => lt_of_le_of_lt hβM_β4 (hβ_gt_all t ht))
        (fun t => (y.state t).augUu ν ρ χ F) (fun t => (y.state t).augUv ν ρ χ T)
        haug_meas haug_pt ⟨s_hi, M, k, hs_hi_pos, by linarith, fun t ht x hx => henv t (by simpa using ht) x hx⟩ hβ i).1
    have hpsid_t : ∀ i : ModeIdx,
        Tendsto (fun t => psiDotFn Φ.PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
        (𝓝[>] 0) (𝓝 (psiDotFn Φ.PF (y.β 0) i ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) :=
      fun i => (hcl3 0 s_hi y.β hs_hi_pos hβ_cont (fun t ht => lt_of_le_of_lt hβM_β4 (hβ_gt_all t ht))
        (fun t => (y.state t).augUu ν ρ χ F) (fun t => (y.state t).augUv ν ρ χ T)
        haug_meas haug_pt ⟨s_hi, M, k, hs_hi_pos, by linarith, fun t ht x hx => henv t (by simpa using ht) x hx⟩ hβ i).2.1
    have hterm : ∀ i : ModeIdx,
        Tendsto (fun t => refDot (cFn i) (y.β t) * (if htβ : βmin ≤ y.β t then (Φ.PF.five (y.β t) htβ).psiFn i
            ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) else 0) +
          cFn i (y.β t) * psiDotFn Φ.PF (y.β t) i ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T))
        (𝓝[>] 0)
        (𝓝 (refDot (cFn i) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn i
            ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
          (Φ.PF.five (y.β 0) hβ).pinCoeff i *
            psiDotFn Φ.PF (y.β 0) i ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T))) := fun i => by
      have h1 := ((to_right (hcd_c i)).mul (hpsi_t i)).add ((to_right (hc_c i)).mul (hpsid_t i))
      simpa only [cFn, dite_eq_left hβ] using h1
    have hsum := (hterm .weak).add (hterm .amp)
    have heq0 := hsigDot (y.β 0) hβ (lt_of_le_of_lt hβM_β6 hβ₀_gt)
      ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) (haug_lt 0 ⟨le_rfl, hs_hi_pos.le⟩ hβ)
    rw [show refDot (cFn .weak) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn .weak
        ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
      (Φ.PF.five (y.β 0) hβ).pinCoeff .weak * psiDotFn Φ.PF (y.β 0) .weak
        ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
      (refDot (cFn .amp) (y.β 0) * (Φ.PF.five (y.β 0) hβ).psiFn .amp
        ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) +
      (Φ.PF.five (y.β 0) hβ).pinCoeff .amp * psiDotFn Φ.PF (y.β 0) .amp
        ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T)) =
      sigmaDotFn Φ.PF (y.β 0) ((y.state 0).augUu ν ρ χ F) ((y.state 0).augUv ν ρ χ T) by
        rw [heq0]; ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    have heqt := hsigDot (y.β t) htβ (lt_of_le_of_lt hβM_β6 (hβ_gt_all t (Ioo_subset_Icc_self ht)))
      ((y.state t).augUu ν ρ χ F) ((y.state t).augUv ν ρ χ T) (haug_lt t (Ioo_subset_Icc_self ht) htβ)
    simp only [dite_eq_left htβ, cFn]; rw [heqt]; ring
  -- Step 5: Combine `T1..T7` into right-limit of `chartPhaseRhsH0` and conclude via `tendsto_nhds_unique`!
  have hbulk_split_sig : ∀ t ∈ Icc 0 s_hi, ∀ htβ : βmin ≤ y.β t,
      (Φ.PF.five (y.β t) htβ).sigmaFn (BndU t) (BndV t) +
        (Φ.PF.five (y.β t) htβ).sigmaFn (deriv (gu t)) (deriv (gv t)) =
        (Φ.PF.five (y.β t) htβ).sigmaFn (bulkPhaseU ν ρ χ F T y (Icc 0 s₁) t)
          (bulkPhaseV ν ρ χ F T y (Icc 0 s₁) t) := by
    intro t ht htβ
    have hat : 0 < refA ν (y.β t) := (Φ.PF.coupled (y.β t) htβ).ha
    -- `BndU/V t` has polynomial envelope `≤ M_bnd * (1 + x)^4` and is measurable, hence `MemLp`
    have hmBndU : MemLp (fun x => (BndU t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) := by
      obtain ⟨hmF, hmT⟩ := hFT_meas t ht
      have pm := hprof_meas t ht
      have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
        (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      have hmddχ : Measurable (fun x => deriv (deriv χ) ((y.state t).lam ρ * x)) :=
        (hddχ_cont.comp (continuous_const.mul continuous_id)).measurable
      have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub pm.2.2.2.2.2.2.1
      have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
        ((measurable_const.mul (hmT.sub measurable_const)).sub pm.2.2.2.2.2.2.2).add measurable_const
      have hmsE : Measurable (fun x => √(Real.exp (profW ν (y.β t) x))) :=
        Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp pm.2.2.2.2.2.2.2)
      have hmz : Measurable (fun x => (y.state t).yh ν x + (y.state t).rawZv ν ρ T x) :=
        (pm.2.2.2.2.2.2.2.sub measurable_const).add hmZv
      have hmQB : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) :=
        ((measurable_const.mul (((measurable_const.add (hmz.div measurable_const)).pow_const ρ).sub measurable_const)).sub hmz)
      have hmburn : Measurable (burnDensity ν ρ χ F T (y.state t)) :=
        (hmχ.mul hmsE).mul (((((pm.2.2.2.2.2.2.1.add hmZu).mul (Real.continuous_exp.measurable.comp (hmZv.add hmQB))).sub
          pm.2.2.2.2.2.2.1).sub hmZu).sub (pm.2.2.2.2.2.2.1.mul hmZv))
      have hm_u : Measurable (BndU t) :=
        ((((hmsE.mul hmburn).neg.sub (measurable_const.mul (hmχ.mul hmZu))).add
          ((measurable_const.mul hmddχ).mul hmZu)).add
          (measurable_const.mul (pm.2.2.2.2.2.2.1.sub pm.2.2.2.2.1))).sub
          ((measurable_const.sub hmχ).mul ((measurable_const.mul pm.2.2.2.2.2.2.1).add
            (measurable_const.mul (pm.2.2.2.2.2.2.1.sub pm.2.2.2.2.1))))
      exact memLp_of_poly_meas (M := MKu + 6 * Cs ^ 2 * M_prof) hat 4 hm_u fun x hx => by
        have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
        have h1 := hMKu t ht x hx
        have h1' : |Ku t x| ≤ MKu * (1 + x) ^ 4 := h1.trans (le_mul_of_one_le_right (by linarith [abs_nonneg (Ku t x)]) h1x4)
        obtain ⟨he_b, _, hμ_b, hb_b, _⟩ := hCs t ht
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        have hf_b : |profF ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
          linarith only [hm, abs_nonneg (profW ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
            abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
            abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
            abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
        have hsdu_b : |refSdotU ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
          linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
            abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
            abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
            abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
        have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
          have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
        have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
        have hPu_b : |Pu t x| ≤ 6 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
          dsimp only [Pu]; unfold refF0U
          have ha1 : |(y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x)| ≤
              2 * Cs * M_prof * (1 + x) ^ 4 := by
            rw [abs_mul]; exact (mul_le_mul he_b ((abs_sub _ _).trans (add_le_add hf_b hsdu_b))
              (abs_nonneg _) (by linarith)).trans_eq (by ring)
          have ha2 : |2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x| ≤
              2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 := by
            rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            have hmb := mul_le_mul hμ_b hb_b (abs_nonneg _) (by linarith)
            linarith only [mul_le_mul (show 2 * (|(y.state t).mu ν| * |(y.state t).b|) ≤ 2 * (Cs * Cs) by linarith)
              hf_b (abs_nonneg _) (by positivity)]
          have ha2' : |(1 - χ ((y.state t).lam ρ * x)) * (2 * (y.state t).mu ν * (y.state t).b * profF ν (y.β t) x +
                (y.state t).speedE ν ρ * (profF ν (y.β t) x - refSdotU ν (y.β t) x))| ≤
              2 * Cs ^ 2 * M_prof * (1 + x) ^ 4 + 2 * Cs * M_prof * (1 + x) ^ 4 := by
            rw [abs_mul]
            exact (mul_le_mul h1χ ((abs_add_le _ _).trans (add_le_add ha2 ha1)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hM4 : 0 ≤ M_prof * (1 + x) ^ 4 := by positivity
          nlinarith only [(abs_sub _ _).trans (add_le_add ha1 ha2'), hCs_sq, hM4]
        have hsp : BndU t x = Ku t x + Pu t x := by dsimp only [BndU, Ku, Pu]; ring
        rw [hsp]; linarith only [abs_add_le (Ku t x) (Pu t x), h1', hPu_b]
    have hmBndV : MemLp (fun x => (BndV t x : ℂ)) 2 (ouMeasure (refA ν (y.β t))) := by
      obtain ⟨hmF, hmT⟩ := hFT_meas t ht
      have pm := hprof_meas t ht
      have hmχ : Measurable (fun x => χ ((y.state t).lam ρ * x)) :=
        (hχ.1.continuous.comp (continuous_const.mul continuous_id)).measurable
      have hmddχ : Measurable (fun x => deriv (deriv χ) ((y.state t).lam ρ * x)) :=
        (hddχ_cont.comp (continuous_const.mul continuous_id)).measurable
      have hmZu : Measurable ((y.state t).rawZu ν ρ F) := (measurable_const.mul hmF).sub pm.2.2.2.2.2.2.1
      have hmZv : Measurable ((y.state t).rawZv ν ρ T) :=
        ((measurable_const.mul (hmT.sub measurable_const)).sub pm.2.2.2.2.2.2.2).add measurable_const
      have hmsE : Measurable (fun x => √(Real.exp (profW ν (y.β t) x))) :=
        Real.continuous_sqrt.measurable.comp (Real.continuous_exp.measurable.comp pm.2.2.2.2.2.2.2)
      have hmz : Measurable (fun x => (y.state t).yh ν x + (y.state t).rawZv ν ρ T x) :=
        (pm.2.2.2.2.2.2.2.sub measurable_const).add hmZv
      have hmQB : Measurable (fun x => lawQB ρ ((y.state t).B ρ) ((y.state t).yh ν x + (y.state t).rawZv ν ρ T x)) :=
        ((measurable_const.mul (((measurable_const.add (hmz.div measurable_const)).pow_const ρ).sub measurable_const)).sub hmz)
      have hmburn : Measurable (burnDensity ν ρ χ F T (y.state t)) :=
        (hmχ.mul hmsE).mul (((((pm.2.2.2.2.2.2.1.add hmZu).mul (Real.continuous_exp.measurable.comp (hmZv.add hmQB))).sub
          pm.2.2.2.2.2.2.1).sub hmZu).sub (pm.2.2.2.2.2.2.1.mul hmZv))
      have hm_v : Measurable (BndV t) :=
        ((((((measurable_const.mul hmsE).mul hmburn).add ((measurable_const.mul hmddχ).mul hmZv)).add
          (measurable_const.mul (pm.2.2.2.2.2.2.2.sub measurable_const))).sub
          (measurable_const.mul pm.2.2.2.2.2.1)).sub
          ((measurable_const.sub hmχ).mul ((measurable_const.mul (pm.2.2.2.2.2.2.2.sub measurable_const)).sub
            (measurable_const.mul pm.2.2.2.2.2.1))))
      exact memLp_of_poly_meas (M := MKv + 6 * Cs ^ 2 * (M_prof + Cs)) hat 4 hm_v fun x hx => by
        have h1x4 : (1 : ℝ) ≤ (1 + x) ^ 4 := one_le_pow₀ (by linarith)
        have h1 := hMKv t ht x hx
        have h1' : |Kv t x| ≤ MKv * (1 + x) ^ 4 := h1.trans (le_mul_of_one_le_right (by linarith [abs_nonneg (Kv t x)]) h1x4)
        obtain ⟨he_b, hε_b, _, _, hWh_b⟩ := hCs t ht
        have hm := (hM_prof (y.β t) (hβ_in_Icc t ht) x hx).1
        have hw_b : |profW ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
          linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profF' ν (y.β t) x),
            abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x), abs_nonneg (refFaV ν (y.β t) x),
            abs_nonneg (refSdotU ν (y.β t) x), abs_nonneg (refSdotV ν (y.β t) x),
            abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
        have hsdv_b : |refSdotV ν (y.β t) x| ≤ M_prof * (1 + x) ^ 4 := by
          linarith only [hm, abs_nonneg (profF ν (y.β t) x), abs_nonneg (profW ν (y.β t) x),
            abs_nonneg (profF' ν (y.β t) x), abs_nonneg (profW' ν (y.β t) x), abs_nonneg (refFaU ν (y.β t) x),
            abs_nonneg (refFaV ν (y.β t) x), abs_nonneg (refSdotU ν (y.β t) x),
            abs_nonneg (refFaDotU ν (y.β t) x), abs_nonneg (refFaDotV ν (y.β t) x)]
        have h1χ : |1 - χ ((y.state t).lam ρ * x)| ≤ 1 := by
          have hb := hχ.2.2.1 ((y.state t).lam ρ * x); rw [abs_le]; constructor <;> linarith
        have hCs_sq : Cs ≤ Cs ^ 2 := by nlinarith only [hCs1]
        have hpos : 0 ≤ (1 + x) ^ 4 := by positivity
        have hPv_b : |Pv t x| ≤ 6 * Cs ^ 2 * (M_prof + Cs) * (1 + x) ^ 4 := by
          dsimp only [Pv]; unfold ChartState.yh
          have hyh_b : |profW ν (y.β t) x - (y.state t).Wh| ≤ (M_prof + Cs) * (1 + x) ^ 4 :=
            by linarith only [(abs_sub _ _).trans (add_le_add hw_b hWh_b), le_mul_of_one_le_right (show 0 ≤ Cs by linarith) h1x4]
          have ha1 : |(y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
              (y.state t).speedE ν ρ * refSdotV ν (y.β t) x| ≤ Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
            have ha := (abs_mul _ _).trans_le (mul_le_mul hε_b hyh_b (abs_nonneg _) (by linarith))
            have hb := (abs_mul _ _).trans_le (mul_le_mul he_b hsdv_b (abs_nonneg _) (by linarith))
            linarith only [(abs_sub _ _).trans (add_le_add ha hb)]
          have ha2' : |(1 - χ ((y.state t).lam ρ * x)) * ((y.state t).eps ν ρ * (profW ν (y.β t) x - (y.state t).Wh) -
                (y.state t).speedE ν ρ * refSdotV ν (y.β t) x)| ≤ Cs * (2 * M_prof + Cs) * (1 + x) ^ 4 := by
            rw [abs_mul]; exact (mul_le_mul h1χ ha1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
          have hβeq : (y.state t).β = y.β t := rfl
          rw [hβeq]
          have hcoef : 2 * Cs * (2 * M_prof + Cs) ≤ 6 * Cs ^ 2 * (M_prof + Cs) := by
            have h1'' := mul_le_mul_of_nonneg_right hCs_sq hM_prof_nn
            have h2'' := le_mul_of_one_le_right (sq_nonneg Cs) hCs1
            have h3'' : 0 ≤ Cs ^ 2 * M_prof := mul_nonneg (sq_nonneg Cs) hM_prof_nn
            have h4'' : 0 ≤ Cs ^ 2 * Cs := mul_nonneg (sq_nonneg Cs) (by linarith only [hCs1])
            linarith only [h1'', h2'', h3'', h4'']
          linarith only [(abs_sub _ _).trans (add_le_add ha1 ha2'), mul_le_mul_of_nonneg_right hcoef hpos]
        have hsp : BndV t x = Kv t x + Pv t x := by dsimp only [BndV, Kv, Pv]; ring
        rw [hsp]; linarith only [abs_add_le (Kv t x) (Pv t x), h1', hPv_b]
    have hdχ_cd : ContDiffOn ℝ 1 (fun x => deriv χ ((y.state t).lam ρ * x)) (Ioi 0) :=
      ((((contDiff_succ_iff_deriv (n := 1)).mp (hχ.1.of_le (by simp))).2.2.of_le (by simp)).comp
        (contDiff_const.mul contDiff_id)).contDiffOn
    have hgu_cd : ContDiffOn ℝ 1 (gu t) (Ioi 0) := (contDiffOn_const.mul hdχ_cd).mul (hZ_cd_Ioi t ht).1
    have hgv_cd : ContDiffOn ℝ 1 (gv t) (Ioi 0) := (contDiffOn_const.mul hdχ_cd).mul (hZ_cd_Ioi t ht).2
    have hdgu_c : ContinuousOn (deriv (gu t)) (Ioi 0) :=
      ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hgu_cd).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
    have hdgv_c : ContinuousOn (deriv (gv t)) (Ioi 0) :=
      ((contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn).mp hgv_cd).2.congr
        fun x hx => (derivWithin_of_mem_nhds (isOpen_Ioi.mem_nhds hx)).symm
    have hsub : Icc X_min X₀ ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hXmin_pos hx.1
    obtain ⟨x1, _, hx1⟩ := isCompact_Icc.exists_isMaxOn ⟨X_min, le_rfl, hXmin_lt_X₀.le⟩ (hdgu_c.mono hsub).abs
    obtain ⟨x2, _, hx2⟩ := isCompact_Icc.exists_isMaxOn ⟨X_min, le_rfl, hXmin_lt_X₀.le⟩ (hdgv_c.mono hsub).abs
    have hmdgu : MemLp (fun x => ((deriv (gu t) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β t))) :=
      memLp_of_bdd_Ioi (M := |deriv (gu t) x1|) hat
        ((Complex.continuous_ofReal.comp_continuousOn hdgu_c).aestronglyMeasurable
          measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) fun x hx => by
        rcases lt_or_ge x X_min with hlt | hge
        · have hev : gu t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) fun r hr => by
              show gu t r = 0; dsimp only [gu]; rw [(hdχ_van_lo t ht r hr.1 hr.2).1]; ring
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
        · rcases le_or_gt x X₀ with hle | hgt
          · exact hx1 ⟨hge, hle⟩
          · have hev : gu t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
              Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt) fun r hr => by
                show gu t r = 0; dsimp only [gu]; rw [(hχ_van_X₀ t ht r hr).2.1]; ring
            rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
    have hmdgv : MemLp (fun x => ((deriv (gv t) x : ℝ) : ℂ)) 2 (ouMeasure (refA ν (y.β t))) :=
      memLp_of_bdd_Ioi (M := |deriv (gv t) x2|) hat
        ((Complex.continuous_ofReal.comp_continuousOn hdgv_c).aestronglyMeasurable
          measurableSet_Ioi |>.mono_ac (ouMeasure_ac' _)) fun x hx => by
        rcases lt_or_ge x X_min with hlt | hge
        · have hev : gv t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (isOpen_Ioo.mem_nhds ⟨hx, hlt⟩) fun r hr => by
              show gv t r = 0; dsimp only [gv]; rw [(hdχ_van_lo t ht r hr.1 hr.2).1]; ring
          rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
        · rcases le_or_gt x X₀ with hle | hgt
          · exact hx2 ⟨hge, hle⟩
          · have hev : gv t =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
              Filter.mem_of_superset (isOpen_Ioi.mem_nhds hgt) fun r hr => by
                show gv t r = 0; dsimp only [gv]; rw [(hχ_van_X₀ t ht r hr).2.1]; ring
            rw [hev.deriv_eq, deriv_const, abs_zero]; exact abs_nonneg _
    exact (sigmaFn_add_ae_Ioi (Φ.PF.five (y.β t) htβ) hmBndU hmBndV hmdgu hmdgv
      (fun x hx => bulkNoDeriv_split_u hχ.1 (((hZ_cd_Ioi t ht).1.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)))
      (fun x hx => bulkNoDeriv_split_v hχ.1 (((hZ_cd_Ioi t ht).2.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioi.mem_nhds hx)))).symm
  have hRHS_tend : Tendsto (fun t => if htβ : βmin ≤ y.β t then
      chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) t htβ else 0)
      (𝓝[>] 0) (𝓝 (chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ)) := by
    have h2ab_cont : ContinuousOn (fun t => 2 * refA ν (y.β t) * (y.state t).b) (Icc 0 s_hi) :=
      ((continuousOn_const (c := (2 : ℝ))).mul ha_cont).mul hb_t_cont
    refine tendsto_rhs_comb hT1 (hT2 .weak (by simp [centralModes])) (hT2 .amp (by simp [centralModes]))
      (to_right h2ab_cont) hT3a hT3b hT4a hT4b
      (to_right hb_t_cont) (to_right he_cont) (to_right hε_cont) hT5 hT6 hT7 ?_ ?_
    · rw [hbulk_split_sig 0 ⟨le_rfl, hs_hi_pos.le⟩ hβ]
      unfold chartPhaseRhsH0 bulkPhaseU bulkPhaseV ChartState.a; rfl
    · filter_upwards [hIoo_mem] with t ht
      have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
      simp only [dite_eq_left htβ]
      rw [hbulk_split_sig t (Ioo_subset_Icc_self ht) htβ]
      unfold chartPhaseRhsH0 bulkPhaseU bulkPhaseV ChartState.a; rfl
  have heq_Ioo : (fun t => if htβ : βmin ≤ y.β t then
      derivWithin y.h (Icc 0 s₁) t * (y.state t).dPhaseG Φ.PF ρ χ F T htβ else 0) =ᶠ[𝓝[>] 0]
      fun t => if htβ : βmin ≤ y.β t then
        chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) t htβ else 0 := by
    filter_upwards [hIoo_mem] with t ht
    have htβ := hβ_min_all t (Ioo_subset_Icc_self ht)
    simp only [dite_eq_left htβ]
    exact hinterior t ht htβ
  exact tendsto_nhds_unique (hLHS_tend.congr' heq_Ioo) hRHS_tend

/-! ### `FinalData` Headline Wrappers -/

/-- `DstarOp` continuity of the canonical Riesz representers of `Φ.modes.Ψ i` for `Φ : FinalData ν wPin`. -/
theorem central_Dstar_tendsto_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) :
    ∃ β_adj : ℝ, max Φ.β₁ 1 ≤ β_adj ∧ Φ.modes.βs ≤ β_adj ∧
      ∀ β₀ (h₀ : Φ.β₁ ≤ β₀), β_adj < β₀ → ∀ i : ModeIdx,
        let D₀ := Φ.PF.coupled β₀ h₀
        let a₀ := refA ν β₀
        let ha₀ := D₀.ha
        let H₀ := Lp ℂ 2 (ouMeasure a₀)
        let wu : ℝ → H₀ := fun β =>
          (InnerProductSpace.toDual ℂ H₀).symm
            ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inl ℂ H₀ H₀))
        let wv : ℝ → H₀ := fun β =>
          (InnerProductSpace.toDual ℂ H₀).symm
            ((Φ.modes.Ψ i β₀ h₀ β).comp (ContinuousLinearMap.inr ℂ H₀ H₀))
        (∀ β (U : H₀ × H₀), Φ.modes.Ψ i β₀ h₀ β U = inner ℂ (wu β) U.1 + inner ℂ (wv β) U.2) ∧
        (∀ᶠ β in 𝓝 β₀, wu β ∈ ouDomain ha₀ ∧ wv β ∈ ouDomain ha₀) ∧
        ∃ (hwu₀ : wu β₀ ∈ ouDomain ha₀) (hwv₀ : wv β₀ ∈ ouDomain ha₀),
          Tendsto wu (𝓝 β₀) (𝓝 (wu β₀)) ∧
          Tendsto wv (𝓝 β₀) (𝓝 (wv β₀)) ∧
          Tendsto (fun β => if h : wu β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wu β, h⟩ else 0)
            (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wu β₀, hwu₀⟩)) ∧
          Tendsto (fun β => if h : wv β ∈ ouDomain ha₀ then DstarOp ha₀ ⟨wv β, h⟩ else 0)
            (𝓝 β₀) (𝓝 (DstarOp ha₀ ⟨wv β₀, hwv₀⟩)) :=
  central_Dstar_tendsto_pack (SmoothPack.ofFinal Φ)

/-- **Exact chart phase equation at `s = 0` under `ChartCtx + IsChartTrajOn'` alone**
for `Φ : FinalData ν wPin` (NO `IsFullPhysicalSol` needed!). -/
theorem init_phase_eq_at_zero_final {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin)
    {ρ : ℕ} (hν1 : 2 / 3 < ν) (hν2 : ν < 1) (hρ : 2 ≤ ρ) :
    ∃ βM : ℝ, max Φ.β₁ 1 ≤ βM ∧
      ∀ {R : ℝ} {χ F₀ T₀ : ℝ → ℝ} {τmax : ℝ} {F T : ℝ → ℝ → ℝ}
        {y : ChartTraj} {s₁ K₀ : ℝ},
        IsPhysCutoff R χ → 0 < R →
        Dyn.ChartCtx ν ρ F₀ T₀ τmax F T y 0 s₁ →
        y.IsChartTrajOn' Φ.PF ρ χ Φ.β₁ K₀ (τmax : EReal) F T 0 (Icc 0 s₁) →
        βM < y.β 0 → y.τ 0 = 0 →
        2 * calWdot (y.β 0) < pExp ρ * chartB ρ (y.β 0) (y.K 0) →
        ContDiffOn ℝ 1 F₀ (Ioi 0) → ContDiffOn ℝ 1 T₀ (Ioi 0) →
        (∃ M₀ : ℝ, ∀ x ∈ Ioo 0 (max (2 * R) 1 / (y.state 0).lam ρ + 1),
          |Dyn.dilOp ((y.state 0).cutVu ν ρ χ F) x| ≤ M₀ ∧
          |Dyn.dilOp ((y.state 0).cutVv ν ρ χ T) x| ≤ M₀) →
        ∀ hβ : Φ.β₁ ≤ y.β 0,
          derivWithin y.h (Icc 0 s₁) 0 * (y.state 0).dPhaseG Φ.PF ρ χ F T hβ =
            chartPhaseRhsH0 Φ.PF ρ χ F T y (Icc 0 s₁) 0 hβ :=
  init_phase_eq_at_zero_pack (SmoothPack.ofFinal Φ) hν1 hν2 hρ

end ThermoBlowup.Dyn.Final.G
