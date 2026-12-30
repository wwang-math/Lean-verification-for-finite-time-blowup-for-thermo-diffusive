/-
Copyright (c) 2026. All rights reserved.

# Track EVIIA (Part 8): `#26 fimiv7:phase`

Delivers:
- **#26 Lemma `fimiv7:phase`** (`fimiv7_phase_of`): proves `fimiv7_phase_statement'` verbatim from
  `filteredprepv6_pinned_statement'`, `filteredprepv6_columns_statement'`,
  `filteredprepv6_rawreserve_statement'`, `filteredprepv6_compatibility_statement'` (all Track EVI),
  `fimiv7_P32_profiles_proved` (`DynVIIA4`, unconditional), `pinFnAt_differentiableAt_and_bound`
  (`DynVIIA7`, unconditional), `Need.mode_classical_C1` (`DynVIIA2`), and the literal Parts III–IV
  predicate `Need.central_row_bounds PF` (`pinmodesv4:c`, `centralspacev4:section`,
  `centralgraphv4:rows`, `pinmodesv4:sigma`, `geomprepv4:prepared`, central burning rows, and
  `C¹` dual kernel representation of the central eigenrows for integration by parts of the cutoff
  commutator).
-/
import ThermoBlowup.DynVIIA7
import ThermoBlowup.ChartIdentities

open Real Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace ThermoBlowup.Dyn.VIIA

/-! ### 1. Literal Parts III–IV hypothesis `Need.central_row_bounds` for `#26 fimiv7:phase` -/

namespace Need

/-- **Uncounted Parts III–IV central eigenrow & `Ḟ_a` bounds** (`pinmodesv4:c`,
`centralspacev4:section`, `centralgraphv4:rows`, `pinmodesv4:sigma`, `geomprepv4:prepared`,
and central burning rows, `paper.txt` lines 25894–25915).
Note: involves ONLY `x2Norm` and Hilbert norms (zero `prepFnNorm` terms). -/
def central_row_bounds {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) : Prop :=
  ∃ (N : PosPoly) (β₀ : ℝ), βmin ≤ β₀ ∧
    ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
      let a := refA ν β
      let P := refP ν β
      let D := PF.coupled β hβ
      let S := PF.five β hβ
      -- (1) Central mode pin coefficients, eigenvalues, dual row norms, differentiability,
      -- burning row bounds, and `C¹` dual-kernel representation on `(0, ∞)`
      (∀ i ∈ centralModes,
        |S.pinCoeff i| ≤ N.eval a / P ∧
        |S.eig i| ≤ N.eval a / P ∧
        ‖S.psi i‖ ≤ N.eval a ∧
        DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff i else 0) β ∧
        (∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          DifferentiableAt ℝ (fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn i u v else 0) β) ∧
        (∀ h : HSpace a, ‖S.psi i (R10.burnSource ν D.prof h)‖ ≤ (N.eval a / P) * ‖h‖) ∧
        (∃ (ψu ψv : ℝ → ℝ),
          ContDiffOn ℝ 1 ψu (Ioi 0) ∧ ContDiffOn ℝ 1 ψv (Ioi 0) ∧
          (∀ (u v : ℝ → ℝ),
            MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
            S.psiFn i u v = ∫ x in Ioi (0 : ℝ), (ψu x * u x + ψv x * v x) * gw a x) ∧
          (∀ x ≥ 4, |ψu x| + |deriv ψu x| + |ψv x| + |deriv ψv x| ≤ N.eval a * (1 + x) ^ 4))) ∧
      -- (2) `σ̇` operator bound (`pinmodesv4:sigma`, paper L25912)
      (∀ (u v : ℝ → ℝ),
        MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) →
        MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
        |sigmaDotFn PF β u v| ≤ (N.eval a / P) * x2Norm a u v) ∧
      -- (3) `Ḟ_a` Gaussian `X²` bound (`geomprepv4:prepared`, paper L25909)
      (x2Norm a (refFaDotU ν β) (refFaDotV ν β) ≤ N.eval a * P ^ (3 / 2 : ℝ) ∧
        MemLp (fun x => (refFaDotU ν β x : ℂ)) 2 (ouMeasure a) ∧
        MemLp (fun x => (refFaDotV ν β x : ℂ)) 2 (ouMeasure a))

end Need

/-- Auxiliary `PosPoly` evaluating to `1 + a`. -/
def posOneAdd : PosPoly := PosPoly.linear 1 1 one_pos zero_le_one

lemma eval_posOneAdd (a : ℝ) : posOneAdd.eval a = 1 + a := by
  simp [posOneAdd, PosPoly.eval_linear]

/-! ### 2. `MemLp` / `toLpOU` / `sigmaFn` linearity and norm helpers -/

/-- Any function continuous on `Ioi 0` with a polynomial bound on `Ioi 0` belongs to `L²(ouMeasure a)`. -/
lemma memLp_ouMeasure_of_continuousOn_Ioi_poly {a M : ℝ} (ha : 0 < a) (k : ℕ) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0))
    (hbd : ∀ x > 0, |f x| ≤ M * (1 + x) ^ k) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) := by
  let g : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise f 0
  have hgm : Measurable g := hc.measurable_piecewise continuousOn_const measurableSet_Ioi
  have hg_mem : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_poly_bound ha k hgm fun x hx => by
      dsimp only [g, Set.piecewise]
      split_ifs with h
      · exact hbd x h
      · rw [Pi.zero_apply, abs_zero]
        have hM : 0 ≤ M := by
          have h1 := hbd 1 zero_lt_one
          have hpos : (0 : ℝ) < (1 + 1 : ℝ) ^ k := by positivity
          exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h1) hpos
        exact mul_nonneg hM (by positivity)
  refine hg_mem.ae_eq ?_
  filter_upwards [ouMeasure_ae_pos a] with x hx
  dsimp only [g, Set.piecewise]
  simp only [mem_Ioi.mpr hx, ↓reduceIte]

/-- Any function bounded and continuous on `Ioi 0` belongs to `L²(ouMeasure a)`. -/
lemma memLp_ouMeasure_of_continuousOn_Ioi_bdd {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ioi 0)) (hbd : ∀ x > 0, |f x| ≤ M) :
    MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) :=
  memLp_ouMeasure_of_continuousOn_Ioi_poly ha 0 hc fun x hx => by simpa using hbd x hx

/-- `R10.toLpOU a` is additive on `MemLp` functions. -/
lemma toLpOU_add_of_memLp {a : ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a)) (hg : MemLp g 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => f x + g x) = R10.toLpOU a f + R10.toLpOU a g := by
  have hfg : MemLp (fun x => f x + g x) 2 (ouMeasure a) := hf.add hg
  rw [R10.toLpOU_eq_of_memLp hfg, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  exact MemLp.toLp_add hf hg

/-- `R10.toLpOU a` is homogeneous on `MemLp` functions. -/
lemma toLpOU_smul_of_memLp {a : ℝ} (c : ℂ) {f : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a)) :
    R10.toLpOU a (fun x => c * f x) = c • R10.toLpOU a f := by
  have hcf : MemLp (fun x => c * f x) 2 (ouMeasure a) := hf.const_mul c
  rw [R10.toLpOU_eq_of_memLp hcf, R10.toLpOU_eq_of_memLp hf]
  exact MemLp.toLp_const_smul c hf

/-- `R10.toLpOU a` respects pointwise equality on `Ioi 0`. -/
lemma toLpOU_congr_Ioi {a : ℝ} {f g : ℝ → ℂ}
    (hf : MemLp f 2 (ouMeasure a))
    (heq : ∀ x > 0, f x = g x) :
    R10.toLpOU a f = R10.toLpOU a g := by
  have hae : f =ᵐ[ouMeasure a] g := by
    filter_upwards [ouMeasure_ae_pos a] with x hx; exact heq x hx
  have hg : MemLp g 2 (ouMeasure a) := hf.ae_eq hae
  rw [R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  exact MemLp.toLp_congr hf hg hae

/-- `S.psiFn i` is additive on `MemLp` pairs. -/
lemma psiFn_add_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
      S.psiFn i u₁ v₁ + S.psiFn i u₂ v₂ := by
  unfold FiveModeData.psiFn
  have h1 : (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) = fun x => (u₁ x : ℂ) + (u₂ x : ℂ) := by
    funext x; push_cast; rfl
  have h2 : (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) = fun x => (v₁ x : ℂ) + (v₂ x : ℂ) := by
    funext x; push_cast; rfl
  rw [h1, h2, toLpOU_add_of_memLp hu₁ hu₂, toLpOU_add_of_memLp hv₁ hv₂, ← Prod.mk_add_mk, map_add,
    Complex.add_re]

/-- `S.psiFn i` is `ℝ`-homogeneous on `MemLp` pairs. -/
lemma psiFn_smul_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) (c : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (fun x => c * u x) (fun x => c * v x) = c * S.psiFn i u v := by
  unfold FiveModeData.psiFn
  have h1 : (fun x => ((c * u x : ℝ) : ℂ)) = fun x => (c : ℂ) * (u x : ℂ) := by
    funext x; push_cast; rfl
  have h2 : (fun x => ((c * v x : ℝ) : ℂ)) = fun x => (c : ℂ) * (v x : ℂ) := by
    funext x; push_cast; rfl
  rw [h1, h2, toLpOU_smul_of_memLp (c : ℂ) hu, toLpOU_smul_of_memLp (c : ℂ) hv,
    ← Prod.smul_mk, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- `S.psiFn i` respects pointwise equality on `Ioi 0`. -/
lemma psiFn_congr_Ioi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (heqU : ∀ x > 0, u₁ x = u₂ x) (heqV : ∀ x > 0, v₁ x = v₂ x) :
    S.psiFn i u₁ v₁ = S.psiFn i u₂ v₂ := by
  unfold FiveModeData.psiFn
  rw [toLpOU_congr_Ioi hu₁ (fun x hx => by rw [heqU x hx]),
    toLpOU_congr_Ioi hv₁ (fun x hx => by rw [heqV x hx])]

/-- `S.sigmaFn` is additive on `MemLp` pairs. -/
lemma sigmaFn_add_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.sigmaFn (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) =
      S.sigmaFn u₁ v₁ + S.sigmaFn u₂ v₂ := by
  unfold FiveModeData.sigmaFn
  rw [psiFn_add_of_memLp S .weak hu₁ hv₁ hu₂ hv₂, psiFn_add_of_memLp S .amp hu₁ hv₁ hu₂ hv₂]
  ring

/-- `S.sigmaFn` is `ℝ`-homogeneous on `MemLp` pairs. -/
lemma sigmaFn_smul_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (c : ℝ) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    S.sigmaFn (fun x => c * u x) (fun x => c * v x) = c * S.sigmaFn u v := by
  unfold FiveModeData.sigmaFn
  rw [psiFn_smul_of_memLp S .weak c hu hv, psiFn_smul_of_memLp S .amp c hu hv]
  ring

/-- `S.sigmaFn` is subtractive on `MemLp` pairs. -/
lemma sigmaFn_sub_of_memLp {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    S.sigmaFn (fun x => u₁ x - u₂ x) (fun x => v₁ x - v₂ x) =
      S.sigmaFn u₁ v₁ - S.sigmaFn u₂ v₂ := by
  have h1 : (fun x => u₁ x - u₂ x) = fun x => u₁ x + (-1 : ℝ) * u₂ x := by funext x; ring
  have h2 : (fun x => v₁ x - v₂ x) = fun x => v₁ x + (-1 : ℝ) * v₂ x := by funext x; ring
  have hu2' : MemLp (fun x => (((-1 : ℝ) * u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have : (fun x => (((-1 : ℝ) * u₂ x : ℝ) : ℂ)) = fun x => (-1 : ℂ) * (u₂ x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact hu₂.const_mul (-1 : ℂ)
  have hv2' : MemLp (fun x => (((-1 : ℝ) * v₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have : (fun x => (((-1 : ℝ) * v₂ x : ℝ) : ℂ)) = fun x => (-1 : ℂ) * (v₂ x : ℂ) := by
      funext x; push_cast; ring
    rw [this]; exact hv₂.const_mul (-1 : ℂ)
  rw [h1, h2, sigmaFn_add_of_memLp S hu₁ hv₁ hu2' hv2', sigmaFn_smul_of_memLp S (-1) hu₂ hv₂]
  ring

/-- `S.sigmaFn` respects pointwise equality on `Ioi 0`. -/
lemma sigmaFn_congr_Ioi {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (heqU : ∀ x > 0, u₁ x = u₂ x) (heqV : ∀ x > 0, v₁ x = v₂ x) :
    S.sigmaFn u₁ v₁ = S.sigmaFn u₂ v₂ := by
  unfold FiveModeData.sigmaFn
  rw [psiFn_congr_Ioi S .weak hu₁ hv₁ heqU heqV, psiFn_congr_Ioi S .amp hu₁ hv₁ heqU heqV]

/-- Norm of a real-valued `MemLp` pair in `H2Space a` is bounded by `x2Norm a u v`. -/
lemma norm_toLpOU_pair_le_x2Norm {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    ‖((R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ))) : H2Space a)‖ ≤
      x2Norm a u v := by
  rw [Prod.norm_def, max_le_iff]
  have hsq : ∀ (f : ℝ → ℝ) (hm : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)),
      ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := fun f hm => by
    rw [norm_sq_eq_integral, integral_ouMeasure a]
    have hae : (R10.toLpOU a (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (f x : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hm]; exact hm.coeFn_toLp
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae)] with x hx hxi
    have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
  have h1_int := integrableOn_sq_mul_gw_of_memLp hu
  have h2_int := integrableOn_sq_mul_gw_of_memLp hv
  have hadd : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
      fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by funext x; ring
  unfold x2Norm
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hu]
    exact Real.sqrt_le_sqrt (setIntegral_mono_on h1_int (hadd ▸ h1_int.add h2_int)
      measurableSet_Ioi fun x _ => by have := gw_pos a x; nlinarith only [sq_nonneg (v x), this])
  · rw [← Real.sqrt_sq (norm_nonneg _), hsq _ hv]
    exact Real.sqrt_le_sqrt (setIntegral_mono_on h2_int (hadd ▸ h1_int.add h2_int)
      measurableSet_Ioi fun x _ => by have := gw_pos a x; nlinarith only [sq_nonneg (u x), this])

/-- Norm of a single real-valued `MemLp` function in `HSpace a` equals `xNorm a f`. -/
lemma norm_toLpOU_eq_xNorm {a : ℝ} {f : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)) :
    ‖R10.toLpOU a (fun x => (f x : ℂ))‖ = xNorm a f := by
  have hsq : ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ^ 2 = ∫ x in Ioi (0 : ℝ), f x ^ 2 * gw a x := by
    rw [norm_sq_eq_integral, integral_ouMeasure a]
    have hae : (R10.toLpOU a (fun x => (f x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a] (fun x => (f x : ℂ)) := by
      rw [R10.toLpOU_eq_of_memLp hf]; exact hf.coeFn_toLp
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp (ouMeasure_ac a hae)] with x hx hxi
    have hgw : ouW a x = gw a x := by unfold ouW gw; ring_nf
    rw [smul_eq_mul, hx hxi, Complex.norm_real, Real.norm_eq_abs, sq_abs, hgw, mul_comm]
  unfold xNorm
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Operator bound `|S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm a u v` on `MemLp` pairs. -/
lemma abs_psiFn_le_opNorm_mul_x2Norm {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    |S.psiFn i u v| ≤ ‖S.psi i‖ * x2Norm a u v := by
  unfold FiveModeData.psiFn
  let U : H2Space a := (R10.toLpOU a (fun x => (u x : ℂ)), R10.toLpOU a (fun x => (v x : ℂ)))
  calc |(S.psi i U).re| ≤ ‖S.psi i U‖ := Complex.abs_re_le_norm _
    _ ≤ ‖S.psi i‖ * ‖U‖ := (S.psi i).le_opNorm U
    _ ≤ ‖S.psi i‖ * x2Norm a u v :=
        mul_le_mul_of_nonneg_left (norm_toLpOU_pair_le_x2Norm hu hv) (norm_nonneg _)

/-- Operator bound on `|S.sigmaFn u v|` from bounds on `|c_i|` and `‖ψ_i‖`. -/
lemma abs_sigmaFn_le_of_bounds {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) {Cc Cψ : ℝ}
    (hc : ∀ i ∈ centralModes, |S.pinCoeff i| ≤ Cc)
    (hψ : ∀ i ∈ centralModes, ‖S.psi i‖ ≤ Cψ)
    {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    |S.sigmaFn u v| ≤ 2 * Cc * Cψ * x2Norm a u v := by
  unfold FiveModeData.sigmaFn
  have hw := abs_psiFn_le_opNorm_mul_x2Norm S .weak hu hv
  have ha := abs_psiFn_le_opNorm_mul_x2Norm S .amp hu hv
  have hx_nn : 0 ≤ x2Norm a u v := Real.sqrt_nonneg _
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc .weak (by simp [centralModes]))
  have h1 : |S.pinCoeff .weak * S.psiFn .weak u v| ≤ Cc * Cψ * x2Norm a u v := by
    rw [abs_mul]
    have h1a : |S.psiFn .weak u v| ≤ Cψ * x2Norm a u v :=
      hw.trans (mul_le_mul_of_nonneg_right (hψ .weak (by simp [centralModes])) hx_nn)
    exact (mul_le_mul (hc .weak (by simp [centralModes])) h1a (abs_nonneg _) hCc).trans_eq (by ring)
  have h2 : |S.pinCoeff .amp * S.psiFn .amp u v| ≤ Cc * Cψ * x2Norm a u v := by
    rw [abs_mul]
    have h2a : |S.psiFn .amp u v| ≤ Cψ * x2Norm a u v :=
      ha.trans (mul_le_mul_of_nonneg_right (hψ .amp (by simp [centralModes])) hx_nn)
    exact (mul_le_mul (hc .amp (by simp [centralModes])) h2a (abs_nonneg _) hCc).trans_eq (by ring)
  exact (abs_add_le _ _).trans (by linarith only [h1, h2])

/-- `burnSource` agrees with `(nonlinExpU, nonlinExpV)` when applied to `burnDensity`. -/
lemma psiFn_nonlinExp_eq_burnSource {ν β a : ℝ} {wPin : ℝ → ℝ} {D : ProfileCoupledData ν β a}
    (S : FiveModeData ν β a wPin D) (i : ModeIdx) {ρ : ℕ} {χ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    {ys : ChartState} (hβeq : ys.β = β)
    (hh_mem : MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a))
    (hu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a))
    (hv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a)) :
    S.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) =
      (S.psi i (R10.burnSource ν D.prof (R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))))).re := by
  unfold FiveModeData.psiFn
  congr 2
  set hLp : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
  have hh_ae : (hLp : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (burnDensity ν ρ χ F T ys x : ℂ) := by
    dsimp only [hLp]; rw [R10.toLpOU_eq_of_memLp hh_mem]; exact hh_mem.coeFn_toLp
  have hu_ae : (R10.toLpOU a (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (nonlinExpU ν ρ χ F T ys x : ℂ) := by
    rw [R10.toLpOU_eq_of_memLp hu_mem]; exact hu_mem.coeFn_toLp
  have hv_ae : (R10.toLpOU a (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => (nonlinExpV ν ρ χ F T ys x : ℂ) := by
    rw [R10.toLpOU_eq_of_memLp hv_mem]; exact hv_mem.coeFn_toLp
  have hSE_ae : ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) hLp : ℝ → ℂ) =ᵐ[ouMeasure a]
      fun x => ((√(D.prof.E x) : ℝ) : ℂ) * (burnDensity ν ρ χ F T ys x : ℂ) := by
    filter_upwards [D.prof.SE.op_ae (μ := ouMeasure a) hLp, hh_ae] with x h1 h2
    rw [h1, h2]; rfl
  have h1 : R10.toLpOU a (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) =
      (R10.burnSource ν D.prof hLp).1 := by
    apply Lp.ext
    unfold R10.burnSource
    filter_upwards [hu_ae, Lp.coeFn_neg (D.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos a] with x hux hneg hse hxpos
    rw [hux]
    change (nonlinExpU ν ρ χ F T ys x : ℂ) = (-(D.prof.SE.op hLp) : HSpace a) x
    rw [hneg, Pi.neg_apply, hse, D.hE_eq, ← profEvalE_eq_profE hxpos.le]
    unfold nonlinExpU burnDensity
    rw [hβeq]
    push_cast
    rfl
  have h2 : R10.toLpOU a (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) =
      (R10.burnSource ν D.prof hLp).2 := by
    apply Lp.ext
    unfold R10.burnSource
    filter_upwards [hv_ae, Lp.coeFn_smul ((ν : ℂ)⁻¹) (D.prof.SE.op hLp), hSE_ae, ouMeasure_ae_pos a]
      with x hvx hsm hse hxpos
    rw [hvx]
    change (nonlinExpV ν ρ χ F T ys x : ℂ) = (((ν : ℂ)⁻¹ • D.prof.SE.op hLp : HSpace a)) x
    rw [hsm, Pi.smul_apply, smul_eq_mul, hse, D.hE_eq, ← profEvalE_eq_profE hxpos.le]
    unfold nonlinExpV burnDensity
    rw [hβeq]
    push_cast
    ring
  exact Prod.ext h1 h2

/-- Gaussian tail integral bound: for `a ≥ 1`, `X ≥ 4`, and `m ≤ 8`, `(1 + x)^m * gw a x` is
integrable on `Ioi X` with integral `≤ 256 * 8! * exp(-a * X^2 / 4)`. -/
lemma gaussian_far_tail_poly {a X : ℝ} (ha : 1 ≤ a) (hX : 4 ≤ X) (m : ℕ) (hm : m ≤ 8) :
    IntegrableOn (fun x => (1 + x) ^ m * gw a x) (Ioi X) ∧
    ∫ x in Ioi X, (1 + x) ^ m * gw a x ≤
      256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * X ^ 2 / 4)) := by
  have hpt : ∀ x ∈ Ioi X, (1 + x) ^ m * gw a x ≤
      256 * Real.exp (-(a * X ^ 2 / 4)) * (x ^ 8 * Real.exp (-x)) := by
    intro x hx
    have hxX : X ≤ x := (mem_Ioi.mp hx).le
    have hx4 : 4 ≤ x := hX.trans hxX
    have hx0 : 0 ≤ x := by linarith only [hx4]
    have h1x : (1 + x) ^ m ≤ (1 + x) ^ 8 := pow_le_pow_right₀ (by linarith only [hx0]) hm
    have h1x8 : (1 + x) ^ 8 ≤ 256 * x ^ 8 := by
      have h1 : 1 + x ≤ 2 * x := by linarith only [hx4]
      have h2 := pow_le_pow_left₀ (by linarith only [hx0]) h1 8
      linarith only [h2, show (2 * x) ^ 8 = 256 * x ^ 8 by ring]
    have hgw_le : gw a x ≤ Real.exp (-(a * X ^ 2 / 4)) * Real.exp (-x) := by
      unfold gw
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : X ^ 2 ≤ x ^ 2 := by nlinarith only [hX, hxX]
      have hquad : x ≤ a * x ^ 2 / 4 := by nlinarith only [ha, hx4]
      nlinarith only [hsq, hquad, ha]
    calc (1 + x) ^ m * gw a x
        ≤ (256 * x ^ 8) * (Real.exp (-(a * X ^ 2 / 4)) * Real.exp (-x)) :=
          mul_le_mul (h1x.trans h1x8) hgw_le (gw_pos a x).le (by positivity)
      _ = 256 * Real.exp (-(a * X ^ 2 / 4)) * (x ^ 8 * Real.exp (-x)) := by ring
  have he8 : IntegrableOn (fun x : ℝ => x ^ 8 * Real.exp (-x)) (Ioi 0) := by
    simpa [one_mul] using (gamma_exp_moment 8 one_pos).1
  have hsub : Ioi X ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith only [hX])
  have he8_X : IntegrableOn (fun x : ℝ => x ^ 8 * Real.exp (-x)) (Ioi X) := he8.mono_set hsub
  have hlhs_int : IntegrableOn (fun x => (1 + x) ^ m * gw a x) (Ioi X) := by
    refine (he8_X.const_mul (256 * Real.exp (-(a * X ^ 2 / 4)))).mono'
      (((continuous_const.add continuous_id).pow m |>.mul (continuous_gw a)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith only [hX, mem_Ioi.mp hx]) _) (gw_pos a x).le)]
    exact hpt x hx
  refine ⟨hlhs_int, ?_⟩
  have hmono_set : ∫ x in Ioi X, x ^ 8 * Real.exp (-x) ≤ ∫ x in Ioi (0 : ℝ), x ^ 8 * Real.exp (-x) :=
    setIntegral_mono_set he8 (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact mul_nonneg (pow_nonneg (mem_Ioi.mp hx).le 8) (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hsub)
  have hval8 : ∫ x in Ioi (0 : ℝ), x ^ 8 * Real.exp (-x) = ((8 : ℕ).factorial : ℝ) := by
    simpa [one_mul] using (gamma_exp_moment 8 one_pos).2
  calc ∫ x in Ioi X, (1 + x) ^ m * gw a x
      ≤ ∫ x in Ioi X, 256 * Real.exp (-(a * X ^ 2 / 4)) * (x ^ 8 * Real.exp (-x)) :=
        setIntegral_mono_on hlhs_int (he8_X.const_mul _) measurableSet_Ioi hpt
    _ = 256 * Real.exp (-(a * X ^ 2 / 4)) * (∫ x in Ioi X, x ^ 8 * Real.exp (-x)) :=
        integral_const_mul _ _
    _ ≤ 256 * Real.exp (-(a * X ^ 2 / 4)) * ((8 : ℕ).factorial : ℝ) :=
        mul_le_mul_of_nonneg_left (hmono_set.trans_eq hval8) (by positivity)
    _ = 256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * X ^ 2 / 4)) := by ring

set_option maxHeartbeats 800000 in
/-- **Integration-by-parts bound on the diffusion cutoff commutator** against any `C¹` dual kernel `ψ`:
eliminates `deriv Z` completely using `χ'(R) = χ'(2 R) = 0`. -/
lemma ibp_cutoff_comm_bound {a R lam Mψ MZ Cχ : ℝ} {χ ψ Z : ℝ → ℝ}
    (ha : 1 ≤ a) (hR : 0 < R) (hχ : IsPhysCutoff R χ) (hCχ : 0 < Cχ)
    (hχd : ∀ X, |deriv χ X| ≤ Cχ ∧ |deriv (deriv χ) X| ≤ Cχ)
    (hlam : 0 < lam) (hXi : 4 ≤ R / lam)
    (hMψ : 0 ≤ Mψ) (hψ_c1 : ContDiffOn ℝ 1 ψ (Ioi 0))
    (hψ_bd : ∀ x ≥ 4, |ψ x| + |deriv ψ x| ≤ Mψ * (1 + x) ^ 4)
    (hMZ : 0 ≤ MZ) (hZ_c1 : ContDiffOn ℝ 1 Z (Ioi 0))
    (hZ_bd : ∀ x ∈ Icc (R / lam) (2 * (R / lam)), |Z x| ≤ MZ * (1 + x)) :
    |∫ x in Ioi (0 : ℝ), ψ x * (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x) * gw a x| ≤
      20 * Mψ * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * (R / lam)) ^ 7 *
        Real.exp (-(a * (R / lam) ^ 2 / 2)) := by
  have hχ_lt : ∀ X, |X| < R → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := fun X hX => by
    have hev : χ =ᶠ[𝓝 X] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hX] with Y hY
      exact hχ.2.2.2.1 Y hY.le
    exact ⟨hev.deriv_eq.trans (deriv_const _ _), (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
  have hχ_gt : ∀ X, 2 * R < |X| → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := fun X hX => by
    have hev : χ =ᶠ[𝓝 X] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hX] with Y hY
      exact hχ.2.2.2.2 Y hY.le
    exact ⟨hev.deriv_eq.trans (deriv_const _ _), (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
  have hχ_ge : ∀ X, 2 * R ≤ |X| → deriv χ X = 0 ∧ deriv (deriv χ) X = 0 := fun X hX => by
    rcases eq_or_lt_of_le hX with hEq | hLt
    · have hc1 : Continuous (deriv χ) := (contDiff_infty_deriv hχ.1).continuous
      have hc2 : Continuous (deriv (deriv χ)) := (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous
      rcases le_total 0 X with hX0 | hX0
      · have hseq : Tendsto (fun n : ℕ => X + 1 / ((n : ℝ) + 1)) atTop (𝓝 X) := by
          simpa using (tendsto_const_nhds (x := X)).add tendsto_one_div_add_atTop_nhds_zero_nat
        have hgt : ∀ n : ℕ, 2 * R < |X + 1 / ((n : ℝ) + 1)| := fun n => by
          have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_nonneg (by linarith only [hX0, hn])]; rw [abs_of_nonneg hX0] at hEq; linarith only [hEq, hn]
        have h1 : Tendsto (fun n : ℕ => deriv χ (X + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv χ X)) :=
          hc1.continuousAt.tendsto.comp hseq
        have h2 : Tendsto (fun n : ℕ => deriv (deriv χ) (X + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv (deriv χ) X)) :=
          hc2.continuousAt.tendsto.comp hseq
        rw [show (fun n : ℕ => deriv χ (X + 1 / ((n : ℝ) + 1))) = fun _ => 0 from funext fun n => (hχ_gt _ (hgt n)).1] at h1
        rw [show (fun n : ℕ => deriv (deriv χ) (X + 1 / ((n : ℝ) + 1))) = fun _ => 0 from funext fun n => (hχ_gt _ (hgt n)).2] at h2
        exact ⟨tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds⟩
      · have hseq : Tendsto (fun n : ℕ => X - 1 / ((n : ℝ) + 1)) atTop (𝓝 X) := by
          simpa using (tendsto_const_nhds (x := X)).sub tendsto_one_div_add_atTop_nhds_zero_nat
        have hgt : ∀ n : ℕ, 2 * R < |X - 1 / ((n : ℝ) + 1)| := fun n => by
          have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_nonpos (by linarith only [hX0, hn])]; rw [abs_of_nonpos hX0] at hEq; linarith only [hEq, hn]
        have h1 : Tendsto (fun n : ℕ => deriv χ (X - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv χ X)) :=
          hc1.continuousAt.tendsto.comp hseq
        have h2 : Tendsto (fun n : ℕ => deriv (deriv χ) (X - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv (deriv χ) X)) :=
          hc2.continuousAt.tendsto.comp hseq
        rw [show (fun n : ℕ => deriv χ (X - 1 / ((n : ℝ) + 1))) = fun _ => 0 from funext fun n => (hχ_gt _ (hgt n)).1] at h1
        rw [show (fun n : ℕ => deriv (deriv χ) (X - 1 / ((n : ℝ) + 1))) = fun _ => 0 from funext fun n => (hχ_gt _ (hgt n)).2] at h2
        exact ⟨tendsto_nhds_unique h1 tendsto_const_nhds, tendsto_nhds_unique h2 tendsto_const_nhds⟩
    · exact hχ_gt X hLt
  set Xi : ℝ := R / lam
  have hXi_pos : 0 < Xi := by linarith only [hXi]
  have hXi_le2 : Xi ≤ 2 * Xi := by linarith only [hXi]
  have hlam_eq : lam = R / Xi := by dsimp only [Xi]; field_simp [hlam.ne']
  have hseqR : Tendsto (fun n : ℕ => R - R / ((n : ℝ) + 2)) atTop (𝓝 R) := by
    have h0 : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp only [Function.comp_def]; push_cast; ring
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := R)).mul hinv
    simpa using (tendsto_const_nhds (x := R)).sub h0
  have hltR_seq : ∀ n : ℕ, |R - R / ((n : ℝ) + 2)| < R := fun n => by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hpos : 0 < R - R / ((n : ℝ) + 2) := by
      have hlt : R / ((n : ℝ) + 2) < R := by rw [div_lt_iff₀ hn]; nlinarith only [hR, hn]
      linarith only [hlt]
    rw [abs_of_pos hpos]; linarith only [div_pos hR hn]
  have hχ'_R : deriv χ R = 0 := by
    have h1 : Tendsto (fun n : ℕ => deriv χ (R - R / ((n : ℝ) + 2))) atTop (𝓝 (deriv χ R)) :=
      (contDiff_infty_deriv hχ.1).continuous.continuousAt.tendsto.comp hseqR
    rw [show (fun n : ℕ => deriv χ (R - R / ((n : ℝ) + 2))) = fun _ => 0 from funext fun n => (hχ_lt _ (hltR_seq n)).1] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  -- Restrict integral from `Ioi 0` to `Ioc Xi (2 * Xi)` (integrand vanishes outside `(Xi, 2 Xi)`)
  have hsub_Ioc : Ioc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => lt_trans hXi_pos hx.1
  have hint_eq : (∫ x in Ioi (0 : ℝ), ψ x * (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x) * gw a x) =
      ∫ x in Xi..(2 * Xi), ψ x * (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x) * gw a x := by
    rw [intervalIntegral.integral_of_le hXi_le2]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet hsub_Ioc
      (Eventually.of_forall fun x hx => ?_)
    have hx0 : 0 < x := mem_Ioi.mp hx.1
    have hnot : x ≤ Xi ∨ 2 * Xi < x := by
      by_contra h; push Not at h; exact hx.2 ⟨h.1, h.2⟩
    rcases hnot with hle | hgt
    · rcases eq_or_lt_of_le hle with rfl | hlt
      · have hlamX : lam * Xi = R := by dsimp only [Xi]; field_simp [hlam.ne']
        have hχ''_R : deriv (deriv χ) R = 0 := by
          have h1 : Tendsto (fun n : ℕ => deriv (deriv χ) (R - R / ((n : ℝ) + 2))) atTop (𝓝 (deriv (deriv χ) R)) :=
            (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.continuousAt.tendsto.comp hseqR
          rw [show (fun n : ℕ => deriv (deriv χ) (R - R / ((n : ℝ) + 2))) = fun _ => 0 from funext fun n => (hχ_lt _ (hltR_seq n)).2] at h1
          exact tendsto_nhds_unique h1 tendsto_const_nhds
        rw [hlamX, hχ'_R, hχ''_R]; ring
      · have hltR : |lam * x| < R := by
          rw [abs_of_pos (mul_pos hlam hx0)]
          have := mul_lt_mul_of_pos_left hlt hlam
          dsimp only [Xi] at this; field_simp [hlam.ne'] at this; linarith only [this]
        rw [(hχ_lt _ hltR).1, (hχ_lt _ hltR).2]; ring
    · have hge2R : 2 * R ≤ |lam * x| := by
        rw [abs_of_pos (mul_pos hlam hx0)]
        have := mul_le_mul_of_nonneg_left hgt.le hlam.le
        dsimp only [Xi] at this; field_simp [hlam.ne'] at this; linarith only [this]
      rw [(hχ_ge _ hge2R).1, (hχ_ge _ hge2R).2]; ring
  -- Integration by parts for `∫_{Xi}^{2 Xi} u(x) Z'(x) dx = -∫_{Xi}^{2 Xi} u'(x) Z(x) dx`
  let u : ℝ → ℝ := fun x => 2 * lam * deriv χ (lam * x) * ψ x * gw a x
  let u' : ℝ → ℝ := fun x =>
    2 * lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x +
    2 * lam * deriv χ (lam * x) * (deriv ψ x - a * x * ψ x) * gw a x
  have hIcc_sub : Icc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hXi_pos hx.1
  have hu_deriv : ∀ x ∈ Icc Xi (2 * Xi), HasDerivAt u (u' x) x := fun x hx => by
    have hx0 : 0 < x := hIcc_sub hx
    have hdχ : HasDerivAt (fun t => deriv χ (lam * t)) (deriv (deriv χ) (lam * x) * lam) x :=
      ((contDiff_infty_deriv hχ.1).differentiable (by simp) (lam * x)).hasDerivAt.comp x
        ((hasDerivAt_id x).const_mul lam |>.congr_deriv (by ring))
    have hdψ : HasDerivAt ψ (deriv ψ x) x :=
      ((hψ_c1.differentiableOn one_ne_zero x hx0).differentiableAt (Ioi_mem_nhds hx0)).hasDerivAt
    have hdgw : HasDerivAt (gw a) (-(a * x) * gw a x) x := by
      have h1 : HasDerivAt (fun t : ℝ => -(a * t ^ 2) / 2) (-(a * x)) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
        exact (((hp.const_mul a).neg).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t ^ 2) / 2))
          (-(a * x) * Real.exp (-(a * x ^ 2) / 2)) x :=
        (h1.exp).congr_deriv (by ring)
      exact h2
    have hprod := (((hdχ.const_mul (2 * lam)).mul hdψ).mul hdgw)
    refine hprod.congr_deriv ?_
    dsimp only [u', Pi.mul_apply]; ring
  have hZ_deriv : ∀ x ∈ Icc Xi (2 * Xi), HasDerivAt Z (deriv Z x) x := fun x hx =>
    ((hZ_c1.differentiableOn one_ne_zero x (hIcc_sub hx)).differentiableAt (Ioi_mem_nhds (hIcc_sub hx))).hasDerivAt
  have hu'_cont : ContinuousOn u' (Icc Xi (2 * Xi)) := by
    have hψ_cont : ContinuousOn ψ (Icc Xi (2 * Xi)) := hψ_c1.continuousOn.mono hIcc_sub
    have hψ'_cont : ContinuousOn (deriv ψ) (Icc Xi (2 * Xi)) := by
      have h1 := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hψ_c1).2.mono hIcc_sub
      refine h1.congr fun x hx => ?_
      rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hIcc_sub hx))]
    have hc1 : Continuous (fun x => deriv χ (lam * x)) :=
      (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun x => deriv (deriv χ) (lam * x)) :=
      (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
    dsimp only [u']
    exact ((((continuousOn_const.mul hc2.continuousOn).mul hψ_cont).mul (continuous_gw a).continuousOn).add
      (((continuousOn_const.mul hc1.continuousOn).mul
        (hψ'_cont.sub ((continuousOn_const.mul continuousOn_id).mul hψ_cont))).mul
        (continuous_gw a).continuousOn))
  have hZ'_cont : ContinuousOn (deriv Z) (Icc Xi (2 * Xi)) := by
    have h1 := ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZ_c1).2.mono hIcc_sub
    refine h1.congr fun x hx => ?_
    rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hIcc_sub hx))]
  have hZ_cont : ContinuousOn Z (Icc Xi (2 * Xi)) := hZ_c1.continuousOn.mono hIcc_sub
  have hu_cont : ContinuousOn u (Icc Xi (2 * Xi)) := by
    have hc1 : Continuous (fun x => deriv χ (lam * x)) :=
      (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
    dsimp only [u]
    exact ((continuousOn_const.mul hc1.continuousOn).mul (hψ_c1.continuousOn.mono hIcc_sub)).mul
      (continuous_gw a).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x hx => hu_deriv x (by rwa [uIcc_of_le hXi_le2] at hx))
    (fun x hx => hZ_deriv x (by rwa [uIcc_of_le hXi_le2] at hx))
    (hu'_cont.intervalIntegrable_of_Icc hXi_le2)
    (hZ'_cont.intervalIntegrable_of_Icc hXi_le2)
  have hu_Xi : u Xi = 0 := by
    dsimp only [u]
    have hlamX : lam * Xi = R := by dsimp only [Xi]; field_simp [hlam.ne']
    rw [hlamX, hχ'_R]; ring
  have hu_2Xi : u (2 * Xi) = 0 := by
    dsimp only [u]
    have hlamX : lam * (2 * Xi) = 2 * R := by dsimp only [Xi]; field_simp [hlam.ne']
    rw [hlamX, (hχ_ge (2 * R) (by rw [abs_of_pos (by positivity)])).1]; ring
  rw [hu_Xi, hu_2Xi, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  -- Rewrite the full integrand as `(lam^2 χ'' ψ gw - u') * Z`
  have hcomb : (∫ x in Xi..(2 * Xi), ψ x * (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
        2 * lam * deriv χ (lam * x) * deriv Z x) * gw a x) =
      ∫ x in Xi..(2 * Xi),
        (lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x - u' x) * Z x := by
    have h1 : (∫ x in Xi..(2 * Xi), ψ x * (lam ^ 2 * deriv (deriv χ) (lam * x) * Z x +
          2 * lam * deriv χ (lam * x) * deriv Z x) * gw a x) =
        ∫ x in Xi..(2 * Xi), ((lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x * Z x) + u x * deriv Z x) :=
      intervalIntegral.integral_congr fun x _ => by dsimp only [u]; ring
    have hcA : ContinuousOn (fun x => lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x * Z x) (Icc Xi (2 * Xi)) := by
      have hc2 : Continuous (fun x => deriv (deriv χ) (lam * x)) :=
        (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
      exact (((continuousOn_const.mul hc2.continuousOn).mul (hψ_c1.continuousOn.mono hIcc_sub)).mul
        (continuous_gw a).continuousOn).mul hZ_cont
    have huZ' : ContinuousOn (fun x => u x * deriv Z x) (Icc Xi (2 * Xi)) := hu_cont.mul hZ'_cont
    have hu'Z : ContinuousOn (fun x => -(u' x * Z x)) (Icc Xi (2 * Xi)) := (hu'_cont.mul hZ_cont).neg
    rw [h1, intervalIntegral.integral_add (hcA.intervalIntegrable_of_Icc hXi_le2)
      (huZ'.intervalIntegrable_of_Icc hXi_le2), hibp, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_add (hcA.intervalIntegrable_of_Icc hXi_le2)
        (hu'Z.intervalIntegrable_of_Icc hXi_le2)]
    refine intervalIntegral.integral_congr fun x _ => ?_; ring
  rw [hint_eq, hcomb]
  -- Pointwise bound on `|(lam^2 χ'' ψ gw - u') * Z|` on `Icc Xi (2 * Xi)`
  set M_int : ℝ := 20 * Mψ * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 6 * Real.exp (-(a * Xi ^ 2 / 2))
  have hpt_bd : ∀ x ∈ Icc Xi (2 * Xi),
      |(lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x - u' x) * Z x| ≤ M_int := by
    intro x hx
    have hx4 : 4 ≤ x := hXi.trans hx.1
    have h1x : 1 + x ≤ 1 + 2 * Xi := by linarith only [hx.2]
    have h1x0 : 0 ≤ 1 + x := by linarith only [hx4]
    have hgw_le : gw a x ≤ Real.exp (-(a * Xi ^ 2 / 2)) := by
      unfold gw; apply Real.exp_le_exp.mpr
      have : Xi ^ 2 ≤ x ^ 2 := by nlinarith only [hXi, hx.1]
      nlinarith only [this, ha]
    have hsimp : lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x - u' x =
        -(lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x +
          2 * lam * deriv χ (lam * x) * (deriv ψ x - a * x * ψ x)) * gw a x := by
      dsimp only [u']; ring
    rw [hsimp, abs_mul, abs_mul, abs_neg, abs_of_pos (gw_pos a x)]
    obtain ⟨hd1, hd2⟩ := hχd (lam * x)
    have hψb := hψ_bd x hx4
    have hψ1 : |ψ x| ≤ Mψ * (1 + x) ^ 4 := by linarith only [hψb, abs_nonneg (deriv ψ x)]
    have hψ2 : |deriv ψ x| ≤ Mψ * (1 + x) ^ 4 := by linarith only [hψb, abs_nonneg (ψ x)]
    have hlam_le : lam ≤ R := by rw [hlam_eq]; exact div_le_self hR.le (by linarith only [hXi])
    have hlam2_le : lam ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hlam.le hlam_le 2
    have ht1 : |lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x| ≤
        R ^ 2 * Cχ * Mψ * (1 + 2 * Xi) ^ 5 * a := by
      rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hlam)]
      have h1 : lam ^ 2 * |deriv (deriv χ) (lam * x)| * |ψ x| ≤ R ^ 2 * Cχ * (Mψ * (1 + x) ^ 4) := by gcongr
      have h2 : (1 + x) ^ 4 ≤ (1 + 2 * Xi) ^ 5 * a := by
        have hp : (1 + x) ^ 4 ≤ (1 + 2 * Xi) ^ 4 := pow_le_pow_left₀ h1x0 h1x 4
        have hp5 : (1 + 2 * Xi) ^ 4 ≤ (1 + 2 * Xi) ^ 5 :=
          pow_le_pow_right₀ (by linarith only [hXi]) (by norm_num)
        exact (hp.trans hp5).trans (le_mul_of_one_le_right (by positivity) ha)
      calc lam ^ 2 * |deriv (deriv χ) (lam * x)| * |ψ x|
          ≤ R ^ 2 * Cχ * (Mψ * (1 + x) ^ 4) := h1
        _ = R ^ 2 * Cχ * Mψ * (1 + x) ^ 4 := by ring
        _ ≤ R ^ 2 * Cχ * Mψ * ((1 + 2 * Xi) ^ 5 * a) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = R ^ 2 * Cχ * Mψ * (1 + 2 * Xi) ^ 5 * a := by ring
    have ht2 : |2 * lam * deriv χ (lam * x) * (deriv ψ x - a * x * ψ x)| ≤
        4 * R * Cχ * Mψ * (1 + 2 * Xi) ^ 5 * a := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos hlam]
      have hsub : |deriv ψ x - a * x * ψ x| ≤ 2 * a * Mψ * (1 + 2 * Xi) ^ 5 := by
        have hax : |a * x * ψ x| ≤ a * Mψ * (1 + 2 * Xi) ^ 5 := by
          rw [abs_mul, abs_mul, abs_of_pos (by linarith only [ha]), abs_of_pos (by linarith only [hx4])]
          have h1 : x * |ψ x| ≤ (1 + 2 * Xi) * (Mψ * (1 + 2 * Xi) ^ 4) :=
            mul_le_mul (by linarith only [hx.2]) (hψ1.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1x0 h1x 4) hMψ))
              (abs_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (by linarith only [ha] : 0 ≤ a)
          linarith only [h2, show a * ((1 + 2 * Xi) * (Mψ * (1 + 2 * Xi) ^ 4)) = a * Mψ * (1 + 2 * Xi) ^ 5 by ring]
        have hψ' : |deriv ψ x| ≤ a * Mψ * (1 + 2 * Xi) ^ 5 := by
          have hp4 : (1 + x) ^ 4 ≤ (1 + 2 * Xi) ^ 5 :=
            (pow_le_pow_left₀ h1x0 h1x 4).trans (pow_le_pow_right₀ (by linarith only [hXi]) (by norm_num))
          have h1 : Mψ * (1 + x) ^ 4 ≤ Mψ * (1 + 2 * Xi) ^ 5 := mul_le_mul_of_nonneg_left hp4 hMψ
          have h2 : Mψ * (1 + 2 * Xi) ^ 5 ≤ a * (Mψ * (1 + 2 * Xi) ^ 5) := le_mul_of_one_le_left (by positivity) ha
          linarith only [hψ2, h1, h2]
        exact (abs_sub _ _).trans (by linarith only [hψ', hax])
      have h1 : 2 * lam * |deriv χ (lam * x)| * |deriv ψ x - a * x * ψ x| ≤
          2 * R * Cχ * (2 * a * Mψ * (1 + 2 * Xi) ^ 5) := by gcongr
      linarith only [h1]
    have hsum : |lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x +
        2 * lam * deriv χ (lam * x) * (deriv ψ x - a * x * ψ x)| ≤
        4 * Mψ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 5 := by
      have h1 := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have hpos : 0 ≤ R ^ 2 * Cχ * Mψ * (1 + 2 * Xi) ^ 5 * a := by positivity
      linarith only [h1, hpos]
    have hZ : |Z x| ≤ MZ * (1 + 2 * Xi) :=
      (hZ_bd x hx).trans (mul_le_mul_of_nonneg_left h1x hMZ)
    calc |lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x +
            2 * lam * deriv χ (lam * x) * (deriv ψ x - a * x * ψ x)| * gw a x * |Z x|
        ≤ (4 * Mψ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 5) * Real.exp (-(a * Xi ^ 2 / 2)) *
            (MZ * (1 + 2 * Xi)) :=
          mul_le_mul (mul_le_mul hsum hgw_le (gw_pos a x).le (by positivity)) hZ (abs_nonneg _) (by positivity)
      _ = 4 * Mψ * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 6 * Real.exp (-(a * Xi ^ 2 / 2)) := by ring
      _ ≤ M_int := by
          dsimp only [M_int]
          have hnn : 0 ≤ Mψ * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 6 * Real.exp (-(a * Xi ^ 2 / 2)) := by positivity
          linarith only [hnn]
  have hbd_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := Xi) (b := 2 * Xi) (C := M_int)
    fun x hx => by
      rw [Real.norm_eq_abs]
      have hx' : x ∈ Icc Xi (2 * Xi) := by
        rw [uIoc_of_le hXi_le2] at hx; exact ⟨hx.1.le, hx.2⟩
      exact hpt_bd x hx'
  rw [Real.norm_eq_abs] at hbd_int
  have habs_sub : |2 * Xi - Xi| = 2 * Xi - Xi := abs_of_nonneg (by linarith only [hXi])
  rw [habs_sub] at hbd_int
  have hlen : 2 * Xi - Xi ≤ 1 + 2 * Xi := by linarith only [hXi]
  have hM_nn : 0 ≤ M_int := by dsimp only [M_int]; positivity
  calc |∫ x in Xi..(2 * Xi), (lam ^ 2 * deriv (deriv χ) (lam * x) * ψ x * gw a x - u' x) * Z x|
      ≤ M_int * (2 * Xi - Xi) := hbd_int
    _ ≤ M_int * (1 + 2 * Xi) := mul_le_mul_of_nonneg_left hlen hM_nn
    _ = 20 * Mψ * MZ * Cχ * (R ^ 2 + R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
        dsimp only [M_int]; ring

/-! ### 3. Clean coarse `L²(gw)` bound on `burnDensity` from `RegionalHypH2` -/

/-- Upper bound `lawQB ρ B z ≤ 2 ^ ρ * z ^ 2 / B` whenever `|z| / B ≤ 1` (`1 ≤ ρ`, `0 < B`). -/
private lemma lawQB_le_sq_div {ρ : ℕ} {B z : ℝ} (hρ : 1 ≤ ρ) (hB : 0 < B)
    (hz : |z| / B ≤ 1) : lawQB ρ B z ≤ (2 : ℝ) ^ ρ * z ^ 2 / B := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  set t : ℝ := z / ((ρ : ℝ) * B)
  have ht1 : |t| ≤ 1 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (mul_pos hρ0 hB)]
    have h1 : |z| / ((ρ : ℝ) * B) ≤ |z| / B := by
      have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
      exact div_le_div_of_nonneg_left (abs_nonneg z) hB (by nlinarith only [hρ1, hB])
    exact h1.trans hz
  have hbinom : (1 + t) ^ ρ - 1 - (ρ : ℝ) * t ≤ (2 : ℝ) ^ ρ * t ^ 2 := by
    set S2 : Finset ℕ := (Finset.range (ρ + 1)).filter (fun m => 2 ≤ m)
    have hsum : (1 + t) ^ ρ - 1 - (ρ : ℝ) * t =
        ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ) := by
      have h01 : Finset.range (ρ + 1) = {0, 1} ∪ S2 := by
        ext m; dsimp only [S2]
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint ({0, 1} : Finset ℕ) S2 := by
        rw [Finset.disjoint_left]; intro m hm1 hm2
        dsimp only [S2] at hm2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        simp only [Finset.mem_filter] at hm2; omega
      have hpow : (1 + t) ^ ρ = 1 + (ρ : ℝ) * t + ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ) := by
        have hcomm : (1 + t) ^ ρ = (t + 1) ^ ρ := by ring
        rw [hcomm, add_pow, h01, Finset.sum_union hdisj, Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
        simp only [pow_zero, pow_one, one_pow, mul_one, Nat.choose_zero_right, Nat.choose_one_right,
          Nat.cast_one]
        ring
      linarith only [hpow]
    rw [hsum]
    calc ∑ m ∈ S2, t ^ m * (ρ.choose m : ℝ)
        ≤ ∑ m ∈ S2, t ^ 2 * (ρ.choose m : ℝ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm2 : 2 ≤ m := (Finset.mem_filter.mp hm).2
          have htm : t ^ m ≤ t ^ 2 := by
            have habs : |t ^ m| ≤ |t| ^ 2 := by
              rw [abs_pow]
              exact pow_le_pow_of_le_one (abs_nonneg t) ht1 hm2
            rw [sq_abs] at habs
            exact (le_abs_self _).trans habs
          exact mul_le_mul_of_nonneg_right htm (Nat.cast_nonneg _)
      _ = t ^ 2 * ∑ m ∈ S2, (ρ.choose m : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ t ^ 2 * ∑ m ∈ Finset.range (ρ + 1), (ρ.choose m : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _) (sq_nonneg t)
      _ = (2 : ℝ) ^ ρ * t ^ 2 := by
          have h2 : ∑ m ∈ Finset.range (ρ + 1), (ρ.choose m : ℝ) = (2 : ℝ) ^ ρ := by
            exact_mod_cast Nat.sum_range_choose ρ
          rw [h2, mul_comm]
  have heq : lawQB ρ B z = B * ((1 + t) ^ ρ - 1 - (ρ : ℝ) * t) := by
    unfold lawQB; dsimp only [t]; field_simp [hρ0.ne', hB.ne']
  rw [heq]
  have ht2 : t ^ 2 ≤ z ^ 2 / B ^ 2 := by
    dsimp only [t]; rw [div_pow, mul_pow]
    have hρ2 : (1 : ℝ) ≤ (ρ : ℝ) ^ 2 := by
      have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
      nlinarith only [hρR1]
    exact div_le_div_of_nonneg_left (sq_nonneg z) (sq_pos_of_pos hB) (by nlinarith only [hρ2, sq_pos_of_pos hB])
  calc B * ((1 + t) ^ ρ - 1 - (ρ : ℝ) * t)
      ≤ B * ((2 : ℝ) ^ ρ * t ^ 2) := mul_le_mul_of_nonneg_left hbinom hB.le
    _ ≤ B * ((2 : ℝ) ^ ρ * (z ^ 2 / B ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht2 (by positivity)) hB.le
    _ = (2 : ℝ) ^ ρ * z ^ 2 / B := by field_simp [hB.ne']

private lemma exists_Q2_poly (ρ : ℕ) (Cstrip : ℝ) (hCs : 0 < Cstrip) (Nn : PosPoly) :
    ∃ Q2 : PosPoly, ∀ a : ℝ,
      Q2.eval a = 2 ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) := by
  refine ⟨(PosPoly.const (2 ^ ρ * 32 * (Cstrip + 1) ^ 2) (by positivity)).mul
    (((Nn.add (PosPoly.const 1 one_pos)).pow 2).mul
      ((Nn.add (PosPoly.const 2 two_pos)).mul (posOneAdd.pow 2))), fun a => ?_⟩
  simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add, eval_posOneAdd]
  ring

private lemma exists_Nburn_poly (Kbig : ℝ) (hK : 0 < Kbig) (Nn : PosPoly) :
    ∃ Nburn : PosPoly, ∀ a : ℝ,
      Nburn.eval a = 10 ^ 5 * Kbig ^ 2 * ((a + 1) ^ 4 * (Nn.eval a + 4) ^ 5) := by
  refine ⟨(PosPoly.const (10 ^ 5 * Kbig ^ 2) (by positivity)).mul
    ((posOneAdd.pow 4).mul ((Nn.add (PosPoly.const 4 (by norm_num))).pow 5)), fun a => ?_⟩
  simp only [PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_pow, PosPoly.eval_add, eval_posOneAdd]
  ring

set_option maxHeartbeats 400000 in
private lemma burnDensity_poly_dom {C_st C_qb Cstar a n M_R2 : ℝ}
    (hC_st : 0 < C_st) (hC_qb : 0 < C_qb) (hCstar : 0 < Cstar)
    (ha1 : 1 ≤ a) (hn : 0 ≤ n) (hM0 : 0 < M_R2)
    (hM : M_R2 ≤ 100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) :
    (3000 * a ^ 2) ^ 2 + C_st * a * (n + 4) * M_R2 ^ 2 +
      384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤
      (10 ^ 5 * (C_st + C_qb + Cstar + 10) ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5)) ^ 2 := by
  set K := C_st + C_qb + Cstar + 10
  set N := 10 ^ 5 * K ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5)
  have ha0 : 0 < a := by linarith only [ha1]
  have hK10 : 10 ≤ K := by dsimp only [K]; linarith only [hC_st, hC_qb, hCstar]
  have hK1 : 1 ≤ K := by linarith only [hK10]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hA0 : 0 ≤ a + 1 := by linarith only [ha1]
  have hN0 : 0 ≤ n + 4 := by linarith only [hn]
  have h1 : 3000 * a ^ 2 ≤ N / 3 := by
    have hA : a ^ 2 ≤ (a + 1) ^ 4 := by nlinarith only [ha1]
    have hB : (1 : ℝ) ≤ (n + 4) ^ 5 := one_le_pow₀ (by linarith only [hn])
    have hC : (10 : ℝ) ≤ K ^ 2 := by nlinarith only [hK10]
    have hprod : 10 ^ 5 * 10 * (a ^ 2 * 1) ≤ N := by
      dsimp only [N]; gcongr
    rw [mul_one] at hprod
    linarith only [hprod, sq_nonneg a]
  have h2 : C_st * a * (n + 4) * M_R2 ^ 2 ≤ (N / 3) ^ 2 := by
    have hC : C_st * a * (n + 4) ≤ K * (a + 1) * (n + 4) := by
      have h1' : C_st ≤ K := by dsimp only [K]; linarith only [hC_qb, hCstar]
      have h2' : a ≤ a + 1 := by linarith only []
      gcongr
    have hCq : C_qb + 1 ≤ K := by dsimp only [K]; linarith only [hC_st, hCstar]
    have hsub : K * (a + 1) * (n + 4) * (100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) ^ 2 ≤
        10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 := by
      have halg1 : ∀ X Y Z W : ℝ, X * Y * Z * (100 * W * Y ^ 2 * Z ^ 4) ^ 2 =
          10 ^ 4 * X * Y ^ 5 * Z ^ 9 * W ^ 2 := fun X Y Z W => by ring
      have halg2 : ∀ X Y Z : ℝ, 10 ^ 4 * X * Y ^ 5 * Z ^ 9 * X ^ 2 =
          10 ^ 4 * X ^ 3 * Y ^ 5 * Z ^ 9 := fun X Y Z => by ring
      calc K * (a + 1) * (n + 4) * (100 * (C_qb + 1) * (a + 1) ^ 2 * (n + 4) ^ 4) ^ 2
          = 10 ^ 4 * K * (a + 1) ^ 5 * (n + 4) ^ 9 * (C_qb + 1) ^ 2 := halg1 K (a + 1) (n + 4) (C_qb + 1)
        _ ≤ 10 ^ 4 * K * (a + 1) ^ 5 * (n + 4) ^ 9 * K ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hC_qb]) hCq 2)
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0) (pow_nonneg hA0 5)) (pow_nonneg hN0 9))
        _ = 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 := halg2 K (a + 1) (n + 4)
    have hsub2 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 ≤ (N / 3) ^ 2 := by
      have hK34 : K ^ 3 ≤ K ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
      have hA58 : (a + 1) ^ 5 ≤ (a + 1) ^ 8 := pow_le_pow_right₀ (by linarith only [ha1]) (by norm_num)
      have hN910 : (n + 4) ^ 9 ≤ (n + 4) ^ 10 := pow_le_pow_right₀ (by linarith only [hn]) (by norm_num)
      have hnum : (10 : ℝ) ^ 4 ≤ (10 ^ 5 / 3) ^ 2 := by norm_num
      have hnum0 : (0 : ℝ) ≤ (10 ^ 5 / 3) ^ 2 := sq_nonneg _
      have hm1 : 10 ^ 4 * K ^ 3 ≤ (10 ^ 5 / 3) ^ 2 * K ^ 4 := mul_le_mul hnum hK34 (pow_nonneg hK0 3) hnum0
      have hm2 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 ≤ (10 ^ 5 / 3) ^ 2 * K ^ 4 * (a + 1) ^ 8 :=
        mul_le_mul hm1 hA58 (pow_nonneg hA0 5) (mul_nonneg hnum0 (pow_nonneg hK0 4))
      have hm3 : 10 ^ 4 * K ^ 3 * (a + 1) ^ 5 * (n + 4) ^ 9 ≤
          (10 ^ 5 / 3) ^ 2 * K ^ 4 * (a + 1) ^ 8 * (n + 4) ^ 10 :=
        mul_le_mul hm2 hN910 (pow_nonneg hN0 9)
          (mul_nonneg (mul_nonneg hnum0 (pow_nonneg hK0 4)) (pow_nonneg hA0 8))
      have halg3 : ∀ X Y Z : ℝ, (10 ^ 5 / 3) ^ 2 * X ^ 4 * Y ^ 8 * Z ^ 10 =
          (10 ^ 5 * X ^ 2 * (Y ^ 4 * Z ^ 5) / 3) ^ 2 := fun X Y Z => by ring
      exact hm3.trans_eq (halg3 K (a + 1) (n + 4))
    exact (mul_le_mul hC (pow_le_pow_left₀ hM0.le hM 2) (sq_nonneg _)
      (mul_nonneg (mul_nonneg hK0 hA0) hN0)).trans (hsub.trans hsub2)
  have h3 : 384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤ (N / 3) ^ 2 := by
    have hbase : 20 * (600 * Cstar * a * (n + 4)) ≤ N / 3 := by
      have hA : a ≤ (a + 1) ^ 4 :=
        (by linarith only [ha1] : a ≤ a + 1).trans (le_self_pow₀ (by linarith only [ha1]) (by norm_num))
      have hB : n + 4 ≤ (n + 4) ^ 5 := le_self_pow₀ (by linarith only [hn]) (by norm_num)
      have hC : Cstar ≤ K ^ 2 := (by dsimp only [K]; linarith only [hC_st, hC_qb] : Cstar ≤ K).trans
        (le_self_pow₀ hK1 (by norm_num))
      have hp1 : Cstar * a ≤ K ^ 2 * (a + 1) ^ 4 := mul_le_mul hC hA ha0.le (sq_nonneg K)
      have hp2 : Cstar * a * (n + 4) ≤ K ^ 2 * (a + 1) ^ 4 * (n + 4) ^ 5 :=
        mul_le_mul hp1 hB hN0 (mul_nonneg (sq_nonneg K) (pow_nonneg hA0 4))
      have hpos : 0 ≤ K ^ 2 * ((a + 1) ^ 4 * (n + 4) ^ 5) :=
        mul_nonneg (sq_nonneg K) (mul_nonneg (pow_nonneg hA0 4) (pow_nonneg hN0 5))
      have h12 := mul_le_mul_of_nonneg_left hp2 (by norm_num : (0 : ℝ) ≤ 12000)
      dsimp only [N]; linarith only [h12, hpos]
    have hsq := pow_le_pow_left₀ (by positivity) hbase 2
    have h384 : 384 * (600 * Cstar * a * (n + 4)) ^ 2 ≤ (20 * (600 * Cstar * a * (n + 4))) ^ 2 := by
      have := sq_nonneg (600 * Cstar * a * (n + 4)); linarith only [this]
    exact h384.trans hsq
  have h1sq := pow_le_pow_left₀ (by positivity) h1 2
  have h39 : ∀ x : ℝ, (x / 3) ^ 2 + (x / 3) ^ 2 + (x / 3) ^ 2 ≤ x ^ 2 := fun x => by
    have hsq := sq_nonneg x
    have heq : (x / 3) ^ 2 + (x / 3) ^ 2 + (x / 3) ^ 2 = x ^ 2 / 3 := by ring
    linarith only [hsq, heq]
  exact (add_le_add (add_le_add h1sq h2) h3).trans (h39 N)

set_option maxHeartbeats 1500000 in
/-- **Coarse `L²(gw)` bound on `burnDensity`** along any `ChartCtx` trajectory satisfying
`(H1)` and `(H2)`: for `s ∈ Ioo s₀ S`, `burnDensity` is `MemLp 2 (ouMeasure a)` and
`xNorm a (burnDensity ...) ≤ Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)`. -/
private lemma burnDensity_xNorm_coarse {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ)
    (M₀ Ng Nδ Nn : PosPoly) {Cstar S0 Ccap : ℝ}
    (hCstar : 0 < Cstar) (hS0 : 4 ≤ S0) (_hCcap : 0 < Ccap) :
    ∃ (Nburn : PosPoly) (β₀ : ℝ), 4 < β₀ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        β₀ ≤ y.β s₀ →
        ChartGaugeH1' ν ρ C.Kminus C.Kplus M₀ Ng y s₀ S →
        RegionalHypH2 ν ρ C χ M₀ Nδ Nn Cstar S0 Ccap F T y s₀ S →
        ∀ s ∈ Ioo s₀ S,
          let ys := y.state s
          let a := ys.a ν
          let P := ys.P ν
          let B := ys.B ρ
          let Δ := deltaScale M₀ ρ a (y.β s)
          MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) ∧
          xNorm a (burnDensity ν ρ χ F T ys) ≤
            Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hρ1 : 1 ≤ ρ := by omega
  have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
  have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
  have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  have hR0 : 0 < C.R := C.hR_pos
  have hJf6 : 6 ≤ C.Jf := C.hH.trans C.hJf
  obtain ⟨βF, hβF1, hF⟩ := refA_facts_eventually
  obtain ⟨βμ, _, hμ_as⟩ := refMu_asymp_canon hν1 hν2
  obtain ⟨βFu, _, hF_up⟩ := Dyn.V.profF_global_upper
  obtain ⟨βD, hβD4, hD⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
  obtain ⟨βAs, hAs_thm⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
  have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
  set Ccap2 : ℝ := max 2 Ccap
  have hCcap2_ge2 : 2 ≤ Ccap2 := le_max_left _ _
  have hCcap2_pos : 0 < Ccap2 := by linarith only [hCcap2_ge2]
  set Ccap_fac : ℝ := max 1 (2 * Ccap2 ^ (ρ - 1))
  have hCcap_fac_pos : 0 < Ccap_fac := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set Cstrip : ℝ := 3 * C.Kc + 26 + |innerC0|
  have hCstrip_pos : 0 < Cstrip := by dsimp only [Cstrip]; linarith only [C.hKc, abs_nonneg innerC0]
  let Q1 : PosPoly := (Nn.add (Nδ.add Ng)).mul M₀
  obtain ⟨βQ1, _, hQ1⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q1 hpm1
    (show (0 : ℝ) < 1 / (32 * Ccap_fac) by positivity)
  obtain ⟨Q2, hQ2_eval⟩ := exists_Q2_poly ρ Cstrip hCstrip_pos Nn
  obtain ⟨βQ2, _, hQ2⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q2 hpm1
    (show (0 : ℝ) < cB / 32 by positivity)
  obtain ⟨βB, hβB4, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 20
    (2 * |Real.log (3 * C.R)| + 20)
  have hcut_lim : Tendsto (fun β => (|innerC0| + (C.Kc + C.Kh) * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
    have hKcKh : 0 < C.Kc + C.Kh := by linarith only [C.hKc, C.hKf, C.hKh]
    have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
      (PosPoly.linear (|innerC0| + 1) (3 * (C.Kc + C.Kh)) (by positivity) (by positivity))
      hν (show (0 : ℝ) < 1 / 2 by norm_num)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_pos : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
      positivity
    · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
      have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
      have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
      have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
      rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
      let L_st : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * (C.Kc + C.Kh)) (by positivity) (by positivity)
      have hlin : |innerC0| + (C.Kc + C.Kh) * (3 * refA ν β) ≤ L_st.eval (refA ν β) := by
        dsimp only [L_st]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
      have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      calc |innerC0| + (C.Kc + C.Kh) * (3 * refA ν β)
          ≤ L_st.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
        _ = L_st.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
        _ = (L_st.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_st.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
  obtain ⟨βcut, hβcut⟩ := eventually_atTop.mp (hcut_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  set βR : ℝ := max (300 * C.R + 2) (max 10 (Real.exp (2 / C.Kc + 2 / C.Kh + 2)))
  set C_st : ℝ := 1200 * (C.Kh + C.Kc + 1)
  have hC_st_pos : 0 < C_st := by dsimp only [C_st]; linarith only [C.hKc, C.hKf, C.hKh]
  set C_qb : ℝ := 2 ^ ρ * (Cstrip + 1) ^ 2
  have hC_qb_pos : 0 < C_qb := by dsimp only [C_qb]; positivity
  obtain ⟨Nburn, hNburn_eval⟩ := exists_Nburn_poly (C_st + C_qb + Cstar + 10) (by positivity) Nn
  set β₀ : ℝ := max (max (max βF βμ) (max βFu βD))
    (max (max (max βT βAs) (max βQ1 βQ2)) (max (max βB βcut) βR))
  have hβ₀4 : 4 < β₀ := lt_of_lt_of_le (by norm_num : (4 : ℝ) < 10)
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
  refine ⟨Nburn, β₀, hβ₀4, fun F₀ T₀ F T τmax y s₀ S hctx hβ₀ hH1 hH2 s hs => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβ_ge : β₀ ≤ y.β s := le_trans hβ₀ (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs_cc)
  have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ_ge
  have hβμ_s : βμ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβ_ge
  have hβFu_s : βFu ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ_ge
  have hβD_s : βD ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβ_ge
  have hβT_s : βT ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβQ1_s : βQ1 ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβQ2_s : βQ2 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))) hβ_ge
  have hβB_s : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ_ge
  have hβcut_s : βcut ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hβ_ge
  have hβR_s : βR ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hβ_ge
  set ys := y.state s
  set β := y.β s
  set a := refA ν β
  set P := refP ν β
  set μ := refMu ν β
  set B := ys.B ρ
  set Δ := deltaScale M₀ ρ a β
  set δ := Nδ.eval a * Δ
  set Xi := ys.Xi ρ C.R
  set ζ := cutPoint (-C.Kc) P
  set bh := cutPoint C.Kh P
  set E := profEvalE ν β
  set f := profF ν β
  set u := ys.rawZu ν ρ F
  set v := ys.rawZv ν ρ T
  set wf := sSup (profW ν β '' Ici 0)
  set d := fun x => wf - profW ν β x
  set hs_fn := fun x => burnDensity ν ρ χ F T ys x
  have hys_β : ys.β = β := rfl
  have hFs := hF β hβF_s ν hν
  have ha5 : 50000 ≤ a := hFs.1
  have ha_pos : 0 < a := by linarith only [ha5]
  have ha1 : 1 ≤ a := by linarith only [ha5]
  have hP8 : (10 : ℝ) ^ 8 ≤ P := hFs.2.2.2.1
  have hP_pos : 0 < P := by linarith only [hP8]
  have hP1 : 1 ≤ P := by linarith only [hP8]
  have hβ10 : 10 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβR_s
  have hβ_pos : 0 < β := by linarith only [hβ10]
  have hlogP_le : Real.log P ≤ 3 * a := by
    have h1 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
    have h2 : 2 * β * a ≤ Real.exp (3 * a) := by
      have hβe : β ≤ Real.exp a := by have := Real.exp_le_exp.mpr hFs.2.2.1; rwa [Real.exp_log hβ_pos] at this
      have h2ae : 2 * a ≤ Real.exp (2 * a) := by linarith only [Real.add_one_le_exp (2 * a)]
      calc 2 * β * a = (2 * a) * β := by ring
        _ ≤ Real.exp (2 * a) * Real.exp a := mul_le_mul h2ae hβe hβ_pos.le (Real.exp_pos _).le
        _ = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
    have h3 := Real.log_le_log hP_pos (h1.trans h2); rwa [Real.log_exp] at h3
  have hH1s := hH1 s hs_cc
  have hB_lo : cB * β ^ pExp ρ ≤ B := by
    have hb := (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
    have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
      dsimp only [cB]; rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
    exact heq.symm.le.trans hb
  have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
  -- Continuity of `u, v, E, f, hs_fn` on `Ici 0`, and vanishing of `hs_fn` for `x ≥ 2 * Xi`
  have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
  have hT_c2 : ContDiff ℝ 2 (T (y.τ s)) := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
  have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
    ((hAs_thm ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
  have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
    ((hAs_thm ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
  have hf_cont : ContinuousOn f (Ici 0) :=
    hprofF_c.continuousOn.congr fun x hx => Dyn.V.profF_eq_pc1 hx
  have hw_cont : ContinuousOn (profW ν β) (Ici 0) :=
    hprofW_c.continuousOn.congr fun x hx => Dyn.V.profW_eq_pc1 hx
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_const.mul (hF_c2.continuous.comp (continuous_const.mul continuous_id))).continuousOn.sub hf_cont
  have hv_cont : ContinuousOn v (Ici 0) :=
    (((continuous_const.mul ((hT_c2.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
      hw_cont).add continuousOn_const
  have hE_cont : ContinuousOn E (Ici 0) := Real.continuous_exp.comp_continuousOn hw_cont
  have hhs_cont : ContinuousOn hs_fn (Ici 0) := by
    have hχc : ContinuousOn (fun x => χ (ys.lam ρ * x)) (Ici 0) :=
      (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn
    have hQB_c : ContinuousOn (fun x => lawQB ρ B (ys.yh ν x + v x)) (Ici 0) := by
      unfold lawQB ChartState.yh
      have hyhv : ContinuousOn (fun x => profW ν β x - ys.Wh + v x) (Ici 0) :=
        (hw_cont.sub continuousOn_const).add hv_cont
      exact (continuousOn_const.mul (((continuousOn_const.add (hyhv.div_const ((ρ : ℝ) * B))).pow ρ).sub continuousOn_const)).sub hyhv
    dsimp only [hs_fn]; unfold burnDensity
    exact (hχc.mul (Real.continuous_sqrt.comp_continuousOn hE_cont)).mul
      (((((hf_cont.add hu_cont).mul (Real.continuous_exp.comp_continuousOn (hv_cont.add hQB_c))).sub hf_cont).sub
        hu_cont).sub (hf_cont.mul hv_cont))
  have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
  have hXi_pos : 0 < Xi := div_pos hR0 hlam_pos
  have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
  have hhs_zero_far : ∀ x ≥ 2 * Xi, hs_fn x = 0 := fun x hx => by
    have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
      rw [abs_of_nonneg (mul_nonneg hlam_pos.le (by linarith only [hXi_pos, hx]))]
      have h1 := mul_le_mul_of_nonneg_left hx hlam_pos.le
      nlinarith only [h1, hXi_mul]
    dsimp only [hs_fn]; unfold burnDensity; rw [hχ.2.2.2.2 _ h2R, zero_mul, zero_mul]
  -- `MemLp` of `hs_fn`, `nonlinExpU`, `nonlinExpV` from continuity on `[0, 2 Xi]` + compact support!
  have hhs_mem : MemLp (fun x => (hs_fn x : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hhs_cont.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mh) ha_pos (hhs_cont.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have := hMh x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mh)
    · rw [hhs_zero_far x (le_of_not_ge hle), abs_zero]; exact le_max_left 0 Mh
  have hnu_mem : MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := by
    have hc : ContinuousOn (nonlinExpU ν ρ χ F T ys) (Ici 0) :=
      ((Real.continuous_sqrt.comp_continuousOn hE_cont).mul hhs_cont).neg
    obtain ⟨Mn, hMn⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mn) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have := hMn x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mn)
    · have h0 : nonlinExpU ν ρ χ F T ys x = 0 := by
        unfold nonlinExpU
        rw [show burnDensity ν ρ χ F T ys x = hs_fn x from rfl,
          hhs_zero_far x (le_of_not_ge hle), mul_zero, neg_zero]
      rw [h0, abs_zero]; exact le_max_left 0 Mn
  have hnv_mem : MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) =
        fun x => (-(ν⁻¹ : ℝ) : ℂ) * (nonlinExpU ν ρ χ F T ys x : ℂ) := by
      funext x; unfold nonlinExpU nonlinExpV; push_cast; ring
    rw [heq]; exact hnu_mem.const_mul _
  -- Quantitative bounds on `Q1`, `Q2`, `ζ`, `bh`, `Xi`
  have hQ1_s : (Nn.eval a + Nδ.eval a + Ng.eval a) * Δ ≤ 1 / (32 * Ccap_fac) := by
    have h1 := hQ1 ν hν β hβQ1_s
    have hQ1_eq : Q1.eval a = (Nn.eval a + Nδ.eval a + Ng.eval a) * M₀.eval a := by
      dsimp only [Q1]; simp only [PosPoly.eval_mul, PosPoly.eval_add]; ring
    rw [hQ1_eq] at h1
    have hpow : β ^ (-(pExp ρ - 1)) = β ^ (1 - pExp ρ) := by congr 1; ring
    rw [hpow] at h1
    unfold Δ deltaScale; linarith only [h1]
  have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
  have hNnΔ : Nn.eval a * Δ ≤ 1 / 32 := by
    have h1 : 1 / (32 * Ccap_fac) ≤ 1 / 32 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))])
    have h2 : 0 ≤ (Nδ.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nδ.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
    linarith only [hQ1_s, h1, h2]
  have hδ_le1 : δ ≤ 1 := by
    have h1 : 1 / (32 * Ccap_fac) ≤ 1 :=
      div_le_one_of_le₀ (by linarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))]) (by positivity)
    have h2 : 0 ≤ (Nn.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
    dsimp only [δ]; linarith only [hQ1_s, h1, h2]
  have hCcap2_δ : 2 * Ccap2 ^ (ρ - 1) * δ ≤ 1 := by
    have h1 : 2 * Ccap2 ^ (ρ - 1) ≤ Ccap_fac := le_max_right _ _
    have h2 : δ ≤ 1 / (32 * Ccap_fac) := by
      have : 0 ≤ (Nn.eval a + Ng.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Ng.eval_nonneg ha_pos.le)) hΔ_pos.le
      dsimp only [δ]; linarith only [hQ1_s, this]
    have h3 : 2 * Ccap2 ^ (ρ - 1) * δ ≤ Ccap_fac * (1 / (32 * Ccap_fac)) :=
      mul_le_mul h1 h2 (mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le) hCcap_fac_pos.le
    have h4 : Ccap_fac * (1 / (32 * Ccap_fac)) = 1 / 32 := by field_simp [hCcap_fac_pos.ne']
    linarith only [h3, h4]
  have hh_abs : |y.h s| ≤ 1 / 8 := by
    have h1 := hH1s.2.2.2.2
    have h2 : Ng.eval a * Δ ≤ 1 / 32 := by
      have hA : 1 / (32 * Ccap_fac) ≤ 1 / 32 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith only [le_max_left 1 (2 * Ccap2 ^ (ρ - 1))])
      have hB : 0 ≤ (Nn.eval a + Nδ.eval a) * Δ := mul_nonneg (add_nonneg (Nn.eval_nonneg ha_pos.le) (Nδ.eval_nonneg ha_pos.le)) hΔ_pos.le
      linarith only [hQ1_s, hA, hB]
    change |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ at h1
    linarith only [h1, h2, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
  have hQ2_B_full : Q2.eval a * β / B ≤ 1 / 32 := by
    have h1 := hQ2 ν hν β hβQ2_s
    have hβp_pos : 0 < β ^ pExp ρ := Real.rpow_pos_of_pos hβ_pos _
    have hpow_mul : β ^ (-(pExp ρ - 1)) * β ^ pExp ρ = β := by
      rw [← Real.rpow_add hβ_pos]; ring_nf; exact Real.rpow_one β
    have h2 : Q2.eval a * β ≤ (cB / 32) * β ^ pExp ρ := by
      calc Q2.eval a * β = (Q2.eval a * β ^ (-(pExp ρ - 1))) * β ^ pExp ρ := by rw [mul_assoc, hpow_mul]
        _ ≤ (cB / 32) * β ^ pExp ρ := mul_le_mul_of_nonneg_right h1 hβp_pos.le
    rw [div_le_iff₀ hB_pos]
    exact h2.trans (by linarith only [hB_lo])
  have hQ2_B : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) / B ≤ 1 / 32 := by
    have hnum : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) ≤ Q2.eval a * β := by
      rw [hQ2_eval a]
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have hP2 : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
      have hCs1 : (1 : ℝ) ≤ (Cstrip + 1) ^ 2 := by nlinarith only [hCstrip_pos]
      have hA : 1 + Nn.eval a * P + P + 20 ≤ 32 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
        have h1' : (Nn.eval a + 1) * P ≤ (Nn.eval a + 2) * (2 * β * a) := by nlinarith only [hP2, hNn_nn, hP_pos]
        have h2' : 2 * a ≤ 2 * (a + 1) ^ 2 := by nlinarith only [ha1]
        have h3' : 21 ≤ 21 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
          have ha2 : 1 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
          have hnb : 1 ≤ (Nn.eval a + 2) * β := by nlinarith only [hNn_nn, hβ10]
          have hprod : 1 ≤ (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
            have := mul_le_mul hnb ha2 zero_le_one (by positivity); linarith only [this]
          linarith only [hprod]
        have h4' : (Nn.eval a + 2) * (2 * β * a) ≤ 2 * (Nn.eval a + 2) * (a + 1) ^ 2 * β := by
          have := mul_le_mul_of_nonneg_left h2' (mul_nonneg (by linarith only [hNn_nn] : 0 ≤ Nn.eval a + 2) hβ_pos.le)
          linarith only [this]
        have hpos : 0 ≤ (Nn.eval a + 2) * (a + 1) ^ 2 * β := by positivity
        linarith only [h1', h3', h4', hpos]
      have hfac := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (2 : ℝ) ^ ρ * (Nn.eval a + 1) ^ 2)
      have hfac2 : 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (32 * (Nn.eval a + 2) * (a + 1) ^ 2 * β) ≤
          2 ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β := by
        have hpos : 0 ≤ 2 ^ ρ * 32 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β := by positivity
        have := mul_le_mul_of_nonneg_left hCs1 hpos
        linarith only [this]
      linarith only [hfac, hfac2]
    exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_B_full
  have hQ2_strip : 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 / B ≤ 1 / 32 := by
    have hnum : 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 ≤ Q2.eval a * β := by
      rw [hQ2_eval a]
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have h1 : 1 + Cstrip * a ≤ (Cstrip + 1) * (a + 1) := by nlinarith only [ha1, hCstrip_pos]
      have hsq1 : (1 + Cstrip * a) ^ 2 ≤ (Cstrip + 1) ^ 2 * (a + 1) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) h1 2
        linarith only [this, show ((Cstrip + 1) * (a + 1)) ^ 2 = (Cstrip + 1) ^ 2 * (a + 1) ^ 2 by ring]
      have hsqN : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
      have hprod : Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 ≤
          (Nn.eval a + 1) ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2) :=
        mul_le_mul hsqN hsq1 (by positivity) (by positivity)
      have hfac32 : (1 : ℝ) ≤ 32 * (Nn.eval a + 2) * β := by nlinarith only [hNn_nn, hβ10]
      have hpos : 0 ≤ 2 ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) := by positivity
      have h32 := mul_le_mul_of_nonneg_left hfac32 hpos
      have hm := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
      linarith only [hm, h32, show (2 : ℝ) ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 = (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2) by ring,
        show (2 : ℝ) ^ ρ * ((Nn.eval a + 1) ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2)) = (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) by ring,
        show (2 : ℝ) ^ ρ * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * (a + 1) ^ 2) * (32 * (Nn.eval a + 2) * β) =
          (2 : ℝ) ^ ρ * 32 * (Cstrip + 1) ^ 2 * ((Nn.eval a + 1) ^ 2 * ((Nn.eval a + 2) * (a + 1) ^ 2)) * β by ring]
    exact (div_le_div_of_nonneg_right hnum hB_pos.le).trans hQ2_B_full
  -- Interval endpoints: `1/2 ≤ ζ < 1 < bh ≤ 3/2` and `3 ≤ Xi`
  have hζ_bh : 1 / 2 ≤ ζ ∧ ζ < 1 ∧ 1 < bh ∧ bh ≤ 3 / 2 := by
    have h1 := hβcut β hβcut_s
    have hKc_pos : 0 < C.Kc := by linarith only [C.hKc]
    have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
    have hlogP_gt8 : 8 < Real.log P := by
      have h8 : Real.exp 8 < P := by
        have he3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith only [this]
        have hp : Real.exp 1 ^ 8 < (3 : ℝ) ^ 8 := pow_lt_pow_left₀ he3 (Real.exp_pos 1).le (by norm_num)
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith only [hp, hP8]
      have := Real.log_lt_log (Real.exp_pos 8) h8; rwa [Real.log_exp] at this
    have hlogP_kc : 2 / C.Kc + 2 / C.Kh + 2 ≤ Real.log P := by
      have h1 : Real.exp (2 / C.Kc + 2 / C.Kh + 2) ≤ P :=
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβR_s).trans hFs.2.2.2.2.1
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    have hζ1 : ζ < 1 := by
      unfold ζ cutPoint
      have hKc_log : 2 ≤ C.Kc * Real.log P := by
        have h1 : 2 / C.Kc ≤ Real.log P := by linarith only [hlogP_kc, div_pos two_pos hKh_pos]
        linarith only [(div_le_iff₀ hKc_pos).mp h1]
      have hnum : -C.Kc * Real.log P - innerC0 < 0 := by linarith only [hKc_log, innerC0_bounds.1]
      have := div_neg_of_neg_of_pos hnum hP_pos; linarith only [this]
    have hζlo : 1 / 2 ≤ ζ := by
      unfold ζ cutPoint
      have hnum : C.Kc * Real.log P + innerC0 ≤ |innerC0| + (C.Kc + C.Kh) * (3 * a) := by
        have hA : C.Kc * Real.log P ≤ C.Kc * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKc_pos.le
        have hB : 0 ≤ C.Kh * (3 * a) := by positivity
        linarith only [hA, hB, le_abs_self innerC0]
      have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
      have heq : (-C.Kc * Real.log P - innerC0) / P = -((C.Kc * Real.log P + innerC0) / P) := by ring
      rw [heq]; linarith only [hdiv]
    have hbh1 : 1 < bh := by
      unfold bh cutPoint
      have hKh2 : 2 < C.Kh := by linarith only [C.hKf, C.hKh]
      have hnum : 0 < C.Kh * Real.log P - innerC0 := by nlinarith only [hKh2, hlogP_gt8, innerC0_bounds.2]
      have := div_pos hnum hP_pos; linarith only [this]
    have hbhhi : bh ≤ 3 / 2 := by
      unfold bh cutPoint
      have hnum : C.Kh * Real.log P - innerC0 ≤ |innerC0| + (C.Kc + C.Kh) * (3 * a) := by
        have hA : C.Kh * Real.log P ≤ C.Kh * (3 * a) := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
        have hB : 0 ≤ C.Kc * (3 * a) := by positivity
        linarith only [hA, hB, neg_le_abs innerC0]
      have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
      linarith only [hdiv]
    exact ⟨hζlo, hζ1, hbh1, hbhhi⟩
  have hXi_ge4 : 4 ≤ Xi := by
    have hBb := hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩
    unfold Xi ChartState.Xi ChartState.lam
    have hXi_eq : C.R / Real.exp ((calW β - B) / 2 + y.h s) =
        Real.exp ((B - calW β) / 2 - y.h s + Real.log C.R) := by
      conv_rhs => rw [Real.exp_add, Real.exp_log hR0]
      rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]; congr 2; ring
    change 4 ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s)
    rw [hXi_eq]
    have hlogR : -|Real.log (3 * C.R)| - 2 ≤ Real.log C.R := by
      have h1 : Real.log (3 * C.R) = Real.log 3 + Real.log C.R := Real.log_mul (by norm_num) hR0.ne'
      have hlog3 : Real.log 3 ≤ 2 := by
        have h3e : (3 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
        have := Real.log_le_log (by norm_num) h3e; rwa [Real.log_exp] at this
      linarith only [neg_abs_le (Real.log (3 * C.R)), h1, hlog3]
    have hexp4 : 4 ≤ Real.exp (4 : ℝ) := by have := Real.add_one_le_exp (4 : ℝ); linarith only [this]
    have hBsub : calW β + (2 * |Real.log (3 * C.R)| + 20) ≤ B := hBb.2.2.1
    exact hexp4.trans (Real.exp_le_exp.mpr (by linarith only [hBsub, hlogR, (abs_le.mp hh_abs).2, abs_nonneg (Real.log (3 * C.R))]))
  -- Extract `(N1)–(N5)`, thermal shapes, and depth facts
  obtain ⟨⟨_, hN1⟩, hN2, hN3, _, hN5⟩ := (hH2 s hs_cc).1
  have hTcap := (hH2 s hs_cc).2.1
  obtain ⟨hD_bdd, hD_nn, hD_wf, hD_calW, hD_cold, hD_hot⟩ := hD ν hν β hβD_s
  obtain ⟨_, hcold_sh, hhot_sh⟩ := hT_shape β hβT_s ν hν
  -- **Region 1 (`[0, ζ]`): `|hs_fn x| ≤ 3000 * a^2 * P ^ (-1/4)`**
  have hR1 : ∀ x ∈ Icc (0 : ℝ) ζ, |hs_fn x| ≤ 3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
    intro x hx
    by_cases hχ0 : χ (ys.lam ρ * x) = 0
    · dsimp only [hs_fn]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, abs_zero]; positivity
    -- Bound `|u x| ≤ 5 * a^2 * Nn(a) * P * Δ ≤ 5 * a^2 * P` via MVT on `[x, ζ]`
    have hu_bd : |u x| ≤ 5 * a ^ 2 * P := by
      have huζ : |u ζ| ≤ Nn.eval a * Δ := by
        have h1 : |u ζ| + |v ζ| ≤ Nn.eval a * Δ := (hN2 ζ ⟨le_rfl, hζ_bh.2.1.le.trans hζ_bh.2.2.1.le⟩).1
        linarith only [h1, abs_nonneg (v ζ)]
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · have h1 : (1 : ℝ) ≤ 5 * a ^ 2 * P := by nlinarith only [ha1, hP1]
        linarith only [huζ, hNnΔ, h1]
      · have hu_diff : ∀ t ∈ Ioo x ζ, HasDerivAt u (deriv u t) t := fun t ht => by
          have ht0 : 0 < t := lt_of_le_of_lt hx.1 ht.1
          have hd1 : DifferentiableAt ℝ (fun z => ys.q * ν * F (y.τ s) (ys.lam ρ * z)) t :=
            ((hF_c2.differentiable (by simp) (ys.lam ρ * t)).comp t
              ((differentiableAt_const _).mul differentiableAt_id)).const_mul _
          have hd2 : DifferentiableAt ℝ f t := by
            have hev : f =ᶠ[𝓝 t] ProfileC1.refF canonK canonK' ν β :=
              Filter.eventually_of_mem (Ioi_mem_nhds ht0) fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)
            exact ((hprofF_c.differentiableOn (by simp) t ht0.le).differentiableAt (Ici_mem_nhds ht0)).congr_of_eventuallyEq hev
          exact (hd1.sub hd2).hasDerivAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) hx_lt
          (hu_cont.mono fun z hz => hx.1.trans hz.1) hu_diff
        have hc_cc : c ∈ Icc (0 : ℝ) ζ := ⟨hx.1.trans hc.1.le, hc.2.le⟩
        have hN1c : gwNu a ν c * |deriv u c| ≤ Nn.eval a * μ * P * Δ := (hN1 c hc_cc).2.2.1
        have hgw_lo : Real.exp (-(a / (2 * ν))) ≤ gwNu a ν c := by
          unfold gwNu; apply Real.exp_le_exp.mpr
          have hc2 : c ^ 2 ≤ 1 := by nlinarith only [hc_cc.1, hc_cc.2, hζ_bh.2.1]
          have h1 : a * c ^ 2 / (2 * ν) ≤ a / (2 * ν) := by
            rw [div_le_div_iff_of_pos_right (by linarith only [hν1])]; nlinarith only [ha_pos, hc2]
          have heq : a / ν * c ^ 2 / 2 = a * c ^ 2 / (2 * ν) := by ring
          linarith only [h1, heq]
        have hμ_exp : μ * Real.exp (a / (2 * ν)) ≤ 4 * a ^ 2 := by
          have h1 := (hμ_as β hβμ_s).2
          have hsqrt : √(2 * a / (Real.pi * ν)) ≤ 2 * a := by
            have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
            have hq : 2 * a / (Real.pi * ν) ≤ (2 * a) ^ 2 := by
              rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1, hden]
            exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by linarith only [ha_pos]))
          have h1' : μ ≤ 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by
            calc μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := h1
              _ ≤ 2 * (a * (2 * a) * Real.exp (-(a / (2 * ν)))) := by gcongr
              _ = 4 * a ^ 2 * Real.exp (-(a / (2 * ν))) := by ring
          have hex : Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν)) = 1 := by rw [← Real.exp_add]; simp
          calc μ * Real.exp (a / (2 * ν))
              ≤ (4 * a ^ 2 * Real.exp (-(a / (2 * ν)))) * Real.exp (a / (2 * ν)) :=
                mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
            _ = 4 * a ^ 2 * (Real.exp (-(a / (2 * ν))) * Real.exp (a / (2 * ν))) := by ring
            _ = 4 * a ^ 2 := by rw [hex, mul_one]
        have hdu_c : |deriv u c| ≤ 4 * a ^ 2 * Nn.eval a * P * Δ := by
          have h1 : |deriv u c| ≤ Nn.eval a * μ * P * Δ / gwNu a ν c :=
            (le_div_iff₀' (Real.exp_pos _)).mpr hN1c
          have h2 : (gwNu a ν c)⁻¹ ≤ Real.exp (a / (2 * ν)) := by
            have := inv_anti₀ (Real.exp_pos _) hgw_lo; rwa [← Real.exp_neg, neg_neg] at this
          have hμ_nn : 0 ≤ μ := hFs.2.2.2.2.2.2.2.1.le
          calc |deriv u c| ≤ Nn.eval a * μ * P * Δ * (gwNu a ν c)⁻¹ := by rw [← div_eq_mul_inv]; exact h1
            _ ≤ Nn.eval a * μ * P * Δ * Real.exp (a / (2 * ν)) :=
                mul_le_mul_of_nonneg_left h2 (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = (Nn.eval a * P * Δ) * (μ * Real.exp (a / (2 * ν))) := by ring
            _ ≤ (Nn.eval a * P * Δ) * (4 * a ^ 2) :=
                mul_le_mul_of_nonneg_left hμ_exp (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = 4 * a ^ 2 * Nn.eval a * P * Δ := by ring
        have hsub : |u x - u ζ| ≤ 4 * a ^ 2 * P := by
          have heq : u ζ - u x = deriv u c * (ζ - x) := by
            have hne : ζ - x ≠ 0 := (sub_pos.mpr hx_lt).ne'
            field_simp [hne] at hslope; linarith only [hslope]
          have hlen : ζ - x ≤ 1 := by linarith only [hx.1, hζ_bh.2.1]
          calc |u x - u ζ| = |u ζ - u x| := abs_sub_comm _ _
            _ = |deriv u c| * (ζ - x) := by rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hx_lt)]
            _ ≤ (4 * a ^ 2 * Nn.eval a * P * Δ) * 1 :=
                mul_le_mul hdu_c hlen (sub_pos.mpr hx_lt).le (by have := Nn.eval_nonneg ha_pos.le; positivity)
            _ = 4 * a ^ 2 * P * (Nn.eval a * Δ) := by ring
            _ ≤ 4 * a ^ 2 * P * 1 := mul_le_mul_of_nonneg_left (by linarith only [hNnΔ]) (by positivity)
            _ = 4 * a ^ 2 * P := mul_one _
        have htri : |u x| ≤ |u x - u ζ| + |u ζ| := by have := abs_add_le (u x - u ζ) (u ζ); simpa using this
        have h1 : 1 ≤ a ^ 2 * P := by nlinarith only [ha1, hP1]
        linarith only [htri, hsub, huζ, hNnΔ, h1]
    have hf_bd : 0 < f x ∧ f x ≤ 4 * P := by
      obtain ⟨hf0, hfle⟩ := (hF_up ν hν β hβFu_s).1 x hx.1
      refine ⟨hf0, ?_⟩
      have h1x : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (1 + x) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by linarith only [hx.1]) (by linarith only [hx.2, hζ_bh.2.1]) (by norm_num)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have hβP : β ≤ P := hFs.2.2.2.2.1
      calc f x ≤ 2 * β * (1 + x) ^ (1 / 4 : ℝ) := hfle
        _ ≤ 2 * β * 2 := mul_le_mul_of_nonneg_left h1x (by positivity)
        _ ≤ 4 * P := by linarith only [hβP]
    obtain ⟨hv_bd, hd_le_P, _, hE_S0⟩ := hN1 x hx
    change |v x| ≤ Nn.eval a * Δ * (1 + d x) at hv_bd
    change d x ≤ Nn.eval a * P at hd_le_P
    change E x ≤ P ^ (-S0) at hE_S0
    have hd_nn : 0 ≤ d x := hD_nn x hx.1
    have hE_P4 : E x ≤ P ^ (-4 : ℝ) := hE_S0.trans (Real.rpow_le_rpow_of_exponent_le hP1 (by linarith only [hS0]))
    have hE_d : E x ≤ Real.exp 10 * P ^ 2 * Real.exp (-d x) := by
      have h1 : profW ν β x = wf - d x := by dsimp only [d]; ring
      have h2 : wf ≤ 2 * Real.log P + 10 := by linarith only [(abs_le.mp hD_wf).2]
      have h3 : Real.exp (2 * Real.log P + 10) = Real.exp 10 * P ^ 2 := by
        rw [Real.exp_add, mul_comm (2 : ℝ), Real.exp_mul, Real.exp_log hP_pos, Real.rpow_two]; ring
      change Real.exp (profW ν β x) ≤ _
      rw [h1, sub_eq_add_neg, Real.exp_add, ← h3]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le
    have hsqrtE : √(E x) ≤ 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by
      have hE_pos : 0 < E x := Real.exp_pos _
      have hsplit : √(E x) = (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hE_pos]; congr 1; norm_num
      have h1 : (E x) ^ (3 / 8 : ℝ) ≤ P ^ (-(3 / 2 : ℝ)) := by
        calc (E x) ^ (3 / 8 : ℝ) ≤ (P ^ (-4 : ℝ)) ^ (3 / 8 : ℝ) :=
              Real.rpow_le_rpow hE_pos.le hE_P4 (by norm_num)
          _ = P ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_mul hP_pos.le]; congr 1; norm_num
      have h2 : (E x) ^ (1 / 8 : ℝ) ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
        have he10 : (Real.exp 10) ^ (1 / 8 : ℝ) ≤ 4 := by
          rw [← Real.exp_mul]
          have h1' : (10 : ℝ) * (1 / 8) ≤ 5 / 4 := by norm_num
          have h2' : Real.exp (5 / 4 : ℝ) ≤ 4 := by
            have h3 := Real.add_one_le_exp (-(5 / 4 : ℝ))
            have h4 : Real.exp (1 : ℝ) ≤ 3 := by have := Real.exp_one_lt_d9; linarith only [this]
            have h5 : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
              have := Real.add_one_le_exp (-(1 / 4 : ℝ))
              have hm : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
              nlinarith only [this, hm, Real.exp_pos (1 / 4 : ℝ)]
            rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.exp_add]
            nlinarith only [h4, h5, Real.exp_pos (1 : ℝ), Real.exp_pos (1 / 4 : ℝ)]
          exact (Real.exp_le_exp.mpr h1').trans h2'
        calc (E x) ^ (1 / 8 : ℝ) ≤ (Real.exp 10 * P ^ 2 * Real.exp (-d x)) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow hE_pos.le hE_d (by norm_num)
          _ = (Real.exp 10) ^ (1 / 8 : ℝ) * (P ^ 2) ^ (1 / 8 : ℝ) * (Real.exp (-d x)) ^ (1 / 8 : ℝ) := by
              rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, Real.mul_rpow (Real.exp_pos _).le (sq_nonneg P)]
          _ ≤ 4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8)) := by
              have hp2 : (P ^ 2) ^ (1 / 8 : ℝ) = P ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast P 2, ← Real.rpow_mul hP_pos.le]; congr 1; norm_num
              have he2 : (Real.exp (-d x)) ^ (1 / 8 : ℝ) = Real.exp (-(d x / 8)) := by
                rw [← Real.exp_mul]; congr 1; ring
              rw [hp2, he2]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he10 (Real.rpow_nonneg hP_pos.le _)) (Real.exp_pos _).le
      rw [hsplit]
      calc (E x) ^ (3 / 8 : ℝ) * (E x) ^ (1 / 8 : ℝ)
          ≤ P ^ (-(3 / 2 : ℝ)) * (4 * P ^ (1 / 4 : ℝ) * Real.exp (-(d x / 8))) :=
            mul_le_mul h1 h2 (Real.rpow_nonneg hE_pos.le _) (Real.rpow_nonneg hP_pos.le _)
        _ = 4 * (P ^ (-(3 / 2 : ℝ)) * P ^ (1 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by ring
        _ = 4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8)) := by rw [← Real.rpow_add hP_pos]; congr 2; norm_num
    -- Bound `v x + lawQB ρ B (yh x + v x) ≤ (1/16) * (1 + d x)`
    have hN5x := hN5.2.2 x ⟨hx.1, hx.2.trans (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le)⟩ hχ0
    change |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B at hN5x
    have hyhv_B : |ys.yh ν x + v x| / B ≤ 1 := by
      have h1 : Nn.eval a * (1 + d x) ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) := by
        have hNn_nn := Nn.eval_nonneg ha_pos.le
        have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
        have hA : Nn.eval a ≤ 2 ^ ρ * (Nn.eval a + 1) ^ 2 := by nlinarith only [h2ρ, hNn_nn]
        have hB : 1 + d x ≤ 1 + Nn.eval a * P + P + 20 := by linarith only [hd_le_P, hP_pos]
        exact mul_le_mul hA hB (by linarith only [hd_nn]) (by positivity)
      exact hN5x.trans ((div_le_div_of_nonneg_right h1 hB_pos.le).trans (by linarith only [hQ2_B]))
    have hQB_bd : lawQB ρ B (ys.yh ν x + v x) ≤ (1 / 32 : ℝ) * (1 + d x) := by
      have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
      have h2 : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) := (div_le_div_iff_of_pos_right hB_pos).mp hN5x
      have h3 : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + d x)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have h4 : (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B ≤ (1 / 32 : ℝ) * (1 + d x) := by
        have hA : (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 ≤
            (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20)) * (1 + d x) := by
          have hNn_nn := Nn.eval_nonneg ha_pos.le
          have hN2 : Nn.eval a ^ 2 ≤ (Nn.eval a + 1) ^ 2 := by nlinarith only [hNn_nn]
          have hd2 : 1 + d x ≤ 1 + Nn.eval a * P + P + 20 := by linarith only [hd_le_P, hP_pos]
          have hprod : Nn.eval a ^ 2 * (1 + d x) ≤ (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) :=
            mul_le_mul hN2 hd2 (by linarith only [hd_nn]) (by positivity)
          have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hprod (by linarith only [hd_nn] : 0 ≤ 1 + d x)) (by positivity : (0 : ℝ) ≤ 2 ^ ρ)
          linarith only [this, show (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 = (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * (1 + d x) * (1 + d x)) by ring,
            show (2 : ℝ) ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) * (1 + d x) = (2 : ℝ) ^ ρ * ((Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) * (1 + d x)) by ring]
        calc (2 : ℝ) ^ ρ * (Nn.eval a * (1 + d x)) ^ 2 / B
            ≤ (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20)) * (1 + d x) / B :=
              div_le_div_of_nonneg_right hA hB_pos.le
          _ = (2 ^ ρ * (Nn.eval a + 1) ^ 2 * (1 + Nn.eval a * P + P + 20) / B) * (1 + d x) := by ring
          _ ≤ (1 / 32 : ℝ) * (1 + d x) := mul_le_mul_of_nonneg_right hQ2_B (by linarith only [hd_nn])
      exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hB_pos.le).trans h4)
    have hv_small : |v x| ≤ (1 / 32 : ℝ) * (1 + d x) :=
      hv_bd.trans (mul_le_mul_of_nonneg_right hNnΔ (by linarith only [hd_nn]))
    have hexp_comb : Real.exp (-(d x / 8)) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 2 := by
      rw [← Real.exp_add]
      have hle : -(d x / 8) + (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 1 / 16 := by
        linarith only [(abs_le.mp hv_small).2, hQB_bd, hd_nn]
      have he16 : Real.exp (1 / 16 : ℝ) ≤ 2 := by
        have := Real.add_one_le_exp (-(1 / 16 : ℝ))
        have hm : Real.exp (1 / 16 : ℝ) * Real.exp (-(1 / 16 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith only [this, hm, Real.exp_pos (1 / 16 : ℝ)]
      exact (Real.exp_le_exp.mpr hle).trans he16
    have hd_exp : (1 + d x) * Real.exp (-(d x / 8)) ≤ 10 := by
      have h1 : 1 + d x / 8 ≤ Real.exp (d x / 8) := by linarith only [Real.add_one_le_exp (d x / 8)]
      have hm : Real.exp (d x / 8) * Real.exp (-(d x / 8)) = 1 := by rw [← Real.exp_add]; simp
      have h2 : 1 + d x ≤ 8 * (1 + d x / 8) := by linarith only [hd_nn]
      have h3 : (1 + d x) * Real.exp (-(d x / 8)) ≤ 8 * (Real.exp (d x / 8) * Real.exp (-(d x / 8))) := by
        have := mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
          (Real.exp_pos (-(d x / 8))).le
        linarith only [this]
      rw [hm, mul_one] at h3; linarith only [h3]
    have hP54_eq : P * P ^ (-(5 / 4 : ℝ)) = P ^ (-(1 / 4 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one P]
      rw [← Real.rpow_add hP_pos]; congr 1; norm_num
    have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
      obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
    dsimp only [hs_fn]; unfold burnDensity
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hinner : √(E x) * |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
        3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
      have htri : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
          (|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + |f x| + |u x| + |f x| * |v x| := by
        have h1 : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x| ≤
            |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))| + |f x| + |u x| + |f x * v x| :=
          (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)) le_rfl)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right (abs_add_le (f x) (u x))
          (Real.exp_pos (v x + lawQB ρ B (ys.yh ν x + v x))).le
        linarith only [h1, h2]
      have hfu : |f x| + |u x| ≤ 9 * a ^ 2 * P := by
        rw [abs_of_pos hf_bd.1]
        have ha2 : 1 ≤ a ^ 2 := by nlinarith only [ha1]
        have : 4 * P ≤ 4 * a ^ 2 * P := by nlinarith only [ha2, hP_pos]
        linarith only [hf_bd.2, hu_bd, this]
      have ht1 : √(E x) * ((|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) ≤
          72 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        calc √(E x) * ((|f x| + |u x|) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)))
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8))) * ((9 * a ^ 2 * P) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) := by gcongr
          _ = 36 * a ^ 2 * (P * P ^ (-(5 / 4 : ℝ))) * (Real.exp (-(d x / 8)) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) := by ring
          _ ≤ 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) * 2 := by rw [hP54_eq]; gcongr
          _ = 72 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by ring
      have ht2 : √(E x) * (|f x| + |u x|) ≤ 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        have he1 : Real.exp (-(d x / 8)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hd_nn])
        calc √(E x) * (|f x| + |u x|)
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * 1) * (9 * a ^ 2 * P) := by
              have hsq' : √(E x) ≤ 4 * P ^ (-(5 / 4 : ℝ)) * 1 := hsqrtE.trans (mul_le_mul_of_nonneg_left he1 (by positivity))
              exact mul_le_mul hsq' hfu (by positivity) (by positivity)
          _ = 36 * a ^ 2 * (P * P ^ (-(5 / 4 : ℝ))) := by ring
          _ = 36 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by rw [hP54_eq]
      have ht3 : √(E x) * (|f x| * |v x|) ≤ 160 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
        have hfv : |f x| * |v x| ≤ 4 * P * ((1 / 32 : ℝ) * (1 + d x)) := by
          rw [abs_of_pos hf_bd.1]; exact mul_le_mul hf_bd.2 hv_small (abs_nonneg _) (by positivity)
        calc √(E x) * (|f x| * |v x|)
            ≤ (4 * P ^ (-(5 / 4 : ℝ)) * Real.exp (-(d x / 8))) * (4 * P * ((1 / 32 : ℝ) * (1 + d x))) := by gcongr
          _ = (1 / 2 : ℝ) * (P * P ^ (-(5 / 4 : ℝ))) * ((1 + d x) * Real.exp (-(d x / 8))) := by ring
          _ ≤ (1 / 2 : ℝ) * P ^ (-(1 / 4 : ℝ)) * 10 := by rw [hP54_eq]; gcongr
          _ ≤ 160 * a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by
              have h1 : (5 : ℝ) ≤ 160 * a ^ 2 := by nlinarith only [ha1]
              have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hP_pos.le (-(1 / 4 : ℝ)))
              linarith only [h2]
      have hmul := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg (E x))
      have hpos : 0 ≤ a ^ 2 * P ^ (-(1 / 4 : ℝ)) := by positivity
      linarith only [hmul, ht1, ht2, ht3, hpos]
    rw [mul_assoc]
    exact (mul_le_mul hχ1 hinner (by positivity) zero_le_one).trans_eq (one_mul _)
  -- **Region 2 (`[ζ, bh]`): `∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ ... * (Δ + B⁻¹)^2`**
  have hexp_lip : ∀ w : ℝ, |w| ≤ 2 → |Real.exp w - 1| ≤ 8 * |w| := fun w hw => by
    have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have := Real.exp_one_lt_d9; nlinarith only [this, Real.exp_pos 1]
    rcases lt_trichotomy w 0 with hlt | rfl | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt
        Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
      rw [Real.exp_zero, zero_sub] at hslope
      have hne : -w ≠ 0 := (neg_pos.mpr hlt).ne'
      have heq : 1 - Real.exp w = Real.exp c * (-w) := by field_simp [hlt.ne] at hslope; linarith only [hslope]
      rw [abs_sub_comm, heq, abs_mul, abs_of_pos (Real.exp_pos c), abs_neg, abs_of_neg hlt]
      have hce : Real.exp c ≤ 8 := (Real.exp_le_exp.mpr (hc.2.le.trans (by norm_num : (0 : ℝ) ≤ 2))).trans he2
      nlinarith only [hce, hlt]
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hgt
        Real.continuous_exp.continuousOn fun t _ => Real.hasDerivAt_exp t
      rw [Real.exp_zero, sub_zero] at hslope
      have heq : Real.exp w - 1 = Real.exp c * w := by field_simp [hgt.ne'] at hslope; linarith only [hslope]
      rw [heq, abs_mul, abs_of_pos (Real.exp_pos c), abs_of_pos hgt]
      have hce : Real.exp c ≤ 8 := (Real.exp_le_exp.mpr (hc.2.le.trans (abs_le.mp hw).2)).trans he2
      nlinarith only [hce, hgt]
  set M_R2 : ℝ := 100 * (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1)
  have hM_R2_pos : 0 < M_R2 := by dsimp only [M_R2]; have := Nn.eval_nonneg ha_pos.le; positivity
  have hR2_int : (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) ≤
      C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by
    have hpt : ∀ x ∈ Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ (Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by
      intro x hx
      by_cases hχ0 : χ (ys.lam ρ * x) = 0
      · dsimp only [hs_fn]; unfold burnDensity; rw [hχ0, zero_mul, zero_mul, zero_pow two_ne_zero, zero_mul]
        have := Nn.eval_nonneg ha_pos.le; positivity
      obtain ⟨huv, hgw, hEx, hfx⟩ := hN2 x hx
      change |u x| + |v x| ≤ Nn.eval a * Δ at huv
      change gw a x ≤ Nn.eval a / P at hgw
      change E x ≤ Nn.eval a * P ^ 2 at hEx
      change f x ≤ Nn.eval a at hfx
      have hx0 : 0 ≤ x := by linarith only [hζ_bh.1, hx.1]
      have hf_nn : 0 ≤ f x := ((hF_up ν hν β hβFu_s).1 x hx0).1.le
      have hu_le : |u x| ≤ Nn.eval a * Δ := by linarith only [huv, abs_nonneg (v x)]
      have hv_le : |v x| ≤ Nn.eval a * Δ := by linarith only [huv, abs_nonneg (u x)]
      have hu1 : |u x| ≤ 1 / 32 := hu_le.trans hNnΔ
      have hv1 : |v x| ≤ 1 / 32 := hv_le.trans hNnΔ
      -- Sharp strip depth bound `d x ≤ Cstrip * a` on `Icc ζ bh`
      have hd_strip : d x ≤ Cstrip * a := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have hlow := (hcold_sh x ⟨hx0, hx1⟩).1
          have hEeq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
            unfold E profEvalE profW; rw [abs_of_nonneg hx0]
          rw [← hEeq] at hlow
          have hlog_lo : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) ≤ profW ν β x := by
            rw [Real.log_le_iff_le_exp (by positivity)]; exact hlow
          have hlog_exp : Real.log (P ^ 2 * Real.exp (-depth a 1 x) / 10 ^ 4) =
              2 * Real.log P - depth a 1 x - Real.log (10 ^ 4 : ℝ) := by
            rw [Real.log_div (by positivity) (by positivity),
              Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]; push_cast; ring
          have hd_up : depth a 1 x ≤ P * (1 - x) := by
            have h := depth_le_of_le_one ha_pos.le hx0 hx1 le_rfl
            rwa [Wd_one ha_pos] at h
          have h1mx : P * (1 - x) ≤ C.Kc * Real.log P + |innerC0| := by
            have h1 : 1 - x ≤ 1 - ζ := by linarith only [hx.1]
            have h2 : P * (1 - ζ) = C.Kc * Real.log P + innerC0 := by
              unfold ζ cutPoint; field_simp [hP_pos.ne']; ring
            have h3 := mul_le_mul_of_nonneg_left h1 hP_pos.le
            linarith only [h3, h2, le_abs_self innerC0]
          have hlog10 : Real.log (10 ^ 4 : ℝ) ≤ 10 := by
            rw [Real.log_le_iff_le_exp (by positivity)]
            have he27 : (27 : ℝ) / 10 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
            have hpow : ((27 : ℝ) / 10) ^ 10 ≤ Real.exp 10 := by
              have h1 := pow_le_pow_left₀ (by norm_num) he27 10
              rwa [Real.exp_one_pow, Nat.cast_ofNat] at h1
            norm_num at hpow ⊢; linarith only [hpow]
          have hKc3 : C.Kc * Real.log P ≤ 3 * C.Kc * a := by
            have := mul_le_mul_of_nonneg_left hlogP_le C.hKc.le; linarith only [this]
          have hrest : 20 + |innerC0| ≤ (26 + |innerC0|) * a := by nlinarith only [ha1, abs_nonneg innerC0]
          have hD_wf' : wf - 2 * Real.log P ≤ 10 := by
            have := (abs_le.mp hD_wf).2; change wf - 2 * Real.log P ≤ 10 at this; exact this
          rw [hlog_exp] at hlog_lo
          dsimp only [d, Cstrip]
          have hgoal : wf - profW ν β x ≤ 3 * C.Kc * a + (26 + |innerC0|) * a := by
            linarith only [hD_wf', hlog_lo, hd_up, h1mx, hlog10, hKc3, hrest]
          linarith only [hgoal,
            show (3 * C.Kc + 26 + |innerC0|) * a = 3 * C.Kc * a + (26 + |innerC0|) * a by ring]
        · have h1 := hD_hot x hx1.le
          have hlog1x : Real.log (1 + x) ≤ 2 := by
            have hle : 1 + x ≤ Real.exp 2 := by
              have := Real.add_one_le_exp (2 : ℝ); linarith only [this, hx.2, hζ_bh.2.2.2]
            have := Real.log_le_log (by linarith only [hx1]) hle; rwa [Real.log_exp] at this
          have h24 : (24 : ℝ) ≤ Cstrip * a := by
            dsimp only [Cstrip]; have : 0 ≤ 3 * C.Kc + |innerC0| := by linarith only [C.hKc, abs_nonneg innerC0]
            nlinarith only [ha1, this]
          dsimp only [d]; linarith only [(abs_le.mp hD_wf).2, (abs_le.mp h1).1, hlog1x, h24]
      have hN5x := hN5.2.2 x ⟨hx0, hx.2⟩ hχ0
      change |ys.yh ν x + v x| / B ≤ Nn.eval a * (1 + d x) / B at hN5x
      have hd_nn := hD_nn x hx0
      have hNn_nn := Nn.eval_nonneg ha_pos.le
      have hyhv_le : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + Cstrip * a) := by
        have h1 : |ys.yh ν x + v x| ≤ Nn.eval a * (1 + d x) := (div_le_div_iff_of_pos_right hB_pos).mp hN5x
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith only [hd_strip]) hNn_nn)
      have hyhv_B : |ys.yh ν x + v x| / B ≤ 1 := by
        have h1 : Nn.eval a * (1 + Cstrip * a) ≤ 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 + 1 := by
          have h2ρ : (1 : ℝ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
          have hpos : 0 ≤ Nn.eval a * (1 + Cstrip * a) := by positivity
          nlinarith only [h2ρ, hpos, sq_nonneg (Nn.eval a * (1 + Cstrip * a) - 1)]
        have hB1 : 1 / B ≤ 1 / 2 := by
          have h2le : 2 ≤ B := by
            have h1 := (hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩).1
            change 20 * β + (2 * |Real.log (3 * C.R)| + 20) ≤ B at h1
            linarith only [h1, hβ10, abs_nonneg (Real.log (3 * C.R))]
          rw [div_le_div_iff₀ hB_pos two_pos]; linarith only [h2le]
        calc |ys.yh ν x + v x| / B
            ≤ (Nn.eval a * (1 + Cstrip * a)) / B := div_le_div_of_nonneg_right hyhv_le hB_pos.le
          _ ≤ (2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 + 1) / B := div_le_div_of_nonneg_right h1 hB_pos.le
          _ = 2 ^ ρ * (Nn.eval a * (1 + Cstrip * a)) ^ 2 / B + 1 / B := add_div _ _ _
          _ ≤ 1 / 32 + 1 / 2 := add_le_add hQ2_strip hB1
          _ ≤ 1 := by norm_num
      have hQB_nn : 0 ≤ lawQB ρ B (ys.yh ν x + v x) := by
        have h := QB_nonneg (z := ys.yh ν x + v x) hB_pos hρR1 (by
          have h1 : |ys.yh ν x + v x| ≤ B := (div_le_one hB_pos).mp hyhv_B
          nlinarith only [(abs_le.mp h1).1, hρR1, hB_pos])
        rwa [Real.rpow_natCast] at h
      have hQB_bd : lawQB ρ B (ys.yh ν x + v x) ≤ C_qb * (Nn.eval a) ^ 2 * (a + 1) ^ 2 * B⁻¹ := by
        have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + Cstrip * a)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_le 2
        have h2 : 1 + Cstrip * a ≤ (Cstrip + 1) * (a + 1) := by nlinarith only [ha1, hCstrip_pos]
        have hsq2 : (1 + Cstrip * a) ^ 2 ≤ (Cstrip + 1) ^ 2 * (a + 1) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) h2 2
          linarith only [this, show ((Cstrip + 1) * (a + 1)) ^ 2 = (Cstrip + 1) ^ 2 * (a + 1) ^ 2 by ring]
        calc lawQB ρ B (ys.yh ν x + v x)
            ≤ (2 : ℝ) ^ ρ * (ys.yh ν x + v x) ^ 2 / B := h1
          _ ≤ (2 : ℝ) ^ ρ * (Nn.eval a ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2)) / B := by
              refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB_pos.le
              calc (ys.yh ν x + v x) ^ 2 ≤ Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 := by linarith only [hsq, show (Nn.eval a * (1 + Cstrip * a)) ^ 2 = Nn.eval a ^ 2 * (1 + Cstrip * a) ^ 2 by ring]
                _ ≤ Nn.eval a ^ 2 * ((Cstrip + 1) ^ 2 * (a + 1) ^ 2) := mul_le_mul_of_nonneg_left hsq2 (sq_nonneg _)
          _ = C_qb * (Nn.eval a) ^ 2 * (a + 1) ^ 2 * B⁻¹ := by dsimp only [C_qb]; rw [div_eq_mul_inv]; ring
      have hQB1 : lawQB ρ B (ys.yh ν x + v x) ≤ 1 := by
        have h1 := lawQB_le_sq_div hρ1 hB_pos hyhv_B
        have hsq : (ys.yh ν x + v x) ^ 2 ≤ (Nn.eval a * (1 + Cstrip * a)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyhv_le 2
        exact h1.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) hB_pos.le).trans
          (by linarith only [hQ2_strip]))
      have hhs_pt : |hs_fn x| ≤ M_R2 * P * (Δ + B⁻¹) := by
        have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
          obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
        have hsqE : √(E x) ≤ (Nn.eval a + 1) * P := by
          have hsqNn : √(Nn.eval a) ≤ Nn.eval a + 1 := by
            have := Real.sq_sqrt hNn_nn; nlinarith only [this, Real.sqrt_nonneg (Nn.eval a)]
          calc √(E x) ≤ √(Nn.eval a * P ^ 2) := Real.sqrt_le_sqrt hEx
            _ = √(Nn.eval a) * √(P ^ 2) := Real.sqrt_mul hNn_nn _
            _ = √(Nn.eval a) * P := by rw [Real.sqrt_sq hP_pos.le]
            _ ≤ (Nn.eval a + 1) * P := mul_le_mul_of_nonneg_right hsqNn hP_pos.le
        set w := v x + lawQB ρ B (ys.yh ν x + v x)
        have hw2 : |w| ≤ 2 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hQB_nn]; linarith only [hv1, hQB1])
        have hw_bd : |w| ≤ (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
          have h1 : |w| ≤ |v x| + lawQB ρ B (ys.yh ν x + v x) := by
            have := abs_add_le (v x) (lawQB ρ B (ys.yh ν x + v x)); rwa [abs_of_nonneg hQB_nn] at this
          have h2 : Nn.eval a * Δ ≤ (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * Δ :=
            mul_le_mul_of_nonneg_right (by linarith only [show 0 ≤ C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 by positivity]) hΔ_pos.le
          have h3 : C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 * B⁻¹ ≤
              (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * B⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith only [hNn_nn]) (inv_nonneg.mpr hB_pos.le)
          linarith only [h1, hv_le, hQB_bd, h2, h3]
        have halg : (f x + u x) * Real.exp w - f x - u x - f x * v x =
            f x * (Real.exp w - 1) - f x * v x + u x * (Real.exp w - 1) := by ring
        have hexp_w := hexp_lip w hw2
        have htri : |(f x + u x) * Real.exp w - f x - u x - f x * v x| ≤
            10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
          rw [halg]
          have h1 : |f x * (Real.exp w - 1) - f x * v x + u x * (Real.exp w - 1)| ≤
              |f x * (Real.exp w - 1)| + |f x * v x| + |u x * (Real.exp w - 1)| :=
            (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hf_nn] at h1
          have htA : f x * |Real.exp w - 1| ≤ 8 * Nn.eval a * |w| := by
            have := mul_le_mul hfx hexp_w (abs_nonneg _) hNn_nn; linarith only [this]
          have htB : f x * |v x| ≤ Nn.eval a * (Nn.eval a * Δ) := mul_le_mul hfx hv_le (abs_nonneg _) hNn_nn
          have htB' : Nn.eval a * (Nn.eval a * Δ) ≤
              (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
            have hA : Nn.eval a ≤ Nn.eval a + 1 := by linarith only []
            have hB : Nn.eval a ≤ Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 := by
              have h0 : 0 ≤ C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 := by positivity
              linarith only [h0]
            have hC : Δ ≤ Δ + B⁻¹ := by linarith only [inv_pos.mpr hB_pos]
            have hAB := mul_le_mul hA hB hNn_nn (by positivity)
            exact (mul_le_mul hAB hC hΔ_pos.le (by positivity)).trans_eq' (by ring)
          have htC : |u x| * |Real.exp w - 1| ≤ 8 * |w| := by
            have := mul_le_mul (by linarith only [hu1] : |u x| ≤ 1) hexp_w (abs_nonneg _) zero_le_one
            linarith only [this]
          have htAC : (8 * Nn.eval a + 8) * |w| ≤
              8 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by
            have := mul_le_mul_of_nonneg_left hw_bd (by positivity : 0 ≤ 8 * (Nn.eval a + 1))
            linarith only [this]
          have hpos : 0 ≤ (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹) := by positivity
          linarith only [h1, htA, htB, htB', htC, htAC, hpos]
        dsimp only [hs_fn]; unfold burnDensity
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hcoef : (Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) ≤ M_R2 := by
          dsimp only [M_R2]
          have h1 : Nn.eval a + 1 ≤ Nn.eval a + 4 := by linarith only []
          have h2 : Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2 ≤
              (Nn.eval a + 4) ^ 2 * (C_qb * (a + 1) ^ 2 + 1) := by
            have hA : Nn.eval a ≤ (Nn.eval a + 4) ^ 2 := by nlinarith only [hNn_nn]
            have hB : Nn.eval a ^ 2 ≤ (Nn.eval a + 4) ^ 2 := by nlinarith only [hNn_nn]
            have hC := mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ C_qb * (a + 1) ^ 2)
            linarith only [hA, hC]
          have hsq : (Nn.eval a + 1) ^ 2 ≤ (Nn.eval a + 4) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          have hp := mul_le_mul hsq h2 (by positivity) (by positivity)
          have hpos : 0 ≤ (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1) := by positivity
          linarith only [hp, hpos, show (Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) =
            10 * ((Nn.eval a + 1) ^ 2 * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2)) by ring,
            show (Nn.eval a + 4) ^ 2 * ((Nn.eval a + 4) ^ 2 * (C_qb * (a + 1) ^ 2 + 1)) = (Nn.eval a + 4) ^ 4 * (C_qb * (a + 1) ^ 2 + 1) by ring]
        have h1 : √(E x) * |(f x + u x) * Real.exp w - f x - u x - f x * v x| ≤ M_R2 * P * (Δ + B⁻¹) := by
          calc √(E x) * |(f x + u x) * Real.exp w - f x - u x - f x * v x|
              ≤ ((Nn.eval a + 1) * P) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2) * (Δ + B⁻¹)) :=
                mul_le_mul hsqE htri (abs_nonneg _) (by positivity)
            _ = ((Nn.eval a + 1) * (10 * (Nn.eval a + 1) * (Nn.eval a + C_qb * Nn.eval a ^ 2 * (a + 1) ^ 2))) * (P * (Δ + B⁻¹)) := by ring
            _ ≤ M_R2 * (P * (Δ + B⁻¹)) := mul_le_mul_of_nonneg_right hcoef (by positivity)
            _ = M_R2 * P * (Δ + B⁻¹) := by ring
        rw [mul_assoc]
        exact (mul_le_mul hχ1 h1 (by positivity) zero_le_one).trans_eq (one_mul _)
      have hsq : hs_fn x ^ 2 ≤ (M_R2 * P * (Δ + B⁻¹)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hhs_pt 2
      have hNn_le : Nn.eval a ≤ Nn.eval a + 4 := by linarith only []
      calc hs_fn x ^ 2 * gw a x
          ≤ (M_R2 * P * (Δ + B⁻¹)) ^ 2 * (Nn.eval a / P) :=
            mul_le_mul hsq hgw (gw_pos a x).le (by positivity)
        _ = Nn.eval a * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by field_simp [hP_pos.ne']
        _ ≤ (Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2 := by gcongr
    have hlen : bh - ζ ≤ 3 * (C.Kh + C.Kc + 1) * a / P := by
      have h1 : bh - ζ = (C.Kh + C.Kc) * Real.log P / P := by unfold bh ζ cutPoint; ring
      rw [h1]
      have hKcKh : 0 ≤ C.Kh + C.Kc := by linarith only [C.hKc, C.hKf, C.hKh]
      have hnum : (C.Kh + C.Kc) * Real.log P ≤ 3 * (C.Kh + C.Kc + 1) * a := by
        have hA := mul_le_mul_of_nonneg_left hlogP_le hKcKh; linarith only [hA, ha_pos]
      exact div_le_div_of_nonneg_right hnum hP_pos.le
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc ζ bh) :=
      (((hhs_cont.mono fun x hx => by show 0 ≤ x; linarith only [hζ_bh.1, hx.1]).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc
    have hmono := setIntegral_mono_on hint_lhs (integrableOn_const (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc hpt
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le)] at hmono
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    have hCst_ge : 3 * (C.Kh + C.Kc + 1) ≤ C_st := by dsimp only [C_st]; linarith only [C.hKc, C.hKf, C.hKh]
    calc ∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x
        ≤ (bh - ζ) * ((Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2) := hmono
      _ ≤ (3 * (C.Kh + C.Kc + 1) * a / P) * ((Nn.eval a + 4) * M_R2 ^ 2 * P * (Δ + B⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = 3 * (C.Kh + C.Kc + 1) * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by field_simp [hP_pos.ne']
      _ ≤ C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * (Δ + B⁻¹) ^ 2 := by gcongr
  -- **Region 3 (`[bh, 2 * Xi]`): `∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x ≤ ... / P^2`**
  have hR3_int : (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x) ≤
      384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := by
    have hpt : ∀ x ∈ Icc bh (2 * Xi),
        hs_fn x ^ 2 * gw a x ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x) := by
      intro x hx
      have hx1 : 1 ≤ x := hζ_bh.2.2.1.le.trans hx.1
      have hx_pos : 0 < x := by linarith only [hx1]
      have hx_nn : 0 ≤ x := hx_pos.le
      have hE_eq : E x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
        unfold E profEvalE profW; rw [abs_of_nonneg hx_nn]
      obtain ⟨hE_lo, hE_hi⟩ := hhot_sh x hx1
      rw [← hE_eq] at hE_lo hE_hi
      have hE_pos : 0 < E x := Real.exp_pos _
      -- Lower bound `-B ≤ ys.yh ν x` and upper bound `ys.yh ν x ≤ ρ * B`
      have hyh_ge : -B ≤ ys.yh ν x := by
        have h300R : 300 * C.R ≤ P := by
          have h1 : 300 * C.R + 2 ≤ β := le_trans (le_max_left _ _) hβR_s
          linarith only [h1, hFs.2.2.2.2.1]
        have h1x_le : 1 + x ≤ 3 * Xi := by linarith only [hx.2, hXi_ge4]
        have h1x_sq : (1 + x) ^ 2 ≤ 9 * Xi ^ 2 := by nlinarith only [h1x_le, hx_pos, hXi_ge4]
        have hratio : ys.lam ρ ^ 2 ≤ E x := by
          have hlam_eq : ys.lam ρ = C.R / Xi := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
          rw [hlam_eq, div_pow]
          have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
            rw [le_div_iff₀ (by positivity)]
            have := pow_le_pow_left₀ (by positivity) h300R 2
            linarith only [this, show (300 * C.R) ^ 2 = 9 * 10 ^ 4 * C.R ^ 2 by ring]
          calc C.R ^ 2 / Xi ^ 2
              ≤ (P ^ 2 / (9 * 10 ^ 4)) / Xi ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
            _ = P ^ 2 / (10 ^ 4 * (9 * Xi ^ 2)) := by ring
            _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) :=
                div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [h1x_sq])
            _ ≤ E x := hE_lo
        rw [ChartCtx.lam_sq_eq ys ρ, hys_β] at hratio
        dsimp only [E] at hratio
        unfold profEvalE at hratio
        have hlog := Real.exp_le_exp.mp hratio
        unfold ChartState.yh ChartState.Wh
        rw [hys_β]
        linarith only [hlog]
      have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
        have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
        rwa [Real.rpow_natCast] at h
      have hyh_le : ys.yh ν x ≤ (ρ : ℝ) * B := by
        have hE24 : E x ≤ 24 * P ^ 2 := hE_hi.trans (div_le_self (by positivity) (by nlinarith only [hx1]))
        have hw_le : profW ν β x ≤ 6 * a + 4 := by
          have hlog := Real.log_le_log hE_pos hE24
          change Real.log (Real.exp (profW ν β x)) ≤ Real.log (24 * P ^ 2) at hlog
          rw [Real.log_exp, Real.log_mul (by norm_num) (sq_pos_of_pos hP_pos).ne', Real.log_pow] at hlog
          have hlog24 : Real.log 24 ≤ 4 := by
            have h24 : (24 : ℝ) ≤ Real.exp 4 := by
              have h1 : (5 : ℝ) / 2 ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith only [this]
              have h4 := pow_le_pow_left₀ (by norm_num) h1 4
              rw [Real.exp_one_pow, Nat.cast_ofNat] at h4; norm_num at h4; linarith only [h4]
            have := Real.log_le_log (by norm_num) h24; rwa [Real.log_exp] at this
          push_cast at hlog; linarith only [hlog, hlog24, hlogP_le]
        have hWh_ge : -1 ≤ ys.Wh := by
          unfold ChartState.Wh calW
          have hlog1 : 1 ≤ Real.log β := by
            have he1 : Real.exp 1 ≤ β := by have := Real.exp_one_lt_d9; linarith only [this, hβ10]
            have := Real.log_le_log (Real.exp_pos 1) he1; rwa [Real.log_exp] at this
          have hll : 0 ≤ Real.log (Real.log β) := Real.log_nonneg hlog1
          change -1 ≤ (2 * Real.log β + 2 * Real.log (Real.log β)) + 2 * y.h s
          linarith only [hlog1, hll, (abs_le.mp hh_abs).1]
        have hBb := (hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩).1
        have hlog_le_β : Real.log β ≤ β := by linarith only [Real.log_le_sub_one_of_pos hβ_pos]
        have ha_le_3β : a ≤ 3 * β := by linarith only [hFs.2.1, hlog_le_β]
        have hB_big' : 6 * a + 5 ≤ (ρ : ℝ) * B := by
          have hB20 : 20 * β + 20 ≤ B := by
            change 20 * β + (2 * |Real.log (3 * C.R)| + 20) ≤ B at hBb
            linarith only [hBb, abs_nonneg (Real.log (3 * C.R))]
          have : 6 * a + 5 ≤ B := by linarith only [hB20, ha_le_3β, hβ10]
          nlinarith only [this, hρR1, ha_pos]
        unfold ChartState.yh; rw [hys_β]; linarith only [hw_le, hWh_ge, hB_big']
      -- Extract `(N3)` at `x`
      obtain ⟨hfu_nn, hfu_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x hx
      change -(Nn.eval a * δ * √(x / bh)) ≤ v x at hv_lo
      change v x ≤ 2 * δ at hv_hi
      set Fbar : ℝ := Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
        (E x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
      have hfu_eq : ys.fullFuel ν ρ F x = f x + u x := by
        dsimp only [f, u]; unfold ChartState.fullFuel ChartState.rawZu; rw [hys_β]; ring
      rw [hfu_eq] at hfu_nn hfu_le
      -- Exponential comparison `exp(v + QB(yh + v)) ≤ 3 * exp(QB(yh))`
      set Y := 1 + ys.yh ν x / ((ρ : ℝ) * B)
      have hY_pos : 0 < Y := by
        dsimp only [Y]
        have h1 : -(1 / (ρ : ℝ)) ≤ ys.yh ν x / ((ρ : ℝ) * B) := by
          rw [← neg_div, div_le_div_iff₀ hρ0 (mul_pos hρ0 hB_pos)]; nlinarith only [hyh_ge, hρ0]
        have h2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
        have h3 : 1 / (ρ : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hρ0 two_pos]; linarith only [h2]
        linarith only [h1, h3]
      set Xw := 1 + (ys.yh ν x + v x) / ((ρ : ℝ) * B)
      have hTh_pos : 0 < ys.Theta ρ := hctx.Theta_pos hρ hs_cc
      have hq_pos : 0 < ys.q := hctx.q_pos hs_cc
      have hqTh : ys.q * ys.Theta ρ = (ρ : ℝ) * B := Dyn.V.q_mul_Theta_eq hρ hβ_pos (hctx.K_pos s hs_cc)
      have hXw_eq : Xw = T (y.τ s) (ys.lam ρ * x) / ys.Theta ρ := by
        dsimp only [Xw]
        have hyhv : ys.yh ν x + v x = ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ) := by
          dsimp only [v]; unfold ChartState.yh ChartState.rawZv
          have hτ : ys.τ = y.τ s := rfl; rw [hτ]; ring
        rw [hyhv, ← hqTh]; field_simp [hq_pos.ne', hTh_pos.ne']; ring
      have hXw_nn : 0 ≤ Xw := by rw [hXw_eq]; exact div_nonneg (hTcap (ys.lam ρ * x)).1 hTh_pos.le
      have hXw_le : Xw ≤ Ccap2 :=
        ((hXw_eq.le).trans ((div_le_iff₀ hTh_pos).mpr (hTcap (ys.lam ρ * x)).2)).trans (le_max_right _ _)
      have hexp_cmp : Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) ≤ 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by
        have hdiff_id : v x + lawQB ρ B (ys.yh ν x + v x) = lawQB ρ B (ys.yh ν x) + B * (Xw ^ ρ - Y ^ ρ) := by
          unfold lawQB; dsimp only [Xw, Y]; ring
        rw [hdiff_id, Real.exp_add]
        have hBdiff : B * (Xw ^ ρ - Y ^ ρ) ≤ 1 := by
          rcases le_or_gt (v x) 0 with hv0 | hv0
          · have hXY : Xw ≤ Y := by
              dsimp only [Xw, Y]
              linarith only [div_le_div_of_nonneg_right (by linarith only [hv0] : ys.yh ν x + v x ≤ ys.yh ν x) (by positivity : 0 ≤ (ρ : ℝ) * B)]
            have hpow : Xw ^ ρ ≤ Y ^ ρ := pow_le_pow_left₀ hXw_nn hXY ρ
            have := mul_nonpos_of_nonneg_of_nonpos hB_pos.le (by linarith only [hpow] : Xw ^ ρ - Y ^ ρ ≤ 0)
            linarith only [this]
          · have hYX : Y ≤ Xw := by
              dsimp only [Xw, Y]
              linarith only [div_le_div_of_nonneg_right (by linarith only [hv0] : ys.yh ν x ≤ ys.yh ν x + v x) (by positivity : 0 ≤ (ρ : ℝ) * B)]
            have hmv := rpow_sub_rpow_le_mul hY_pos hYX hρR1
            rw [Real.rpow_natCast, Real.rpow_natCast] at hmv
            have hXmY : Xw - Y = v x / ((ρ : ℝ) * B) := by dsimp only [Xw, Y]; ring
            have hXrpow : Xw ^ ((ρ : ℝ) - 1) = Xw ^ (ρ - 1) := by
              rw [← Real.rpow_natCast, Nat.cast_sub hρ1, Nat.cast_one]
            rw [hXmY, hXrpow] at hmv
            have h1 : B * (Xw ^ ρ - Y ^ ρ) ≤ Xw ^ (ρ - 1) * v x := by
              calc B * (Xw ^ ρ - Y ^ ρ) ≤ B * ((ρ : ℝ) * Xw ^ (ρ - 1) * (v x / ((ρ : ℝ) * B))) :=
                    mul_le_mul_of_nonneg_left hmv hB_pos.le
                _ = Xw ^ (ρ - 1) * v x := by field_simp [hρ0.ne', hB_pos.ne']
            have h2 : Xw ^ (ρ - 1) * v x ≤ Ccap2 ^ (ρ - 1) * (2 * δ) :=
              mul_le_mul (pow_le_pow_left₀ hXw_nn hXw_le (ρ - 1)) hv_hi hv0.le (by positivity)
            linarith only [h1, h2, hCcap2_δ]
        have he1 : Real.exp (B * (Xw ^ ρ - Y ^ ρ)) ≤ 3 :=
          (Real.exp_le_exp.mpr hBdiff).trans (by have := Real.exp_one_lt_d9; linarith only [this])
        calc Real.exp (lawQB ρ B (ys.yh ν x)) * Real.exp (B * (Xw ^ ρ - Y ^ ρ))
            ≤ Real.exp (lawQB ρ B (ys.yh ν x)) * 3 := mul_le_mul_of_nonneg_left he1 (Real.exp_pos _).le
          _ = 3 * Real.exp (lawQB ρ B (ys.yh ν x)) := by ring
      have hEFbar : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar ≤ Cstar * a := by
        have hcancel : E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar =
            Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x) := by
          dsimp only [Fbar]; field_simp [hE_pos.ne', (Real.exp_pos _).ne']
        rw [hcancel]
        have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
        have hδ2 : δ ^ 2 ≤ 1 := by nlinarith only [hδ_nn, hδ_le1]
        have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [hJf6])
        have hbhx : √(bh / x) ≤ 1 := by
          rw [Real.sqrt_le_one]; exact (div_le_one hx_pos).mpr hx.1
        calc Cstar * a * δ ^ 2 * P ^ (-C.Jf) * √(bh / x)
            ≤ Cstar * a * 1 * 1 * 1 := by gcongr
          _ = Cstar * a := by ring
      have hEFbar0 : E x * Fbar ≤ Cstar * a := by
        have h1 : 1 ≤ Real.exp (lawQB ρ B (ys.yh ν x)) := Real.one_le_exp hQyh_nn
        calc E x * Fbar = E x * 1 * Fbar := by ring
          _ ≤ E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar := by
              have hFbar_nn : 0 ≤ Fbar := by dsimp only [Fbar]; positivity
              gcongr
          _ ≤ Cstar * a := hEFbar
      have hinv_sqE : (√(E x))⁻¹ ≤ 100 * (1 + x) / P := by
        have hlo : P / (100 * (1 + x)) ≤ √(E x) := by
          have heq : P / (100 * (1 + x)) = √(P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) := by
            rw [Real.sqrt_div (sq_nonneg P), Real.sqrt_sq hP_pos.le,
              show (10 : ℝ) ^ 4 * (1 + x) ^ 2 = (100 * (1 + x)) ^ 2 by ring,
              Real.sqrt_sq (by positivity)]
          rw [heq]; exact Real.sqrt_le_sqrt hE_lo
        have h1 := inv_anti₀ (by positivity : 0 < P / (100 * (1 + x))) hlo
        rwa [inv_div] at h1
      have hv_abs : |v x| ≤ (Nn.eval a + 2) * (1 + x) := by
        have hxbh : √(x / bh) ≤ 1 + x := by
          have h1 : x / bh ≤ x := div_le_self hx_nn hζ_bh.2.2.1.le
          have h2 : √x ≤ 1 + x := by have := Real.sq_sqrt hx_nn; nlinarith only [this, Real.sqrt_nonneg x]
          exact (Real.sqrt_le_sqrt h1).trans h2
        have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
        rw [abs_le]
        refine ⟨?_, ?_⟩
        · have h1 : Nn.eval a * δ * √(x / bh) ≤ Nn.eval a * 1 * (1 + x) := by
            have := Nn.eval_nonneg ha_pos.le; gcongr
          have h2 : 0 ≤ 2 * (1 + x) := by positivity
          linarith only [hv_lo, h1, h2]
        · have h1 : 2 * δ ≤ 2 * (1 + x) := by nlinarith only [hδ_le1, hx1]
          have h2 : 0 ≤ Nn.eval a * (1 + x) := mul_nonneg (Nn.eval_nonneg ha_pos.le) (by positivity)
          linarith only [hv_hi, h1, h2]
      have hf_nn : 0 ≤ f x := ((hF_up ν hν β hβFu_s).1 x hx_nn).1.le
      have hhs_pt : |hs_fn x| ≤ 600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
        have hχ1 : |χ (ys.lam ρ * x)| ≤ 1 := by
          obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x); rw [abs_of_nonneg h0]; exact h1
        have hsqE_pos : 0 < √(E x) := Real.sqrt_pos.mpr hE_pos
        have hsqE_mul : √(E x) = E x * (√(E x))⁻¹ := by
          have hsq := Real.mul_self_sqrt hE_pos.le
          field_simp [hsqE_pos.ne']; linarith only [hsq]
        change |χ (ys.lam ρ * x) * √(E x) *
            ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x)| ≤ _
        rw [abs_mul, abs_mul, abs_of_nonneg hsqE_pos.le]
        have halg : (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - f x - u x - f x * v x =
            (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x := by ring
        rw [halg]
        have htri : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
            (f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) + (f x + u x) + f x * |v x| := by
          have h1 : |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
              |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))| + |f x + u x| + |f x * v x| :=
            (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hfu_nn, abs_mul, abs_of_nonneg hf_nn] at h1
          exact h1
        have ht1 : √(E x) * ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x))) ≤
            300 * Cstar * a * (1 + x) / P := by
          calc √(E x) * ((f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)))
              ≤ √(E x) * (Fbar * (3 * Real.exp (lawQB ρ B (ys.yh ν x)))) := by
                have hFbar_nn : 0 ≤ Fbar := by dsimp only [Fbar]; positivity
                exact mul_le_mul_of_nonneg_left (mul_le_mul hfu_le hexp_cmp (Real.exp_pos _).le hFbar_nn) hsqE_pos.le
            _ = 3 * (E x * Real.exp (lawQB ρ B (ys.yh ν x)) * Fbar) * (√(E x))⁻¹ := by
                (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ 3 * (Cstar * a) * (100 * (1 + x) / P) := by gcongr
            _ = 300 * Cstar * a * (1 + x) / P := by ring
        have ht2 : √(E x) * (f x + u x) ≤ 100 * Cstar * a * (1 + x) / P := by
          calc √(E x) * (f x + u x)
              ≤ √(E x) * Fbar := mul_le_mul_of_nonneg_left hfu_le hsqE_pos.le
            _ = (E x * Fbar) * (√(E x))⁻¹ := by (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ (Cstar * a) * (100 * (1 + x) / P) := by gcongr
            _ = 100 * Cstar * a * (1 + x) / P := by ring
        have ht3 : √(E x) * (f x * |v x|) ≤ 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P := by
          calc √(E x) * (f x * |v x|)
              ≤ (√(E x) * Fbar) * ((Nn.eval a + 2) * (1 + x)) := by
                rw [← mul_assoc]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hf_le hsqE_pos.le) hv_abs (abs_nonneg _)
                  (by dsimp only [Fbar]; positivity)
            _ = ((E x * Fbar) * (√(E x))⁻¹) * ((Nn.eval a + 2) * (1 + x)) := by (conv_lhs => rw [hsqE_mul]); ring
            _ ≤ ((Cstar * a) * (100 * (1 + x) / P)) * ((Nn.eval a + 2) * (1 + x)) := by
                have := Nn.eval_nonneg ha_pos.le; gcongr
            _ = 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P := by ring
        have h1x_le : (1 + x) ≤ (1 + x) ^ 2 := by nlinarith only [hx1]
        have hmul := mul_le_mul_of_nonneg_left htri hsqE_pos.le
        have htot : √(E x) * |(f x + u x) * Real.exp (v x + lawQB ρ B (ys.yh ν x + v x)) - (f x + u x) - f x * v x| ≤
            600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
          have hA : 400 * Cstar * a * (1 + x) / P ≤ 400 * Cstar * a * (1 + x) ^ 2 / P := by gcongr
          have hB : 400 * Cstar * a * (1 + x) ^ 2 / P + 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P ≤
              600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by
            have hNn_nn := Nn.eval_nonneg ha_pos.le
            have hpos : 0 ≤ Cstar * a * (1 + x) ^ 2 / P := by positivity
            have hN : 400 + 100 * (Nn.eval a + 2) ≤ 600 * (Nn.eval a + 4) := by linarith only [hNn_nn]
            calc 400 * Cstar * a * (1 + x) ^ 2 / P + 100 * Cstar * a * (Nn.eval a + 2) * (1 + x) ^ 2 / P
                = (400 + 100 * (Nn.eval a + 2)) * (Cstar * a * (1 + x) ^ 2 / P) := by ring
              _ ≤ (600 * (Nn.eval a + 4)) * (Cstar * a * (1 + x) ^ 2 / P) := mul_le_mul_of_nonneg_right hN hpos
              _ = 600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P := by ring
          rw [mul_add, mul_add] at hmul
          have h300 : 300 * Cstar * a * (1 + x) / P + 100 * Cstar * a * (1 + x) / P =
              400 * Cstar * a * (1 + x) / P := by ring
          linarith only [hmul, ht1, ht2, ht3, h300, hA, hB]
        rw [mul_assoc]
        exact (mul_le_mul hχ1 htot (by positivity) zero_le_one).trans_eq (one_mul _)
      have hsq : hs_fn x ^ 2 ≤ (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4 := by
        rw [← sq_abs]
        calc |hs_fn x| ^ 2 ≤ (600 * Cstar * a * (Nn.eval a + 4) * (1 + x) ^ 2 / P) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hhs_pt 2
          _ = (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4 := by ring
      have h1x4_gw : (1 + x) ^ 4 * gw a x ≤ 384 * Real.exp (-x) := by
        have h1x2 : 1 + x ≤ 2 * x := by linarith only [hx1]
        have h1x4 : (1 + x) ^ 4 ≤ 16 * x ^ 4 := by
          have := pow_le_pow_left₀ (by positivity) h1x2 4
          linarith only [this, show (2 * x) ^ 4 = 16 * x ^ 4 by ring]
        have hx4_exp : x ^ 4 ≤ 24 * Real.exp x := by
          have hsum := Real.sum_le_exp_of_nonneg hx_nn 5
          simp [Finset.sum_range_succ, Nat.factorial] at hsum
          have : 0 ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
          linarith only [hsum, this]
        have hgw_le : gw a x ≤ Real.exp (-(2 * x)) := by
          unfold gw; apply Real.exp_le_exp.mpr
          have hx2 : x ≤ x ^ 2 := by nlinarith only [hx1]
          nlinarith only [ha5, hx2]
        have heq : Real.exp x * Real.exp (-(2 * x)) = Real.exp (-x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc (1 + x) ^ 4 * gw a x
            ≤ (16 * (24 * Real.exp x)) * Real.exp (-(2 * x)) :=
              mul_le_mul (h1x4.trans (mul_le_mul_of_nonneg_left hx4_exp (by norm_num))) hgw_le (gw_pos a x).le (by positivity)
          _ = 384 * (Real.exp x * Real.exp (-(2 * x))) := by ring
          _ = 384 * Real.exp (-x) := by rw [heq]
      calc hs_fn x ^ 2 * gw a x
          ≤ ((600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (1 + x) ^ 4) * gw a x :=
            mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
        _ = (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * ((1 + x) ^ 4 * gw a x) := by ring
        _ ≤ (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * (384 * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h1x4_gw (by positivity)
        _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x) := by ring
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc bh (2 * Xi)) :=
      (((hhs_cont.mono fun x (hx : x ∈ Icc bh (2 * Xi)) => by show (0 : ℝ) ≤ x; linarith only [hζ_bh.2.2.1, hx.1]).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc
    have hint_rhs : IntegrableOn (fun x => 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * Real.exp (-x))
        (Icc bh (2 * Xi)) :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).continuousOn.integrableOn_Icc
    have hbh_le_2Xi : bh ≤ 2 * Xi := by linarith only [hζ_bh.2.2.2, hXi_ge4]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Icc hpt
    have hrew_exp : (∫ x in Icc bh (2 * Xi), Real.exp (-x)) = ∫ x in bh..(2 * Xi), Real.exp (-x) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hbh_le_2Xi]
    rw [integral_const_mul, hrew_exp] at hmono
    have hexp_int : ∫ x in bh..(2 * Xi), Real.exp (-x) ≤ 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := bh) (b := 2 * Xi)
        (f := fun x => -Real.exp (-x)) (f' := fun x => Real.exp (-x))
        (fun x _ => (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).neg).congr_deriv (by ring))
        (Real.continuous_exp.comp continuous_neg).continuousOn.intervalIntegrable
      rw [hftc]
      have h1 : Real.exp (-bh) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hζ_bh.2.2.1])
      linarith only [h1, Real.exp_pos (-(2 * Xi))]
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    calc ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x
        ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * ∫ x in bh..(2 * Xi), Real.exp (-x) := hmono
      _ ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hexp_int (by positivity)
      _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := mul_one _
  -- **Combine all 3 regions into `xNorm a hs_fn ≤ Nburn.eval a * (P ^ (-1/4) + Δ + B⁻¹)`**
  refine ⟨hhs_mem, hnu_mem, hnv_mem, ?_⟩
  have hR1_int : (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) ≤ (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := by
    have hint_lhs : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Icc (0 : ℝ) ζ) :=
      (((hhs_cont.mono fun x (hx : x ∈ Icc (0 : ℝ) ζ) => hx.1).pow 2).mul (continuous_gw a).continuousOn).integrableOn_Icc
    have hmono := setIntegral_mono_on hint_lhs
      (integrableOn_const (C := (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) (hs := measure_Icc_lt_top.ne))
      measurableSet_Icc
      fun x hx => by
        have hsq : hs_fn x ^ 2 ≤ (3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ))) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hR1 x hx) 2
        have hgw1 : gw a x ≤ 1 := by unfold gw; exact Real.exp_le_one_iff.mpr (by nlinarith only [ha_pos, sq_nonneg x])
        calc hs_fn x ^ 2 * gw a x ≤ (3000 * a ^ 2 * P ^ (-(1 / 4 : ℝ))) ^ 2 * 1 :=
              mul_le_mul hsq hgw1 (gw_pos a x).le (by positivity)
          _ = (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := by ring
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith only [hζ_bh.1]), sub_zero] at hmono
    calc ∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x
        ≤ ζ * ((3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) := hmono
      _ ≤ 1 * ((3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_right hζ_bh.2.1.le (by positivity)
      _ = (3000 * a ^ 2) ^ 2 * (P ^ (-(1 / 4 : ℝ))) ^ 2 := one_mul _
  have hIoi_eq : (∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x) =
      (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) +
      (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) +
      (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x) := by
    have htrunc : (∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x) =
        ∫ x in Ioc (0 : ℝ) (2 * Xi), hs_fn x ^ 2 * gw a x := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
        measurableSet_Ioi.nullMeasurableSet Ioc_subset_Ioi_self
        (Filter.Eventually.of_forall fun x hx => ?_)
      have hge : 2 * Xi ≤ x := by
        by_contra hlt; exact hx.2 ⟨hx.1, le_of_not_ge hlt⟩
      rw [hhs_zero_far x hge, zero_pow two_ne_zero, zero_mul]
    have hsplit1 : Ioc (0 : ℝ) (2 * Xi) = Ioc 0 ζ ∪ Ioc ζ (2 * Xi) :=
      (Ioc_union_Ioc_eq_Ioc (by linarith only [hζ_bh.1]) (by linarith only [hζ_bh.2.1, hXi_ge4])).symm
    have hsplit2 : Ioc ζ (2 * Xi) = Ioc ζ bh ∪ Ioc bh (2 * Xi) :=
      (Ioc_union_Ioc_eq_Ioc (hζ_bh.2.1.le.trans hζ_bh.2.2.1.le) (by linarith only [hζ_bh.2.2.2, hXi_ge4])).symm
    have hint0 : IntegrableOn (fun x => hs_fn x ^ 2 * gw a x) (Ioc (0 : ℝ) (2 * Xi)) :=
      ((((hhs_cont.mono fun x (hx : x ∈ Icc (0 : ℝ) (2 * Xi)) => hx.1).pow 2).mul
        (continuous_gw a).continuousOn).integrableOn_Icc).mono_set Ioc_subset_Icc_self
    rw [htrunc, hsplit1, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint0.mono_set (Ioc_subset_Ioc_right (by linarith only [hζ_bh.2.1, hXi_ge4])))
        (hint0.mono_set (Ioc_subset_Ioc_left (by linarith only [hζ_bh.1]))),
      hsplit2, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint0.mono_set (Ioc_subset_Ioc (by linarith only [hζ_bh.1]) (by linarith only [hζ_bh.2.2.2, hXi_ge4])))
        (hint0.mono_set (Ioc_subset_Ioc_left (by linarith only [hζ_bh.2.2.1]))),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc, add_assoc]
  set S_sc : ℝ := P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹
  have hS_sc_pos : 0 < S_sc := by dsimp only [S_sc]; positivity
  have hP2_le : (1 : ℝ) / P ^ 2 ≤ (P ^ (-(1 / 4 : ℝ))) ^ 2 := by
    rw [← Real.rpow_natCast (P ^ (-(1 / 4 : ℝ))) 2, ← Real.rpow_mul hP_pos.le, one_div,
      ← Real.rpow_natCast P 2, ← Real.rpow_neg hP_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hNburn_ge : (3000 * a ^ 2) ^ 2 + C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 +
      384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 ≤ Nburn.eval a ^ 2 := by
    rw [hNburn_eval a]
    have hNn_nn := Nn.eval_nonneg ha_pos.le
    have hM_le : M_R2 ≤ 100 * (C_qb + 1) * (a + 1) ^ 2 * (Nn.eval a + 4) ^ 4 := by
      dsimp only [M_R2]
      have h1' : C_qb * (a + 1) ^ 2 + 1 ≤ (C_qb + 1) * (a + 1) ^ 2 := by nlinarith only [ha1, hC_qb_pos]
      have := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 100 * (Nn.eval a + 4) ^ 4)
      linarith only [this]
    exact burnDensity_poly_dom hC_st_pos hC_qb_pos hCstar ha1 hNn_nn hM_R2_pos hM_le
  have htot_int : ∫ x in Ioi (0 : ℝ), hs_fn x ^ 2 * gw a x ≤ (Nburn.eval a * S_sc) ^ 2 := by
    rw [hIoi_eq]
    have hP14_le : (P ^ (-(1 / 4 : ℝ))) ^ 2 ≤ S_sc ^ 2 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hP_pos.le _) (by dsimp only [S_sc]; linarith only [hΔ_pos, inv_pos.mpr hB_pos]) 2
    have hΔB_le : (Δ + B⁻¹) ^ 2 ≤ S_sc ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by dsimp only [S_sc]; linarith only [Real.rpow_pos_of_pos hP_pos (-(1 / 4 : ℝ))]) 2
    have hR3' : ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x ≤
        384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * S_sc ^ 2 := by
      calc ∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x
          ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 / P ^ 2 := hR3_int
        _ = 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * (1 / P ^ 2) := by ring
        _ ≤ 384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2 * S_sc ^ 2 :=
            mul_le_mul_of_nonneg_left (hP2_le.trans hP14_le) (by positivity)
    have hR1' : ∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x ≤ (3000 * a ^ 2) ^ 2 * S_sc ^ 2 :=
      hR1_int.trans (mul_le_mul_of_nonneg_left hP14_le (by positivity))
    have hR2' : ∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x ≤ C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 * S_sc ^ 2 :=
      hR2_int.trans (mul_le_mul_of_nonneg_left hΔB_le (by have := Nn.eval_nonneg ha_pos.le; positivity))
    have hsum := add_le_add (add_le_add hR1' hR2') hR3'
    calc (∫ x in Icc (0 : ℝ) ζ, hs_fn x ^ 2 * gw a x) + (∫ x in Icc ζ bh, hs_fn x ^ 2 * gw a x) +
          (∫ x in Icc bh (2 * Xi), hs_fn x ^ 2 * gw a x)
        ≤ ((3000 * a ^ 2) ^ 2 + C_st * a * (Nn.eval a + 4) * M_R2 ^ 2 +
            384 * (600 * Cstar * a * (Nn.eval a + 4)) ^ 2) * S_sc ^ 2 :=
          hsum.trans_eq (by rw [← add_mul, ← add_mul])
      _ ≤ (Nburn.eval a) ^ 2 * S_sc ^ 2 := mul_le_mul_of_nonneg_right hNburn_ge (sq_nonneg _)
      _ = (Nburn.eval a * S_sc) ^ 2 := (mul_pow _ _ 2).symm
  unfold xNorm
  exact (Real.sqrt_le_sqrt htot_int).trans_eq (Real.sqrt_sq (mul_nonneg (Nburn.eval_nonneg ha_pos.le) hS_sc_pos.le))

/-! ### 4. Auxiliary `x2Norm`, `MemLp`, pin, and `e + μ` lemmas for `#26 fimiv7:phase` -/

/-- Unconditional extraction of `√P * x2Norm ≤ prepFnNorm` when `0 ≤ cutPoint Kc P`
(all three terms of `prepNorm` are `≥ 0`). -/
lemma x2Norm_le_of_prepFnNorm {a P H J Kc : ℝ} {gu gv : ℝ → ℝ} (hP : 0 ≤ P)
    (hcut : 0 ≤ cutPoint Kc P) :
    √P * x2Norm a gu gv ≤ prepFnNorm a P H J Kc gu gv := by
  unfold prepFnNorm prepNorm x2Norm
  have h2 : 0 ≤ sSup ((fun x => |gu x| + |gv x|) '' Icc 0 3) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ => h ▸ add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h3 : 0 ≤ P ^ H * sSup ((fun x => (1 + x) ^ (-J) * |gu x|) '' Ici (1 + (Kc * Real.log P - innerC0) / P)) :=
    mul_nonneg (Real.rpow_nonneg hP H)
      (Real.sSup_nonneg fun _ ⟨x, hx, h⟩ => by
        rw [← h]
        have hx0 : 0 ≤ x := hcut.trans hx
        exact mul_nonneg (Real.rpow_nonneg (by linarith only [hx0]) _) (abs_nonneg _))
  linarith only [h2, h3]

/-- `x2Norm` triangle inequality (with clean factor `2`) for `MemLp` pairs. -/
lemma x2Norm_add_le_two {a : ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ}
    (hu₁ : MemLp (fun x => (u₁ x : ℂ)) 2 (ouMeasure a))
    (hv₁ : MemLp (fun x => (v₁ x : ℂ)) 2 (ouMeasure a))
    (hu₂ : MemLp (fun x => (u₂ x : ℂ)) 2 (ouMeasure a))
    (hv₂ : MemLp (fun x => (v₂ x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a (fun x => u₁ x + u₂ x) (fun x => v₁ x + v₂ x) ≤
      2 * (x2Norm a u₁ v₁ + x2Norm a u₂ v₂) := by
  have hint_pair : ∀ (u v : ℝ → ℝ),
      MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
      IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := fun u v hu hv => by
    have h1 := integrableOn_sq_mul_gw_of_memLp hu
    have h2 := integrableOn_sq_mul_gw_of_memLp hv
    have heq : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) = fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by
      funext x; ring
    rw [heq]; exact h1.add h2
  have hu12 : MemLp (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((u₁ x + u₂ x : ℝ) : ℂ)) = fun x => (u₁ x : ℂ) + (u₂ x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hu₁.add hu₂
  have hv12 : MemLp (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((v₁ x + v₂ x : ℝ) : ℂ)) = fun x => (v₁ x : ℂ) + (v₂ x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hv₁.add hv₂
  have h1 := hint_pair u₁ v₁ hu₁ hv₁
  have h2 := hint_pair u₂ v₂ hu₂ hv₂
  have h12 := hint_pair _ _ hu12 hv12
  have hmono : ∫ x in Ioi (0 : ℝ), ((u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2) * gw a x ≤
      2 * (∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
      2 * (∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2) (h2.const_mul 2)]
    refine setIntegral_mono_on h12 ((h1.const_mul 2).add (h2.const_mul 2)) measurableSet_Ioi fun x _ => ?_
    have hsq : (u₁ x + u₂ x) ^ 2 + (v₁ x + v₂ x) ^ 2 ≤ 2 * (u₁ x ^ 2 + v₁ x ^ 2) + 2 * (u₂ x ^ 2 + v₂ x ^ 2) := by
      nlinarith [sq_nonneg (u₁ x - u₂ x), sq_nonneg (v₁ x - v₂ x)]
    have := mul_le_mul_of_nonneg_right hsq (gw_pos a x).le
    linarith only [this]
  have hI1 : 0 ≤ ∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hI2 : 0 ≤ ∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  unfold x2Norm
  have hsq_rhs : 2 * (∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
      2 * (∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x) ≤
      (2 * (√(∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x) +
        √(∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x))) ^ 2 := by
    have hs1 := Real.sq_sqrt hI1
    have hs2 := Real.sq_sqrt hI2
    nlinarith only [hs1, hs2, Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), (u₁ x ^ 2 + v₁ x ^ 2) * gw a x),
      Real.sqrt_nonneg (∫ x in Ioi (0 : ℝ), (u₂ x ^ 2 + v₂ x ^ 2) * gw a x), hI1, hI2]
  exact (Real.sqrt_le_sqrt (hmono.trans hsq_rhs)).trans_eq (Real.sqrt_sq (by positivity))

/-- Multiplying a `MemLp` pair by a bounded continuous real function `|m| ≤ 1` preserves `MemLp`
and does not increase `x2Norm`. -/
lemma x2Norm_mul_bdd_le {a : ℝ} {m u v : ℝ → ℝ}
    (hm_cont : Continuous m) (hm_le : ∀ x, |m x| ≤ 1)
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    MemLp (fun x => ((m x * u x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    MemLp (fun x => ((m x * v x : ℝ) : ℂ)) 2 (ouMeasure a) ∧
    x2Norm a (fun x => m x * u x) (fun x => m x * v x) ≤ x2Norm a u v := by
  have hm_c : AEStronglyMeasurable (fun x => (m x : ℂ)) (ouMeasure a) :=
    (Complex.continuous_ofReal.comp hm_cont).aestronglyMeasurable
  have hm_bd : ∀ᵐ x ∂(ouMeasure a), ‖(m x : ℂ)‖ ≤ 1 :=
    Filter.Eventually.of_forall fun x => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hm_le x
  have hmu : MemLp (fun x => ((m x * u x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((m x * u x : ℝ) : ℂ)) = fun x => (m x : ℂ) * (u x : ℂ) := by funext x; push_cast; rfl
    rw [heq]
    exact hu.mono (hm_c.mul hu.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_le x))
  have hmv : MemLp (fun x => ((m x * v x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => ((m x * v x : ℝ) : ℂ)) = fun x => (m x : ℂ) * (v x : ℂ) := by funext x; push_cast; rfl
    rw [heq]
    exact hv.mono (hm_c.mul hv.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; exact mul_le_of_le_one_left (norm_nonneg _) (hm_le x))
  refine ⟨hmu, hmv, ?_⟩
  unfold x2Norm
  refine Real.sqrt_le_sqrt ?_
  have hint_l : IntegrableOn (fun x => ((m x * u x) ^ 2 + (m x * v x) ^ 2) * gw a x) (Ioi 0) := by
    have heq : (fun x => ((m x * u x) ^ 2 + (m x * v x) ^ 2) * gw a x) =
        fun x => (m x * u x) ^ 2 * gw a x + (m x * v x) ^ 2 * gw a x := by funext x; ring
    rw [heq]; exact (integrableOn_sq_mul_gw_of_memLp hmu).add (integrableOn_sq_mul_gw_of_memLp hmv)
  have hint_r : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
    have heq : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
        fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by funext x; ring
    rw [heq]; exact (integrableOn_sq_mul_gw_of_memLp hu).add (integrableOn_sq_mul_gw_of_memLp hv)
  refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun x _ => ?_
  have hm2 : m x ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hm_le x, abs_nonneg (m x)]
  have hsq : (m x * u x) ^ 2 + (m x * v x) ^ 2 ≤ u x ^ 2 + v x ^ 2 := by
    have : (m x * u x) ^ 2 + (m x * v x) ^ 2 = m x ^ 2 * (u x ^ 2 + v x ^ 2) := by ring
    rw [this]; exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm2
  exact mul_le_mul_of_nonneg_right hsq (gw_pos a x).le

/-- Dropping one component does not increase `x2Norm`. -/
lemma x2Norm_fst_le {a : ℝ} {u v : ℝ → ℝ}
    (hu : MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a))
    (hv : MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a)) :
    x2Norm a u (fun _ => 0) ≤ x2Norm a u v := by
  unfold x2Norm
  refine Real.sqrt_le_sqrt ?_
  have hint_l : IntegrableOn (fun x => (u x ^ 2 + 0 ^ 2) * gw a x) (Ioi 0) := by
    simpa using integrableOn_sq_mul_gw_of_memLp hu
  have hint_r : IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
    have heq : (fun x => (u x ^ 2 + v x ^ 2) * gw a x) =
        fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by funext x; ring
    rw [heq]; exact (integrableOn_sq_mul_gw_of_memLp hu).add (integrableOn_sq_mul_gw_of_memLp hv)
  refine setIntegral_mono_on hint_l hint_r measurableSet_Ioi fun x _ =>
    mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg (v x)]) (gw_pos a x).le

/-- Unconditional `MemLp 2 (ouMeasure a)` of `refSdotU ν β` and `refSdotV ν β` for large `β`
(via pointwise limit of difference quotients of continuous profiles + polynomial bound). -/
lemma memLp_refSdot_eventually {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (C : CutsData) :
    ∃ β₀ : ℝ, 4 < β₀ ∧ ∀ β ≥ β₀,
      let a := refA ν β
      MemLp (fun x => (refSdotU ν β x : ℂ)) 2 (ouMeasure a) ∧
      MemLp (fun x => (refSdotV ν β x : ℂ)) 2 (ouMeasure a) := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βPf, hPf⟩ := param_functions canonColdFamily
  obtain ⟨βc, _, hc⟩ := profile_continuousOn_eventually hν1 hν2
  obtain ⟨Nprof, βp, _, hp⟩ := fimiv7_P32_profiles_proved hν1 hν2 C
  set β₀ : ℝ := max (max βF βPf) (max (max βc βp) 10)
  refine ⟨β₀, lt_of_lt_of_le (by norm_num : (4 : ℝ) < 10) (le_trans (le_max_right _ _) (le_max_right _ _)),
    fun β hβ => ?_⟩
  have hβF : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβPf : βPf ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβc : βc ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have hβp : βp ≤ β := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβ
  have ha_pos : 0 < refA ν β := by linarith only [(hF β hβF ν hν).1]
  have hP_pos : 0 < refP ν β := by linarith only [(hF β hβF ν hν).2.2.2.1]
  have hpt_bd := (hp β hβp 0 (by simp)).2
  have hmk : ∀ (g : ℝ → ℝ → ℝ),
      (∀ β' ≥ βc, ContinuousOn (g β') (Ici 0)) →
      (∀ x ≥ (0 : ℝ), DifferentiableAt ℝ (fun β' => g β' x) β) →
      (∀ x ≥ (0 : ℝ), |refDot (fun β' => g β' x) β| ≤ Nprof.eval (refA ν β) * refP ν β ^ 2 * (1 + x) ^ 2) →
      MemLp (fun x => (refDot (fun β' => g β' x) β : ℂ)) 2 (ouMeasure (refA ν β)) := by
    intro g hg_c hg_d hg_bd
    let fn : ℕ → ℝ → ℝ := fun n x =>
      if 0 < x then β * ((g (β + ((n : ℝ) + 1)⁻¹) x - g β x) * ((n : ℝ) + 1)) else 0
    let glim : ℝ → ℝ := fun x => if 0 < x then refDot (fun β' => g β' x) β else 0
    have hfn_m : ∀ n, Measurable (fn n) := fun n => by
      have hβn : βc ≤ β + ((n : ℝ) + 1)⁻¹ := by linarith only [hβc, inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hc1 : ContinuousOn (g (β + ((n : ℝ) + 1)⁻¹)) (Ioi 0) := (hg_c _ hβn).mono Ioi_subset_Ici_self
      have hc2 : ContinuousOn (g β) (Ioi 0) := (hg_c β hβc).mono Ioi_subset_Ici_self
      have hcomb : ContinuousOn (fun x => β * ((g (β + ((n : ℝ) + 1)⁻¹) x - g β x) * ((n : ℝ) + 1))) (Ioi 0) :=
        continuousOn_const.mul ((hc1.sub hc2).mul continuousOn_const)
      exact hcomb.measurable_piecewise continuousOn_const measurableSet_Ioi
    have hlim : ∀ x, Tendsto (fun n => fn n x) atTop (𝓝 (glim x)) := fun x => by
      by_cases hx : 0 < x
      · simp only [fn, glim, hx, ↓reduceIte]
        have hd := (hg_d x hx.le).hasDerivAt
        have hslope := hd.tendsto_slope_zero_right
        have hseq : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => one_div _,
            Filter.Eventually.of_forall fun n => inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)⟩
        have h1 := (hslope.comp hseq).const_mul β
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_def]
        rw [smul_eq_mul, inv_inv]; ring
      · simp only [fn, glim, hx, ↓reduceIte]; exact tendsto_const_nhds
    have hglim_m : Measurable glim := measurable_of_tendsto_metrizable hfn_m (tendsto_pi_nhds.mpr hlim)
    have hglim_mem : MemLp (fun x => (glim x : ℂ)) 2 (ouMeasure (refA ν β)) := by
      refine memLp_ouMeasure_of_poly_bound (M := Nprof.eval (refA ν β) * refP ν β ^ 2) ha_pos 2 hglim_m fun x hx => ?_
      dsimp only [glim]
      split_ifs with h
      · exact hg_bd x hx
      · rw [abs_zero]; have := Nprof.eval_nonneg ha_pos.le; positivity
    refine hglim_mem.ae_eq ?_
    filter_upwards [ouMeasure_ae_pos (refA ν β)] with x hx
    simp only [glim, hx, ↓reduceIte]
  refine ⟨hmk (profF ν) (fun β' h => (hc β' h).1) (fun x hx => ?_) (fun x hx => ?_),
    hmk (profW ν) (fun β' h => (hc β' h).2.1) (fun x hx => ?_) (fun x hx => ?_)⟩
  · obtain ⟨_, fd, _, _, hfd, _, _, _, _⟩ := hPf β hβPf ν hν x hx
    have heq : (fun β' => profF ν β' x) = fun β' => asmF canonK canonK' β' ν (mZero canonK canonK' β' ν) x :=
      funext fun β' => by unfold profF; rw [abs_of_nonneg hx]
    rw [heq]; exact hfd.differentiableAt
  · have h := hpt_bd x hx
    unfold refSdotU at h
    linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotV ν β x),
      abs_nonneg (profW ν β x - (calW β + 2 * 0))]
  · obtain ⟨wd, _, _, hwd, _, _, _, _, _⟩ := hPf β hβPf ν hν x hx
    have heq : (fun β' => profW ν β' x) = fun β' => asmW canonK canonK' β' ν (mZero canonK canonK' β' ν) x :=
      funext fun β' => by unfold profW; rw [abs_of_nonneg hx]
    rw [heq]; exact hwd.differentiableAt
  · have h := hpt_bd x hx
    unfold refSdotV at h
    linarith only [h, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x),
      abs_nonneg (profW ν β x - (calW β + 2 * 0))]

/-- Clean bound `|P * pinFnAt wPin ν β u v| ≤ Cpin * Ssup` using ONLY the supremum of `|v|` on
`stripSet P C.M` (pure constant `Cpin` depending only on `wPin`). -/
lemma abs_pinFnAt_mul_P_le_of_stripSup {ν : ℝ} {wPin : ℝ → ℝ}
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hw : IsPinWeight wPin) (C : CutsData) :
    ∃ (Cpin β₀ : ℝ), 0 < Cpin ∧ 4 < β₀ ∧
      ∀ β ≥ β₀,
        let P := refP ν β
        ∀ (u v : ℝ → ℝ) (Ssup : ℝ),
          0 ≤ Ssup →
          ContinuousOn v (Icc (1 / 4 : ℝ) 2) →
          (∀ x ∈ stripSet P C.M, |v x| ≤ Ssup) →
          |P * pinFnAt wPin ν β u v| ≤ Cpin * Ssup := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨_, M₀, _, _, hM₀_nn, _, _, hM₀_le, _, _⟩ := isPinWeight_quad_bound hw
  obtain ⟨_, βp, _, hβp4, hp⟩ := pinFnAt_differentiableAt_and_bound hν1 hν2 hw
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  set β₀ : ℝ := max (max βp βF) (max (4 * (1 + |innerC0|) + 10) (Real.exp (C.M⁻¹ + 2)))
  have hβ₀4 : 4 < β₀ := lt_of_lt_of_le hβp4 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hM_pos : 0 < C.M := C.hM_pos
  set d0 : ℝ := |∫ η, wPin η * deriv innerTheta η|
  have hd0_pos : 0 < d0 := abs_pos.mpr hw.2.2
  refine ⟨4 * M₀ / d0 + 1, β₀, by positivity, hβ₀4, fun β hβ u v Ssup hSsup hv_cont hv_bd => ?_⟩
  have hβp : βp ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβF : βF ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβc : 4 * (1 + |innerC0|) + 10 ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβ
  have hβe : Real.exp (C.M⁻¹ + 2) ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβ
  set P := refP ν β
  have hFs := hF β hβF ν hν
  have hP_pos : 0 < P := by linarith only [hFs.2.2.2.1]
  have hβP : β ≤ P := hFs.2.2.2.2.1
  have hden := (hp β hβp).1
  have hlogP_ge : C.M⁻¹ + 2 ≤ Real.log P := by
    have := Real.log_le_log (Real.exp_pos _) (hβe.trans hβP); rwa [Real.log_exp] at this
  have h1_le_Mlog : 1 ≤ C.M * Real.log P := by
    have h1 := mul_le_mul_of_nonneg_left hlogP_ge hM_pos.le
    rw [mul_add, mul_inv_cancel₀ hM_pos.ne'] at h1; linarith only [h1, hM_pos]
  set xL : ℝ := 1 + (-1 - innerC0) / P
  set xR : ℝ := 1 + (1 - innerC0) / P
  have hxL_ge : (1 / 4 : ℝ) ≤ xL := by
    dsimp only [xL]
    have h1 : (1 + |innerC0|) / P ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hP_pos (by norm_num : (0 : ℝ) < 4)]
      linarith only [hβc, hβP]
    have h2 : -(1 + |innerC0|) ≤ -1 - innerC0 := by linarith only [le_abs_self innerC0]
    have h3 : -((1 + |innerC0|) / P) ≤ (-1 - innerC0) / P := by
      rw [← neg_div]; exact div_le_div_of_nonneg_right h2 hP_pos.le
    linarith only [h1, h3]
  have hxR_le : xR ≤ 2 := by
    dsimp only [xR]
    have h1 : (1 + |innerC0|) / P ≤ 1 := by
      rw [div_le_one hP_pos]; linarith only [hβc, hβP, abs_nonneg innerC0]
    have h2 : 1 - innerC0 ≤ 1 + |innerC0| := by linarith only [neg_abs_le innerC0]
    have h3 := div_le_div_of_nonneg_right h2 hP_pos.le
    linarith only [h1, h3]
  have hxLR : xL ≤ xR := by dsimp only [xL, xR]; linarith only [div_pos two_pos hP_pos, show (1 - innerC0) / P - (-1 - innerC0) / P = 2 / P by ring]
  have hsub_14 : Icc xL xR ⊆ Icc (1 / 4 : ℝ) 2 := fun x hx => ⟨hxL_ge.trans hx.1, hx.2.trans hxR_le⟩
  have hsub_strip : Icc xL xR ⊆ stripSet P C.M := fun x hx => by
    refine ⟨by linarith only [hxL_ge, hx.1], ?_⟩
    have hη_lo : -1 ≤ etaCoord P x := by
      unfold etaCoord
      have h1 : P * (xL - 1) = -1 - innerC0 := by dsimp only [xL]; field_simp [hP_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 1) hP_pos.le
      linarith only [h1, h2]
    have hη_hi : etaCoord P x ≤ 1 := by
      unfold etaCoord
      have h1 : P * (xR - 1) = 1 - innerC0 := by dsimp only [xR]; field_simp [hP_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 1) hP_pos.le
      linarith only [h1, h2]
    exact (abs_le.mpr ⟨hη_lo, hη_hi⟩).trans h1_le_Mlog
  have hraw_eq : pinRaw wPin P v = (∫ η, wPin η * deriv innerTheta η)⁻¹ *
      ∫ x in Icc xL xR, wPin (etaCoord P x) * v x := by
    unfold pinRaw
    congr 1
    have hsub_oi : Icc xL xR ⊆ Ioi (0 : ℝ) := fun x hx => by show 0 < x; linarith only [hxL_ge, hx.1]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
      (f := fun x => wPin (etaCoord P x) * v x) measurableSet_Ioi.nullMeasurableSet hsub_oi
      (Filter.Eventually.of_forall fun x hx => ?_)
    have hge1 : 1 ≤ |etaCoord P x| := by
      by_contra hlt; push Not at hlt
      apply hx.2
      have h1 := abs_lt.mp hlt
      refine ⟨?_, ?_⟩
      · dsimp only [xL]; unfold etaCoord at h1
        have : (-1 - innerC0) / P ≤ x - 1 := by rw [div_le_iff₀ hP_pos]; linarith only [h1.1]
        linarith only [this]
      · dsimp only [xR]; unfold etaCoord at h1
        have : x - 1 ≤ (1 - innerC0) / P := by rw [le_div_iff₀ hP_pos]; linarith only [h1.2]
        linarith only [this]
    rw [hw.2.1 _ hge1, zero_mul]
  have hint_c : ContinuousOn (fun x => wPin (etaCoord P x) * v x) (Icc xL xR) :=
    (hw.1.continuous.comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn.mul
      (hv_cont.mono hsub_14)
  have hraw_bd : |pinRaw wPin P v| ≤ 2 * M₀ * Ssup / (d0 * P) := by
    rw [hraw_eq, abs_mul, abs_inv]
    have h1 : |∫ x in Icc xL xR, wPin (etaCoord P x) * v x| ≤
        ∫ x in Icc xL xR, |wPin (etaCoord P x) * v x| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x => wPin (etaCoord P x) * v x)
    have h2 : ∫ x in Icc xL xR, |wPin (etaCoord P x) * v x| ≤ ∫ _ in Icc xL xR, M₀ * Ssup :=
      setIntegral_mono_on hint_c.abs.integrableOn_Icc (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        fun x hx => by
          rw [abs_mul]; exact mul_le_mul (hM₀_le _) (hv_bd x (hsub_strip hx)) (abs_nonneg _) hM₀_nn
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hxLR] at h2
    have hlen : xR - xL = 2 / P := by dsimp only [xR, xL]; ring
    rw [hlen] at h2
    have h3 : |∫ x in Icc xL xR, wPin (etaCoord P x) * v x| ≤ 2 * M₀ * Ssup / P := by
      linarith only [h1, h2, show 2 / P * (M₀ * Ssup) = 2 * M₀ * Ssup / P by ring]
    calc d0⁻¹ * |∫ x in Icc xL xR, wPin (etaCoord P x) * v x|
        ≤ d0⁻¹ * (2 * M₀ * Ssup / P) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hd0_pos.le)
      _ = 2 * M₀ * Ssup / (d0 * P) := by ring
  unfold pinFnAt
  rw [abs_mul, abs_div, abs_of_pos hP_pos]
  have hden_pos : 0 < |R10.pinNormDenom wPin P (profW' ν β)| := by
    rw [abs_of_pos (by linarith only [hden])]; linarith only [hden]
  have hden_ge : (1 / 2 : ℝ) ≤ |R10.pinNormDenom wPin P (profW' ν β)| := by
    rw [abs_of_pos (by linarith only [hden])]; exact hden
  calc P * (|pinRaw wPin P v| / |R10.pinNormDenom wPin P (profW' ν β)|)
      ≤ P * ((2 * M₀ * Ssup / (d0 * P)) / (1 / 2)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hraw_bd (by norm_num) hden_ge) hP_pos.le
    _ = (4 * M₀ / d0) * Ssup := by field_simp [hP_pos.ne', hd0_pos.ne']; ring
    _ ≤ (4 * M₀ / d0 + 1) * Ssup := by nlinarith only [hSsup]

/-- Lower bound `a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) ≤ ys.speedE ν ρ + ys.mu ν` holding for
ALL `2 ≤ ρ` and ALL `ν ∈ [1/2, 1)` along any `ChartCtx` state with `K ≥ Kminus / 2`, `|h| ≤ 1/8`. -/
lemma speedE_add_mu_lower_bound {ν β : ℝ} {ρ : ℕ} (hρ : 2 ≤ ρ) {Kminus : ℝ} (hKm : 0 < Kminus)
    {ys : ChartState} (hβeq : ys.β = β) (hβ10 : 10 ≤ β) (hKlo : Kminus / 2 ≤ ys.K) (hh : |ys.h| ≤ 1 / 8)
    (ha_pos : 0 < refA ν β) (hμ_pos : 0 < refMu ν β) (he_nn : 0 ≤ ys.speedE ν ρ)
    (hdenom : calWdot β < pExp ρ * ys.B ρ) :
    let C_B : ℝ := ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ)
    refA ν β / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) ≤ ys.speedE ν ρ + refMu ν β := by
  subst hβeq
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hp0 : 0 < pExp ρ := lt_trans zero_lt_one (Dyn.V.one_lt_pExp_of_ge_two hρ)
  have hβ_pos : 0 < ys.β := by linarith only [hβ10]
  have hK_pos : 0 < ys.K := by linarith only [hKm, hKlo]
  set C_B : ℝ := ((ρ : ℝ) * (Kminus / 2)) ^ (-pExp ρ)
  have hCB_pos : 0 < C_B := Real.rpow_pos_of_pos (by positivity) _
  have hB_hi : ys.B ρ ≤ C_B * ys.β ^ pExp ρ := by
    have h1 := (Dyn.V.chartB_bounds hρ hKm hKlo (le_rfl : ys.K ≤ ys.K) hβ_pos).2
    have h2 : (ys.β / ((ρ : ℝ) * (Kminus / 2))) ^ pExp ρ = C_B * ys.β ^ pExp ρ := by
      dsimp only [C_B]; rw [Real.div_rpow hβ_pos.le (by positivity), Real.rpow_neg (by positivity)]; ring
    exact h1.trans h2.le
  have hB_pos : 0 < ys.B ρ := Real.rpow_pos_of_pos (div_pos hβ_pos (mul_pos hρ0 hK_pos)) _
  have hcalWdot_pos : 0 < calWdot ys.β := by
    unfold calWdot
    have hlog_pos : 0 < Real.log ys.β := Real.log_pos (by linarith only [hβ10])
    positivity
  have hden_pos : 0 < pExp ρ * ys.B ρ - calWdot ys.β := sub_pos.mpr hdenom
  have hden_lt : pExp ρ * ys.B ρ - calWdot ys.β ≤ pExp ρ * ys.B ρ := by linarith only [hcalWdot_pos]
  have hA_ge : (1 / 2 : ℝ) ≤ ys.A := by
    unfold ChartState.A
    have h1 : -(1 / 4 : ℝ) ≤ 2 * ys.h := by linarith only [(abs_le.mp hh).1]
    have h2 : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
    exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans (h2.trans (Real.exp_le_exp.mpr h1))
  have hinv_B : (C_B * ys.β ^ pExp ρ)⁻¹ ≤ (ys.B ρ)⁻¹ := inv_anti₀ hB_pos hB_hi
  have hbase : refA ν ys.β / (2 * pExp ρ * C_B) * ys.β ^ (-pExp ρ) =
      refA ν ys.β / (2 * pExp ρ) * (C_B * ys.β ^ pExp ρ)⁻¹ := by
    rw [mul_inv, Real.rpow_neg hβ_pos.le]; ring
  dsimp only
  rw [hbase]
  rcases le_or_gt (pExp ρ * ys.B ρ * refMu ν ys.β) (refA ν ys.β) with hle | hgt
  · have he_ge : refA ν ys.β / (2 * pExp ρ) * (ys.B ρ)⁻¹ ≤ ys.speedE ν ρ := by
      unfold ChartState.speedE chartSpeed ChartState.a ChartState.mu
      have hnum : refA ν ys.β ≤ 2 * refA ν ys.β - pExp ρ * ys.B ρ * refMu ν ys.β := by linarith only [hle]
      calc refA ν ys.β / (2 * pExp ρ) * (ys.B ρ)⁻¹
          = (1 / 2) * refA ν ys.β / (pExp ρ * ys.B ρ) := by field_simp [hp0.ne', hB_pos.ne']
        _ ≤ ys.A * (2 * refA ν ys.β - pExp ρ * ys.B ρ * refMu ν ys.β) / (pExp ρ * ys.B ρ - calWdot ys.β) :=
            div_le_div₀ (mul_nonneg (by linarith only [hA_ge]) (by linarith only [hnum, ha_pos]))
              (mul_le_mul hA_ge hnum ha_pos.le (by linarith only [hA_ge])) hden_pos hden_lt
    have h1 : refA ν ys.β / (2 * pExp ρ) * (C_B * ys.β ^ pExp ρ)⁻¹ ≤ refA ν ys.β / (2 * pExp ρ) * (ys.B ρ)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_B (by positivity)
    linarith only [h1, he_ge, hμ_pos]
  · have hμ_ge : refA ν ys.β / (pExp ρ) * (ys.B ρ)⁻¹ ≤ refMu ν ys.β := by
      have h1 : refA ν ys.β / (pExp ρ * ys.B ρ) ≤ refMu ν ys.β := by
        rw [div_le_iff₀ (mul_pos hp0 hB_pos)]; linarith only [hgt]
      linarith only [h1, show refA ν ys.β / pExp ρ * (ys.B ρ)⁻¹ = refA ν ys.β / (pExp ρ * ys.B ρ) by field_simp [hp0.ne', hB_pos.ne']]
    have h1 : refA ν ys.β / (2 * pExp ρ) * (C_B * ys.β ^ pExp ρ)⁻¹ ≤ refA ν ys.β / pExp ρ * (ys.B ρ)⁻¹ := by
      have hhalf : refA ν ys.β / (2 * pExp ρ) ≤ refA ν ys.β / pExp ρ := by
        rw [div_le_div_iff₀ (by positivity) hp0]; nlinarith only [ha_pos, hp0]
      exact mul_le_mul hhalf hinv_B (inv_nonneg.mpr (by positivity)) (by positivity)
    linarith only [h1, hμ_ge, he_nn]

/-! ### 5. #26 Lemma `fimiv7:phase` (`fimiv7_phase_of`) -/

set_option maxHeartbeats 1600000 in
/-- Part (1) of #26 Lemma `fimiv7:phase`: exact ODEs `(fimiv7:bs)` and `(fimiv7:hs)` on `Ioo s₀ S`. -/
private lemma fimiv7_phase_part1 {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) {ρ : ℕ} (hρ : 2 ≤ ρ) (C : CutsData) {χ : ℝ → ℝ}
    (hχ : IsPhysCutoff C.R χ)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF) :
    ∃ β₁ : ℝ, max βmin 4 ≤ β₁ ∧
      ∀ (F₀ T₀ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ) (τmax : ℝ) (y : ChartTraj) (s₀ S : ℝ),
        ChartCtx ν ρ F₀ T₀ τmax F T y s₀ S →
        (∀ s ∈ Icc s₀ S, β₁ ≤ y.β s) →
        ExactGaugeH3 PF ρ χ F T y s₀ S →
        ∀ s ∈ Ioo s₀ S, ∀ hβ : βmin ≤ y.β s,
          let ys := y.state s
          let a := ys.a ν
          let e := ys.speedE ν ρ
          let μ := ys.mu ν
          let ε := ys.eps ν ρ
          let Ss := PF.five (y.β s) hβ
          let hs := derivWithin y.h (Icc s₀ S) s
          let ks := derivWithin y.k (Icc s₀ S) s
          let dsigmaU := sigmaDotFn PF (y.β s) (ys.augUu ν ρ χ F) (ys.augUv ν ρ χ T)
          let Vu := ys.cutVu ν ρ χ F
          let Vv := ys.cutVv ν ρ χ T
          HasDerivAt (fun t => (y.state t).b)
            (ks +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              Ss.sigmaFn (y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s)
                (y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s) +
              e * dsigmaU) s ∧
          hs * (ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG)) =
            ks +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
              Ss.sigmaFn
                (fun x => nonlinExpOnlyU ν (y.β s) Vu Vv x +
                  χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
                  e * (refF0U ν (y.β s) x - refSdotU ν (y.β s) x) -
                  μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x)
                (fun x => nonlinExpOnlyV ν (y.β s) Vu Vv x +
                  χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
                  ε * ys.yh ν x - e * refSdotV ν (y.β s) x +
                  y.cutResV' ν ρ χ F T (Icc s₀ S) s x) +
              ys.b * e * Ss.sigmaFn (refFaDotU ν (y.β s)) (refFaDotV ν (y.β s)) -
              ys.b * ε * (1 - Ss.deltaG) + e * dsigmaU := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βm, hβm_ge, hm⟩ := hC1
  obtain ⟨Ncr, βcr, hβcr_ge, hcr_all⟩ := hcr
  obtain ⟨Ncol, βcol, hβcol_ge, hcol_all⟩ := hcols
  obtain ⟨βF, _, hF⟩ := refA_facts_eventually
  obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
  obtain ⟨βc, _, hc⟩ := profile_continuousOn_eventually PF.hν1 PF.hν2
  set β₁ : ℝ := max (max (max βm βcr) (max βcol βF)) (max (max βAs βc) (max βmin 10))
  have hβ₁_ge : max βmin 4 ≤ β₁ :=
    max_le (le_trans (le_max_left βmin 10) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (by norm_num : (4 : ℝ) ≤ 10) (le_trans (le_max_right βmin 10) (le_trans (le_max_right _ _) (le_max_right _ _))))
  refine ⟨β₁, hβ₁_ge, fun F₀ T₀ F T τmax y s₀ S hctx hβ₁ hH3 s hs hβ => ?_⟩
  have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
  have hβs_ge : β₁ ≤ y.β s := hβ₁ s hs_cc
  have hβm_all : ∀ t ∈ Icc s₀ S, βm ≤ y.β t := fun t ht =>
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) (hβ₁ t ht)
  have hβcr_s : βcr ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβs_ge
  have hβcol_s : βcol ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
  have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hβs_ge
  have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
  have hβc_s : βc ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hβs_ge
  set ys := y.state s
  set β := y.β s
  set a := ys.a ν
  set e := ys.speedE ν ρ
  set μ := ys.mu ν
  set ε := ys.eps ν ρ
  set Ss := PF.five β hβ
  set hs_v := derivWithin y.h (Icc s₀ S) s
  set ks_v := derivWithin y.k (Icc s₀ S) s
  set Uu := ys.augUu ν ρ χ F
  set Uv := ys.augUv ν ρ χ T
  set Vu := ys.cutVu ν ρ χ F
  set Vv := ys.cutVv ν ρ χ T
  set gu := y.sourceGU_u' ν ρ χ F T (Icc s₀ S) s
  set gv := y.sourceGU_v' ν ρ χ F T (Icc s₀ S) s
  have ha_pos : 0 < a := by show 0 < refA ν β; linarith only [(hF β hβF_s ν hν).1]
  -- Extract `Need.mode_classical_C1` at `s`
  have hm_s := (hm β hβ (hβm_all s hs_cc)).2.2 hρ C.hR_pos hχ hctx hβm_all hs rfl
  obtain ⟨hUu_mem, hUv_mem, hgu_mem, hgv_mem, hq_deriv, _⟩ := hm_s
  -- Extract `Need.central_row_bounds` at `β`
  obtain ⟨hcr_m, _, hFaDot_bd, hFaDotU_mem, hFaDotV_mem⟩ := hcr_all β hβ hβcr_s
  have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
  have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
  have hcw_d := (hcr_m .weak hw_mem).2.2.2.1
  have hca_d := (hcr_m .amp ha_mem).2.2.2.1
  have hpw_d := (hcr_m .weak hw_mem).2.2.2.2.1 Uu Uv hUu_mem hUv_mem
  have hpa_d := (hcr_m .amp ha_mem).2.2.2.2.1 Uu Uv hUu_mem hUv_mem
  -- Derivative of `y.β` and `y.k` at `s`
  have hdβ : HasDerivAt y.β (β * e) s := (hctx.deriv_β s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdk_w : HasDerivWithinAt y.k (ys.phik PF ρ χ F T hβ) (Icc s₀ S) s := hH3.2.2.1 s hs_cc hβ
  have hks_eq : ks_v = ys.phik PF ρ χ F T hβ := hdk_w.derivWithin (hctx.uniqueDiffOn s hs_cc)
  have hdk : HasDerivAt y.k ks_v s := hks_eq ▸ hdk_w.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  -- Expand `sigmaDotFn PF β Uu Uv` via product rule on `c_w * p_w + c_a * p_a`
  let cwFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff .weak else 0
  let caFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).pinCoeff .amp else 0
  let pwFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn .weak Uu Uv else 0
  let paFn : ℝ → ℝ := fun β' => if h : βmin ≤ β' then (PF.five β' h).psiFn .amp Uu Uv else 0
  have hσ_eq_fn : (fun β' => if h : βmin ≤ β' then (PF.five β' h).sigmaFn Uu Uv else 0) =
      fun β' => cwFn β' * pwFn β' + caFn β' * paFn β' := by
    funext β'; dsimp only [cwFn, caFn, pwFn, paFn]; split_ifs with h
    · rfl
    · ring
  have hσ_deriv : HasDerivAt (fun β' => if h : βmin ≤ β' then (PF.five β' h).sigmaFn Uu Uv else 0)
      (deriv cwFn β * pwFn β + cwFn β * deriv pwFn β + (deriv caFn β * paFn β + caFn β * deriv paFn β)) β := by
    rw [hσ_eq_fn]
    exact (hcw_d.hasDerivAt.mul hpw_d.hasDerivAt).add (hca_d.hasDerivAt.mul hpa_d.hasDerivAt)
  have hdsigma_eq : sigmaDotFn PF β Uu Uv =
      β * deriv cwFn β * ys.modeQ PF ρ χ F T hβ .weak + Ss.pinCoeff .weak * psiDotFn PF β .weak Uu Uv +
      β * deriv caFn β * ys.modeQ PF ρ χ F T hβ .amp + Ss.pinCoeff .amp * psiDotFn PF β .amp Uu Uv := by
    unfold sigmaDotFn psiDotFn refDot
    rw [hσ_deriv.deriv]
    have hcw_at : cwFn β = Ss.pinCoeff .weak := by dsimp only [cwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hca_at : caFn β = Ss.pinCoeff .amp := by dsimp only [caFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hpw_at : pwFn β = ys.modeQ PF ρ χ F T hβ .weak := by dsimp only [pwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hpa_at : paFn β = ys.modeQ PF ρ χ F T hβ .amp := by dsimp only [paFn]; simp only [hβ, ↓reduceDIte]; rfl
    rw [hcw_at, hca_at, hpw_at, hpa_at]; ring
  -- **(1a) Proof of `(fimiv7:bs)`**
  let qwFn : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .weak else 0
  let qaFn : ℝ → ℝ := fun t => if ht : βmin ≤ y.β t then (y.state t).modeQ PF ρ χ F T ht .amp else 0
  have hqw_d : HasDerivAt qwFn
      ((Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak + Ss.psiFn .weak gu gv + e * psiDotFn PF β .weak Uu Uv) s :=
    hq_deriv .weak hw_mem
  have hqa_d : HasDerivAt qaFn
      ((Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp + Ss.psiFn .amp gu gv + e * psiDotFn PF β .amp Uu Uv) s :=
    hq_deriv .amp ha_mem
  have hcw_t : HasDerivAt (fun t => cwFn (y.β t)) (deriv cwFn β * (β * e)) s :=
    hcw_d.hasDerivAt.comp s hdβ
  have hca_t : HasDerivAt (fun t => caFn (y.β t)) (deriv caFn β * (β * e)) s :=
    hca_d.hasDerivAt.comp s hdβ
  have hprod_sum : HasDerivAt (fun t => y.k t + (cwFn (y.β t) * qwFn t + caFn (y.β t) * qaFn t))
      (ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv) s := by
    have h1 := hdk.add ((hcw_t.mul hqw_d).add (hca_t.mul hqa_d))
    refine h1.congr_deriv ?_
    have hcw_at : cwFn β = Ss.pinCoeff .weak := by dsimp only [cwFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hca_at : caFn β = Ss.pinCoeff .amp := by dsimp only [caFn]; simp only [hβ, ↓reduceDIte]; rfl
    have hqw_at : qwFn s = ys.modeQ PF ρ χ F T hβ .weak := by dsimp only [qwFn]; split_ifs; rfl
    have hqa_at : qaFn s = ys.modeQ PF ρ χ F T hβ .amp := by dsimp only [qaFn]; split_ifs; rfl
    rw [hcw_at, hca_at, hqw_at, hqa_at, hdsigma_eq]
    unfold FiveModeData.sigmaFn; ring
  have hb_ev : (fun t => (y.state t).b) =ᶠ[𝓝 s]
      fun t => y.k t + (cwFn (y.β t) * qwFn t + caFn (y.β t) * qaFn t) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with t ht
    have hβt := hH3.1 t ht
    have hg0 := hH3.2.1 t ht hβt
    unfold ChartState.gaugeG FiveModeData.sigmaFn at hg0
    dsimp only [cwFn, caFn, qwFn, qaFn]
    simp only [hβt, ↓reduceDIte]
    change (y.state t).b = (y.state t).k +
      ((PF.five (y.state t).β hβt).pinCoeff .weak * (y.state t).modeQ PF ρ χ F T hβt .weak +
       (PF.five (y.state t).β hβt).pinCoeff .amp * (y.state t).modeQ PF ρ χ F T hβt .amp)
    unfold ChartState.modeQ; linarith only [hg0]
  have hdb_bs : HasDerivAt (fun t => (y.state t).b)
      (ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv) s :=
    hprod_sum.congr_of_eventuallyEq hb_ev
  refine ⟨hdb_bs, ?_⟩
  -- **(1b) Proof of `(fimiv7:hs)` via `HasDerivAt.unique` + `sigmaFn` linearity**
  have hdh : HasDerivAt y.h hs_v s := (hctx.hasDerivWithinAt_h hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hdb_A : HasDerivAt (fun t => (y.state t).b) (ys.A * hs_v) s := by
    have heq : (fun t => (y.state t).b) = fun t => (Real.exp (2 * y.h t) - 1) / 2 := rfl
    rw [heq]
    have h1 := (((hdh.const_mul 2).exp).sub_const 1).div_const 2
    refine h1.congr_deriv ?_; dsimp only [ys, ChartTraj.state]; unfold ChartState.A; ring
  have hAhs_eq : ys.A * hs_v =
      ks_v +
        Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
        Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
        Ss.sigmaFn gu gv + e * sigmaDotFn PF β Uu Uv :=
    hdb_A.unique hdb_bs
  -- Establish `MemLp` of the 4 additive pieces of `(gu, gv)`
  have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
  have hT_c2 : ContDiff ℝ 2 (T (y.τ s)) := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
  have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
    ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
  have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
    ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
  have hZu_c1 : ContDiffOn ℝ 1 (ys.rawZu ν ρ F) (Ici 0) := by
    have hf1 : ContDiffOn ℝ 1 (profF ν β) (Ici 0) :=
      (hprofF_c.of_le (by simp)).congr fun x hx => Dyn.V.profF_eq_pc1 hx
    have hF1 : ContDiffOn ℝ 1 (fun x => ys.q * ν * F (y.τ s) (ys.lam ρ * x)) (Ici 0) :=
      (contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn
    exact hF1.sub hf1
  have hZv_c1 : ContDiffOn ℝ 1 (ys.rawZv ν ρ T) (Ici 0) := by
    have hw1 : ContDiffOn ℝ 1 (profW ν β) (Ici 0) :=
      (hprofW_c.of_le (by simp)).congr fun x hx => Dyn.V.profW_eq_pc1 hx
    have hT1 : ContDiffOn ℝ 1 (fun x => ys.q * (T (y.τ s) (ys.lam ρ * x) - ys.Theta ρ)) (Ici 0) :=
      (contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn
    exact (hT1.sub hw1).add contDiffOn_const
  have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
  set Xi := ys.Xi ρ C.R
  have hXi_pos : 0 < Xi := div_pos C.hR_pos hlam_pos
  have hdilV_mem : ∀ (Z : ℝ → ℝ), ContDiffOn ℝ 1 Z (Ici 0) →
      MemLp (fun x => (dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x : ℂ)) 2 (ouMeasure a) := by
    intro Z hZ
    have hχZ_c1 : ContDiffOn ℝ 1 (fun x => χ (ys.lam ρ * x) * Z x) (Ici 0) :=
      (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul hZ
    have hd_Ici : ContinuousOn (derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0)) (Ici 0) :=
      ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hχZ_c1).2
    have hdw_eq : ∀ x > 0, deriv (fun yx => χ (ys.lam ρ * yx) * Z yx) x =
        derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0) x := fun x hx =>
      (derivWithin_of_mem_nhds (Ici_mem_nhds hx)).symm
    have hd_cont : ContinuousOn (fun x => dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x) (Ioi 0) :=
      (continuousOn_id.mul ((hd_Ici.mono Ioi_subset_Ici_self).congr fun x hx => hdw_eq x hx)).neg
    have hzero_far : ∀ x > 2 * Xi, dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x = 0 := fun x hx => by
      have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
      have hev : (fun yx => χ (ys.lam ρ * yx) * Z yx) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx] with yx hyx
        have hyx_gt : 2 * Xi < yx := mem_Ioi.mp hyx
        have h2R : 2 * C.R ≤ |ys.lam ρ * yx| := by
          rw [abs_of_pos (mul_pos hlam_pos (by linarith only [hXi_pos, hyx_gt]))]
          have h1 := mul_le_mul_of_nonneg_left hyx_gt.le hlam_pos.le
          nlinarith only [h1, hXi_mul]
        rw [hχ.2.2.2.2 _ h2R, zero_mul]
      unfold dilOp; rw [hev.deriv_eq, deriv_const, mul_zero, neg_zero]
    obtain ⟨Md, hMd⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((continuousOn_id.mul hd_Ici).neg.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
    refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Md) ha_pos hd_cont fun x hx => ?_
    by_cases hle : x ≤ 2 * Xi
    · have h1 := hMd x ⟨hx.le, hle⟩
      rw [Real.norm_eq_abs] at h1
      have heq : dilOp (fun yx => χ (ys.lam ρ * yx) * Z yx) x =
          -(x * derivWithin (fun yx => χ (ys.lam ρ * yx) * Z yx) (Ici 0) x) := by
        unfold dilOp; rw [hdw_eq x hx]
      rw [heq]; exact h1.trans (le_max_right 0 Md)
    · rw [hzero_far x (lt_of_not_ge hle), abs_zero]; exact le_max_left 0 Md
  have hdVu_mem : MemLp (fun x => (dilOp Vu x : ℂ)) 2 (ouMeasure a) := hdilV_mem _ hZu_c1
  have hdVv_mem : MemLp (fun x => (dilOp Vv x : ℂ)) 2 (ouMeasure a) := hdilV_mem _ hZv_c1
  have hFa_col := (hcol_all β hβ hβcol_s).2.1
  have hP_pos : 0 < refP ν β := by linarith only [(hF β hβF_s ν hν).2.2.2.1]
  have ha_eq : a = refA ν β := rfl
  have hFaU_mem : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * refP ν β) ha_pos 1
      ((hc β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
        have := hFa_col x hx.le; rw [ha_eq, pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
  have hFaV_mem : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
    memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * refP ν β) ha_pos 1
      ((hc β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
        have := hFa_col x hx.le; rw [ha_eq, pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
  -- Define the middle `(restU, restV)` matching `(fimiv7:hs)` verbatim and deduce `MemLp` by subtraction!
  set c_v := y.cVelOn ν (Icc s₀ S) s
  let restU : ℝ → ℝ := fun x =>
    nonlinExpOnlyU ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
      e * (refF0U ν β x - refSdotU ν β x) - μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x
  let restV : ℝ → ℝ := fun x =>
    nonlinExpOnlyV ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
      ε * ys.yh ν x - e * refSdotV ν β x + y.cutResV' ν ρ χ F T (Icc s₀ S) s x
  have hgu_split : gu = fun x =>
      ((c_v * dilOp Vu x + restU x) + (ys.b * e) * refFaDotU ν β x) + (ys.b * (2 * hs_v - ε)) * refFaU ν β x := by
    funext x; dsimp only [gu, restU, c_v, hs_v, e, μ, Vu, Vv, ys, β]; unfold ChartTraj.sourceGU_u'; ring
  have hgv_split : gv = fun x =>
      ((c_v * dilOp Vv x + restV x) + (ys.b * e) * refFaDotV ν β x) + (ys.b * (2 * hs_v - ε)) * refFaV ν β x := by
    funext x; dsimp only [gv, restV, c_v, hs_v, e, ε, Vu, Vv, ys, β]; unfold ChartTraj.sourceGU_v'; ring
  have hcmul_mem : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
    have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.const_mul (k : ℂ)
  have hadd_mem : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
    have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
    rw [heq]; exact hf.add hg
  have hrestU_mem : MemLp (fun x => (restU x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (restU x : ℂ)) = fun x =>
        (((gu x : ℂ) - ((c_v : ℂ) * (dilOp Vu x : ℂ))) - ((ys.b * e : ℝ) : ℂ) * (refFaDotU ν β x : ℂ)) -
        ((ys.b * (2 * hs_v - ε) : ℝ) : ℂ) * (refFaU ν β x : ℂ) := by
      funext x; rw [congrFun hgu_split x]; push_cast; ring
    rw [heq]
    exact ((hgu_mem.sub (hdVu_mem.const_mul _)).sub (hFaDotU_mem.const_mul _)).sub (hFaU_mem.const_mul _)
  have hrestV_mem : MemLp (fun x => (restV x : ℂ)) 2 (ouMeasure a) := by
    have heq : (fun x => (restV x : ℂ)) = fun x =>
        (((gv x : ℂ) - ((c_v : ℂ) * (dilOp Vv x : ℂ))) - ((ys.b * e : ℝ) : ℂ) * (refFaDotV ν β x : ℂ)) -
        ((ys.b * (2 * hs_v - ε) : ℝ) : ℂ) * (refFaV ν β x : ℂ) := by
      funext x; rw [congrFun hgv_split x]; push_cast; ring
    rw [heq]
    exact ((hgv_mem.sub (hdVv_mem.const_mul _)).sub (hFaDotV_mem.const_mul _)).sub (hFaV_mem.const_mul _)
  have hσ_gu_gv : Ss.sigmaFn gu gv =
      c_v * Ss.sigmaFn (dilOp Vu) (dilOp Vv) + Ss.sigmaFn restU restV +
      ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) +
      ys.b * (2 * hs_v - ε) * (1 - Ss.deltaG) := by
    rw [hgu_split, hgv_split,
      sigmaFn_add_of_memLp Ss
        (hadd_mem _ _ (hadd_mem _ _ (hcmul_mem _ _ hdVu_mem) hrestU_mem) (hcmul_mem _ _ hFaDotU_mem))
        (hadd_mem _ _ (hadd_mem _ _ (hcmul_mem _ _ hdVv_mem) hrestV_mem) (hcmul_mem _ _ hFaDotV_mem))
        (hcmul_mem _ _ hFaU_mem) (hcmul_mem _ _ hFaV_mem),
      sigmaFn_add_of_memLp Ss
        (hadd_mem _ _ (hcmul_mem _ _ hdVu_mem) hrestU_mem)
        (hadd_mem _ _ (hcmul_mem _ _ hdVv_mem) hrestV_mem)
        (hcmul_mem _ _ hFaDotU_mem) (hcmul_mem _ _ hFaDotV_mem),
      sigmaFn_add_of_memLp Ss (hcmul_mem _ _ hdVu_mem) (hcmul_mem _ _ hdVv_mem) hrestU_mem hrestV_mem,
      sigmaFn_smul_of_memLp Ss c_v hdVu_mem hdVv_mem,
      sigmaFn_smul_of_memLp Ss (ys.b * e) hFaDotU_mem hFaDotV_mem,
      sigmaFn_smul_of_memLp Ss (ys.b * (2 * hs_v - ε)) hFaU_mem hFaV_mem]
    have hdG : Ss.sigmaFn (refFaU ν β) (refFaV ν β) = 1 - Ss.deltaG := by
      unfold FiveModeData.deltaG; ring
    rw [hdG]
  have hc_def : c_v = 2 * a * ys.b - hs_v := rfl
  rw [hσ_gu_gv, hc_def] at hAhs_eq
  linarith only [hAhs_eq]

set_option maxHeartbeats 3200000 in
/-- **#26 Lemma `fimiv7:phase` (Exact phase equation and velocity bounds, paper line 25850).**
Proves `fimiv7_phase_statement'` verbatim from `filteredprepv6_pinned_statement'`,
`filteredprepv6_columns_statement'`, `filteredprepv6_rawreserve_statement'`,
`filteredprepv6_compatibility_statement'` (all Track EVI), `fimiv7_P32_profiles_proved`
(`DynVIIA4`, unconditional), `Need.mode_classical_C1` (`DynVIIA2`), and `Need.central_row_bounds`. -/
theorem fimiv7_phase_of {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ}
    (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) (χ : ℝ → ℝ)
    (hpinned : filteredprepv6_pinned_statement' PF C)
    (hcols : filteredprepv6_columns_statement' PF C)
    (hraw : filteredprepv6_rawreserve_statement' PF ρ C χ)
    (hcompat : filteredprepv6_compatibility_statement' PF ρ C χ)
    (hC1 : Need.mode_classical_C1 PF)
    (hcr : Need.central_row_bounds PF) :
    fimiv7_phase_statement' PF ρ C χ := by
  intro hχ
  by_cases hρ : 2 ≤ ρ
  · -- Main physical case `2 ≤ ρ`
    have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
    have hν1 : 1 / 2 ≤ ν := PF.hν1
    have hν2 : ν < 1 := PF.hν2
    have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
    have hρ1 : 1 ≤ ρ := by omega
    have hρR1 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
    have hp1 : 1 < pExp ρ := Dyn.V.one_lt_pExp_of_ge_two hρ
    have hp_le2 : pExp ρ ≤ 2 := by
      unfold pExp
      have hρ2 : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
      rw [div_le_iff₀ (by linarith only [hρ2])]; linarith only [hρ2]
    have hpm1 : 0 < pExp ρ - 1 := sub_pos.mpr hp1
    have hKp0 : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
    have hR0 : 0 < C.R := C.hR_pos
    have hM_pos : 0 < C.M := C.hM_pos
    -- Unpack all `M₀`-independent inputs FIRST so `Nh, Nb, Nem, Nς` do not depend on `M₀, ..., tp`!
    obtain ⟨βp1, hβp1_ge, hp1_all⟩ := fimiv7_phase_part1 PF hρ C hχ hcols hC1 hcr
    obtain ⟨Ncr, βcr, hβcr_ge, hcr_all⟩ := hcr
    obtain ⟨Npin, βpin, hβpin_ge, hpin_q⟩ := hpinned
    obtain ⟨Npin0, hpin0⟩ := hpin_q 0
    obtain ⟨Ncol, βcol, hβcol_ge, hcol_all⟩ := hcols
    obtain ⟨Ncom, βcom, hβcom_ge, hcom_all⟩ := hcompat hχ
    obtain ⟨Nprof, βprof, _, hprof_all⟩ := fimiv7_P32_profiles_proved hν1 hν2 C
    obtain ⟨Cpin, βpinfn, hCpin_pos, _, hpinfn_all⟩ := abs_pinFnAt_mul_P_le_of_stripSup hν1 hν2 PF.hwPin C
    obtain ⟨βSdot, _, hSdot_mem⟩ := memLp_refSdot_eventually hν1 hν2 C
    obtain ⟨βfw, _, hfw⟩ := filtWv_continuousOn_x PF
    obtain ⟨_, _, Cχ, hCχ_pos, hχd⟩ := isPhysCutoff_deriv_bounds hR0 hχ
    obtain ⟨βF, _, hF⟩ := refA_facts_eventually
    obtain ⟨βμ, _, hμ_as⟩ := refMu_asymp_canon hν1 hν2
    obtain ⟨βC, hC_diff⟩ := fixedCut_C1 canonColdFamily
    obtain ⟨βAs, hAs⟩ := ProfileC1.assemblev3_theorem canonColdFamily
    obtain ⟨βc, _, hc_prof⟩ := profile_continuousOn_eventually hν1 hν2
    obtain ⟨βT, hT_shape⟩ := thermal_shapes canonColdFamily
    obtain ⟨βFu, _, hF_up⟩ := Dyn.V.profF_global_upper
    obtain ⟨βB, _, hB_big⟩ := Dyn.V.chartB_large_bounds hρ C.hKminus_pos C.hKmp 8
      (2 * |Real.log (3 * C.R)| + 20)
    -- `bh ≤ 3` threshold via `posPoly_refA_mul_exp_neg_tendsto_zero`
    have hbh_lim : Tendsto (fun β => (|innerC0| + C.Kh * (3 * refA ν β)) / refP ν β) atTop (𝓝 0) := by
      have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
      have h1 := posPoly_refA_mul_exp_neg_tendsto_zero
        (PosPoly.linear (|innerC0| + 1) (3 * C.Kh) (by positivity) (by positivity))
        hν (show (0 : ℝ) < 1 / 2 by norm_num)
      refine squeeze_zero' ?_ ?_ h1
      · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
        have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
        have : 0 < refA ν β := by linarith only [hFb.1]
        have : 0 < refP ν β := by linarith only [hFb.2.2.2.1]
        positivity
      · filter_upwards [eventually_ge_atTop (max βF 2)] with β hβ
        have hFb := hF β (le_trans (le_max_left _ _) hβ) ν hν
        have ha_pos : 0 < refA ν β := by linarith only [hFb.1]
        have hP_ge : Real.exp (refA ν β / 2) ≤ refP ν β := hFb.2.2.2.2.2.2.1
        rw [div_le_iff₀ (lt_of_lt_of_le (Real.exp_pos _) hP_ge)]
        let L_st : PosPoly := PosPoly.linear (|innerC0| + 1) (3 * C.Kh) (by positivity) (by positivity)
        have hlin : |innerC0| + C.Kh * (3 * refA ν β) ≤ L_st.eval (refA ν β) := by
          dsimp only [L_st]; simp [PosPoly.linear, PosPoly.eval, Finset.sum_range_succ]; linarith only []
        have hexp : Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        calc |innerC0| + C.Kh * (3 * refA ν β)
            ≤ L_st.eval (refA ν β) * 1 := by rw [mul_one]; exact hlin
          _ = L_st.eval (refA ν β) * (Real.exp (-(1 / 2 * refA ν β)) * Real.exp (refA ν β / 2)) := by rw [hexp]
          _ = (L_st.eval (refA ν β) * Real.exp (-(1 / 2 * refA ν β))) * Real.exp (refA ν β / 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hP_ge (mul_nonneg (L_st.eval_nonneg ha_pos.le) (Real.exp_pos _).le)
    obtain ⟨βbh, hβbh⟩ := eventually_atTop.mp (hbh_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    -- Define the four `M₀, ..., tp`-independent `PosPoly`s
    let Nh : PosPoly := PosPoly.const (2 * Cpin + 1) (by positivity)
    let Nb : PosPoly := Ncr.add (PosPoly.const 1 one_pos)
    let Nem : PosPoly :=
      ((PosPoly.const 64 (by norm_num)).mul ((Ncr.pow 2).mul Nprof)).add (PosPoly.const 16 (by norm_num))
    let Nς : PosPoly :=
      (PosPoly.linear 2 2 two_pos two_pos.le).add
        (((PosPoly.const 2 two_pos).mul Nh).add ((PosPoly.const 4 (by norm_num)).mul Nem))
    refine ⟨Nh, Nb, Nem, Nς, fun M₀ Ng Nδ Nn Cstar S0 Ccap tp hCstar hS0 hCcap => ?_⟩
    -- Define `ϑh β = β ^ (-1/4)` and prove `Tendsto (fun β => ϑh β * (CD + Qstar + K)) atTop (𝓝 0)`
    let ϑh : ℝ → ℝ := fun β => β ^ (-(1 / 4 : ℝ))
    let P_sum : PosPoly := tp.CD.add (tp.Qstar.add tp.K)
    have hϑ_tendsto : Tendsto (fun β => ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) +
        tp.K.eval (refA ν β))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨βe, _, hbe⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le P_sum (show (0 : ℝ) < 1 / 4 by norm_num)
        (show (0 : ℝ) < ε / 2 by positivity)
      refine ⟨max (max βe βF) 2, fun β hβ => ?_⟩
      have hβe : βe ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
      have hβF' : βF ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
      have hβ2 : 2 ≤ β := le_trans (le_max_right _ _) hβ
      have ha_pos : 0 < refA ν β := by linarith only [(hF β hβF' ν hν).1]
      have hPsum_eq : P_sum.eval (refA ν β) =
          tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β) := by
        dsimp only [P_sum]; simp only [PosPoly.eval_add]; ring
      have h1 := hbe ν hν β hβe
      rw [hPsum_eq] at h1
      have hnn : 0 ≤ ϑh β * (tp.CD.eval (refA ν β) + tp.Qstar.eval (refA ν β) + tp.K.eval (refA ν β)) :=
        mul_nonneg (Real.rpow_nonneg (by linarith only [hβ2]) _)
          (add_nonneg (add_nonneg (tp.CD.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le))
            (tp.K.eval_nonneg ha_pos.le))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      dsimp only [ϑh]; linarith only [h1, hε]
    -- Unpack `M₀`-dependent inputs
    obtain ⟨Nraw, βraw, hβraw_ge, hraw_all⟩ := hraw hχ M₀ Ng Nδ Nn Cstar S0 Ccap hCstar hS0 hCcap
    obtain ⟨Nburn, βburn, _, hburn_all⟩ := burnDensity_xNorm_coarse hν1 hν2 hρ C hχ M₀ Ng Nδ Nn hCstar hS0 hCcap
    -- Collect asymptotic smallness thresholds (all via `Dyn.V.posPoly_refA_mul_rpow_neg_le`!)
    set cB : ℝ := ((ρ : ℝ) * C.Kplus) ^ (-pExp ρ)
    have hcB_pos : 0 < cB := Real.rpow_pos_of_pos (mul_pos hρ0 hKp0) _
    set C_B : ℝ := ((ρ : ℝ) * (C.Kminus / 2)) ^ (-pExp ρ)
    have hCB_pos : 0 < C_B := Real.rpow_pos_of_pos (mul_pos hρ0 (half_pos C.hKminus_pos)) _
    -- T1: Gauge smallness `(Ng + Nn + Nδ) * M₀ * β^{1 - p} ≤ 1 / 32` and raw smallness
    let Q_g : PosPoly := ((Ng.add (Nn.add Nδ)).add
      ((PosPoly.const 2 two_pos).mul (((Ncr.add (PosPoly.const 1 one_pos)).pow 2).mul
        (Nraw.add ((Ng.mul Ncol).add (PosPoly.const 1 one_pos)))))).mul M₀
    obtain ⟨βQ_g, _, hQ_g⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_g hpm1 (show (0 : ℝ) < 1 / 32 by norm_num)
    -- T2: `μ * β^{1/4}` smallness (using `μ ≤ 4 a^2 β^{-1/(2ν)}`, exponent `1/(2ν) - 1/4 > 1/4 > 0`)
    have hexp_μ : 0 < 1 / (2 * ν) - 1 / 4 := by
      have h1 : 1 / 2 < 1 / (2 * ν) := by
        rw [div_lt_div_iff₀ two_pos (by linarith only [hν1])]; linarith only [hν2]
      linarith only [h1]
    let Q_μ : PosPoly := (PosPoly.const 8 (by norm_num)).mul
      ((posOneAdd.pow 2).mul (Ncom.add ((Ncom.mul Ncr).add (Ncr.add (PosPoly.const 1 one_pos)))))
    obtain ⟨βQ_μ, _, hQ_μ⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_μ hexp_μ (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T3: `β^{1/4 - p}` and `β^{3/4 - p}` smallness (for dilation, modal, `Ḟ_a`, `e ≤ 1/2` terms)
    have hexp_p34 : 0 < pExp ρ - 3 / 4 := by linarith only [hp1]
    let Q_dil : PosPoly :=
      (((PosPoly.const 8 (by norm_num)).mul ((posOneAdd.mul (Ng.add (PosPoly.const 1 one_pos))).mul
        (((Ncr.pow 2).mul ((tp.CD.add (Npin0.mul tp.Qstar)).add (Npin0.add (PosPoly.const 1 one_pos)))).mul M₀))).add
      ((PosPoly.const 8 (by norm_num)).mul (posOneAdd.mul
        (((Ncr.pow 3).mul (Ncr.add (PosPoly.const 1 one_pos))).mul (Ng.add (PosPoly.const 1 one_pos)))))).add
      ((Ncr.add (PosPoly.const 1 one_pos)).mul (Ng.add (PosPoly.const 1 one_pos)))
    obtain ⟨βQ_dil, _, hQ_dil⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_dil hexp_p34 (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T4: `β^{-3/4}` smallness (for `Ncr^2 / P * β^{1/4}` and far-cutoff `Fa`)
    let Q_34 : PosPoly :=
      ((Ncr.pow 2).add ((PosPoly.const 40000 (by norm_num)).mul
        ((posOneAdd.mul (Ncr.add (PosPoly.const 1 one_pos))).mul ((Ncr.pow 2).mul Ncol))))
    obtain ⟨βQ_34, _, hQ_34⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_34 (show (0 : ℝ) < 3 / 4 by norm_num)
      (show (0 : ℝ) < 1 / 64 by norm_num)
    -- T5: Burning term & diffusion commutator vs `e + μ ≥ a / (2 p C_B) * β^{-p}`
    have hexp_burn : 0 < min (1 / 4 : ℝ) (pExp ρ - 1) := lt_min (by norm_num) hpm1
    let Q_burn : PosPoly :=
      (PosPoly.const (8 * pExp ρ * C_B * (1 + cB⁻¹)) (by positivity)).mul
        (((Ncr.pow 2).mul Nburn).mul (M₀.add (PosPoly.const 1 one_pos)))
    obtain ⟨βQ_burn, _, hQ_burn⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_burn hexp_burn (show (0 : ℝ) < 1 / 2 by norm_num)
    let Q_comm : PosPoly :=
      (PosPoly.const (2 * pExp ρ * C_B * 10 ^ 16 * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1)) (by positivity)).mul
        ((posOneAdd.pow 2).mul ((Ncr.pow 2).mul (Nn.add (PosPoly.const 2 two_pos))))
    obtain ⟨βQ_comm, _, hQ_comm⟩ := Dyn.V.posPoly_refA_mul_rpow_neg_le Q_comm (show (0 : ℝ) < 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num)
    -- Extra geometric thresholds for `cutPoint C.Kin P ≥ 0`, `300 * C.R ≤ P`, `1 ≤ bh ≤ 3`, `β ≥ 10`
    set βgeom : ℝ := max (max (max (300 * C.R + 2) (Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) + 10))
      (max (4 * (1 + |innerC0|) + 10) (Real.exp (C.M⁻¹ + 2) + 10))) (max βFu βbh)
    set βstar : ℝ :=
      max (max (max (max βcr βpin) (max βcol βcom)) (max (max βprof βpinfn) (max βp1 (max βSdot βfw))))
        (max (max (max (max βF βμ) (max βC βAs)) (max (max βc βT) (max βB βgeom)))
          (max (max (max βraw βburn) (max βQ_g βQ_μ)) (max (max βQ_dil βQ_34) (max βQ_burn βQ_comm))))
    have hβstar_min : βmin ≤ βstar :=
      le_trans hβcr_ge (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    refine ⟨ϑh, βstar, hϑ_tendsto, hβstar_min,
      fun F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβstar hβmin_all hH1 hH2 hH3 hTube => ?_⟩
    -- Unpack `βstar ≤ y.β s` for all `s ∈ Icc s₀ S`
    have hβ_all : ∀ s ∈ Icc s₀ S, βstar ≤ y.β s := fun s hs =>
      le_trans hβstar (chartPathCtx_beta_ge_init hctx.toChartPathCtx hH1 hs)
    have hβp1_all : ∀ s ∈ Icc s₀ S, βp1 ≤ y.β s := fun s hs =>
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) (hβ_all s hs)
    have hβraw_s₀ : βraw ≤ y.β s₀ :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβstar
    have hβburn_s₀ : βburn ≤ y.β s₀ :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβstar
    -- **(1) Exact ODEs `(fimiv7:bs)` and `(fimiv7:hs)` on `Ioo s₀ S`**
    have hpart1 := hp1_all F₀ T₀ F T τmax y s₀ S hctx hβp1_all hH3
    refine ⟨hpart1, ?_⟩
    -- **(2) First prove the main bound `|hs| ≤ Nh(a) CZ(a) Δ + ϑh(β) (CD + Qstar + K) Δ + Nem(a) (e + μ)` on `Ioo s₀ S`**
    have hraw_s := hraw_all F₀ T₀ F T τmax y s₀ S hctx hF₀ hT₀ hβraw_s₀ hβmin_all hH1 hH2
    have hburn_s := hburn_all F₀ T₀ F T τmax y s₀ S hctx hβburn_s₀ hH1 hH2
    have hhs_Ioo : ∀ s ∈ Ioo s₀ S,
        let ys := y.state s
        let a := ys.a ν
        let e := ys.speedE ν ρ
        let μ := ys.mu ν
        let Δ := deltaScale M₀ ρ a (y.β s)
        |derivWithin y.h (Icc s₀ S) s| ≤
          Nh.eval a * tp.CZ.eval a * Δ +
          ϑh (y.β s) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
          Nem.eval a * (e + μ) := by
      intro s hs
      have hs_cc : s ∈ Icc s₀ S := Ioo_subset_Icc_self hs
      have hβ : βmin ≤ y.β s := hβmin_all s hs_cc
      have hβ_ge : βstar ≤ y.β s := hβ_all s hs_cc
      -- Extract individual threshold bounds at `β = y.β s`
      have hβcr_s : βcr ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβpin_s : βpin ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβcol_s : βcol ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβcom_s : βcom ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
      have hβprof_s : βprof ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge
      have hβpinfn_s : βpinfn ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge
      have hβSdot_s : βSdot ≤ y.β s := le_trans (le_max_left _ _) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge)
      have hβfw_s : βfw ≤ y.β s := le_trans (le_max_right _ _) (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))) hβ_ge)
      have hβF_s : βF ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβμ_s : βμ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβAs_s : βAs ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβc_s : βc ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβT_s : βT ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβB_s : βB ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβgeom_s : βgeom ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
      have hβQg_s : βQ_g ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQμ_s : βQ_μ ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQdil_s : βQ_dil ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQ34_s : βQ_34 ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQburn_s : βQ_burn ≤ y.β s := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      have hβQcomm_s : βQ_comm ≤ y.β s := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
      -- Local shorthands
      set ys := y.state s
      set β := y.β s
      set a := refA ν β
      set P := refP ν β
      set μ := refMu ν β
      set e := ys.speedE ν ρ
      set ε := ys.eps ν ρ
      set B := ys.B ρ
      set Δ := deltaScale M₀ ρ a β
      set δ := Nδ.eval a * Δ
      set Ds := PF.coupled β hβ
      set Ss := PF.five β hβ
      set hs_v := derivWithin y.h (Icc s₀ S) s
      set ks_v := derivWithin y.k (Icc s₀ S) s
      set c_v := y.cVelOn ν (Icc s₀ S) s
      set Vu := ys.cutVu ν ρ χ F
      set Vv := ys.cutVv ν ρ χ T
      set Uu := ys.augUu ν ρ χ F
      set Uv := ys.augUv ν ρ χ T
      set Wu := ys.filtWu PF ρ χ F T hβ
      set Wv := ys.filtWv PF ρ χ F T hβ
      set Zu := ys.rawZu ν ρ F
      set Zv := ys.rawZv ν ρ T
      set Xi := ys.Xi ρ C.R
      set bh := cutPoint C.Kh P
      have hys_β : ys.β = β := rfl
      have hFs := hF β hβF_s ν hν
      have ha5 : 50000 ≤ a := hFs.1
      have ha_pos : 0 < a := by linarith only [ha5]
      have ha1 : 1 ≤ a := by linarith only [ha5]
      have hP8 : (10 : ℝ) ^ 8 ≤ P := hFs.2.2.2.1
      have hP_pos : 0 < P := by linarith only [hP8]
      have hP1 : 1 ≤ P := by linarith only [hP8]
      have hβP : β ≤ P := hFs.2.2.2.2.1
      have hP_hi : P ≤ 2 * β * a := hFs.2.2.2.2.2.1
      have hμ_pos : 0 < μ := hFs.2.2.2.2.2.2.2.1
      have hβ10 : 10 ≤ β := by
        have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) + 10 ≤ β :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s
        linarith only [h1, Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)]
      have hβ_pos : 0 < β := by linarith only [hβ10]
      have hβ1 : 1 ≤ β := by linarith only [hβ10]
      have hlogβ_le_a : Real.log β ≤ a := hFs.2.2.1
      have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
      have hH1s := hH1 s hs_cc
      have he_nn : 0 ≤ e := hH1s.2.2.1
      have he_hi : e ≤ Ng.eval a * β ^ (-pExp ρ) := hH1s.2.2.2.1
      have hB_lo : cB * β ^ pExp ρ ≤ B := by
        have hb := (Dyn.V.chartB_bounds hρ C.hKminus_pos hH1s.1 hH1s.2.1 hβ_pos).1
        have heq : (β / ((ρ : ℝ) * C.Kplus)) ^ pExp ρ = cB * β ^ pExp ρ := by
          dsimp only [cB]; rw [Real.div_rpow hβ_pos.le (mul_pos hρ0 hKp0).le, Real.rpow_neg (mul_pos hρ0 hKp0).le]; ring
        exact heq.symm.le.trans hb
      have hB_pos : 0 < B := lt_of_lt_of_le (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
      -- Unpack `hQ_g` smallness bounds
      have hQg_bd : ((Ng.eval a + Nn.eval a + Nδ.eval a) +
          2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ ≤ 1 / 32 := by
        have h1 := hQ_g ν hν β hβQg_s
        have heq : Q_g.eval a = ((Ng.eval a + Nn.eval a + Nδ.eval a) +
            2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * M₀.eval a := by
          dsimp only [Q_g]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; ring
        rw [heq, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at h1
        unfold Δ deltaScale; linarith only [h1]
      have hNgΔ : Ng.eval a * Δ ≤ 1 / 32 := by
        have hnn : 0 ≤ (Nn.eval a + Nδ.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
          have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le
          have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
          have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
        linarith only [hQg_bd, hnn]
      have hδ_le1 : δ ≤ 1 := by
        have hnn : 0 ≤ (Ng.eval a + Nn.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
          have := Ng.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le
          have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
          have := Ncol.eval_nonneg ha_pos.le; positivity
        dsimp only [δ]; linarith only [hQg_bd, hnn]
      have hraw_Δ : 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ ≤ 1 / 32 := by
        have hnn : 0 ≤ (Ng.eval a + Nn.eval a + Nδ.eval a) * Δ := by
          have := Ng.eval_nonneg ha_pos.le; have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le; positivity
        linarith only [hQg_bd, hnn]
      have hh_abs : |y.h s| ≤ 1 / 8 := by
        have h1 := hH1s.2.2.2.2
        change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
        linarith only [h1, hNgΔ, abs_nonneg ys.b, abs_nonneg c_v]
      have hb_le32 : |ys.b| ≤ 1 / 32 := by
        have h1 := hH1s.2.2.2.2
        change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
        linarith only [h1, hNgΔ, abs_nonneg (y.h s), abs_nonneg c_v]
      have hA_lo : 3 / 4 ≤ ys.A := by
        unfold ChartState.A
        have h1 : -(1 / 4 : ℝ) ≤ 2 * y.h s := by linarith only [(abs_le.mp hh_abs).1]
        have h2 : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
        exact (by norm_num : (3 / 4 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans (h2.trans (Real.exp_le_exp.mpr h1))
      have hA_hi : ys.A ≤ 2 := by
        unfold ChartState.A
        have h1 : 2 * y.h s ≤ 1 / 4 := by linarith only [(abs_le.mp hh_abs).2]
        have h2 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
          have := Real.add_one_le_exp (-(1 / 4 : ℝ))
          have hm : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
          nlinarith only [this, hm, Real.exp_pos (1 / 4 : ℝ)]
        exact (Real.exp_le_exp.mpr h1).trans h2
      have hε_le_em : ε ≤ e + 2 * μ := by
        unfold ε ChartState.eps ChartState.mu; rw [hys_β]; nlinarith only [hA_hi, hμ_pos]
      -- Lower bound `e + μ ≥ a / (2 p C_B) * β ^ (-p)`
      have hem_lo : a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) ≤ e + μ :=
        speedE_add_mu_lower_bound hρ C.hKminus_pos hys_β hβ10 hH1s.1 hh_abs ha_pos hμ_pos he_nn (hctx.denom_pos s hs_cc)
      -- Asymptotic bound on `μ * β ^ (1/4)`
      have hμ_rpow : μ ≤ 4 * a ^ 2 * β ^ (-(1 / (2 * ν))) := by
        have h1 := (hμ_as β hβμ_s).2
        have hsqrt : √(2 * a / (Real.pi * ν)) ≤ 2 * a := by
          have hden : (3 / 2 : ℝ) ≤ Real.pi * ν := by nlinarith only [Real.pi_gt_three, hν1]
          have hq : 2 * a / (Real.pi * ν) ≤ (2 * a) ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith only [ha1, hden]
          exact (Real.sqrt_le_sqrt hq).trans_eq (Real.sqrt_sq (by linarith only [ha_pos]))
        have h2 : Real.exp (-(a / (2 * ν))) ≤ β ^ (-(1 / (2 * ν))) := by
          rw [Real.rpow_def_of_pos hβ_pos]
          apply Real.exp_le_exp.mpr
          have hdiv : Real.log β / (2 * ν) ≤ a / (2 * ν) := div_le_div_of_nonneg_right hlogβ_le_a (by linarith only [hν1])
          linarith only [hdiv, show Real.log β * -(1 / (2 * ν)) = -(Real.log β / (2 * ν)) by ring]
        calc μ ≤ 2 * (a * √(2 * a / (Real.pi * ν)) * Real.exp (-(a / (2 * ν)))) := h1
          _ ≤ 2 * (a * (2 * a) * β ^ (-(1 / (2 * ν)))) := by gcongr
          _ = 4 * a ^ 2 * β ^ (-(1 / (2 * ν))) := by ring
      have hμ_Q : 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ ≤ ϑh β / 64 := by
        have h1 := hQ_μ ν hν β hβQμ_s
        have heq : Q_μ.eval a = 8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) := by
          dsimp only [Q_μ]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
        rw [heq] at h1
        have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
        have hpow_eq : β ^ (-(1 / (2 * ν))) = β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
        have hnn_f : 0 ≤ Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1 := by
          have := Ncom.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; positivity
        calc 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ
            ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (4 * a ^ 2 * β ^ (-(1 / (2 * ν)))) :=
              mul_le_mul_of_nonneg_left hμ_rpow (by positivity)
          _ = 8 * a ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β) := by
              rw [hpow_eq]; ring
          _ ≤ 8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * (β ^ (-(1 / (2 * ν) - 1 / 4)) * ϑh β) := by
              have hA : 8 * a ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) ≤
                  8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) := by gcongr
              exact mul_le_mul_of_nonneg_right hA
                (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (Real.rpow_nonneg hβ_pos.le _))
          _ = (8 * (a + 1) ^ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * β ^ (-(1 / (2 * ν) - 1 / 4))) * ϑh β := by ring
          _ ≤ (1 / 64) * ϑh β := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hβ_pos.le _)
          _ = ϑh β / 64 := by ring
      have hϑ_le1 : ϑh β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
      -- Unpack `hcr_all`, `hcom_all`, `hTube`, `hpin0`, `hcol_all`, `hprof_all`
      obtain ⟨hcr_m, hcr_σdot, hFaDot_x2, hFaDotU_mem, hFaDotV_mem⟩ := hcr_all β hβ hβcr_s
      have hw_mem : ModeIdx.weak ∈ centralModes := by simp [centralModes]
      have ha_mem : ModeIdx.amp ∈ centralModes := by simp [centralModes]
      have hcw_le : |Ss.pinCoeff .weak| ≤ Ncr.eval a / P := (hcr_m .weak hw_mem).1
      have hca_le : |Ss.pinCoeff .amp| ≤ Ncr.eval a / P := (hcr_m .amp ha_mem).1
      have hlw_le : |Ss.eig .weak| ≤ Ncr.eval a / P := (hcr_m .weak hw_mem).2.1
      have hla_le : |Ss.eig .amp| ≤ Ncr.eval a / P := (hcr_m .amp ha_mem).2.1
      have hψw_le : ‖Ss.psi .weak‖ ≤ Ncr.eval a := (hcr_m .weak hw_mem).2.2.1
      have hψa_le : ‖Ss.psi .amp‖ ≤ Ncr.eval a := (hcr_m .amp ha_mem).2.2.1
      have hσ_op : ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a u v := fun u v hu hv => by
        have h1 := abs_sigmaFn_le_of_bounds Ss (fun i hi => (hcr_m i hi).1) (fun i hi => (hcr_m i hi).2.2.1) hu hv
        linarith only [h1, show 2 * (Ncr.eval a / P) * Ncr.eval a * x2Norm a u v = 2 * Ncr.eval a ^ 2 / P * x2Norm a u v by ring]
      obtain ⟨hδG_bd, _, hcom_st⟩ := hcom_all β hβ hβcom_s
      obtain ⟨hT1_prep, hT1_pt, hT2_y0, hT3_pt, hT4_k, _, hT5_Q, _⟩ := hTube s hs_cc hβ
      change prepFnNorm a P C.H C.Jsp C.Kin (fun x => dilOp Wu x / (P * Δ)) (fun x => dilOp Wv x / (P * Δ)) ≤ tp.CD.eval a at hT1_prep
      change ∀ x ≥ 0, |dilOp Wu x| + |dilOp Wv x| ≤ tp.CD.eval a * P * Δ * (1 + x) ^ 4 at hT1_pt
      change y0FnNorm a P C.M (profEvalE ν β) Wu Wv ≤ tp.CZ.eval a * Δ at hT2_y0
      change ∀ x ≥ 0, |Wu x| + |Wv x| + |ys.remRu PF ρ χ F T hβ x| + |ys.remRv PF ρ χ F T hβ x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2 at hT3_pt
      change |y.k s| ≤ tp.K.eval a * Δ at hT4_k
      change |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ tp.Qstar.eval a * P * Δ at hT5_Q
      -- `|ys.b| ≤ (tp.K(a) + Ncr(a) * tp.Qstar(a)) * Δ`
      have hq_id : ys.b - y.k s = Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by
        have hg0 := hH3.2.1 s hs_cc hβ
        change ys.b - y.k s - (Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hg0
        linarith only [hg0]
      have hb_tube : |ys.b| ≤ (tp.K.eval a + Ncr.eval a * tp.Qstar.eval a) * Δ := by
        have hbeq : ys.b = y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by linarith only [hq_id]
        rw [hbeq]
        have htri : |y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
            |y.k s| + |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| := by
          have h1 : |y.k s + Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
              |y.k s| + |Ss.pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak| +
              |Ss.pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          rwa [abs_mul, abs_mul] at h1
        have hmod : |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤ Ncr.eval a * tp.Qstar.eval a * Δ := by
          have h1 : |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
              |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤
              (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
            have hA := mul_le_mul_of_nonneg_right hcw_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
            have hB := mul_le_mul_of_nonneg_right hca_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
            linarith only [hA, hB]
          calc |Ss.pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
                |Ss.pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp|
              ≤ (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := h1
            _ ≤ (Ncr.eval a / P) * (tp.Qstar.eval a * P * Δ) :=
                mul_le_mul_of_nonneg_left hT5_Q (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
            _ = Ncr.eval a * tp.Qstar.eval a * Δ := by field_simp [hP_pos.ne']
        linarith only [htri, hT4_k, hmod]
      have hb_tube' : |ys.b| ≤ (1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ := by
        have hKnn := tp.K.eval_nonneg ha_pos.le
        have hQnn := tp.Qstar.eval_nonneg ha_pos.le
        have hNnn := Ncr.eval_nonneg ha_pos.le
        have h1 : tp.K.eval a + Ncr.eval a * tp.Qstar.eval a ≤ (1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) := by
          nlinarith only [hKnn, hQnn, hNnn]
        exact hb_tube.trans (mul_le_mul_of_nonneg_right h1 hΔ_pos.le)
      -- **Core estimate on `|Ss.sigmaFn (dilOp Vu) (dilOp Vv)|` via `Vu = Wu + q_w χ_w + q_a χ_a`**
      have hσ_dV : |Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤
          2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ := by
        -- First prove `dilOp Vu = dilOp Wu + q_w * dilOp χ_w + q_a * dilOp χ_a` on `Ioi 0`
        have hVu_eq : Vu = fun x => Wu x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak x +
            ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp x := by
          funext x
          have hWu : Wu x = Vu x + ys.b * refFaU ν β x - y.k s * refFaU ν β x -
              ys.modeQ PF ρ χ F T hβ .weak * Ss.phiU .weak x -
              ys.modeQ PF ρ χ F T hβ .amp * Ss.phiU .amp x := by
            dsimp only [Wu, Vu, Ss, ys, β]
            unfold ChartState.filtWu ChartState.remRu ChartState.augUu
            simp only [ChartTraj.state]
            ring
          have hcw : Ss.chiU .weak x = Ss.phiU .weak x - Ss.pinCoeff .weak * refFaU ν β x := rfl
          have hca : Ss.chiU .amp x = Ss.phiU .amp x - Ss.pinCoeff .amp * refFaU ν β x := rfl
          rw [hWu, hcw, hca]
          linear_combination -refFaU ν β x * hq_id
        have hVv_eq : Vv = fun x => Wv x + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak x +
            ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp x := by
          funext x
          have hWv : Wv x = Vv x + ys.b * refFaV ν β x - y.k s * refFaV ν β x -
              ys.modeQ PF ρ χ F T hβ .weak * Ss.phiV .weak x -
              ys.modeQ PF ρ χ F T hβ .amp * Ss.phiV .amp x := by
            dsimp only [Wv, Vv, Ss, ys, β]
            unfold ChartState.filtWv ChartState.remRv ChartState.augUv
            simp only [ChartTraj.state]
            ring
          have hcw : Ss.chiV .weak x = Ss.phiV .weak x - Ss.pinCoeff .weak * refFaV ν β x := rfl
          have hca : Ss.chiV .amp x = Ss.phiV .amp x - Ss.pinCoeff .amp * refFaV ν β x := rfl
          rw [hWv, hcw, hca]
          linear_combination -refFaV ν β x * hq_id
        have hphi_diff : ∀ i : ModeIdx, ∀ x > 0,
            DifferentiableAt ℝ (Ss.phiU i) x ∧ DifferentiableAt ℝ (Ss.phiV i) x := fun i x hx => by
          have hd1 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).1, (Submodule.mem_prod.mp (Ss.phi i).2).1⟩).2.2.1 x hx
          have hd2 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).2, (Submodule.mem_prod.mp (Ss.phi i).2).2⟩).2.2.1 x hx
          have hev1 : Ss.phiU i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).1 z).re := by
            filter_upwards [Ioi_mem_nhds hx] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos (mem_Ioi.mp hz)]
          have hev2 : Ss.phiV i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).2 z).re := by
            filter_upwards [Ioi_mem_nhds hx] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos (mem_Ioi.mp hz)]
          exact ⟨(Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1).differentiableAt.congr_of_eventuallyEq hev1,
            (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd2).differentiableAt.congr_of_eventuallyEq hev2⟩
        have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
        have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
        have hode := ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).1
        have hpf'_hd : ∀ x > 0, HasDerivAt (profF' ν β)
            ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν) x := fun x hx => by
          have hev : profF' ν β =ᶠ[𝓝 x] ProfileC1.refF' canonK canonK' ν β := by
            filter_upwards [Ioi_mem_nhds hx] with z hz
            unfold profF'; split_ifs with h
            · rfl
            · exact absurd (mem_Ioi.mp hz).le h
          have h0 := (hode x hx.le).2.1.congr_of_eventuallyEq hev
          have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
          have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
          have h3 : ProfileC1.refF' canonK canonK' ν β x = profF' ν β x := (hev.eq_of_nhds).symm
          rw [h1, h2, h3] at h0; exact h0
        have hpw'_hd : ∀ x > 0, HasDerivAt (profW' ν β)
            (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a) x := fun x hx => by
          have hev : profW' ν β =ᶠ[𝓝 x] ProfileC1.refW' canonK canonK' ν β := by
            filter_upwards [Ioi_mem_nhds hx] with z hz
            unfold profW'; split_ifs with h
            · rfl
            · exact absurd (mem_Ioi.mp hz).le h
          have h0 := (hode x hx.le).2.2.2.congr_of_eventuallyEq hev
          have h1 : ProfileC1.refF canonK canonK' ν β x = profF ν β x := (Dyn.V.profF_eq_pc1 hx.le).symm
          have h2 : ProfileC1.refW canonK canonK' ν β x = profW ν β x := (Dyn.V.profW_eq_pc1 hx.le).symm
          have h3 : ProfileC1.refW' canonK canonK' ν β x = profW' ν β x := (hev.eq_of_nhds).symm
          rw [h1, h2, h3] at h0; exact h0
        have hFa_diff : ∀ x > 0, DifferentiableAt ℝ (refFaU ν β) x ∧ DifferentiableAt ℝ (refFaV ν β) x := fun x hx =>
          ⟨(differentiableAt_id.mul (hpf'_hd x hx).differentiableAt).neg,
            ((differentiableAt_id.mul (hpw'_hd x hx).differentiableAt).neg).sub (differentiableAt_const 2)⟩
        have hchi_diff : ∀ i : ModeIdx, ∀ x > 0,
            DifferentiableAt ℝ (Ss.chiU i) x ∧ DifferentiableAt ℝ (Ss.chiV i) x := fun i x hx =>
          ⟨(hphi_diff i x hx).1.sub ((hFa_diff x hx).1.const_mul _),
            (hphi_diff i x hx).2.sub ((hFa_diff x hx).2.const_mul _)⟩
        have hF_c2 : ContDiff ℝ 2 (F (y.τ s)) := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
        have hT_c2 : ContDiff ℝ 2 (T (y.τ s)) := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
        have hV_diff : ∀ x > 0, DifferentiableAt ℝ Vu x ∧ DifferentiableAt ℝ Vv x := fun x hx => by
          have hχd' : DifferentiableAt ℝ (fun z => χ (ys.lam ρ * z)) x :=
            (hχ.1.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)
          have hfd : DifferentiableAt ℝ (profF ν β) x :=
            (((hprofF_c.differentiableOn (by simp) x hx.le).differentiableAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => Dyn.V.profF_eq_pc1 (le_of_lt hz)))
          have hwd : DifferentiableAt ℝ (profW ν β) x :=
            (((hprofW_c.differentiableOn (by simp) x hx.le).differentiableAt (Ici_mem_nhds hx)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun z hz => Dyn.V.profW_eq_pc1 (le_of_lt hz)))
          have hZud : DifferentiableAt ℝ Zu x :=
            (((hF_c2.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)).const_mul _).sub hfd
          have hZvd : DifferentiableAt ℝ Zv x :=
            (((((hT_c2.differentiable (by simp) _).comp x ((differentiableAt_const _).mul differentiableAt_id)).sub
              (differentiableAt_const _)).const_mul _).sub hwd).add (differentiableAt_const _)
          exact ⟨hχd'.mul hZud, hχd'.mul hZvd⟩
        have hW_diff : ∀ x > 0, DifferentiableAt ℝ Wu x ∧ DifferentiableAt ℝ Wv x := fun x hx => by
          have hu : Wu = fun z => Vu z - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z -
              ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z := funext fun z => by rw [congrFun hVu_eq z]; ring
          have hv : Wv = fun z => Vv z - ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z -
              ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z := funext fun z => by rw [congrFun hVv_eq z]; ring
          rw [hu, hv]
          exact ⟨((hV_diff x hx).1.sub ((hchi_diff .weak x hx).1.const_mul _)).sub ((hchi_diff .amp x hx).1.const_mul _),
            ((hV_diff x hx).2.sub ((hchi_diff .weak x hx).2.const_mul _)).sub ((hchi_diff .amp x hx).2.const_mul _)⟩
        have hdVu_eq : ∀ x > 0, dilOp Vu x = dilOp Wu x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiU .weak) x +
            ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiU .amp) x := fun x hx => by
          unfold dilOp
          have hd1 : HasDerivAt (fun z => Wu z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiU .weak z +
              ys.modeQ PF ρ χ F T hβ .amp * Ss.chiU .amp z)
              (deriv Wu x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiU .weak) x +
                ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiU .amp) x) x :=
            ((hW_diff x hx).1.hasDerivAt.add ((hchi_diff .weak x hx).1.hasDerivAt.const_mul _)).add
              ((hchi_diff .amp x hx).1.hasDerivAt.const_mul _)
          rw [hVu_eq, hd1.deriv]; ring
        have hdVv_eq : ∀ x > 0, dilOp Vv x = dilOp Wv x + ys.modeQ PF ρ χ F T hβ .weak * dilOp (Ss.chiV .weak) x +
            ys.modeQ PF ρ χ F T hβ .amp * dilOp (Ss.chiV .amp) x := fun x hx => by
          unfold dilOp
          have hd1 : HasDerivAt (fun z => Wv z + ys.modeQ PF ρ χ F T hβ .weak * Ss.chiV .weak z +
              ys.modeQ PF ρ χ F T hβ .amp * Ss.chiV .amp z)
              (deriv Wv x + ys.modeQ PF ρ χ F T hβ .weak * deriv (Ss.chiV .weak) x +
                ys.modeQ PF ρ χ F T hβ .amp * deriv (Ss.chiV .amp) x) x :=
            ((hW_diff x hx).2.hasDerivAt.add ((hchi_diff .weak x hx).2.hasDerivAt.const_mul _)).add
              ((hchi_diff .amp x hx).2.hasDerivAt.const_mul _)
          rw [hVv_eq, hd1.deriv]; ring
        -- `MemLp` of `dilOp Wu/Wv` and `dilOp (chiU/chiV i)` (via `ContinuousOn` + polynomial bounds!)
        have hphiD_cont : ∀ i : ModeIdx, ContinuousOn (deriv (Ss.phiU i)) (Ioi 0) ∧ ContinuousOn (deriv (Ss.phiV i)) (Ioi 0) :=
          fun i => by
            have h1 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).1, (Submodule.mem_prod.mp (Ss.phi i).2).1⟩)
            have h2 := (ouRep_domain Ds.ha ⟨(Ss.phi i : H2Space a).2, (Submodule.mem_prod.mp (Ss.phi i).2).2⟩)
            refine ⟨(Complex.reCLM.continuous.comp_continuousOn (h1.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_,
              (Complex.reCLM.continuous.comp_continuousOn (h2.1.mono Ioi_subset_Ici_self)).congr fun x hx => ?_⟩
            · have hx0 : 0 < x := mem_Ioi.mp hx
              have hev : Ss.phiU i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).1 z).re := by
                filter_upwards [Ioi_mem_nhds hx0] with z hz; unfold FiveModeData.phiU; rw [abs_of_pos (mem_Ioi.mp hz)]
              exact (hev.deriv_eq).trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h1.2.2.1 x hx0)).deriv
            · have hx0 : 0 < x := mem_Ioi.mp hx
              have hev : Ss.phiV i =ᶠ[𝓝 x] fun z => (ouRep Ds.ha (Ss.phi i : H2Space a).2 z).re := by
                filter_upwards [Ioi_mem_nhds hx0] with z hz; unfold FiveModeData.phiV; rw [abs_of_pos (mem_Ioi.mp hz)]
              exact (hev.deriv_eq).trans (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (h2.2.2.1 x hx0)).deriv
        have hFaD_cont : ContinuousOn (deriv (refFaU ν β)) (Ioi 0) ∧ ContinuousOn (deriv (refFaV ν β)) (Ioi 0) := by
          have hpf'_c : ContinuousOn (profF' ν β) (Ioi 0) := fun x hx => (hpf'_hd x hx).continuousAt.continuousWithinAt
          have hpw'_c : ContinuousOn (profW' ν β) (Ioi 0) := fun x hx => (hpw'_hd x hx).continuousAt.continuousWithinAt
          have hpf_c : ContinuousOn (profF ν β) (Ioi 0) := (hc_prof β hβc_s).1.mono Ioi_subset_Ici_self
          have hpw_c : ContinuousOn (profW ν β) (Ioi 0) := (hc_prof β hβc_s).2.1.mono Ioi_subset_Ici_self
          refine ⟨?_, ?_⟩
          · have hcont : ContinuousOn (fun x => -(profF' ν β x +
                x * ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν))) (Ioi 0) :=
              (hpf'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpf'_c).sub
                ((continuousOn_const.sub (Real.continuous_exp.comp_continuousOn hpw_c)).mul hpf_c)).div_const ν))).neg
            refine hcont.congr fun x hx => ?_
            have hd : HasDerivAt (refFaU ν β)
                (-(profF' ν β x + x * ((a * x * profF' ν β x - (μ - Real.exp (profW ν β x)) * profF ν β x) / ν))) x :=
              (((hasDerivAt_id x).mul (hpf'_hd x (mem_Ioi.mp hx))).neg).congr_deriv (by simp only [id_eq]; ring)
            exact hd.deriv
          · have hcont : ContinuousOn (fun x => -(profW' ν β x +
                x * (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a))) (Ioi 0) :=
              (hpw'_c.add (continuousOn_id.mul ((((continuousOn_const.mul continuousOn_id).mul hpw'_c).sub
                ((continuousOn_const.mul (Real.continuous_exp.comp_continuousOn hpw_c)).mul hpf_c)).add continuousOn_const))).neg
            refine hcont.congr fun x hx => ?_
            have hd : HasDerivAt (refFaV ν β)
                (-(profW' ν β x + x * (a * x * profW' ν β x - 1 / ν * Real.exp (profW ν β x) * profF ν β x + 2 * a))) x :=
              ((((hasDerivAt_id x).mul (hpw'_hd x (mem_Ioi.mp hx))).neg).sub_const 2).congr_deriv (by simp only [id_eq]; ring)
            exact hd.deriv
        have hdchi_cont : ∀ i : ModeIdx, ContinuousOn (dilOp (Ss.chiU i)) (Ioi 0) ∧ ContinuousOn (dilOp (Ss.chiV i)) (Ioi 0) :=
          fun i => ⟨by
            refine (continuousOn_id.mul ((hphiD_cont i).1.sub ((continuousOn_const (c := Ss.pinCoeff i)).mul hFaD_cont.1))).neg.congr fun x hx => ?_
            have hd : HasDerivAt (Ss.chiU i) (deriv (Ss.phiU i) x - Ss.pinCoeff i * deriv (refFaU ν β) x) x :=
              (hphi_diff i x (mem_Ioi.mp hx)).1.hasDerivAt.sub ((hFa_diff x (mem_Ioi.mp hx)).1.hasDerivAt.const_mul _)
            dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
            unfold dilOp; rw [hd.deriv],
          by
            refine (continuousOn_id.mul ((hphiD_cont i).2.sub ((continuousOn_const (c := Ss.pinCoeff i)).mul hFaD_cont.2))).neg.congr fun x hx => ?_
            have hd : HasDerivAt (Ss.chiV i) (deriv (Ss.phiV i) x - Ss.pinCoeff i * deriv (refFaV ν β) x) x :=
              (hphi_diff i x (mem_Ioi.mp hx)).2.hasDerivAt.sub ((hFa_diff x (mem_Ioi.mp hx)).2.hasDerivAt.const_mul _)
            dsimp only [Pi.neg_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
            unfold dilOp; rw [hd.deriv]⟩
        have hdchi_mem : ∀ i ∈ centralModes,
            MemLp (fun x => (dilOp (Ss.chiU i) x : ℂ)) 2 (ouMeasure a) ∧
            MemLp (fun x => (dilOp (Ss.chiV i) x : ℂ)) 2 (ouMeasure a) := fun i hi => by
          have hpt := (hpin0 β hβ hβpin_s i hi).2.2.1
          exact ⟨memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Npin.eval a) ha_pos 3 (hdchi_cont i).1 fun x hx => by
              have := hpt x hx.le; linarith only [this, abs_nonneg (dilOp (Ss.chiV i) x)],
            memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Npin.eval a) ha_pos 3 (hdchi_cont i).2 fun x hx => by
              have := hpt x hx.le; linarith only [this, abs_nonneg (dilOp (Ss.chiU i) x)]⟩
        have hZu_c1 : ContDiffOn ℝ 1 Zu (Ici 0) :=
          ((contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn).sub
            ((hprofF_c.of_le (by simp)).congr fun x hx => Dyn.V.profF_eq_pc1 hx)
        have hZv_c1 : ContDiffOn ℝ 1 Zv (Ici 0) :=
          (((contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub
            ((hprofW_c.of_le (by simp)).congr fun x hx => Dyn.V.profW_eq_pc1 hx)).add contDiffOn_const
        have hdVu_cont : ContinuousOn (dilOp Vu) (Ioi 0) := by
          have hc1 : ContDiffOn ℝ 1 Vu (Ioi 0) :=
            (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul (hZu_c1.mono Ioi_subset_Ici_self)
          exact (continuousOn_id.mul ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hc1).2).congr fun x hx => by
            rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)])).neg
        have hdVv_cont : ContinuousOn (dilOp Vv) (Ioi 0) := by
          have hc1 : ContDiffOn ℝ 1 Vv (Ioi 0) :=
            (((hχ.1.of_le (by simp)).comp (contDiff_const.mul contDiff_id)).contDiffOn).mul (hZv_c1.mono Ioi_subset_Ici_self)
          exact (continuousOn_id.mul ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hc1).2).congr fun x hx => by
            rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)])).neg
        have hdWu_mem : MemLp (fun x => (dilOp Wu x : ℂ)) 2 (ouMeasure a) := by
          have hc : ContinuousOn (dilOp Wu) (Ioi 0) :=
            ((hdVu_cont.sub ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .weak)).mul (hdchi_cont .weak).1)).sub
              ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .amp)).mul (hdchi_cont .amp).1)).congr fun x hx => by
              dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith only [hdVu_eq x (mem_Ioi.mp hx)]
          exact memLp_ouMeasure_of_continuousOn_Ioi_poly (M := tp.CD.eval a * P * Δ) ha_pos 4 hc fun x hx => by
            have := hT1_pt x hx.le; linarith only [this, abs_nonneg (dilOp Wv x)]
        have hdWv_mem : MemLp (fun x => (dilOp Wv x : ℂ)) 2 (ouMeasure a) := by
          have hc : ContinuousOn (dilOp Wv) (Ioi 0) :=
            ((hdVv_cont.sub ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .weak)).mul (hdchi_cont .weak).2)).sub
              ((continuousOn_const (c := ys.modeQ PF ρ χ F T hβ .amp)).mul (hdchi_cont .amp).2)).congr fun x hx => by
              dsimp only [Pi.sub_apply, Pi.mul_apply]; linarith only [hdVv_eq x (mem_Ioi.mp hx)]
          exact memLp_ouMeasure_of_continuousOn_Ioi_poly (M := tp.CD.eval a * P * Δ) ha_pos 4 hc fun x hx => by
            have := hT1_pt x hx.le; linarith only [this, abs_nonneg (dilOp Wu x)]
        have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
          have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact hf.const_mul (k : ℂ)
        have hadd_m : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
            MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
          have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
          rw [heq]; exact hf.add hg
        have hσ_eq : Ss.sigmaFn (dilOp Vu) (dilOp Vv) =
            Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
            ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
            ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)) := by
          have h1 := sigmaFn_congr_Ioi Ss
            (hadd_m _ _ (hadd_m _ _ hdWu_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).1)) (hcmul_m _ _ (hdchi_mem .amp ha_mem).1))
            (hadd_m _ _ (hadd_m _ _ hdWv_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).2)) (hcmul_m _ _ (hdchi_mem .amp ha_mem).2))
            (fun x hx => (hdVu_eq x hx).symm) (fun x hx => (hdVv_eq x hx).symm)
          rw [← h1,
            sigmaFn_add_of_memLp Ss (hadd_m _ _ hdWu_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).1))
              (hadd_m _ _ hdWv_mem (hcmul_m _ _ (hdchi_mem .weak hw_mem).2))
              (hcmul_m _ _ (hdchi_mem .amp ha_mem).1) (hcmul_m _ _ (hdchi_mem .amp ha_mem).2),
            sigmaFn_add_of_memLp Ss hdWu_mem hdWv_mem
              (hcmul_m _ _ (hdchi_mem .weak hw_mem).1) (hcmul_m _ _ (hdchi_mem .weak hw_mem).2),
            sigmaFn_smul_of_memLp Ss _ (hdchi_mem .weak hw_mem).1 (hdchi_mem .weak hw_mem).2,
            sigmaFn_smul_of_memLp Ss _ (hdchi_mem .amp ha_mem).1 (hdchi_mem .amp ha_mem).2]
        -- Extract `x2Norm a (dilOp Wu) (dilOp Wv) ≤ tp.CD.eval a * √P * Δ` from `(T1)`
        have hcut_Kin : 0 ≤ cutPoint C.Kin P := by
          unfold cutPoint
          have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hlogP_ge : |innerC0| / C.Kin ≤ Real.log P := by
            have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
              (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
            linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKh_pos.le]
          have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by
            have h1 := (div_le_iff₀ hKin_pos).mp hlogP_ge
            linarith only [h1, le_abs_self innerC0]
          linarith only [div_nonneg hnum hP_pos.le]
        have hdW_x2 : x2Norm a (dilOp Wu) (dilOp Wv) ≤ tp.CD.eval a * √P * Δ := by
          have h1 := (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin).trans hT1_prep
          have hdiv_eq : x2Norm a (fun x => dilOp Wu x / (P * Δ)) (fun x => dilOp Wv x / (P * Δ)) =
              (P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv) := by
            have hfun1 : (fun x => dilOp Wu x / (P * Δ)) = fun x => (P * Δ)⁻¹ * dilOp Wu x := funext fun x => div_eq_inv_mul _ _
            have hfun2 : (fun x => dilOp Wv x / (P * Δ)) = fun x => (P * Δ)⁻¹ * dilOp Wv x := funext fun x => div_eq_inv_mul _ _
            rw [hfun1, hfun2, x2Norm_smul, abs_of_pos (inv_pos.mpr (mul_pos hP_pos hΔ_pos))]
          rw [hdiv_eq] at h1
          have hsqP_pos : 0 < √P := Real.sqrt_pos.mpr hP_pos
          have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ √P * Δ)
          have hsqP : √P * √P = P := Real.mul_self_sqrt hP_pos.le
          have hlhs : √P * Δ * (√P * ((P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv))) = x2Norm a (dilOp Wu) (dilOp Wv) := by
            have : √P * Δ * (√P * ((P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv))) =
                ((√P * √P) * Δ) * (P * Δ)⁻¹ * x2Norm a (dilOp Wu) (dilOp Wv) := by ring
            rw [this, hsqP, mul_inv_cancel₀ (mul_pos hP_pos hΔ_pos).ne', one_mul]
          linarith only [hmul, hlhs]
        have hdchi_x2 : ∀ i ∈ centralModes, x2Norm a (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i)) ≤ Npin0.eval a / √P :=
          fun i hi => by simpa only [pow_zero, one_mul] using (hpin0 β hβ hβpin_s i hi).2.1
        rw [hσ_eq]
        have htri : |Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
            ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)) +
            ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| ≤
            |Ss.sigmaFn (dilOp Wu) (dilOp Wv)| +
            |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak))| +
            |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| := by
          have h0 := (abs_add_le
              (Ss.sigmaFn (dilOp Wu) (dilOp Wv) +
                ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))
              (ys.modeQ PF ρ χ F T hβ .amp * Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp)))).trans
            (add_le_add (abs_add_le
              (Ss.sigmaFn (dilOp Wu) (dilOp Wv))
              (ys.modeQ PF ρ χ F T hβ .weak * Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak)))) le_rfl)
          rwa [abs_mul, abs_mul] at h0
        have h1 : |Ss.sigmaFn (dilOp Wu) (dilOp Wv)| ≤ 2 * Ncr.eval a ^ 2 / √P * tp.CD.eval a * Δ := by
          calc |Ss.sigmaFn (dilOp Wu) (dilOp Wv)|
              ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (dilOp Wu) (dilOp Wv) := hσ_op _ _ hdWu_mem hdWv_mem
            _ ≤ 2 * Ncr.eval a ^ 2 / P * (tp.CD.eval a * √P * Δ) :=
                mul_le_mul_of_nonneg_left hdW_x2 (by positivity)
            _ = 2 * Ncr.eval a ^ 2 / √P * tp.CD.eval a * Δ := by
                have hsqP0 := (Real.sqrt_pos.mpr hP_pos).ne'
                field_simp [hP_pos.ne', hsqP0]; rw [Real.sq_sqrt hP_pos.le]; ring
        have h2 : |ys.modeQ PF ρ χ F T hβ .weak| * |Ss.sigmaFn (dilOp (Ss.chiU .weak)) (dilOp (Ss.chiV .weak))| +
            |ys.modeQ PF ρ χ F T hβ .amp| * |Ss.sigmaFn (dilOp (Ss.chiU .amp)) (dilOp (Ss.chiV .amp))| ≤
            2 * Ncr.eval a ^ 2 / √P * (Npin0.eval a * tp.Qstar.eval a) * Δ := by
          have hσc : ∀ i ∈ centralModes, |Ss.sigmaFn (dilOp (Ss.chiU i)) (dilOp (Ss.chiV i))| ≤
              2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P) := fun i hi =>
            (hσ_op _ _ (hdchi_mem i hi).1 (hdchi_mem i hi).2).trans
              (mul_le_mul_of_nonneg_left (hdchi_x2 i hi) (by positivity))
          have hA := mul_le_mul_of_nonneg_left (hσc .weak hw_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have hB := mul_le_mul_of_nonneg_left (hσc .amp ha_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          have hsum : (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) *
              (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) ≤
              (tp.Qstar.eval a * P * Δ) * (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) :=
            mul_le_mul_of_nonneg_right hT5_Q (by have := Npin0.eval_nonneg ha_pos.le; positivity)
          have hsimp : (tp.Qstar.eval a * P * Δ) * (2 * Ncr.eval a ^ 2 / P * (Npin0.eval a / √P)) =
              2 * Ncr.eval a ^ 2 / √P * (Npin0.eval a * tp.Qstar.eval a) * Δ := by
            field_simp [hP_pos.ne', (Real.sqrt_pos.mpr hP_pos).ne']
          linarith only [hA, hB, hsum, hsimp]
        linarith only [htri, h1, h2]
      -- Bound `hQ_dil` consequences on `|σ(DV)|`, `2 a |b| |σ(DV)|`, and `|b| e |σ(Ḟ_a)|`
      have hQdil_bd := hQ_dil ν hν β hβQdil_s
      have hQdil_eq : Q_dil.eval a =
          8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
            (Npin0.eval a + 1)) * M₀.eval a)) +
          8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
          (Ncr.eval a + 1) * (Ng.eval a + 1) := by
        dsimp only [Q_dil]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
      rw [hQdil_eq] at hQdil_bd
      have hσ_dV_small : |Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤ 1 / 16 := by
        have hsqP_ge : β ^ (1 / 2 : ℝ) ≤ √P := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hβ_pos.le hβP (by norm_num)
        have hΔ_sqP : Δ / √P ≤ M₀.eval a * β ^ (1 / 2 - pExp ρ) := by
          unfold Δ deltaScale
          calc M₀.eval a * β ^ (1 - pExp ρ) / √P
              ≤ M₀.eval a * β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) :=
                div_le_div_of_nonneg_left (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
                  (Real.rpow_pos_of_pos hβ_pos _) hsqP_ge
            _ = M₀.eval a * (β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ)) := by ring
            _ = M₀.eval a * β ^ (1 / 2 - pExp ρ) := by rw [← Real.rpow_sub hβ_pos]; congr 2; ring
        have hpow_le : β ^ (1 / 2 - pExp ρ) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
          Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have hcoef : 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * M₀.eval a ≤
            Q_dil.eval a := by
          rw [hQdil_eq]
          have h1 : (1 : ℝ) ≤ a + 1 := by linarith only [ha1]
          have h2 : (1 : ℝ) ≤ Ng.eval a + 1 := by linarith only [Ng.eval_nonneg ha_pos.le]
          have h3 : tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a ≤
              (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1) := by
            linarith only [Npin0.eval_nonneg ha_pos.le]
          have hnn2 : 0 ≤ Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a := by
            have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
            have := tp.Qstar.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
          have hA : Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * M₀.eval a ≤
              Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg (Ncr.eval a))) (M₀.eval_nonneg ha_pos.le)
          have hB : (1 : ℝ) ≤ (a + 1) * (Ng.eval a + 1) := by nlinarith only [h1, h2]
          have hnn3 : 0 ≤ 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
              (Ncr.eval a + 1) * (Ng.eval a + 1) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
          nlinarith only [hA, hB, hnn2, hnn3]
        calc |Ss.sigmaFn (dilOp Vu) (dilOp Vv)|
            ≤ 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) := by
              linarith only [hσ_dV, show 2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ =
                2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) by ring]
          _ ≤ 2 * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (M₀.eval a * β ^ (-(pExp ρ - 3 / 4))) := by
              have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              exact mul_le_mul_of_nonneg_left (hΔ_sqP.trans (mul_le_mul_of_nonneg_left hpow_le (M₀.eval_nonneg ha_pos.le))) (by positivity)
          _ ≤ Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4)) := by
              rw [← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)
          _ ≤ 1 / 64 := by rw [hQdil_eq]; exact hQdil_bd
          _ ≤ 1 / 16 := by norm_num
      have hterm_dil : |2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
        have hb_g : |ys.b| ≤ Ng.eval a * Δ := by
          have h1 := hH1s.2.2.2.2; change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
          linarith only [h1, abs_nonneg (y.h s), abs_nonneg c_v]
        have hsqP_ge : β ^ (1 / 2 : ℝ) ≤ √P := by rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow hβ_pos.le hβP (by norm_num)
        have hΔ_sqP : Δ / √P ≤ M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
          have hpow : β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) = β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
            dsimp only [ϑh]; rw [← Real.rpow_sub hβ_pos, ← Real.rpow_add hβ_pos]; congr 1; ring
          unfold Δ deltaScale
          calc M₀.eval a * β ^ (1 - pExp ρ) / √P
              ≤ M₀.eval a * β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ) :=
                div_le_div_of_nonneg_left (mul_nonneg (M₀.eval_nonneg ha_pos.le) (Real.rpow_nonneg hβ_pos.le _))
                  (Real.rpow_pos_of_pos hβ_pos _) hsqP_ge
            _ = M₀.eval a * (β ^ (1 - pExp ρ) / β ^ (1 / 2 : ℝ)) := by ring
            _ = M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by rw [hpow]; ring
        have hCDQ : tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a ≤
            (Npin0.eval a + 1) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
          have := tp.K.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
          nlinarith only [this, tp.CD.eval_nonneg ha_pos.le, tp.Qstar.eval_nonneg ha_pos.le, tp.K.eval_nonneg ha_pos.le]
        have hcoef : 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a ≤ Q_dil.eval a := by
          rw [hQdil_eq]
          have h1 : a ≤ a + 1 := by linarith only []
          have h2 : Ng.eval a ≤ Ng.eval a + 1 := by linarith only []
          have h3 : Npin0.eval a + 1 ≤ (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1) := by
            have hCD := tp.CD.eval_nonneg ha_pos.le
            have hNp := Npin0.eval_nonneg ha_pos.le
            have hQs := tp.Qstar.eval_nonneg ha_pos.le
            nlinarith only [hCD, hNp, hQs]
          have hA : a * Ng.eval a ≤ (a + 1) * (Ng.eval a + 1) := mul_le_mul h1 h2 (Ng.eval_nonneg ha_pos.le) (by positivity)
          have hB : Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a ≤
              Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) + (Npin0.eval a + 1)) * M₀.eval a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)) (M₀.eval_nonneg ha_pos.le)
          have hAB := mul_le_mul hA hB
            (mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [Npin0.eval_nonneg ha_pos.le])) (M₀.eval_nonneg ha_pos.le))
            (mul_nonneg (by linarith only [ha1]) (by linarith only [Ng.eval_nonneg ha_pos.le]))
          have hnn2 : 0 ≤ 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) +
              (Ncr.eval a + 1) * (Ng.eval a + 1) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity
          have hnn1 : 0 ≤ (a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
              (Npin0.eval a + 1)) * M₀.eval a) := by
            have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
            have := Ng.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
          linarith only [hAB, hnn1, hnn2, show 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a =
            4 * (a * Ng.eval a * (Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a)) by ring]
        have hsum_nn : 0 ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; positivity
        calc 2 * a * |ys.b| * |Ss.sigmaFn (dilOp Vu) (dilOp Vv)|
            ≤ 2 * a * (Ng.eval a * Δ) * (2 * Ncr.eval a ^ 2 / √P * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * Δ) := by
              have h1 := mul_le_mul_of_nonneg_left hb_g (by positivity : 0 ≤ 2 * a)
              exact mul_le_mul h1 hσ_dV (abs_nonneg _) (by have := Ng.eval_nonneg ha_pos.le; positivity)
          _ = 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) * (Δ / √P) * Δ := by ring
          _ ≤ 4 * a * Ng.eval a * Ncr.eval a ^ 2 * ((Npin0.eval a + 1) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a)) *
                (M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) * ϑh β) * Δ := by
              have := Ng.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le
              have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              gcongr
          _ = (4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a * β ^ (-(pExp ρ - 3 / 4))) *
                ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by ring
          _ ≤ (1 / 64) * ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have h1 : 4 * a * Ng.eval a * Ncr.eval a ^ 2 * (Npin0.eval a + 1) * M₀.eval a * β ^ (-(pExp ρ - 3 / 4)) ≤ 1 / 64 := by
                have hA := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le (-(pExp ρ - 3 / 4)))
                rw [hQdil_eq] at hA; exact hA.trans hQdil_bd
              have hpos : 0 ≤ ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hsum_nn) hΔ_pos.le
              have := mul_le_mul_of_nonneg_right h1 hpos
              linarith only [this]
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have hpos : 0 ≤ ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
                mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) hsum_nn) hΔ_pos.le
              linarith only [hpos]
      -- **Far cutoff `σ((1 - χ) Fa)` estimate + `Xi ≥ 4`**
      have hlam_pos : 0 < ys.lam ρ := Real.exp_pos _
      have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
      have hXi_ge4 : 4 ≤ Xi := by
        have hBb := hB_big ν hν β hβB_s (y.K s) ⟨hH1s.1, hH1s.2.1⟩
        unfold Xi ChartState.Xi ChartState.lam
        have hXi_eq : C.R / Real.exp ((calW β - B) / 2 + y.h s) =
            Real.exp ((B - calW β) / 2 - y.h s + Real.log C.R) := by
          conv_rhs => rw [Real.exp_add, Real.exp_log hR0]
          rw [div_eq_mul_inv, ← Real.exp_neg, mul_comm]; congr 2; ring
        change 4 ≤ C.R / Real.exp ((calW β - B) / 2 + y.h s)
        rw [hXi_eq]
        have hlogR : -|Real.log (3 * C.R)| - 2 ≤ Real.log C.R := by
          have h1 : Real.log (3 * C.R) = Real.log 3 + Real.log C.R := Real.log_mul (by norm_num) hR0.ne'
          have hlog3 : Real.log 3 ≤ 2 := by
            have := Real.log_le_log (by norm_num) ((by linarith only [Real.add_one_le_exp (2 : ℝ)] : (3 : ℝ) ≤ Real.exp 2))
            rwa [Real.log_exp] at this
          linarith only [neg_abs_le (Real.log (3 * C.R)), h1, hlog3]
        have hexp4 : 4 ≤ Real.exp (4 : ℝ) := by linarith only [Real.add_one_le_exp (4 : ℝ)]
        have hBsub : calW β + (2 * |Real.log (3 * C.R)| + 20) ≤ B := hBb.2.2.1
        exact hexp4.trans (Real.exp_le_exp.mpr (by linarith only [hBsub, hlogR, (abs_le.mp hh_abs).2, abs_nonneg (Real.log (3 * C.R))]))
      have h1mχ_cont : Continuous (fun x => 1 - χ (ys.lam ρ * x)) :=
        continuous_const.sub (hχ.1.continuous.comp (continuous_const.mul continuous_id))
      have h1mχ_le1 : ∀ x, |1 - χ (ys.lam ρ * x)| ≤ 1 := fun x => by
        obtain ⟨h0, h1⟩ := hχ.2.2.1 (ys.lam ρ * x)
        rw [abs_of_nonneg (by linarith only [h1])]; linarith only [h0]
      have hFaU_mem : MemLp (fun x => (refFaU ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * P) ha_pos 1
          ((hc_prof β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
            have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
      have hFaV_mem : MemLp (fun x => (refFaV ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Ncol.eval a * P) ha_pos 1
          ((hc_prof β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
            have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
      have h1mχFa_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hFaU_mem hFaV_mem
      have hσ_1mχFa : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤ 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) := by
        -- Integral is supported on `Ioi Xi` since `1 - χ(lam * x) = 0` for `x ≤ Xi`
        have hx2_bd : x2Norm a (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) ≤ 10000 * Ncol.eval a * P * β ^ (-2 : ℝ) := by
          unfold x2Norm
          have hint_eq : (∫ x in Ioi (0 : ℝ),
              (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) =
              ∫ x in Ioi Xi,
                (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x := by
            refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume)
              (f := fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
                ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x)
              measurableSet_Ioi.nullMeasurableSet
              (Ioi_subset_Ioi (by linarith only [hXi_ge4]))
              (Filter.Eventually.of_forall fun x hx => ?_)
            have hxle : x ≤ Xi := le_of_not_gt hx.2
            have hR_le : |ys.lam ρ * x| ≤ C.R := by
              rw [abs_of_pos (mul_pos hlam_pos hx.1)]
              have h1 := mul_le_mul_of_nonneg_left hxle hlam_pos.le
              linarith only [h1, hXi_mul]
            rw [hχ.2.2.2.1 _ hR_le, sub_self, zero_mul, zero_mul, zero_pow two_ne_zero, add_zero, zero_mul]
          rw [hint_eq]
          have htail := gaussian_far_tail_poly ha1 hXi_ge4 2 (by norm_num)
          have hint_l : IntegrableOn (fun x =>
              (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) (Ioi Xi) := by
            have heq : (fun x => (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
                  ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x) =
                fun x => ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 * gw a x +
                  ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 * gw a x := by funext x; ring
            rw [heq]
            exact ((integrableOn_sq_mul_gw_of_memLp h1mχFa_mem.1).add
              (integrableOn_sq_mul_gw_of_memLp h1mχFa_mem.2.1)).mono_set (Ioi_subset_Ioi (by linarith only [hXi_ge4]))
          have hmono : ∫ x in Ioi Xi, (((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 +
                ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2) * gw a x ≤
              (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x := by
            rw [← integral_const_mul]
            refine setIntegral_mono_on hint_l (htail.1.const_mul _) measurableSet_Ioi fun x hx => ?_
            have hx0 : 0 ≤ x := by linarith only [hXi_ge4, mem_Ioi.mp hx]
            have hFa_x := (hcol_all β hβ hβcol_s).2.1 x hx0
            have hsq_m : (1 - χ (ys.lam ρ * x)) ^ 2 ≤ 1 := by
              rw [← sq_abs]; nlinarith only [h1mχ_le1 x, abs_nonneg (1 - χ (ys.lam ρ * x))]
            have hsq_uv : refFaU ν β x ^ 2 + refFaV ν β x ^ 2 ≤ (Ncol.eval a * P * (1 + x)) ^ 2 := by
              have h1 : refFaU ν β x ^ 2 + refFaV ν β x ^ 2 ≤ (|refFaU ν β x| + |refFaV ν β x|) ^ 2 := by
                rw [← sq_abs (refFaU ν β x), ← sq_abs (refFaV ν β x)]; nlinarith only [abs_nonneg (refFaU ν β x), abs_nonneg (refFaV ν β x)]
              exact h1.trans (pow_le_pow_left₀ (by positivity) hFa_x 2)
            have hsq_tot : ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 ≤
                (Ncol.eval a * P) ^ 2 * (1 + x) ^ 2 := by
              have h1 : ((1 - χ (ys.lam ρ * x)) * refFaU ν β x) ^ 2 + ((1 - χ (ys.lam ρ * x)) * refFaV ν β x) ^ 2 =
                  (1 - χ (ys.lam ρ * x)) ^ 2 * (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) := by ring
              rw [h1]
              exact (mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_m).trans
                (hsq_uv.trans_eq (by ring))
            have := mul_le_mul_of_nonneg_right hsq_tot (gw_pos a x).le
            linarith only [this]
          have hXi_exp : 256 * ((8 : ℕ).factorial : ℝ) * Real.exp (-(a * Xi ^ 2 / 4)) ≤ 10 ^ 8 * β ^ (-4 : ℝ) := by
            have hexp_le : Real.exp (-(a * Xi ^ 2 / 4)) ≤ β ^ (-4 : ℝ) := by
              rw [Real.rpow_def_of_pos hβ_pos]; apply Real.exp_le_exp.mpr
              have hXi2 : 16 ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
              have h1 : 4 * a ≤ a * Xi ^ 2 / 4 := by nlinarith only [ha5, hXi2]
              linarith only [h1, hlogβ_le_a]
            have hnum : 256 * ((8 : ℕ).factorial : ℝ) ≤ 10 ^ 8 := by norm_num [Nat.factorial]
            exact mul_le_mul hnum hexp_le (Real.exp_pos _).le (by positivity)
          have htot : (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x ≤ (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) ^ 2 := by
            have hβ4_eq : (β ^ (-2 : ℝ)) ^ 2 = β ^ (-4 : ℝ) := by
              rw [← Real.rpow_natCast (β ^ (-2 : ℝ)) 2, ← Real.rpow_mul hβ_pos.le]; congr 1; norm_num
            calc (Ncol.eval a * P) ^ 2 * ∫ x in Ioi Xi, (1 + x) ^ 2 * gw a x
                ≤ (Ncol.eval a * P) ^ 2 * (10 ^ 8 * β ^ (-4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left (htail.2.trans hXi_exp) (sq_nonneg _)
              _ = (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) ^ 2 := by rw [← hβ4_eq]; ring
          exact (Real.sqrt_le_sqrt (hmono.trans htot)).trans_eq
            (Real.sqrt_sq (by have := Ncol.eval_nonneg ha_pos.le; positivity))
        calc |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)|
            ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) := hσ_op _ _ h1mχFa_mem.1 h1mχFa_mem.2.1
          _ ≤ 2 * Ncr.eval a ^ 2 / P * (10000 * Ncol.eval a * P * β ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hx2_bd (by positivity)
          _ = 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) := by field_simp [hP_pos.ne']; ring
      have hQ34_bd := hQ_34 ν hν β hβQ34_s
      have hQ34_eq : Q_34.eval a = Ncr.eval a ^ 2 +
          40000 * ((a + 1) * (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a)) := by
        dsimp only [Q_34]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
      rw [hQ34_eq] at hQ34_bd
      have hσ_1mχFa_small : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤ 1 / 16 := by
        have h1 : 20000 * Ncr.eval a ^ 2 * Ncol.eval a ≤ Q_34.eval a := by
          rw [hQ34_eq]
          have hA : (1 : ℝ) ≤ (a + 1) * (Ncr.eval a + 1) := by nlinarith only [ha1, Ncr.eval_nonneg ha_pos.le]
          have hnn : 0 ≤ Ncr.eval a ^ 2 * Ncol.eval a := by have := Ncol.eval_nonneg ha_pos.le; positivity
          nlinarith only [hA, hnn, sq_nonneg (Ncr.eval a)]
        have hpow : β ^ (-2 : ℝ) ≤ β ^ (-(3 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        calc |Ss.sigmaFn _ _| ≤ 20000 * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) := hσ_1mχFa
          _ ≤ Q_34.eval a * β ^ (-(3 / 4 : ℝ)) := mul_le_mul h1 hpow (Real.rpow_nonneg hβ_pos.le _) (Q_34.eval_nonneg ha_pos.le)
          _ ≤ 1 / 64 := by rw [hQ34_eq]; exact hQ34_bd
          _ ≤ 1 / 16 := by norm_num
      -- **Bracket lower bound `1 / 2 ≤ B_eff`**
      set B_eff : ℝ := ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG) -
        Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)
      have h1mδG : |1 - Ss.deltaG| ≤ 1 / 16 := by
        have h1 : |1 - Ss.deltaG| ≤ Ncom.eval a * μ := by rwa [abs_sub_comm]
        have h2 : Ncom.eval a * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
          have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
          have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
          nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
        linarith only [h1, h2, hμ_Q, hϑ_le1]
      have hBeff_ge : 1 / 2 ≤ B_eff := by
        have h2bδ : |2 * ys.b * (1 - Ss.deltaG)| ≤ 1 / 16 := by
          rw [abs_mul, abs_mul, abs_two]
          have h1 := mul_le_mul hb_le32 h1mδG (abs_nonneg _) (by norm_num)
          linarith only [h1]
        dsimp only [B_eff]
        linarith only [hA_lo, (abs_le.mp hσ_dV_small).1, (abs_le.mp h2bδ).2, (abs_le.mp hσ_1mχFa_small).2]
      -- **Rewrite `(fimiv7:hs)` moving `hs_v * σ((1 - χ) Fa)` to the LHS (`hs_v * B_eff = rhs_tot`)**
      have hhs_eq := (hpart1 s hs hβ).2
      -- Prove `MemLp` for all profile, cutoff, and commutator pieces
      have hF0U_mem : MemLp (fun x => (refF0U ν β x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nprof.eval a * P ^ 2) ha_pos 2
          ((hc_prof β hβc_s).1.mono Ioi_subset_Ici_self) fun x hx => by
            have hpt := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).2 x hx.le
            change |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 at hpt
            linarith only [hpt, abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x), abs_nonneg (ys.yh ν x)]
      have hyh_mem : MemLp (fun x => (ys.yh ν x : ℂ)) 2 (ouMeasure a) :=
        memLp_ouMeasure_of_continuousOn_Ioi_poly (M := Nprof.eval a * P ^ 2) ha_pos 2
          (((hc_prof β hβc_s).2.1.sub continuousOn_const).mono Ioi_subset_Ici_self) fun x hx => by
            have hpt := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).2 x hx.le
            change |refF0U ν β x| + |refSdotU ν β x| + |refSdotV ν β x| + |ys.yh ν x| ≤ Nprof.eval a * P ^ 2 * (1 + x) ^ 2 at hpt
            linarith only [hpt, abs_nonneg (refF0U ν β x), abs_nonneg (refSdotU ν β x), abs_nonneg (refSdotV ν β x)]
      obtain ⟨hSdotU_mem, hSdotV_mem⟩ := hSdot_mem β hβSdot_s
      have h0_mem : MemLp (fun _ : ℝ => ((0 : ℝ) : ℂ)) 2 (ouMeasure a) := by
        simp only [Complex.ofReal_zero]
        exact (MemLp.zero : MemLp (0 : ℝ → ℂ) 2 (ouMeasure a))
      have hVu_mem : MemLp (fun x => (Vu x : ℂ)) 2 (ouMeasure a) := by
        have hF_c2 := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
        have hc : ContinuousOn Vu (Ici 0) :=
          (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((continuous_const.mul (hF_c2.continuous.comp (continuous_const.mul continuous_id))).continuousOn.sub
              (hc_prof β hβc_s).1)
        obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mv) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
        by_cases hle : x ≤ 2 * Xi
        · have := hMv x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mv)
        · have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hle) hlam_pos.le
            have hXi_mul : ys.lam ρ * Xi = C.R := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
            nlinarith only [h1, hXi_mul]
          unfold Vu ChartState.cutVu; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left 0 Mv
      have hVv_mem : MemLp (fun x => (Vv x : ℂ)) 2 (ouMeasure a) := by
        have hT_c2 := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
        have hc : ContinuousOn Vv (Ici 0) :=
          (hχ.1.continuous.comp (continuous_const.mul continuous_id)).continuousOn.mul
            ((((continuous_const.mul ((hT_c2.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const)).continuousOn).sub
              (hc_prof β hβc_s).2.1).add continuousOn_const)
        obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hc.mono (fun x (hx : x ∈ Icc 0 (2 * Xi)) => hx.1))
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mv) ha_pos (hc.mono Ioi_subset_Ici_self) fun x hx => ?_
        by_cases hle : x ≤ 2 * Xi
        · have := hMv x ⟨hx.le, hle⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mv)
        · have h2R : 2 * C.R ≤ |ys.lam ρ * x| := by
            rw [abs_of_pos (mul_pos hlam_pos hx)]
            have h1 := mul_le_mul_of_nonneg_left (le_of_not_ge hle) hlam_pos.le
            nlinarith only [h1, hXi_mul]
          unfold Vv ChartState.cutVv; rw [hχ.2.2.2.2 _ h2R, zero_mul, abs_zero]; exact le_max_left 0 Mv
      obtain ⟨hhs_burn_mem, hnu_mem, hnv_mem, hburn_xN⟩ := hburn_s s hs
      change MemLp (fun x => (burnDensity ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hhs_burn_mem
      change MemLp (fun x => (nonlinExpU ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hnu_mem
      change MemLp (fun x => (nonlinExpV ν ρ χ F T ys x : ℂ)) 2 (ouMeasure a) at hnv_mem
      change xNorm a (burnDensity ν ρ χ F T ys) ≤ Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹) at hburn_xN
      -- Commutator `diffCommU, diffCommV`
      let diffCommU : ℝ → ℝ := fun x =>
        ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zu x + 2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zu x
      let diffCommV : ℝ → ℝ := fun x =>
        ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Zv x + 2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Zv x
      have hZu_c1 : ContDiffOn ℝ 1 Zu (Ioi 0) := by
        have hF_c2 := hctx.sol.contDiffSpace_F (y.τ s) (hctx.τ_mem_Ioo hs)
        have hprofF_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refF canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.1
        exact ((contDiff_const.mul ((hF_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id))).contDiffOn).sub
          (((hprofF_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profF_eq_pc1 (le_of_lt hx))
      have hZv_c1 : ContDiffOn ℝ 1 Zv (Ioi 0) := by
        have hT_c2 := hctx.sol.contDiffSpace_T (y.τ s) (hctx.τ_mem_Ioo hs)
        have hprofW_c : ContDiffOn ℝ (⊤ : ℕ∞) (ProfileC1.refW canonK canonK' ν β) (Ici 0) :=
          ((hAs ν hν).2.2.2.2.2.2.2 β hβAs_s).2.2.2.2.2.2.1.2
        exact (((contDiff_const.mul (((hT_c2.of_le (by norm_num)).comp (contDiff_const.mul contDiff_id)).sub contDiff_const)).contDiffOn).sub
          (((hprofW_c.of_le (by simp)).mono Ioi_subset_Ici_self).congr fun x hx => Dyn.V.profW_eq_pc1 (le_of_lt hx))).add contDiffOn_const
      have hcomm_mem : ∀ (Z : ℝ → ℝ), ContDiffOn ℝ 1 Z (Ioi 0) →
          MemLp (fun x => ((ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Z x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Z x : ℝ) : ℂ)) 2 (ouMeasure a) := fun Z hZ => by
        have hZc : ContinuousOn Z (Ioi 0) := hZ.continuousOn
        have hZd : ContinuousOn (deriv Z) (Ioi 0) :=
          (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZ).2).congr fun x hx => by
            rw [derivWithin_of_mem_nhds (Ioi_mem_nhds hx)]
        have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
          (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
        have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
          (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
        have hcont : ContinuousOn (fun x => ys.lam ρ ^ 2 * deriv (deriv χ) (ys.lam ρ * x) * Z x +
            2 * ys.lam ρ * deriv χ (ys.lam ρ * x) * deriv Z x) (Ioi 0) :=
          ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
        have hsub : Icc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => by show 0 < x; linarith only [hXi_ge4, hx.1]
        obtain ⟨Mc, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcont.mono hsub)
        refine memLp_ouMeasure_of_continuousOn_Ioi_bdd (M := max 0 Mc) ha_pos hcont fun x hx => ?_
        by_cases hmem : x ∈ Icc Xi (2 * Xi)
        · have := hMc x hmem; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right 0 Mc)
        · have hzero : deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with hlt | hgt
            · have hltR : |ys.lam ρ * x| < C.R := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hlt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 1 := by
                filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with y hy
                exact hχ.2.2.2.1 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
            · have hgt2R : 2 * C.R < |ys.lam ρ * x| := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hgt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2R] with y hy
                exact hχ.2.2.2.2 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
          rw [hzero.1, hzero.2]; simp only [mul_zero, zero_mul, add_zero, abs_zero]; exact le_max_left 0 Mc
      have hcommU_mem : MemLp (fun x => (diffCommU x : ℂ)) 2 (ouMeasure a) := hcomm_mem Zu hZu_c1
      have hcommV_mem : MemLp (fun x => (diffCommV x : ℂ)) 2 (ouMeasure a) := hcomm_mem Zv hZv_c1
      have hcmul_m : ∀ (k : ℝ) (f : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => ((k * f x : ℝ) : ℂ)) 2 (ouMeasure a) := fun k f hf => by
        have heq : (fun x => ((k * f x : ℝ) : ℂ)) = fun x => (k : ℂ) * (f x : ℂ) := by funext x; push_cast; rfl
        rw [heq]; exact hf.const_mul (k : ℂ)
      have hadd_m : ∀ (f g : ℝ → ℝ), MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
          MemLp (fun x => ((f x + g x : ℝ) : ℂ)) 2 (ouMeasure a) := fun f g hf hg => by
        have heq : (fun x => ((f x + g x : ℝ) : ℂ)) = fun x => (f x : ℂ) + (g x : ℂ) := by funext x; push_cast; rfl
        rw [heq]; exact hf.add hg
      have h1mχF0_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hF0U_mem h0_mem
      have h1mχSd_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 hSdotU_mem hSdotV_mem
      have h1mχyh_mem := x2Norm_mul_bdd_le h1mχ_cont h1mχ_le1 h0_mem hyh_mem
      -- Split `Ss.sigmaFn restU restV` cleanly into its 10 bounded pieces!
      let restU : ℝ → ℝ := fun x =>
        nonlinExpOnlyU ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhU ν ρ ys Vu Vv x +
          e * (refF0U ν β x - refSdotU ν β x) - μ * Vu x + y.cutResU' ν ρ χ F T (Icc s₀ S) s x
      let restV : ℝ → ℝ := fun x =>
        nonlinExpOnlyV ν β Vu Vv x + χ (ys.lam ρ * x) * lawRemLhV ν ρ ys Vu Vv x +
          ε * ys.yh ν x - e * refSdotV ν β x + y.cutResV' ν ρ χ F T (Icc s₀ S) s x
      have hrest_split : Ss.sigmaFn restU restV =
          Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
          e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
          (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
          ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
          (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
          (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV +
          (-c_v) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x) +
          (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
          e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
          (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x) := by
        have hrestU_eq : restU = fun x =>
            ((((((((nonlinExpU ν ρ χ F T ys x + e * refF0U ν β x) + (-e) * refSdotU ν β x) +
              ε * 0) + (-μ) * Vu x) + (-1) * (ν * diffCommU x)) +
              (-c_v) * ((1 - χ (ys.lam ρ * x)) * refFaU ν β x)) +
              (-(2 * μ * ys.b + e)) * ((1 - χ (ys.lam ρ * x)) * refF0U ν β x)) +
              e * ((1 - χ (ys.lam ρ * x)) * refSdotU ν β x)) + (-ε) * 0 := by
          funext x
          have h1 := y.sourceGU_u'_eq_nonlinExpU ν ρ χ F T (Icc s₀ S) s x
          unfold ChartTraj.sourceGU_u' at h1
          dsimp only at h1
          have hmu_eq : (y.state s).mu ν = refMu ν (y.β s) := rfl
          rw [hmu_eq] at h1
          dsimp only [restU, diffCommU, c_v, e, μ, ε, Vu, Vv, Zu, ys, β]
          linarith only [h1]
        have hrestV_eq : restV = fun x =>
            ((((((((nonlinExpV ν ρ χ F T ys x + e * 0) + (-e) * refSdotV ν β x) +
              ε * ys.yh ν x) + (-μ) * 0) + (-1) * diffCommV x) +
              (-c_v) * ((1 - χ (ys.lam ρ * x)) * refFaV ν β x)) +
              (-(2 * μ * ys.b + e)) * 0) +
              e * ((1 - χ (ys.lam ρ * x)) * refSdotV ν β x)) +
              (-ε) * ((1 - χ (ys.lam ρ * x)) * ys.yh ν x) := by
          funext x
          have h1 := y.sourceGU_v'_eq_nonlinExpV ν ρ χ F T (Icc s₀ S) s x
          dsimp only at h1; unfold ChartTraj.sourceGU_v' at h1
          dsimp only [restV, diffCommV, c_v, e, μ, ε, Vu, Vv, Zv, ys, β]
          linarith only [h1]
        have hU1 := hadd_m _ _ hnu_mem (hcmul_m e _ hF0U_mem)
        have hV1 := hadd_m _ _ hnv_mem (hcmul_m e _ h0_mem)
        have hU2 := hadd_m _ _ hU1 (hcmul_m (-e) _ hSdotU_mem)
        have hV2 := hadd_m _ _ hV1 (hcmul_m (-e) _ hSdotV_mem)
        have hU3 := hadd_m _ _ hU2 (hcmul_m ε _ h0_mem)
        have hV3 := hadd_m _ _ hV2 (hcmul_m ε _ hyh_mem)
        have hU4 := hadd_m _ _ hU3 (hcmul_m (-μ) _ hVu_mem)
        have hV4 := hadd_m _ _ hV3 (hcmul_m (-μ) _ h0_mem)
        have hU5 := hadd_m _ _ hU4 (hcmul_m (-1) _ (hcmul_m ν _ hcommU_mem))
        have hV5 := hadd_m _ _ hV4 (hcmul_m (-1) _ hcommV_mem)
        have hU6 := hadd_m _ _ hU5 (hcmul_m (-c_v) _ h1mχFa_mem.1)
        have hV6 := hadd_m _ _ hV5 (hcmul_m (-c_v) _ h1mχFa_mem.2.1)
        have hU7 := hadd_m _ _ hU6 (hcmul_m (-(2 * μ * ys.b + e)) _ h1mχF0_mem.1)
        have hV7 := hadd_m _ _ hV6 (hcmul_m (-(2 * μ * ys.b + e)) _ h0_mem)
        have hU8 := hadd_m _ _ hU7 (hcmul_m e _ h1mχSd_mem.1)
        have hV8 := hadd_m _ _ hV7 (hcmul_m e _ h1mχSd_mem.2.1)
        rw [hrestU_eq, hrestV_eq,
          sigmaFn_add_of_memLp Ss hU8 hV8 (hcmul_m (-ε) _ h0_mem) (hcmul_m (-ε) _ h1mχyh_mem.2.1),
          sigmaFn_add_of_memLp Ss hU7 hV7 (hcmul_m e _ h1mχSd_mem.1) (hcmul_m e _ h1mχSd_mem.2.1),
          sigmaFn_add_of_memLp Ss hU6 hV6 (hcmul_m (-(2 * μ * ys.b + e)) _ h1mχF0_mem.1) (hcmul_m (-(2 * μ * ys.b + e)) _ h0_mem),
          sigmaFn_add_of_memLp Ss hU5 hV5 (hcmul_m (-c_v) _ h1mχFa_mem.1) (hcmul_m (-c_v) _ h1mχFa_mem.2.1),
          sigmaFn_add_of_memLp Ss hU4 hV4 (hcmul_m (-1) _ (hcmul_m ν _ hcommU_mem)) (hcmul_m (-1) _ hcommV_mem),
          sigmaFn_add_of_memLp Ss hU3 hV3 (hcmul_m (-μ) _ hVu_mem) (hcmul_m (-μ) _ h0_mem),
          sigmaFn_add_of_memLp Ss hU2 hV2 (hcmul_m ε _ h0_mem) (hcmul_m ε _ hyh_mem),
          sigmaFn_add_of_memLp Ss hU1 hV1 (hcmul_m (-e) _ hSdotU_mem) (hcmul_m (-e) _ hSdotV_mem),
          sigmaFn_add_of_memLp Ss hnu_mem hnv_mem (hcmul_m e _ hF0U_mem) (hcmul_m e _ h0_mem),
          sigmaFn_smul_of_memLp Ss e hF0U_mem h0_mem,
          sigmaFn_smul_of_memLp Ss (-e) hSdotU_mem hSdotV_mem,
          sigmaFn_smul_of_memLp Ss ε h0_mem hyh_mem,
          sigmaFn_smul_of_memLp Ss (-μ) hVu_mem h0_mem,
          sigmaFn_smul_of_memLp Ss (-1) (hcmul_m ν _ hcommU_mem) hcommV_mem,
          sigmaFn_smul_of_memLp Ss (-c_v) h1mχFa_mem.1 h1mχFa_mem.2.1,
          sigmaFn_smul_of_memLp Ss (-(2 * μ * ys.b + e)) h1mχF0_mem.1 h0_mem,
          sigmaFn_smul_of_memLp Ss e h1mχSd_mem.1 h1mχSd_mem.2.1,
          sigmaFn_smul_of_memLp Ss (-ε) h0_mem h1mχyh_mem.2.1]
      -- Now bound each of the remaining 11 RHS pieces cleanly!
      -- Piece 1: `|ks_v| ≤ Cpin * tp.CZ.eval a * Δ`
      have hT_ks : |ks_v| ≤ Cpin * tp.CZ.eval a * Δ := by
        have hks_eq : ks_v = ys.phik PF ρ χ F T hβ :=
          (hH3.2.2.1 s hs_cc hβ).derivWithin (hctx.uniqueDiffOn s hs_cc)
        have hphik_eq : ys.phik PF ρ χ F T hβ = P * pinFnAt wPin ν β Wu Wv :=
          ((hcom_st ys F T hβ rfl).2.2.2 (hH3.2.1 s hs_cc hβ)).1
        have hWv_cont : ContinuousOn Wv (Icc (1 / 4 : ℝ) 2) :=
          (hfw hχ hctx s hs_cc hβ hβfw_s).mono fun x hx => ⟨by linarith only [hx.1], by linarith only [hx.2]⟩
        have hstrip_bdd : BddAbove ((fun x => max |Wu x| |Wv x|) '' stripSet P C.M) := by
          refine ⟨tp.CP.eval a * P * Δ * (1 + (1 + (C.M * Real.log P + |innerC0|) / P)) ^ 2, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          have hx_le : x ≤ 1 + (C.M * Real.log P + |innerC0|) / P := by
            have h1 := (abs_le.mp hx.2).2; unfold etaCoord at h1
            have h2 : x - 1 ≤ (C.M * Real.log P + |innerC0|) / P := by
              rw [le_div_iff₀ hP_pos]; linarith only [h1, neg_abs_le innerC0]
            linarith only [h2]
          have hT3 := hT3_pt x hx.1
          have hmax : max |Wu x| |Wv x| ≤ tp.CP.eval a * P * Δ * (1 + x) ^ 2 :=
            max_le (by linarith only [hT3, abs_nonneg (Wv x), abs_nonneg (ys.remRu PF ρ χ F T hβ x), abs_nonneg (ys.remRv PF ρ χ F T hβ x)])
              (by linarith only [hT3, abs_nonneg (Wu x), abs_nonneg (ys.remRu PF ρ χ F T hβ x), abs_nonneg (ys.remRv PF ρ χ F T hβ x)])
          have h1x_sq : (1 + x) ^ 2 ≤ (1 + (1 + (C.M * Real.log P + |innerC0|) / P)) ^ 2 :=
            pow_le_pow_left₀ (by linarith only [hx.1]) (by linarith only [hx_le]) 2
          exact hmax.trans (mul_le_mul_of_nonneg_left h1x_sq (by have := tp.CP.eval_nonneg ha_pos.le; positivity))
        have hWv_bd : ∀ x ∈ stripSet P C.M, |Wv x| ≤ tp.CZ.eval a * Δ := fun x hx => by
          have h1 : |Wv x| ≤ stripSupFn P C.M Wu Wv :=
            (le_max_right |Wu x| |Wv x|).trans (le_csSup hstrip_bdd ⟨x, hx, rfl⟩)
          have h2 : stripSupFn P C.M Wu Wv ≤ y0FnNorm a P C.M (profEvalE ν β) Wu Wv := by
            unfold y0FnNorm
            linarith only [mul_nonneg (Real.rpow_nonneg ha_pos.le (-(1 / 4 : ℝ))) (xNorm_nonneg a (fun x => √(profEvalE ν β x) * Wu x))]
          exact h1.trans (h2.trans hT2_y0)
        rw [hks_eq, hphik_eq]
        have h1 := hpinfn_all β hβpinfn_s Wu Wv (tp.CZ.eval a * Δ)
          (mul_nonneg (tp.CZ.eval_nonneg ha_pos.le) hΔ_pos.le) hWv_cont hWv_bd
        linarith only [h1]
      -- Piece 2: `|c_w (λ_w + ε) q_w + c_a (λ_a + ε) q_a| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_mod : |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
          Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        have hε_bd : |ε| ≤ Ng.eval a * β ^ (-pExp ρ) + 2 * μ := by
          have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
          rw [abs_of_nonneg hε_nn]; linarith only [hε_le_em, he_hi]
        have hfac : ∀ i ∈ centralModes, |Ss.pinCoeff i * (Ss.eig i + ε)| ≤
            (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) := fun i hi => by
          rw [abs_mul]
          have hc := (hcr_m i hi).1
          have hl := (hcr_m i hi).2.1
          have h1 : |Ss.eig i + ε| ≤ Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ :=
            (abs_add_le _ _).trans (by linarith only [hl, hε_bd])
          exact mul_le_mul hc h1 (abs_nonneg _) (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
        have hrate : Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) ≤ ϑh β / 16 := by
          have hr1 : Ncr.eval a ^ 2 / P ≤ ϑh β / 64 := by
            have hP_rpow : β ^ (3 / 4 : ℝ) * (ϑh β)⁻¹ ≤ P := by
              have heq : β ^ (3 / 4 : ℝ) * (ϑh β)⁻¹ = β := by
                dsimp only [ϑh]; rw [← Real.rpow_neg hβ_pos.le, neg_neg, ← Real.rpow_add hβ_pos]; norm_num
              rw [heq]; exact hβP
            have h1 : Ncr.eval a ^ 2 / P ≤ Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) * ϑh β := by
              rw [div_le_iff₀ hP_pos]
              have hinv : 1 ≤ β ^ (-(3 / 4 : ℝ)) * ϑh β * P := by
                have hA : β ^ (-(3 / 4 : ℝ)) * ϑh β = β⁻¹ := by
                  dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos, show -(3 / 4 : ℝ) + -(1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
                rw [hA, inv_mul_eq_div, one_le_div hβ_pos]; exact hβP
              calc Ncr.eval a ^ 2 = Ncr.eval a ^ 2 * 1 := (mul_one _).symm
                _ ≤ Ncr.eval a ^ 2 * (β ^ (-(3 / 4 : ℝ)) * ϑh β * P) := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
                _ = Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) * ϑh β * P := by ring
            have h2 : Ncr.eval a ^ 2 * β ^ (-(3 / 4 : ℝ)) ≤ 1 / 64 := by
              have hnn : 0 ≤ 40000 * ((a + 1) * (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a)) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
              exact (mul_le_mul_of_nonneg_right (by linarith only [hnn] : Ncr.eval a ^ 2 ≤ _) (Real.rpow_nonneg hβ_pos.le _)).trans hQ34_bd
            exact h1.trans (by nlinarith only [h2, Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))])
          have hr2 : Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ)) ≤ ϑh β / 64 := by
            have hpow : β ^ (-pExp ρ) = β ^ (-(pExp ρ - 1 / 4)) * ϑh β := by
              dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; congr 1; ring
            have hpow2 : β ^ (-(pExp ρ - 1 / 4)) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
            have hcoef : Ncr.eval a * Ng.eval a ≤ Q_dil.eval a := by
              rw [hQdil_eq]
              have h1 : Ncr.eval a * Ng.eval a ≤ (Ncr.eval a + 1) * (Ng.eval a + 1) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; nlinarith only [this, Ncr.eval_nonneg ha_pos.le]
              have hnn : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                  (Npin0.eval a + 1)) * M₀.eval a)) +
                  8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by
                have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
                have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
              linarith only [h1, hnn]
            calc Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ))
                = (Ncr.eval a * Ng.eval a * β ^ (-(pExp ρ - 1 / 4))) * ϑh β := by rw [hpow]; ring
              _ ≤ (Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4))) * ϑh β := by
                  have hA := mul_le_mul hcoef hpow2 (Real.rpow_nonneg hβ_pos.le _) (Q_dil.eval_nonneg ha_pos.le)
                  exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg hβ_pos.le _)
              _ ≤ (1 / 64) * ϑh β := by rw [hQdil_eq]; exact mul_le_mul_of_nonneg_right hQdil_bd (Real.rpow_nonneg hβ_pos.le _)
              _ = ϑh β / 64 := by ring
          have hr3 : Ncr.eval a * (2 * μ) ≤ ϑh β / 64 := by
            have h1 : 2 * Ncr.eval a * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
              have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
              have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
              nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
            linarith only [h1, hμ_Q]
          have h1 : Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) =
              Ncr.eval a ^ 2 / P + Ncr.eval a * (Ng.eval a * β ^ (-pExp ρ)) + Ncr.eval a * (2 * μ) := by ring
          linarith only [h1, hr1, hr2, hr3, Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have htri : |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp| ≤
            (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) *
              (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
          have h1 := abs_add_le
            (Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak)
            (Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp)
          rw [abs_mul (Ss.pinCoeff .weak * (Ss.eig .weak + ε)),
            abs_mul (Ss.pinCoeff .amp * (Ss.eig .amp + ε))] at h1
          have hA := mul_le_mul_of_nonneg_right (hfac .weak hw_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have hB := mul_le_mul_of_nonneg_right (hfac .amp ha_mem) (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          linarith only [h1, hA, hB]
        have hsum_nn : 0 ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; positivity
        calc |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp|
            ≤ (Ncr.eval a / P) * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) *
                (tp.Qstar.eval a * P * Δ) :=
              htri.trans (mul_le_mul_of_nonneg_left hT5_Q (by have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity))
          _ = Ncr.eval a * (Ncr.eval a / P + Ng.eval a * β ^ (-pExp ρ) + 2 * μ) * tp.Qstar.eval a * Δ := by
              field_simp [hP_pos.ne']
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
              have hQle : tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
                linarith only [tp.CD.eval_nonneg ha_pos.le, tp.K.eval_nonneg ha_pos.le]
              have h1 := mul_le_mul hrate hQle (tp.Qstar.eval_nonneg ha_pos.le) (by positivity)
              exact mul_le_mul_of_nonneg_right h1 hΔ_pos.le
      -- Piece 3: `|-(2 a b) * σ((1-χ) Fa)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_farFa : |-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
          (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
        have hpow : β ^ (-2 : ℝ) ≤ β ^ (-(3 / 4 : ℝ)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
        have hcoef : 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a ≤ Q_34.eval a := by
          rw [hQ34_eq]
          have h1 : a ≤ a + 1 := by linarith only []
          have hnn : 0 ≤ (Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a) := by
            have := Ncr.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
          have hA := mul_le_mul_of_nonneg_right h1 hnn
          linarith only [hA, sq_nonneg (Ncr.eval a), show 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a =
            40000 * (a * ((Ncr.eval a + 1) * (Ncr.eval a ^ 2 * Ncol.eval a))) by ring]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have h1 : 2 * a * |ys.b| * |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| ≤
            (40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ)) *
              (tp.K.eval a + tp.Qstar.eval a) * Δ := by
          have hA := mul_le_mul_of_nonneg_left hb_tube' (by positivity : 0 ≤ 2 * a)
          have hB := mul_le_mul hA hσ_1mχFa (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; positivity)
          linarith only [hB]
        have h2 : 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ) ≤ ϑh β / 16 := by
          calc 40000 * a * (1 + Ncr.eval a) * Ncr.eval a ^ 2 * Ncol.eval a * β ^ (-2 : ℝ)
              ≤ Q_34.eval a * (β ^ (-(3 / 4 : ℝ)) * ϑh β) :=
                mul_le_mul hcoef hpow (Real.rpow_nonneg hβ_pos.le _) (Q_34.eval_nonneg ha_pos.le)
            _ = (Q_34.eval a * β ^ (-(3 / 4 : ℝ))) * ϑh β := by ring
            _ ≤ (1 / 64) * ϑh β := by rw [hQ34_eq]; exact mul_le_mul_of_nonneg_right hQ34_bd (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul h2 hKQ hKQ_nn (by positivity)) hΔ_pos.le)
      -- Piece 4: `|b * e * σ(Ḟ_a)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_FaDot : |ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_mul, abs_mul, abs_of_nonneg he_nn]
        have hσ_fd : |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| ≤ 2 * Ncr.eval a ^ 3 * √P := by
          have hP32 : P ^ (3 / 2 : ℝ) = P * √P := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hP_pos.le (by norm_num)]; congr 1; norm_num
          calc |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)|
              ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a (refFaDotU ν β) (refFaDotV ν β) := hσ_op _ _ hFaDotU_mem hFaDotV_mem
            _ ≤ 2 * Ncr.eval a ^ 2 / P * (Ncr.eval a * P ^ (3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hFaDot_x2 (by positivity)
            _ = 2 * Ncr.eval a ^ 3 * √P := by rw [hP32]; field_simp [hP_pos.ne']
        have hsqP_hi : √P ≤ 2 * a * β ^ (1 / 2 : ℝ) := by
          have ha2 : 2 * a ≤ (2 * a) ^ 2 := by nlinarith only [ha1]
          have h1 : P ≤ (2 * a) ^ 2 * β := by nlinarith only [hP_hi, ha2, hβ_pos]
          calc √P ≤ √((2 * a) ^ 2 * β) := Real.sqrt_le_sqrt h1
            _ = √((2 * a) ^ 2) * √β := Real.sqrt_mul (sq_nonneg _) _
            _ = 2 * a * β ^ (1 / 2 : ℝ) := by rw [Real.sqrt_sq (by linarith only [ha_pos]), Real.sqrt_eq_rpow]
        have hpow_eq : β ^ (1 / 2 : ℝ) * β ^ (-pExp ρ) = β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by
          dsimp only [ϑh]; rw [← Real.rpow_add hβ_pos, ← Real.rpow_add hβ_pos]; congr 1; ring
        have hrate : (1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ) ≤
            ϑh β / 16 := by
          have hcoef : 4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a ≤ Q_dil.eval a := by
            rw [hQdil_eq]
            have h1 : a ≤ a + 1 := by linarith only []
            have h2 : Ng.eval a ≤ Ng.eval a + 1 := by linarith only []
            have hA := mul_le_mul h1 h2 (Ng.eval_nonneg ha_pos.le) (by positivity)
            have hnn1 : 0 ≤ Ncr.eval a ^ 3 * (Ncr.eval a + 1) := by have := Ncr.eval_nonneg ha_pos.le; positivity
            have hnn2 : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                (Npin0.eval a + 1)) * M₀.eval a)) + (Ncr.eval a + 1) * (Ng.eval a + 1) := by
              have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
              have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
            have hB := mul_le_mul_of_nonneg_right hA hnn1
            have hB_nn : 0 ≤ (a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1)) :=
              mul_nonneg (mul_nonneg (by linarith only [ha1]) (by linarith only [Ng.eval_nonneg ha_pos.le])) hnn1
            calc 4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a
                = 4 * (a * Ng.eval a * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) := by ring
              _ ≤ 4 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) :=
                  mul_le_mul_of_nonneg_left hB (by norm_num)
              _ ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1))) := by linarith only [hB_nn]
              _ = 8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by ring
              _ ≤ _ := by linarith only [hnn2]
          calc (1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ)
              = (4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a) * (β ^ (1 / 2 : ℝ) * β ^ (-pExp ρ)) := by ring
            _ = (4 * a * Ncr.eval a ^ 3 * (1 + Ncr.eval a) * Ng.eval a) * β ^ (-(pExp ρ - 3 / 4)) * ϑh β := by rw [hpow_eq]; ring
            _ ≤ (Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4))) * ϑh β :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le _)) (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ (1 / 64) * ϑh β := by rw [hQdil_eq]; exact mul_le_mul_of_nonneg_right hQdil_bd (Real.rpow_nonneg hβ_pos.le _)
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        calc |ys.b| * e * |Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)|
            ≤ ((1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ) * (Ng.eval a * β ^ (-pExp ρ)) *
                (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) := by
              have h1 := mul_le_mul hb_tube' he_hi he_nn (by have := Ncr.eval_nonneg ha_pos.le; positivity)
              have h2 := hσ_fd.trans (mul_le_mul_of_nonneg_left hsqP_hi (by have := Ncr.eval_nonneg ha_pos.le; positivity))
              exact mul_le_mul h1 h2 (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; positivity)
          _ = ((1 + Ncr.eval a) * Ng.eval a * (2 * Ncr.eval a ^ 3 * (2 * a * β ^ (1 / 2 : ℝ))) * β ^ (-pExp ρ)) *
                (tp.K.eval a + tp.Qstar.eval a) * Δ := by ring
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hrate hKQ hKQ_nn (by positivity)) hΔ_pos.le
      -- Piece 5: `|-b * ε * (1 - δ_G)| ≤ (ϑh β / 16) * (CD + Qstar + K) * Δ`
      have hT_dG : |-(ys.b * ε * (1 - Ss.deltaG))| ≤
          (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        rw [abs_neg, abs_mul, abs_mul]
        have hε_le1 : |ε| ≤ 1 := by
          have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
          rw [abs_of_nonneg hε_nn]
          have h2μ : 2 * μ ≤ 1 / 2 := by
            have h1 : 2 * μ ≤ 2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
              have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
              have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
              nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
            linarith only [h1, hμ_Q, hϑ_le1]
          have he12 : e ≤ 1 / 2 := by
            have hNg_le : Ng.eval a ≤ Q_dil.eval a := by
              rw [hQdil_eq]
              have h1 : Ng.eval a ≤ (Ncr.eval a + 1) * (Ng.eval a + 1) := by
                have := Ncr.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; nlinarith only [this, Ncr.eval_nonneg ha_pos.le]
              have hnn : 0 ≤ 8 * ((a + 1) * (Ng.eval a + 1) * (Ncr.eval a ^ 2 * ((tp.CD.eval a + Npin0.eval a * tp.Qstar.eval a) +
                  (Npin0.eval a + 1)) * M₀.eval a)) +
                  8 * ((a + 1) * (Ncr.eval a ^ 3 * (Ncr.eval a + 1) * (Ng.eval a + 1))) := by
                have := tp.CD.eval_nonneg ha_pos.le; have := Npin0.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
                have := Ng.eval_nonneg ha_pos.le; have := Ncr.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le; positivity
              linarith only [h1, hnn]
            have hpow : β ^ (-pExp ρ) ≤ β ^ (-(pExp ρ - 3 / 4)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by norm_num)
            calc e ≤ Ng.eval a * β ^ (-pExp ρ) := he_hi
              _ ≤ Q_dil.eval a * β ^ (-(pExp ρ - 3 / 4)) :=
                  mul_le_mul hNg_le hpow (Real.rpow_nonneg hβ_pos.le _) (Q_dil.eval_nonneg ha_pos.le)
              _ ≤ 1 / 64 := by rw [hQdil_eq]; exact hQdil_bd
              _ ≤ 1 / 2 := by norm_num
          linarith only [hε_le_em, he12, h2μ]
        have hrate : (1 + Ncr.eval a) * |1 - Ss.deltaG| ≤ ϑh β / 16 := by
          have h1 : |1 - Ss.deltaG| ≤ Ncom.eval a * μ := by rwa [abs_sub_comm]
          have h2 : (1 + Ncr.eval a) * (Ncom.eval a * μ) ≤
              2 * (Ncom.eval a + Ncom.eval a * Ncr.eval a + Ncr.eval a + 1) * μ := by
            have hNcom_nn := Ncom.eval_nonneg ha_pos.le; have hNcr_nn := Ncr.eval_nonneg ha_pos.le
            have hprod_nn : 0 ≤ Ncom.eval a * Ncr.eval a := mul_nonneg hNcom_nn hNcr_nn
            nlinarith only [hNcom_nn, hNcr_nn, hprod_nn, hμ_pos]
          calc (1 + Ncr.eval a) * |1 - Ss.deltaG|
              ≤ (1 + Ncr.eval a) * (Ncom.eval a * μ) := mul_le_mul_of_nonneg_left h1 (by have := Ncr.eval_nonneg ha_pos.le; positivity)
            _ ≤ ϑh β / 64 := h2.trans hμ_Q
            _ ≤ ϑh β / 16 := by linarith only [Real.rpow_nonneg hβ_pos.le (-(1 / 4 : ℝ))]
        have hKQ : tp.K.eval a + tp.Qstar.eval a ≤ tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a := by
          linarith only [tp.CD.eval_nonneg ha_pos.le]
        have hKQ_nn : 0 ≤ tp.K.eval a + tp.Qstar.eval a := add_nonneg (tp.K.eval_nonneg ha_pos.le) (tp.Qstar.eval_nonneg ha_pos.le)
        calc |ys.b| * |ε| * |1 - Ss.deltaG|
            ≤ ((1 + Ncr.eval a) * (tp.K.eval a + tp.Qstar.eval a) * Δ) * 1 * |1 - Ss.deltaG| :=
              mul_le_mul_of_nonneg_right (mul_le_mul hb_tube' hε_le1 (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)) (abs_nonneg _)
          _ = ((1 + Ncr.eval a) * |1 - Ss.deltaG|) * (tp.K.eval a + tp.Qstar.eval a) * Δ := by ring
          _ ≤ (ϑh β / 16) * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hrate hKQ hKQ_nn (by positivity)) hΔ_pos.le
      -- Piece 6: `|e * sigmaDotFn PF β Uu Uv| ≤ e`
      have hraw_x2 : x2Norm a Vu Vv ≤ Nraw.eval a * P * Δ := by
        have h1 := (hraw_s s hs_cc hβ).2.1
        change x2Norm a Vu Vv + √(xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2) ≤ Nraw.eval a * P * Δ at h1
        linarith only [h1, Real.sqrt_nonneg (xTildeNorm a Vu ^ 2 + xTildeNorm a Vv ^ 2)]
      have hT_σdot : |e * sigmaDotFn PF β Uu Uv| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_of_nonneg he_nn]
        have hUu_m : MemLp (fun x => (Uu x : ℂ)) 2 (ouMeasure a) := hadd_m _ _ hVu_mem (hcmul_m _ _ hFaU_mem)
        have hUv_m : MemLp (fun x => (Uv x : ℂ)) 2 (ouMeasure a) := hadd_m _ _ hVv_mem (hcmul_m _ _ hFaV_mem)
        have hFa_x2 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ Ncol.eval a * P := by
          have h1 : x2Norm a (refFaU ν β) (refFaV ν β) ≤ √(xTildeNorm a (refFaU ν β) ^ 2 + xTildeNorm a (refFaV ν β) ^ 2) := by
            unfold x2Norm xTildeNorm
            have hI1 : 0 ≤ ∫ x in Ioi (0 : ℝ), refFaU ν β x ^ 2 * gwHalf a x :=
              setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            have hI2 : 0 ≤ ∫ x in Ioi (0 : ℝ), refFaV ν β x ^ 2 * gwHalf a x :=
              setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
            rw [Real.sq_sqrt hI1, Real.sq_sqrt hI2]
            refine Real.sqrt_le_sqrt ?_
            have hgw_half : ∀ x, gw a x ≤ gwHalf a x := fun x => by
              unfold gw gwHalf; exact Real.exp_le_exp.mpr (by nlinarith only [ha_pos, sq_nonneg x])
            have hint1 : IntegrableOn (fun x => refFaU ν β x ^ 2 * gwHalf a x) (Ioi 0) := by
              have h1 := memLp_ouMeasure_of_continuousOn_Ioi_poly (a := a / 2) (M := Ncol.eval a * P) (half_pos ha_pos) 1
                ((hc_prof β hβc_s).2.2.1.mono Ioi_subset_Ici_self) fun x hx => by
                  have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaV ν β x)]
              have hgw_eq : (fun x => refFaU ν β x ^ 2 * gw (a / 2) x) = fun x => refFaU ν β x ^ 2 * gwHalf a x := by
                funext x; unfold gw gwHalf; congr 2; ring
              rw [← hgw_eq]; exact integrableOn_sq_mul_gw_of_memLp h1
            have hint2 : IntegrableOn (fun x => refFaV ν β x ^ 2 * gwHalf a x) (Ioi 0) := by
              have h1 := memLp_ouMeasure_of_continuousOn_Ioi_poly (a := a / 2) (M := Ncol.eval a * P) (half_pos ha_pos) 1
                ((hc_prof β hβc_s).2.2.2.mono Ioi_subset_Ici_self) fun x hx => by
                  have := (hcol_all β hβ hβcol_s).2.1 x hx.le; rw [pow_one]; linarith only [this, abs_nonneg (refFaU ν β x)]
              have hgw_eq : (fun x => refFaV ν β x ^ 2 * gw (a / 2) x) = fun x => refFaV ν β x ^ 2 * gwHalf a x := by
                funext x; unfold gw gwHalf; congr 2; ring
              rw [← hgw_eq]; exact integrableOn_sq_mul_gw_of_memLp h1
            rw [← integral_add hint1 hint2]
            have hint_l : IntegrableOn (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) (Ioi 0) := by
              have heq : (fun x => (refFaU ν β x ^ 2 + refFaV ν β x ^ 2) * gw a x) =
                  fun x => refFaU ν β x ^ 2 * gw a x + refFaV ν β x ^ 2 * gw a x := by funext x; ring
              rw [heq]; exact (integrableOn_sq_mul_gw_of_memLp hFaU_mem).add (integrableOn_sq_mul_gw_of_memLp hFaV_mem)
            refine setIntegral_mono_on hint_l (hint1.add hint2) measurableSet_Ioi fun x _ => ?_
            have := mul_le_mul_of_nonneg_left (hgw_half x) (add_nonneg (sq_nonneg (refFaU ν β x)) (sq_nonneg (refFaV ν β x)))
            linarith only [this]
          exact h1.trans (hcol_all β hβ hβcol_s).2.2.1
        have hU_x2 : x2Norm a Uu Uv ≤ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a) * P * Δ := by
          have hb_g : |ys.b| ≤ Ng.eval a * Δ := by
            have h1 := hH1s.2.2.2.2; change |ys.b| + |y.h s| + |c_v| ≤ Ng.eval a * Δ at h1
            linarith only [h1, abs_nonneg (y.h s), abs_nonneg c_v]
          have h1 := x2Norm_add_le_two hVu_mem hVv_mem (hcmul_m ys.b _ hFaU_mem) (hcmul_m ys.b _ hFaV_mem)
          rw [x2Norm_smul] at h1
          change x2Norm a Uu Uv ≤ 2 * (x2Norm a Vu Vv + |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β)) at h1
          have h2 : |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β) ≤ Ng.eval a * Ncol.eval a * P * Δ := by
            calc |ys.b| * x2Norm a (refFaU ν β) (refFaV ν β)
                ≤ (Ng.eval a * Δ) * (Ncol.eval a * P) := mul_le_mul hb_g hFa_x2 (x2Norm_nonneg _ _ _) (by have := Ng.eval_nonneg ha_pos.le; positivity)
              _ = Ng.eval a * Ncol.eval a * P * Δ := by ring
          linarith only [h1, hraw_x2, h2]
        have hσd_le : |sigmaDotFn PF β Uu Uv| ≤ 1 := by
          have h1 := hcr_σdot Uu Uv hUu_m hUv_m
          have hNcr_le : Ncr.eval a ≤ (Ncr.eval a + 1) ^ 2 := by nlinarith only [Ncr.eval_nonneg ha_pos.le]
          calc |sigmaDotFn PF β Uu Uv|
              ≤ (Ncr.eval a / P) * x2Norm a Uu Uv := h1
            _ ≤ (Ncr.eval a / P) * (2 * (Nraw.eval a + Ng.eval a * Ncol.eval a) * P * Δ) :=
                mul_le_mul_of_nonneg_left hU_x2 (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
            _ = 2 * Ncr.eval a * (Nraw.eval a + Ng.eval a * Ncol.eval a) * Δ := by field_simp [hP_pos.ne']
            _ ≤ 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ := by
                have := Nraw.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le
                have hA : Nraw.eval a + Ng.eval a * Ncol.eval a ≤ Nraw.eval a + Ng.eval a * Ncol.eval a + 1 := by linarith only []
                have hB := mul_le_mul hNcr_le hA (by positivity) (by positivity)
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB two_pos.le) hΔ_pos.le
                linarith only [this]
            _ ≤ 1 := by linarith only [hraw_Δ]
        nlinarith only [hσd_le, he_nn, hμ_pos]
      -- Piece 7: Burning term `|σ(nonlinExpU, nonlinExpV)| ≤ 1 * (e + μ)`
      have hT_burn : |Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤ 1 * (e + μ) := by
        have hburn_i : ∀ i ∈ centralModes,
            |Ss.psiFn i (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
              (Ncr.eval a / P) * xNorm a (burnDensity ν ρ χ F T ys) := fun i hi => by
          have heq := psiFn_nonlinExp_eq_burnSource Ss i rfl hhs_burn_mem hnu_mem hnv_mem
          rw [heq]
          set hin : HSpace a := R10.toLpOU a (fun x => (burnDensity ν ρ χ F T ys x : ℂ))
          calc |(Ss.psi i (R10.burnSource ν Ds.prof hin)).re|
              ≤ ‖Ss.psi i (R10.burnSource ν Ds.prof hin)‖ := Complex.abs_re_le_norm _
            _ ≤ (Ncr.eval a / P) * ‖hin‖ := (hcr_m i hi).2.2.2.2.2.1 hin
            _ = (Ncr.eval a / P) * xNorm a (burnDensity ν ρ χ F T ys) := by rw [norm_toLpOU_eq_xNorm hhs_burn_mem]
        have hσ_burn : |Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
            2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) := by
          unfold FiveModeData.sigmaFn
          have hA := mul_le_mul hcw_le (hburn_i .weak hw_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have hB := mul_le_mul hca_le (hburn_i .amp ha_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have h1 : |Ss.pinCoeff .weak * Ss.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
              Ss.pinCoeff .amp * Ss.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| ≤
              2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) := by
            have h0 := abs_add_le
              (Ss.pinCoeff .weak * Ss.psiFn .weak (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys))
              (Ss.pinCoeff .amp * Ss.psiFn .amp (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys))
            rw [abs_mul, abs_mul] at h0
            linarith only [h0, hA, hB]
          have h2 : 2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) ≤
              2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) := by
            have := mul_le_mul_of_nonneg_left hburn_xN (by positivity : 0 ≤ 2 * Ncr.eval a ^ 2 / P ^ 2)
            linarith only [this, show 2 * (Ncr.eval a / P * (Ncr.eval a / P * xNorm a (burnDensity ν ρ χ F T ys))) =
              2 * Ncr.eval a ^ 2 / P ^ 2 * xNorm a (burnDensity ν ρ χ F T ys) by ring]
          linarith only [h1, h2]
        have hβp_P2 : β ^ pExp ρ / P ^ 2 ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hP_pos)]
          calc β ^ pExp ρ ≤ β ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hβ1 hp_le2
            _ = β ^ 2 := Real.rpow_two β
            _ ≤ P ^ 2 := pow_le_pow_left₀ hβ_pos.le hβP 2
        have hsc_le : P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹ ≤
            (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
          have ht1 : P ^ (-(1 / 4 : ℝ)) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            calc P ^ (-(1 / 4 : ℝ)) ≤ β ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_nonpos hβ_pos hβP (by norm_num)
              _ ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := Real.rpow_le_rpow_of_exponent_le hβ1 (neg_le_neg (min_le_left _ _))
          have ht2 : Δ ≤ M₀.eval a * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            unfold Δ deltaScale
            have h1 : β ^ (1 - pExp ρ) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [min_le_right (1 / 4 : ℝ) (pExp ρ - 1)])
            exact mul_le_mul_of_nonneg_left h1 (M₀.eval_nonneg ha_pos.le)
          have ht3 : B⁻¹ ≤ cB⁻¹ * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) := by
            have h1 : B⁻¹ ≤ cB⁻¹ * β ^ (-pExp ρ) := by
              have hinv := inv_anti₀ (mul_pos hcB_pos (Real.rpow_pos_of_pos hβ_pos _)) hB_lo
              rwa [mul_inv, ← Real.rpow_neg hβ_pos.le] at hinv
            have h2 : β ^ (-pExp ρ) ≤ β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) :=
              Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [min_le_right (1 / 4 : ℝ) (pExp ρ - 1)])
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcB_pos.le))
          have hMnn := M₀.eval_nonneg ha_pos.le
          have hcBnn : 0 ≤ cB⁻¹ := inv_nonneg.mpr hcB_pos.le
          have hcoef : 1 + M₀.eval a + cB⁻¹ ≤ (M₀.eval a + 1) * (1 + cB⁻¹) := by nlinarith only [hMnn, hcBnn]
          have := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hβ_pos.le (-min (1 / 4 : ℝ) (pExp ρ - 1)))
          linarith only [ht1, ht2, ht3, this]
        have hQb := hQ_burn ν hν β hβQburn_s
        have hQb_eq : Q_burn.eval a = 8 * pExp ρ * C_B * (1 + cB⁻¹) * (Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1)) := by
          dsimp only [Q_burn]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]
        rw [hQb_eq] at hQb
        have hp0 : 0 < pExp ρ := lt_trans zero_lt_one hp1
        have hstep : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
            a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) := by
          have hinv_p : β ^ (-pExp ρ) * β ^ pExp ρ = 1 := by rw [← Real.rpow_add hβ_pos]; simp
          have h1 : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
              (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                (β ^ pExp ρ / P ^ 2) * β ^ (-pExp ρ) := by
            have hA : 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹)) ≤
                2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsc_le (Nburn.eval_nonneg ha_pos.le)) (by positivity)
            refine hA.trans_eq ?_
            calc 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))))
                = 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * ((M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)))) *
                    (β ^ (-pExp ρ) * β ^ pExp ρ) := by rw [hinv_p, mul_one]
              _ = _ := by ring
          have h2 : 2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1)) ≤
              a / (2 * pExp ρ * C_B) := by
            rw [le_div_iff₀ (by positivity)]
            have h3 : (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                (2 * pExp ρ * C_B) ≤ 1 / 2 := by
              have : (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                  (2 * pExp ρ * C_B) =
                  (1 / 2) * (8 * pExp ρ * C_B * (1 + cB⁻¹) * (Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1)) *
                    β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) := by ring
              rw [this]; linarith only [hQb]
            linarith only [h3, ha1]
          calc 2 * Ncr.eval a ^ 2 / P ^ 2 * (Nburn.eval a * (P ^ (-(1 / 4 : ℝ)) + Δ + B⁻¹))
              ≤ (2 * Ncr.eval a ^ 2 * Nburn.eval a * (M₀.eval a + 1) * (1 + cB⁻¹) * β ^ (-min (1 / 4 : ℝ) (pExp ρ - 1))) *
                  (β ^ pExp ρ / P ^ 2) * β ^ (-pExp ρ) := h1
            _ ≤ (a / (2 * pExp ρ * C_B)) * 1 * β ^ (-pExp ρ) := by
                have := Nburn.eval_nonneg ha_pos.le; have := M₀.eval_nonneg ha_pos.le
                exact mul_le_mul_of_nonneg_right (mul_le_mul h2 hβp_P2 (by positivity) (by positivity)) (Real.rpow_nonneg hβ_pos.le _)
            _ = a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) := by rw [mul_one]
        linarith only [hσ_burn, hstep, hem_lo]
      -- Piece 8: Profile terms (own + far): `≤ 28 * Ncr(a)^2 * Nprof(a) * (e + μ)`
      have hcut_Kin : 0 ≤ cutPoint C.Kin P := by
        unfold cutPoint
        have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
        have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
        have hlogP_ge : |innerC0| / C.Kin ≤ Real.log P := by
          have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
            (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
              (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
          have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
          linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKh_pos.le]
        have hnum : 0 ≤ C.Kin * Real.log P - innerC0 := by
          have h1 := (div_le_iff₀ hKin_pos).mp hlogP_ge
          linarith only [h1, le_abs_self innerC0]
        linarith only [div_nonneg hnum hP_pos.le]
      have hprof_prep := (hprof_all β hβprof_s (y.h s) (by linarith only [hh_abs])).1
      change prepFnNorm a P C.H C.Jsp C.Kin (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)) +
          prepFnNorm a P C.H C.Jsp C.Kin (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a at hprof_prep
      have hP32_extract : ∀ (u v : ℝ → ℝ),
          prepFnNorm a P C.H C.Jsp C.Kin (fun x => u x / P ^ (3 / 2 : ℝ)) (fun x => v x / P ^ (3 / 2 : ℝ)) ≤ Nprof.eval a →
          x2Norm a u v ≤ Nprof.eval a * P := fun u v hle => by
        have h1 := (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin).trans hle
        have hP32_pos : 0 < P ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hP_pos _
        have hdiv : x2Norm a (fun x => u x / P ^ (3 / 2 : ℝ)) (fun x => v x / P ^ (3 / 2 : ℝ)) =
            (P ^ (3 / 2 : ℝ))⁻¹ * x2Norm a u v := by
          have hfun1 : (fun x => u x / P ^ (3 / 2 : ℝ)) = fun x => (P ^ (3 / 2 : ℝ))⁻¹ * u x := funext fun x => div_eq_inv_mul _ _
          have hfun2 : (fun x => v x / P ^ (3 / 2 : ℝ)) = fun x => (P ^ (3 / 2 : ℝ))⁻¹ * v x := funext fun x => div_eq_inv_mul _ _
          rw [hfun1, hfun2, x2Norm_smul, abs_of_pos (inv_pos.mpr hP32_pos)]
        rw [hdiv] at h1
        have hmul := mul_le_mul_of_nonneg_right h1 hP_pos.le
        have hP32_eq : P ^ (3 / 2 : ℝ) = √P * P := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one' hP_pos.le (by norm_num)]; congr 1; norm_num
        have hlhs : √P * ((P ^ (3 / 2 : ℝ))⁻¹ * x2Norm a u v) * P = x2Norm a u v := by
          rw [hP32_eq]; field_simp [(Real.sqrt_pos.mpr hP_pos).ne', hP_pos.ne']
        linarith only [hmul, hlhs]
      have hprep_nn : ∀ (u v : ℝ → ℝ), 0 ≤ prepFnNorm a P C.H C.Jsp C.Kin u v := fun u v =>
        le_trans (mul_nonneg (Real.sqrt_nonneg P) (x2Norm_nonneg a u v)) (x2Norm_le_of_prepFnNorm hP_pos.le hcut_Kin)
      have hF0_x2 : x2Norm a (refF0U ν β) (fun _ => 0) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          have h0eq : (fun _ : ℝ => (0 : ℝ) / P ^ (3 / 2 : ℝ)) = fun _ => 0 := funext fun _ => zero_div _
          rw [h0eq]; linarith only [hprof_prep, hprep_nn (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ)),
            hprep_nn (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))])
      have hSd_x2 : x2Norm a (refSdotU ν β) (refSdotV ν β) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          linarith only [hprof_prep, hprep_nn (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0),
            hprep_nn (fun _ => 0) (fun x => ys.yh ν x / P ^ (3 / 2 : ℝ))])
      have hyh_x2 : x2Norm a (fun _ => 0) (ys.yh ν) ≤ Nprof.eval a * P :=
        hP32_extract _ _ (by
          have h0eq : (fun _ : ℝ => (0 : ℝ) / P ^ (3 / 2 : ℝ)) = fun _ => 0 := funext fun _ => zero_div _
          rw [h0eq]; linarith only [hprof_prep, hprep_nn (fun x => refF0U ν β x / P ^ (3 / 2 : ℝ)) (fun _ => 0),
            hprep_nn (fun x => refSdotU ν β x / P ^ (3 / 2 : ℝ)) (fun x => refSdotV ν β x / P ^ (3 / 2 : ℝ))])
      have hσ_prof_bd : ∀ (u v : ℝ → ℝ),
          MemLp (fun x => (u x : ℂ)) 2 (ouMeasure a) → MemLp (fun x => (v x : ℂ)) 2 (ouMeasure a) →
          x2Norm a u v ≤ Nprof.eval a * P → |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := fun u v hu hv hx2 => by
        calc |Ss.sigmaFn u v| ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a u v := hσ_op u v hu hv
          _ ≤ 2 * Ncr.eval a ^ 2 / P * (Nprof.eval a * P) := mul_le_mul_of_nonneg_left hx2 (by positivity)
          _ = 2 * Ncr.eval a ^ 2 * Nprof.eval a := by field_simp [hP_pos.ne']
      have hT_prof :
          |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0)| +
          |(-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β)| +
          |ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν)| +
          |(-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0)| +
          |e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x)| +
          |(-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤
          28 * Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) := by
        have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
        have h1 : |Ss.sigmaFn (refF0U ν β) (fun _ => 0)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ hF0U_mem h0_mem hF0_x2
        have h2 : |Ss.sigmaFn (refSdotU ν β) (refSdotV ν β)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ hSdotU_mem hSdotV_mem hSd_x2
        have h3 : |Ss.sigmaFn (fun _ => 0) (ys.yh ν)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := hσ_prof_bd _ _ h0_mem hyh_mem hyh_x2
        have h4 : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := by
          have heq0 : (fun x => (1 - χ (ys.lam ρ * x)) * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
          exact hσ_prof_bd _ _ h1mχF0_mem.1 h0_mem (by rw [← heq0]; exact h1mχF0_mem.2.2.trans hF0_x2)
        have h5 : |Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a :=
          hσ_prof_bd _ _ h1mχSd_mem.1 h1mχSd_mem.2.1 (h1mχSd_mem.2.2.trans hSd_x2)
        have h6 : |Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤ 2 * Ncr.eval a ^ 2 * Nprof.eval a := by
          have heq0 : (fun x => (1 - χ (ys.lam ρ * x)) * (0 : ℝ)) = fun _ => 0 := funext fun _ => mul_zero _
          exact hσ_prof_bd _ _ h0_mem h1mχyh_mem.2.1 (by rw [← heq0]; exact h1mχyh_mem.2.2.trans hyh_x2)
        have h2μb_e : |-(2 * μ * ys.b + e)| ≤ e + μ := by
          rw [abs_neg]
          have h1 := abs_add_le (2 * μ * ys.b) e
          rw [abs_mul, abs_mul, abs_two, abs_of_pos hμ_pos, abs_of_nonneg he_nn] at h1
          nlinarith only [h1, hb_le32, hμ_pos]
        set M_p := 2 * Ncr.eval a ^ 2 * Nprof.eval a
        have hMp_nn : 0 ≤ M_p := by dsimp only [M_p]; have := Nprof.eval_nonneg ha_pos.le; positivity
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg, abs_neg,
          abs_of_nonneg he_nn, abs_of_nonneg hε_nn]
        have ha1 := mul_le_mul_of_nonneg_left h1 he_nn
        have ha2 := mul_le_mul_of_nonneg_left h2 he_nn
        have ha3 := mul_le_mul_of_nonneg_left h3 hε_nn
        have ha4 := mul_le_mul h2μb_e h4 (abs_nonneg _) (by linarith only [he_nn, hμ_pos])
        rw [abs_neg] at ha4
        have ha5 := mul_le_mul_of_nonneg_left h5 he_nn
        have ha6 := mul_le_mul_of_nonneg_left h6 hε_nn
        have hgoal_eq : 28 * Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) = 14 * M_p * (e + μ) := by
          dsimp only [M_p]; ring
        rw [hgoal_eq]
        nlinarith only [ha1, ha2, ha3, ha4, ha5, ha6, hε_le_em, hMp_nn, he_nn, hμ_pos]
      -- Piece 9: `|-μ * σ(Vu, 0)| ≤ 1 * (e + μ)`
      have hT_Vu : |(-μ) * Ss.sigmaFn Vu (fun _ => 0)| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_neg, abs_of_pos hμ_pos]
        have h1 : |Ss.sigmaFn Vu (fun _ => 0)| ≤ 1 := by
          have hN2 : Ncr.eval a ^ 2 ≤ (Ncr.eval a + 1) ^ 2 := by nlinarith only [Ncr.eval_nonneg ha_pos.le]
          calc |Ss.sigmaFn Vu (fun _ => 0)|
              ≤ 2 * Ncr.eval a ^ 2 / P * x2Norm a Vu (fun _ => 0) := hσ_op Vu _ hVu_mem h0_mem
            _ ≤ 2 * Ncr.eval a ^ 2 / P * (Nraw.eval a * P * Δ) :=
                mul_le_mul_of_nonneg_left ((x2Norm_fst_le hVu_mem hVv_mem).trans hraw_x2) (by positivity)
            _ = 2 * Ncr.eval a ^ 2 * Nraw.eval a * Δ := by field_simp [hP_pos.ne']
            _ ≤ 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1) * Δ := by
                have := Nraw.eval_nonneg ha_pos.le; have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le
                have hA : Nraw.eval a ≤ Nraw.eval a + Ng.eval a * Ncol.eval a + 1 := by
                  linarith only [mul_nonneg (Ng.eval_nonneg ha_pos.le) (Ncol.eval_nonneg ha_pos.le)]
                have hB := mul_le_mul hN2 hA (by positivity) (by positivity)
                have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB two_pos.le) hΔ_pos.le
                linarith only [this]
            _ ≤ 1 := by linarith only [hraw_Δ]
        nlinarith only [h1, hμ_pos, he_nn]
      -- Piece 10: Diffusion commutator `|(-1) * σ(ν diffCommU, diffCommV)| ≤ 1 * (e + μ)` via `ibp_cutoff_comm_bound`
      have hT_comm : |(-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| ≤ 1 * (e + μ) := by
        rw [abs_mul, abs_neg, abs_one, one_mul]
        -- Bound `|Zu x|` and `|Zv x|` on `Icc Xi (2 * Xi)` from `(N3)`
        have hN3 := (hH2 s hs_cc).1.2.2.1
        obtain ⟨_, _, hhot_sh⟩ := hT_shape β hβT_s ν hν
        have hβFu_s : βFu ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβgeom_s
        have hβbh_s : βbh ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβgeom_s
        have hlogP_le : Real.log P ≤ 3 * a := by
          have h2 : 2 * β * a ≤ Real.exp (3 * a) := by
            have hβe : β ≤ Real.exp a := by have := Real.exp_le_exp.mpr hlogβ_le_a; rwa [Real.exp_log hβ_pos] at this
            have h2ae : 2 * a ≤ Real.exp (2 * a) := by linarith only [Real.add_one_le_exp (2 * a)]
            calc 2 * β * a = (2 * a) * β := by ring
              _ ≤ Real.exp (2 * a) * Real.exp a := mul_le_mul h2ae hβe hβ_pos.le (Real.exp_pos _).le
              _ = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
          have h3 := Real.log_le_log hP_pos (hP_hi.trans h2); rwa [Real.log_exp] at h3
        have hbh_le_Xi : bh ≤ Xi := by
          have h1 := hβbh β hβbh_s
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hnum : C.Kh * Real.log P - innerC0 ≤ |innerC0| + C.Kh * (3 * a) := by
            have hA := mul_le_mul_of_nonneg_left hlogP_le hKh_pos.le
            linarith only [hA, neg_le_abs innerC0]
          have hdiv := (div_le_div_of_nonneg_right hnum hP_pos.le).trans h1.le
          unfold bh cutPoint; linarith only [hdiv, hXi_ge4]
        have hbh1 : 1 ≤ bh := by
          unfold bh cutPoint
          have hKin_pos : 0 < C.Kin := by linarith only [C.hKf, C.hK0, C.hK01, C.hKin_gt_K1]
          have hKh_pos : 0 < C.Kh := by linarith only [C.hKf, C.hKh]
          have hlogP_ge : |innerC0| / C.Kh ≤ Real.log P := by
            have h1 : Real.exp (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2) ≤ P :=
              (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [Real.exp_pos (|innerC0| / C.Kin + |innerC0| / C.Kh + C.M⁻¹ + 2)])).trans hβP
            have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
            linarith only [h2, inv_pos.mpr hM_pos, div_nonneg (abs_nonneg innerC0) hKin_pos.le]
          have : 0 ≤ C.Kh * Real.log P - innerC0 := by
            have := (div_le_iff₀ hKh_pos).mp hlogP_ge; linarith only [this, le_abs_self innerC0]
          linarith only [div_nonneg this hP_pos.le]
        set MZ : ℝ := 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) + (Nn.eval a + 2)
        have hMZ_nn : 0 ≤ MZ := by dsimp only [MZ]; have := Nn.eval_nonneg ha_pos.le; positivity
        have hZ_bd : ∀ x ∈ Icc Xi (2 * Xi), |Zu x| ≤ MZ * (1 + x) ∧ |Zv x| ≤ MZ * (1 + x) := by
          intro x hx
          have hx_ge1 : 1 ≤ x := by linarith only [hXi_ge4, hx.1]
          have hx_nn : 0 ≤ x := by linarith only [hx_ge1]
          have hx_N3 : x ∈ Icc bh (2 * Xi) := ⟨hbh_le_Xi.trans hx.1, hx.2⟩
          obtain ⟨hfu_nn, hfu_le, hf_le, hv_lo, hv_hi, _⟩ := hN3 x hx_N3
          change 0 ≤ ys.fullFuel ν ρ F x at hfu_nn
          change ys.fullFuel ν ρ F x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) at hfu_le
          change profF ν β x ≤ Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
            (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) at hf_le
          change -(Nn.eval a * δ * √(x / bh)) ≤ Zv x at hv_lo
          change Zv x ≤ 2 * δ at hv_hi
          have hE_eq : profEvalE ν β x = Real.exp (asmW canonK canonK' β ν (mZero canonK canonK' β ν) x) := by
            unfold profEvalE profW; rw [abs_of_nonneg hx_nn]
          have hE_lo : P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x := by
            rw [hE_eq]; exact (hhot_sh x hx_ge1).1
          have hyh_ge : -B ≤ ys.yh ν x := by
            have h300R : 300 * C.R ≤ P :=
              (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hβgeom_s |>.trans'
                (by linarith only [])).trans hβP
            have h1x_sq : (1 + x) ^ 2 ≤ 9 * Xi ^ 2 := by
              have : 1 + x ≤ 3 * Xi := by linarith only [hx.2, hXi_ge4]
              nlinarith only [this, hx_ge1, hXi_ge4]
            have hratio : ys.lam ρ ^ 2 ≤ profEvalE ν β x := by
              have hlam_eq : ys.lam ρ = C.R / Xi := by unfold Xi ChartState.Xi; field_simp [hlam_pos.ne']
              rw [hlam_eq, div_pow]
              have hnum : C.R ^ 2 ≤ P ^ 2 / (9 * 10 ^ 4) := by
                rw [le_div_iff₀ (by positivity)]
                have := pow_le_pow_left₀ (by positivity) h300R 2
                linarith only [this, show (300 * C.R) ^ 2 = 9 * 10 ^ 4 * C.R ^ 2 by ring]
              calc C.R ^ 2 / Xi ^ 2 ≤ (P ^ 2 / (9 * 10 ^ 4)) / Xi ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
                _ = P ^ 2 / (10 ^ 4 * (9 * Xi ^ 2)) := by ring
                _ ≤ P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) := div_le_div_of_nonneg_left (sq_nonneg P) (by positivity) (by nlinarith only [h1x_sq])
                _ ≤ profEvalE ν β x := hE_lo
            rw [ChartCtx.lam_sq_eq ys ρ, hys_β] at hratio
            unfold profEvalE at hratio
            have hlog := Real.exp_le_exp.mp hratio
            unfold ChartState.yh ChartState.Wh; rw [hys_β]; linarith only [hlog]
          have hQyh_nn : 0 ≤ lawQB ρ B (ys.yh ν x) := by
            have h := QB_nonneg (z := ys.yh ν x) hB_pos hρR1 (by nlinarith only [hyh_ge, hρR1, hB_pos])
            rwa [Real.rpow_natCast] at h
          have hFbar_le : Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
              (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x) ≤
              Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by
            have hinv_E0 : (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ ≤ 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 := by
              have h1 : P ^ 2 / (10 ^ 4 * (1 + x) ^ 2) ≤ profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)) :=
                hE_lo.trans (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp hQyh_nn))
              have h2 := inv_anti₀ (by positivity : 0 < P ^ 2 / (10 ^ 4 * (1 + x) ^ 2)) h1
              rwa [inv_div] at h2
            have hδ2 : δ ^ 2 ≤ 1 := by
              have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
              nlinarith only [hδ_nn, hδ_le1]
            have hPJ : P ^ (-C.Jf) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith only [C.hH, C.hJf])
            have hbhx : √(bh / x) ≤ 1 := by rw [Real.sqrt_le_one]; exact (div_le_one (by linarith only [hx_ge1])).mpr hx_N3.1
            have hinv_P2 : 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 ≤ 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by
              have h1 : (1 + x) ^ 2 ≤ (1 + 2 * Xi) * (1 + x) := by
                have : 1 + x ≤ 1 + 2 * Xi := by linarith only [hx.2]
                nlinarith only [this, hx_ge1]
              have h2 : 10 ^ 4 * (1 + x) ^ 2 / P ^ 2 ≤ 10 ^ 4 * (1 + x) ^ 2 :=
                div_le_self (by positivity) (by nlinarith only [hP1])
              linarith only [h2, mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 10 ^ 4)]
            calc Cstar * a * δ ^ 2 * P ^ (-C.Jf) *
                  (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ * √(bh / x)
                ≤ Cstar * a * 1 * 1 * (10 ^ 4 * (1 + 2 * Xi) * (1 + x)) * 1 := by
                  have hinv_le := hinv_E0.trans hinv_P2
                  have hinv_nn : 0 ≤ (profEvalE ν β x * Real.exp (lawQB ρ B (ys.yh ν x)))⁻¹ :=
                    inv_nonneg.mpr (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                  gcongr
              _ = Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x) := by ring
          have hZu_bd : |Zu x| ≤ MZ * (1 + x) := by
            have hfu_eq : ys.fullFuel ν ρ F x = profF ν β x + Zu x := by
              dsimp only [Zu]; unfold ChartState.fullFuel ChartState.rawZu; rw [hys_β]; ring
            rw [hfu_eq] at hfu_nn hfu_le
            have hf_nn : 0 ≤ profF ν β x := ((hF_up ν hν β hβFu_s).1 x hx_nn).1.le
            have h1 : |Zu x| ≤ (profF ν β x + Zu x) + profF ν β x := by
              rw [abs_le]; exact ⟨by linarith only [hfu_nn, hf_nn], by linarith only [hf_nn]⟩
            have h2 : 2 * (Cstar * a * 10 ^ 4 * (1 + 2 * Xi) * (1 + x)) ≤ MZ * (1 + x) := by
              dsimp only [MZ]; have := Nn.eval_nonneg ha_pos.le; nlinarith only [this, hx_ge1]
            linarith only [h1, hfu_le, hf_le, hFbar_le, h2]
          have hZv_bd : |Zv x| ≤ MZ * (1 + x) := by
            have hxbh : √(x / bh) ≤ 1 + x := by
              have h1 : x / bh ≤ x := div_le_self hx_nn hbh1
              have h2 : √x ≤ 1 + x := by have := Real.sq_sqrt hx_nn; nlinarith only [this, Real.sqrt_nonneg x]
              exact (Real.sqrt_le_sqrt h1).trans h2
            have hδ_nn : 0 ≤ δ := mul_nonneg (Nδ.eval_nonneg ha_pos.le) hΔ_pos.le
            have h1 : |Zv x| ≤ (Nn.eval a + 2) * (1 + x) := by
              rw [abs_le]
              refine ⟨?_, ?_⟩
              · have hA : Nn.eval a * δ * √(x / bh) ≤ Nn.eval a * 1 * (1 + x) := by have := Nn.eval_nonneg ha_pos.le; gcongr
                have hB : 0 ≤ 2 * (1 + x) := by positivity
                linarith only [hv_lo, hA, hB]
              · have hA : 2 * δ ≤ 2 * (1 + x) := by nlinarith only [hδ_le1, hx_ge1]
                have hB : 0 ≤ Nn.eval a * (1 + x) := mul_nonneg (Nn.eval_nonneg ha_pos.le) (by positivity)
                linarith only [hv_hi, hA, hB]
            have h2 : Nn.eval a + 2 ≤ MZ := by
              dsimp only [MZ]
              have hnn : 0 ≤ 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) := by positivity
              linarith only [hnn]
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
          exact ⟨hZu_bd, hZv_bd⟩
        -- Apply `ibp_cutoff_comm_bound` to each central mode `i ∈ {.weak, .amp}`
        have hcomm_supp : ∀ x > 0, x ∉ Icc Xi (2 * Xi) → diffCommU x = 0 ∧ diffCommV x = 0 := fun x hx hmem => by
          have hzero : deriv χ (ys.lam ρ * x) = 0 ∧ deriv (deriv χ) (ys.lam ρ * x) = 0 := by
            rw [mem_Icc, not_and_or, not_le, not_le] at hmem
            rcases hmem with hlt | hgt
            · have hltR : |ys.lam ρ * x| < C.R := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hlt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 1 := by
                filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hltR] with y hy
                exact hχ.2.2.2.1 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
            · have hgt2R : 2 * C.R < |ys.lam ρ * x| := by
                rw [abs_of_pos (mul_pos hlam_pos hx)]
                have h1 := mul_lt_mul_of_pos_left hgt hlam_pos
                linarith only [h1, hXi_mul]
              have hev : χ =ᶠ[𝓝 (ys.lam ρ * x)] fun _ => 0 := by
                filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hgt2R] with y hy
                exact hχ.2.2.2.2 y hy.le
              exact ⟨hev.deriv_eq.trans (deriv_const _ _),
                (Filter.EventuallyEq.deriv hev).deriv_eq.trans (by simp [deriv_const])⟩
          dsimp only [diffCommU, diffCommV]; rw [hzero.1, hzero.2]; simp
        have hpsi_comm : ∀ i ∈ centralModes,
            |Ss.psiFn i (fun x => ν * diffCommU x) diffCommV| ≤
              40 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
          intro i hi
          obtain ⟨ψu, ψv, hψu_c1, hψv_c1, hrep, hψ_bd⟩ := (hcr_m i hi).2.2.2.2.2.2
          rw [hrep _ _ (hcmul_m ν _ hcommU_mem) hcommV_mem]
          have hsub : Icc Xi (2 * Xi) ⊆ Ioi (0 : ℝ) := fun x hx => by show 0 < x; linarith only [hXi_ge4, hx.1]
          have h1 := ibp_cutoff_comm_bound ha1 hR0 hχ hCχ_pos hχd hlam_pos hXi_ge4
            (Mψ := Ncr.eval a) (Ncr.eval_nonneg ha_pos.le) hψu_c1 (fun x hx => by
              have := hψ_bd x hx; linarith only [this, abs_nonneg (ψv x), abs_nonneg (deriv ψv x)])
            hMZ_nn hZu_c1 (fun x hx => (hZ_bd x hx).1)
          have h2 := ibp_cutoff_comm_bound ha1 hR0 hχ hCχ_pos hχd hlam_pos hXi_ge4
            (Mψ := Ncr.eval a) (Ncr.eval_nonneg ha_pos.le) hψv_c1 (fun x hx => by
              have := hψ_bd x hx; linarith only [this, abs_nonneg (ψu x), abs_nonneg (deriv ψu x)])
            hMZ_nn hZv_c1 (fun x hx => (hZ_bd x hx).2)
          have htrunc : ∀ (g : ℝ → ℝ), (∀ x > 0, x ∉ Icc Xi (2 * Xi) → g x = 0) →
              (∫ x in Ioi (0 : ℝ), g x) = ∫ x in Icc Xi (2 * Xi), g x := fun g hg =>
            setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (μ := volume) (f := g)
              measurableSet_Ioi.nullMeasurableSet hsub
              (Filter.Eventually.of_forall fun x hx => hg x hx.1 hx.2)
          have hdu_cont : ContinuousOn diffCommU (Icc Xi (2 * Xi)) := by
            have hZc := hZu_c1.continuousOn.mono hsub
            have hZd : ContinuousOn (deriv Zu) (Icc Xi (2 * Xi)) :=
              ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZu_c1).2).mono hsub).congr fun x hx => by
                rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hsub hx))]
            have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
              (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
            have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
              (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
            exact ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
          have hdv_cont : ContinuousOn diffCommV (Icc Xi (2 * Xi)) := by
            have hZc := hZv_c1.continuousOn.mono hsub
            have hZd : ContinuousOn (deriv Zv) (Icc Xi (2 * Xi)) :=
              ((((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ioi 0)).mp hZv_c1).2).mono hsub).congr fun x hx => by
                rw [derivWithin_of_mem_nhds (Ioi_mem_nhds (hsub hx))]
            have hc1 : Continuous (fun x => deriv χ (ys.lam ρ * x)) :=
              (contDiff_infty_deriv hχ.1).continuous.comp (continuous_const.mul continuous_id)
            have hc2 : Continuous (fun x => deriv (deriv χ) (ys.lam ρ * x)) :=
              (contDiff_infty_deriv (contDiff_infty_deriv hχ.1)).continuous.comp (continuous_const.mul continuous_id)
            exact ((continuousOn_const.mul hc2.continuousOn).mul hZc).add ((continuousOn_const.mul hc1.continuousOn).mul hZd)
          have hint_u : IntegrableOn (fun x => ψu x * diffCommU x * gw a x) (Icc Xi (2 * Xi)) :=
            (((hψu_c1.continuousOn.mono hsub).mul hdu_cont).mul (continuous_gw a).continuousOn).integrableOn_Icc
          have hint_v : IntegrableOn (fun x => ψv x * diffCommV x * gw a x) (Icc Xi (2 * Xi)) :=
            (((hψv_c1.continuousOn.mono hsub).mul hdv_cont).mul (continuous_gw a).continuousOn).integrableOn_Icc
          have hsplit : (∫ x in Ioi (0 : ℝ), (ψu x * (ν * diffCommU x) + ψv x * diffCommV x) * gw a x) =
              ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x) +
              (∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x) := by
            rw [htrunc _ (fun x hx hmem => by rw [(hcomm_supp x hx hmem).1, (hcomm_supp x hx hmem).2]; ring),
              htrunc (fun x => ψu x * diffCommU x * gw a x) (fun x hx hmem => by rw [(hcomm_supp x hx hmem).1]; ring),
              htrunc (fun x => ψv x * diffCommV x * gw a x) (fun x hx hmem => by rw [(hcomm_supp x hx hmem).2]; ring),
              ← integral_const_mul, ← integral_add (hint_u.const_mul ν) hint_v]
            refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_; ring
          rw [hsplit]
          have h1' : |∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x| ≤
              20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := h1
          have h2' : |∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x| ≤
              20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := h2
          have htri : |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x) +
              (∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x)| ≤
              |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x)| +
              |∫ x in Ioi (0 : ℝ), ψv x * diffCommV x * gw a x| := abs_add_le _ _
          have hνu : |ν * (∫ x in Ioi (0 : ℝ), ψu x * diffCommU x * gw a x)| ≤
              20 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
            rw [abs_mul, abs_of_pos (by linarith only [hν1] : 0 < ν)]
            exact (mul_le_of_le_one_left (abs_nonneg _) hν2.le).trans h1'
          linarith only [htri, hνu, h2']
        -- Combine modes `.weak` and `.amp` + bound `(1 + 2 * Xi)^8 * exp(-a Xi^2 / 2)` vs `e + μ`
        have hσ_comm : |Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| ≤
            80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
          unfold FiveModeData.sigmaFn
          have hA := mul_le_mul hcw_le (hpsi_comm .weak hw_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have hB := mul_le_mul hca_le (hpsi_comm .amp ha_mem) (abs_nonneg _) (by have := Ncr.eval_nonneg ha_pos.le; positivity)
          have h1 : |Ss.pinCoeff .weak * Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV +
              Ss.pinCoeff .amp * Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV| ≤
              |Ss.pinCoeff .weak| * |Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV| +
              |Ss.pinCoeff .amp| * |Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV| := by
            have h0 := abs_add_le
              (Ss.pinCoeff .weak * Ss.psiFn .weak (fun x => ν * diffCommU x) diffCommV)
              (Ss.pinCoeff .amp * Ss.psiFn .amp (fun x => ν * diffCommU x) diffCommV)
            rwa [abs_mul, abs_mul] at h0
          linarith only [h1, hA, hB, show 2 * (Ncr.eval a / P * (40 * Ncr.eval a * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)))) =
            80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) by ring]
        have hMZ_le : MZ ≤ 2 * 10 ^ 4 * (Cstar + 1) * a * (Nn.eval a + 2) * (1 + 2 * Xi) := by
          dsimp only [MZ]
          have hNn_nn := Nn.eval_nonneg ha_pos.le
          have h1 : 2 * Cstar * a * 10 ^ 4 * (1 + 2 * Xi) ≤ 2 * 10 ^ 4 * (Cstar + 1) * a * (Nn.eval a + 2) * (1 + 2 * Xi) / 2 := by
            have hA : Cstar ≤ Cstar + 1 := by linarith only []
            have hB : (2 : ℝ) ≤ Nn.eval a + 2 := by linarith only [hNn_nn]
            have hpos : 0 ≤ 10 ^ 4 * a * (1 + 2 * Xi) := by positivity
            have hAB : 2 * Cstar ≤ (Cstar + 1) * (Nn.eval a + 2) := by nlinarith only [hA, hB, hCstar]
            have := mul_le_mul_of_nonneg_right hAB hpos
            linarith only [this]
          have h2 : Nn.eval a + 2 ≤ 10 ^ 4 * (Cstar + 1) * a * (Nn.eval a + 2) * (1 + 2 * Xi) := by
            have hA : (1 : ℝ) ≤ 10 ^ 4 * (Cstar + 1) * a * (1 + 2 * Xi) := by
              have h1' : (1 : ℝ) ≤ Cstar + 1 := by linarith only [hCstar]
              have h2' : (1 : ℝ) ≤ 1 + 2 * Xi := by linarith only [hXi_ge4]
              have h1a : (1 : ℝ) ≤ (Cstar + 1) * a := by nlinarith only [h1', ha1]
              nlinarith only [h1a, h2']
            have := mul_le_mul_of_nonneg_right hA (by linarith only [hNn_nn] : 0 ≤ Nn.eval a + 2)
            linarith only [this]
          linarith only [h1, h2]
        have hXi8_exp : (1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2)) ≤ 3 * 10 ^ 8 * β ^ (-4 : ℝ) := by
          have h1 : (1 + 2 * Xi) ^ 8 ≤ (3 * Xi) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith only [hXi_ge4]) 8
          have hXi8 : Xi ^ 8 ≤ 40320 * Real.exp Xi := by
            have hsum := Real.sum_le_exp_of_nonneg (by linarith only [hXi_ge4] : 0 ≤ Xi) 9
            simp [Finset.sum_range_succ, Nat.factorial] at hsum
            have hpos : 0 ≤ 1 + Xi + Xi ^ 2 / 2 + Xi ^ 3 / 6 + Xi ^ 4 / 24 + Xi ^ 5 / 120 + Xi ^ 6 / 720 + Xi ^ 7 / 5040 := by
              have : 0 ≤ Xi := by linarith only [hXi_ge4]
              positivity
            linarith only [hsum, hpos]
          have hexp_split : Real.exp (-(a * Xi ^ 2 / 2)) ≤ Real.exp (-Xi) * Real.exp (-(4 * a)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
            have hXi2 : 16 ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
            have hA : 4 * Xi ≤ a * Xi ^ 2 / 4 := by
              have hXi_a : 16 * Xi ≤ a * Xi ^ 2 := by
                have h1 : 4 * Xi ≤ Xi ^ 2 := by nlinarith only [hXi_ge4]
                nlinarith only [ha5, h1, hXi_ge4]
              linarith only [hXi_a]
            have hB : 4 * a ≤ a * Xi ^ 2 / 4 := by nlinarith only [ha5, hXi2]
            linarith only [hA, hB, hXi_ge4]
          have hβ4 : Real.exp (-(4 * a)) ≤ β ^ (-4 : ℝ) := by
            rw [Real.rpow_def_of_pos hβ_pos]; apply Real.exp_le_exp.mpr; linarith only [hlogβ_le_a]
          have hcancel : Real.exp Xi * Real.exp (-Xi) = 1 := by rw [← Real.exp_add]; simp
          calc (1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2))
              ≤ (3 ^ 8 * (40320 * Real.exp Xi)) * (Real.exp (-Xi) * Real.exp (-(4 * a))) := by
                have hA : (1 + 2 * Xi) ^ 8 ≤ 3 ^ 8 * (40320 * Real.exp Xi) :=
                  h1.trans (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hXi8 (by positivity))
                exact mul_le_mul hA hexp_split (Real.exp_pos _).le (by positivity)
            _ = (3 ^ 8 * 40320) * (Real.exp Xi * Real.exp (-Xi)) * Real.exp (-(4 * a)) := by ring
            _ = (3 ^ 8 * 40320) * Real.exp (-(4 * a)) := by rw [hcancel, mul_one]
            _ ≤ (3 ^ 8 * 40320) * β ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left hβ4 (by norm_num)
            _ ≤ 3 * 10 ^ 8 * β ^ (-4 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hβ_pos.le _)
        have hQc := hQ_comm ν hν β hβQcomm_s
        have hQc_eq : Q_comm.eval a =
            2 * pExp ρ * C_B * 10 ^ 16 * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
              ((a + 1) ^ 2 * (Ncr.eval a ^ 2 * (Nn.eval a + 2))) := by
          dsimp only [Q_comm]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const, eval_posOneAdd]; ring
        rw [hQc_eq] at hQc
        have hstep : 80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) ≤
            a / (2 * pExp ρ * C_B) * β ^ (-pExp ρ) := by
          have hp0 : 0 < pExp ρ := lt_trans zero_lt_one hp1
          have hβ4_split : β ^ (-4 : ℝ) ≤ β ^ (-2 : ℝ) * β ^ (-pExp ρ) := by
            rw [← Real.rpow_add hβ_pos]; exact Real.rpow_le_rpow_of_exponent_le hβ1 (by linarith only [hp_le2])
          have h1 : 80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) ≤
              (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-4 : ℝ) := by
            have hP_inv : P⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hP1
            have hNn_nn := Nn.eval_nonneg ha_pos.le
            calc 80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2))
                ≤ 80 * Ncr.eval a ^ 2 * 1 * (2 * 10 ^ 4 * (Cstar + 1) * a * (Nn.eval a + 2) * (1 + 2 * Xi)) *
                    Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2)) := by
                  rw [div_eq_mul_inv]; gcongr
              _ = (80 * 2 * 10 ^ 4) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                    (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * ((1 + 2 * Xi) ^ 8 * Real.exp (-(a * Xi ^ 2 / 2))) := by ring
              _ ≤ (80 * 2 * 10 ^ 4) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                    (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * (3 * 10 ^ 8 * β ^ (-4 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hXi8_exp (by positivity)
              _ = (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                    (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-4 : ℝ) := by ring
          have h2 : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
              (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-2 : ℝ) ≤ a / (2 * pExp ρ * C_B) := by
            rw [le_div_iff₀ (by positivity)]
            have ha2 : a ^ 2 ≤ (a + 1) ^ 2 := by nlinarith only [ha1]
            have hnum : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8 : ℝ) ≤ 10 ^ 16 := by norm_num
            have hNn_nn := Nn.eval_nonneg ha_pos.le
            have hprod : ((80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-2 : ℝ)) * (2 * pExp ρ * C_B) ≤
                2 * pExp ρ * C_B * 10 ^ 16 * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                  ((a + 1) ^ 2 * (Ncr.eval a ^ 2 * (Nn.eval a + 2))) * β ^ (-2 : ℝ) := by
              have hA : (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * a ^ 2 ≤ 10 ^ 16 * (a + 1) ^ 2 :=
                mul_le_mul hnum ha2 (sq_nonneg a) (by norm_num)
              have hpos : 0 ≤ 2 * pExp ρ * C_B * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) * (Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-2 : ℝ) := by positivity
              have := mul_le_mul_of_nonneg_right hA hpos
              linarith only [this]
            linarith only [hprod, hQc, ha1]
          calc 80 * Ncr.eval a ^ 2 / P * MZ * Cχ * (C.R ^ 2 + C.R) * a * (1 + 2 * Xi) ^ 7 * Real.exp (-(a * Xi ^ 2 / 2))
              ≤ (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                  (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-4 : ℝ) := h1
            _ ≤ (80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                  (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * (β ^ (-2 : ℝ) * β ^ (-pExp ρ)) := by
                have := Nn.eval_nonneg ha_pos.le; exact mul_le_mul_of_nonneg_left hβ4_split (by positivity)
            _ = ((80 * 2 * 10 ^ 4 * 3 * 10 ^ 8) * Cχ * (C.R ^ 2 + C.R) * (Cstar + 1) *
                  (a ^ 2 * Ncr.eval a ^ 2 * (Nn.eval a + 2)) * β ^ (-2 : ℝ)) * β ^ (-pExp ρ) := by ring
            _ ≤ (a / (2 * pExp ρ * C_B)) * β ^ (-pExp ρ) := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hβ_pos.le _)
        linarith only [hσ_comm, hstep, hem_lo]
      -- **Combine all 10 RHS pieces via `hs_v * B_eff = rhs_tot` and `B_eff ≥ 1 / 2`**
      have hBeff_eq : hs_v * B_eff =
          ks_v +
          (Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
            Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp) +
          2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
          (-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
            (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)) +
          ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) +
          (-(ys.b * ε * (1 - Ss.deltaG))) +
          e * sigmaDotFn PF β Uu Uv +
          Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
          (e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
            (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
            ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
            (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
            e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
            (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)) +
          (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
          (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV := by
        have hc_def : c_v = 2 * a * ys.b - hs_v := rfl
        have h1 : hs_v * (ys.A + Ss.sigmaFn (dilOp Vu) (dilOp Vv) - 2 * ys.b * (1 - Ss.deltaG)) =
            ks_v +
              Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp +
              2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
              Ss.sigmaFn restU restV +
              ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) -
              ys.b * ε * (1 - Ss.deltaG) + e * sigmaDotFn PF β Uu Uv := hhs_eq
        rw [hrest_split, hc_def] at h1
        dsimp only [B_eff]
        linarith only [h1]
      have habs_rhs : |hs_v * B_eff| ≤
          Cpin * tp.CZ.eval a * Δ +
          (5 / 16 : ℝ) * ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ +
          (28 * Ncr.eval a ^ 2 * Nprof.eval a + 4) * (e + μ) := by
        rw [hBeff_eq]
        have htri_prof :
            |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
              (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
              ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
              (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
              e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
              (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤
            28 * Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) := by
          have h1 : |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
              (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
              ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
              (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
              e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
              (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| ≤
              |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0)| +
              |(-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β)| +
              |ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν)| +
              |(-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0)| +
              |e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x)| +
              |(-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| :=
            (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl))
              le_rfl)) le_rfl)
          linarith only [h1, hT_prof]
        have htri : |ks_v +
            (Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp) +
            2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv) +
            (-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)) +
            ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β) +
            (-(ys.b * ε * (1 - Ss.deltaG))) +
            e * sigmaDotFn PF β Uu Uv +
            Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys) +
            (e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
              (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
              ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
              (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
              e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
              (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)) +
            (-μ) * Ss.sigmaFn Vu (fun _ => 0) +
            (-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| ≤
            |ks_v| +
            |Ss.pinCoeff .weak * (Ss.eig .weak + ε) * ys.modeQ PF ρ χ F T hβ .weak +
              Ss.pinCoeff .amp * (Ss.eig .amp + ε) * ys.modeQ PF ρ χ F T hβ .amp| +
            |2 * a * ys.b * Ss.sigmaFn (dilOp Vu) (dilOp Vv)| +
            |-(2 * a * ys.b) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refFaU ν β x)
              (fun x => (1 - χ (ys.lam ρ * x)) * refFaV ν β x)| +
            |ys.b * e * Ss.sigmaFn (refFaDotU ν β) (refFaDotV ν β)| +
            |-(ys.b * ε * (1 - Ss.deltaG))| +
            |e * sigmaDotFn PF β Uu Uv| +
            |Ss.sigmaFn (nonlinExpU ν ρ χ F T ys) (nonlinExpV ν ρ χ F T ys)| +
            |e * Ss.sigmaFn (refF0U ν β) (fun _ => 0) +
              (-e) * Ss.sigmaFn (refSdotU ν β) (refSdotV ν β) +
              ε * Ss.sigmaFn (fun _ => 0) (ys.yh ν) +
              (-(2 * μ * ys.b + e)) * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refF0U ν β x) (fun _ => 0) +
              e * Ss.sigmaFn (fun x => (1 - χ (ys.lam ρ * x)) * refSdotU ν β x)
                (fun x => (1 - χ (ys.lam ρ * x)) * refSdotV ν β x) +
              (-ε) * Ss.sigmaFn (fun _ => 0) (fun x => (1 - χ (ys.lam ρ * x)) * ys.yh ν x)| +
            |(-μ) * Ss.sigmaFn Vu (fun _ => 0)| +
            |(-1) * Ss.sigmaFn (fun x => ν * diffCommU x) diffCommV| := by
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
            ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl))
            le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
        linarith only [htri, hT_ks, hT_mod, hterm_dil, hT_farFa, hT_FaDot, hT_dG,
          hT_σdot, hT_burn, htri_prof, hT_Vu, hT_comm]
      have hhs_le2 : |hs_v| ≤ 2 * |hs_v * B_eff| := by
        rw [abs_mul, abs_of_pos (by linarith only [hBeff_ge] : 0 < B_eff)]
        nlinarith only [hBeff_ge, abs_nonneg hs_v]
      have hNh_eval : Nh.eval a = 2 * Cpin + 1 := by dsimp only [Nh]; simp [PosPoly.eval_const]
      have hNem_eval : Nem.eval a = 64 * (Ncr.eval a ^ 2 * Nprof.eval a) + 16 := by
        dsimp only [Nem]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_pow, PosPoly.eval_const]
      change |hs_v| ≤ Nh.eval a * tp.CZ.eval a * Δ +
        ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ + Nem.eval a * (e + μ)
      rw [hNh_eval, hNem_eval]
      have hpos1 : 0 ≤ tp.CZ.eval a * Δ := mul_nonneg (tp.CZ.eval_nonneg ha_pos.le) hΔ_pos.le
      have hpos2 : 0 ≤ ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ := by
        have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hβ_pos.le _) (by positivity)) hΔ_pos.le
      have hpos3 : 0 ≤ Ncr.eval a ^ 2 * Nprof.eval a * (e + μ) := by
        have := Nprof.eval_nonneg ha_pos.le; positivity
      have hpos4 : 0 ≤ e + μ := by linarith only [he_nn, hμ_pos]
      linarith only [hhs_le2, habs_rhs, hpos1, hpos2, hpos3, hpos4]
    -- **Extend `|hs| ≤ ...` from `Ioo s₀ S` to the closed interval `Icc s₀ S` by continuity, then prove the 3 remaining bounds!**
    have hβC_all : ∀ s ∈ Icc s₀ S, βC ≤ y.β s := fun s hs =>
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) (hβ_all s hs)
    have hcont_a : ContinuousOn (fun s => (y.state s).a ν) (Icc s₀ S) := fun s hs => by
      obtain ⟨_, _, _, _, da, _⟩ := hC_diff (y.β s) (hβC_all s hs) ν hν
      exact da.continuousAt.comp_continuousWithinAt (hctx.cont_β s hs)
    have hcont_μ : ContinuousOn (fun s => (y.state s).mu ν) (Icc s₀ S) := fun s hs => by
      obtain ⟨_, _, _, _, _, _, _, _, _, dμ, _⟩ := hC_diff (y.β s) (hβC_all s hs) ν hν
      exact dμ.continuousAt.comp_continuousWithinAt (hctx.cont_β s hs)
    have hcont_e : ContinuousOn (fun s => (y.state s).speedE ν ρ) (Icc s₀ S) := by
      have hcont_B : ContinuousOn (fun s => (y.state s).B ρ) (Icc s₀ S) := by
        refine ContinuousOn.rpow_const ?_ fun s hs => Or.inl (div_pos (lt_trans zero_lt_one (hctx.β_gt_one s hs))
          (mul_pos hρ0 (hctx.K_pos s hs))).ne'
        exact hctx.cont_β.div (continuousOn_const.mul hctx.cont_K) fun s hs => (mul_pos hρ0 (hctx.K_pos s hs)).ne'
      have hcont_Wdot : ContinuousOn (fun s => calWdot (y.β s)) (Icc s₀ S) := by
        unfold calWdot
        have hβne : ∀ s ∈ Icc s₀ S, y.β s ≠ 0 := fun s hs => (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne'
        have hlogne : ∀ s ∈ Icc s₀ S, Real.log (y.β s) ≠ 0 := fun s hs => (Real.log_pos (hctx.β_gt_one s hs)).ne'
        exact continuousOn_const.add (continuousOn_const.div (hctx.cont_β.log hβne) hlogne)
      have hcont_A : ContinuousOn (fun s => (y.state s).A) (Icc s₀ S) :=
        Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hctx.cont_h)
      unfold ChartState.speedE chartSpeed
      exact (hcont_A.mul ((continuousOn_const.mul hcont_a).sub ((continuousOn_const.mul hcont_B).mul hcont_μ))).div
        ((continuousOn_const.mul hcont_B).sub hcont_Wdot) fun s hs => (sub_pos.mpr (hctx.denom_pos s hs)).ne'
    have hcont_Δ : ContinuousOn (fun s => deltaScale M₀ ρ ((y.state s).a ν) (y.β s)) (Icc s₀ S) := by
      unfold deltaScale
      exact (M₀.continuous_eval.comp_continuousOn hcont_a).mul
        (hctx.cont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne')
    have hcont_ϑ : ContinuousOn (fun s => ϑh (y.β s)) (Icc s₀ S) :=
      hctx.cont_β.rpow_const fun s hs => Or.inl (lt_trans zero_lt_one (hctx.β_gt_one s hs)).ne'
    have hcont_rhs : ContinuousOn (fun s =>
        Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν)) (Icc s₀ S) :=
      ((((Nh.continuous_eval.comp_continuousOn hcont_a).mul (tp.CZ.continuous_eval.comp_continuousOn hcont_a)).mul hcont_Δ).add
        ((hcont_ϑ.mul (((tp.CD.continuous_eval.comp_continuousOn hcont_a).add
          (tp.Qstar.continuous_eval.comp_continuousOn hcont_a)).add (tp.K.continuous_eval.comp_continuousOn hcont_a))).mul hcont_Δ)).add
        ((Nem.continuous_eval.comp_continuousOn hcont_a).mul (hcont_e.add hcont_μ))
    intro s hs hβ
    have hhs_cc : |derivWithin y.h (Icc s₀ S) s| ≤
        Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
          deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
        Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν) := by
      have hs_cl : s ∈ closure (Ioo s₀ S) := by rwa [closure_Ioo hctx.s₀_lt_s₁.ne]
      have : NeBot (𝓝[Ioo s₀ S] s) := mem_closure_iff_nhdsWithin_neBot.mp hs_cl
      have htl : Tendsto (fun t => |derivWithin y.h (Icc s₀ S) t|) (𝓝[Ioo s₀ S] s)
          (𝓝 |derivWithin y.h (Icc s₀ S) s|) :=
        (hctx.continuousOn_hDeriv.abs s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
      have htr : Tendsto (fun t =>
          Nh.eval ((y.state t).a ν) * tp.CZ.eval ((y.state t).a ν) * deltaScale M₀ ρ ((y.state t).a ν) (y.β t) +
          ϑh (y.β t) * (tp.CD.eval ((y.state t).a ν) + tp.Qstar.eval ((y.state t).a ν) + tp.K.eval ((y.state t).a ν)) *
            deltaScale M₀ ρ ((y.state t).a ν) (y.β t) +
          Nem.eval ((y.state t).a ν) * ((y.state t).speedE ν ρ + (y.state t).mu ν)) (𝓝[Ioo s₀ S] s)
          (𝓝 (Nh.eval ((y.state s).a ν) * tp.CZ.eval ((y.state s).a ν) * deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
          ϑh (y.β s) * (tp.CD.eval ((y.state s).a ν) + tp.Qstar.eval ((y.state s).a ν) + tp.K.eval ((y.state s).a ν)) *
            deltaScale M₀ ρ ((y.state s).a ν) (y.β s) +
          Nem.eval ((y.state s).a ν) * ((y.state s).speedE ν ρ + (y.state s).mu ν))) :=
        (hcont_rhs s hs).mono_left (nhdsWithin_mono s Ioo_subset_Icc_self)
      exact le_of_tendsto_of_tendsto htl htr (eventually_nhdsWithin_of_forall hhs_Ioo)
    -- Local shorthands at `s ∈ Icc s₀ S` for the 3 remaining inequalities
    set ys := y.state s
    set β := y.β s
    set a := refA ν β
    set P := refP ν β
    set e := ys.speedE ν ρ
    set μ := refMu ν β
    set ε := ys.eps ν ρ
    set Δ := deltaScale M₀ ρ a β
    set hs_v := derivWithin y.h (Icc s₀ S) s
    set c_v := y.cVelWithin ν s₀ S s
    have hβ_ge : βstar ≤ β := hβ_all s hs
    have hβF_s : βF ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))))) hβ_ge
    have hβcr_s : βcr ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))) hβ_ge
    have hβQg_s : βQ_g ≤ β := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hβ_ge
    have hys_β : ys.β = β := rfl
    have hFs := hF β hβF_s ν hν
    have ha_pos : 0 < a := by linarith only [hFs.1]
    have hP_pos : 0 < P := by linarith only [hFs.2.2.2.1]
    have hβ_pos : 0 < β := lt_trans zero_lt_one (hctx.β_gt_one s hs)
    have hβ1 : 1 ≤ β := (hctx.β_gt_one s hs).le
    have hΔ_pos : 0 < Δ := mul_pos (M₀.eval_pos ha_pos.le) (Real.rpow_pos_of_pos hβ_pos _)
    have hμ_pos : 0 < μ := hFs.2.2.2.2.2.2.2.1
    have he_nn : 0 ≤ e := (hH1 s hs).2.2.1
    have hc_bd : |c_v| ≤ 2 * a * |ys.b| + |hs_v| := by
      have hc_eq : c_v = 2 * a * ys.b - hs_v := rfl
      rw [hc_eq]
      calc |2 * a * ys.b - hs_v| ≤ |2 * a * ys.b| + |hs_v| := abs_sub _ _
        _ = 2 * a * |ys.b| + |hs_v| := by rw [abs_mul, abs_mul, abs_two, abs_of_pos ha_pos]
    have hb_bd : |ys.b| ≤ (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) * Δ := by
      obtain ⟨_, _, _, _, hk_le, _, hQ_le, _⟩ := hTube s hs hβ
      change |y.k s| ≤ tp.K.eval a * Δ at hk_le
      change |ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp| ≤ tp.Qstar.eval a * P * Δ at hQ_le
      obtain ⟨hcr_m, _, _, _, _⟩ := hcr_all β hβ hβcr_s
      have hcw_le : |(PF.five β hβ).pinCoeff .weak| ≤ Ncr.eval a / P := (hcr_m .weak (by simp [centralModes])).1
      have hca_le : |(PF.five β hβ).pinCoeff .amp| ≤ Ncr.eval a / P := (hcr_m .amp (by simp [centralModes])).1
      have hg0 := hH3.2.1 s hs hβ
      change ys.b - y.k s - ((PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp) = 0 at hg0
      have hbeq : ys.b = y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp := by linarith only [hg0]
      rw [hbeq]
      have htri : |y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
          (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
          |y.k s| + |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
          |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| := by
        have h1 : |y.k s + (PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak +
            (PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| ≤
            |y.k s| + |(PF.five β hβ).pinCoeff .weak * ys.modeQ PF ρ χ F T hβ .weak| +
            |(PF.five β hβ).pinCoeff .amp * ys.modeQ PF ρ χ F T hβ .amp| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        rwa [abs_mul, abs_mul] at h1
      have hmod : |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
          |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤ Ncr.eval a * tp.Qstar.eval a * Δ := by
        have h1 : |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
            |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp| ≤
            (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := by
          have hA := mul_le_mul_of_nonneg_right hcw_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .weak))
          have hB := mul_le_mul_of_nonneg_right hca_le (abs_nonneg (ys.modeQ PF ρ χ F T hβ .amp))
          linarith only [hA, hB]
        calc |(PF.five β hβ).pinCoeff .weak| * |ys.modeQ PF ρ χ F T hβ .weak| +
              |(PF.five β hβ).pinCoeff .amp| * |ys.modeQ PF ρ χ F T hβ .amp|
            ≤ (Ncr.eval a / P) * (|ys.modeQ PF ρ χ F T hβ .weak| + |ys.modeQ PF ρ χ F T hβ .amp|) := h1
          _ ≤ (Ncr.eval a / P) * (tp.Qstar.eval a * P * Δ) :=
              mul_le_mul_of_nonneg_left hQ_le (div_nonneg (Ncr.eval_nonneg ha_pos.le) hP_pos.le)
          _ = Ncr.eval a * tp.Qstar.eval a * Δ := by field_simp [hP_pos.ne']
      have hNb_eval : Nb.eval a = Ncr.eval a + 1 := by dsimp only [Nb]; simp [PosPoly.eval_add, PosPoly.eval_const]
      rw [hNb_eval]
      have hQΔ_nn : 0 ≤ tp.Qstar.eval a * Δ := mul_nonneg (tp.Qstar.eval_nonneg ha_pos.le) hΔ_pos.le
      linarith only [htri, hk_le, hmod, hQΔ_nn]
    have hc_hs_bd : |c_v| + |hs_v| ≤
        Nς.eval a * ((tp.CZ.eval a + (tp.K.eval a + Nb.eval a * tp.Qstar.eval a) + tp.CD.eval a) * Δ + ε) := by
      set Kb := tp.K.eval a + Nb.eval a * tp.Qstar.eval a
      set ς := (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ + ε
      have hNb_ge1 : 1 ≤ Nb.eval a := by dsimp only [Nb]; simp [PosPoly.eval_add, PosPoly.eval_const]; exact Ncr.eval_nonneg ha_pos.le
      have hKb_nn : 0 ≤ Kb := by dsimp only [Kb]; have := tp.K.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; positivity
      have hA_lo : 1 / 2 ≤ ys.A := by
        have hQg := hQ_g ν hν β hβQg_s
        have heq : Q_g.eval a = ((Ng.eval a + Nn.eval a + Nδ.eval a) +
            2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * M₀.eval a := by
          dsimp only [Q_g]; simp only [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_pow, PosPoly.eval_const]; ring
        rw [heq, show -(pExp ρ - 1) = 1 - pExp ρ by ring] at hQg
        have hNgΔ : Ng.eval a * Δ ≤ 1 / 32 := by
          have hnn : 0 ≤ (Nn.eval a + Nδ.eval a + 2 * (Ncr.eval a + 1) ^ 2 * (Nraw.eval a + Ng.eval a * Ncol.eval a + 1)) * Δ := by
            have := Nn.eval_nonneg ha_pos.le; have := Nδ.eval_nonneg ha_pos.le
            have := Ncr.eval_nonneg ha_pos.le; have := Nraw.eval_nonneg ha_pos.le
            have := Ng.eval_nonneg ha_pos.le; have := Ncol.eval_nonneg ha_pos.le; positivity
          unfold Δ deltaScale at *; linarith only [hQg, hnn]
        have hh_abs : |y.h s| ≤ 1 / 8 := by
          have h1 := (hH1 s hs).2.2.2.2
          change |ys.b| + |y.h s| + |y.cVelOn ν (Icc s₀ S) s| ≤ Ng.eval a * Δ at h1
          linarith only [h1, hNgΔ, abs_nonneg ys.b, abs_nonneg (y.cVelOn ν (Icc s₀ S) s)]
        unfold ChartState.A
        have h1 : -(1 / 4 : ℝ) ≤ 2 * y.h s := by linarith only [(abs_le.mp hh_abs).1]
        have h2 : -(1 / 4 : ℝ) + 1 ≤ Real.exp (-(1 / 4 : ℝ)) := Real.add_one_le_exp _
        exact (by norm_num : (1 / 2 : ℝ) ≤ -(1 / 4 : ℝ) + 1).trans (h2.trans (Real.exp_le_exp.mpr h1))
      have hem_2ε : e + μ ≤ 2 * ε := by
        change e + μ ≤ 2 * (e + ys.A * μ); nlinarith only [hA_lo, he_nn, hμ_pos]
      have hε_nn : 0 ≤ ε := by unfold ε ChartState.eps; exact add_nonneg he_nn (mul_nonneg (Real.exp_pos _).le hμ_pos.le)
      have hϑ1 : ϑh β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hβ1 (by norm_num)
      have hsum_le_Kb : tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a ≤ tp.CZ.eval a + Kb + tp.CD.eval a := by
        dsimp only [Kb]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le
        nlinarith only [this, tp.CZ.eval_nonneg ha_pos.le, hNb_ge1]
      have hCZ_le_ς : tp.CZ.eval a * Δ ≤ ς := by
        dsimp only [ς]; have := tp.CD.eval_nonneg ha_pos.le; nlinarith only [hKb_nn, this, hΔ_pos, hε_nn]
      have hKb_le_ς : Kb * Δ ≤ ς := by
        dsimp only [ς]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.CD.eval_nonneg ha_pos.le
        nlinarith only [this, tp.CZ.eval_nonneg ha_pos.le, hΔ_pos, hε_nn]
      have hϑ_le_ς : ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ ≤ ς := by
        have h1 : ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ ≤
            1 * (tp.CZ.eval a + Kb + tp.CD.eval a) * Δ := by
          have := tp.CD.eval_nonneg ha_pos.le; have := tp.Qstar.eval_nonneg ha_pos.le; have := tp.K.eval_nonneg ha_pos.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul hϑ1 hsum_le_Kb (by positivity) zero_le_one) hΔ_pos.le
        dsimp only [ς]; linarith only [h1, hε_nn]
      have hhs_ς : |hs_v| ≤ (Nh.eval a + 2 * Nem.eval a + 1) * ς := by
        change |hs_v| ≤ Nh.eval a * tp.CZ.eval a * Δ +
          ϑh β * (tp.CD.eval a + tp.Qstar.eval a + tp.K.eval a) * Δ + Nem.eval a * (e + μ) at hhs_cc
        have h1 := mul_le_mul_of_nonneg_left hCZ_le_ς (Nh.eval_nonneg ha_pos.le)
        have h2 : Nem.eval a * (e + μ) ≤ 2 * Nem.eval a * ς := by
          have hA : e + μ ≤ 2 * ς := by
            have : ε ≤ ς := by dsimp only [ς]; have := tp.CZ.eval_nonneg ha_pos.le; have := tp.CD.eval_nonneg ha_pos.le; nlinarith only [hKb_nn, this, tp.CZ.eval_nonneg ha_pos.le, hΔ_pos]
            linarith only [hem_2ε, this]
          have := mul_le_mul_of_nonneg_left hA (Nem.eval_nonneg ha_pos.le)
          linarith only [this]
        linarith only [hhs_cc, h1, hϑ_le_ς, h2]
      have hNς_eval : Nς.eval a = 2 + 2 * a + (2 * Nh.eval a + 4 * Nem.eval a) := by
        dsimp only [Nς]; simp only [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_linear]
      rw [hNς_eval]
      have h2ab : 2 * a * |ys.b| ≤ 2 * a * ς := by
        have h1 : |ys.b| ≤ ς := hb_bd.trans hKb_le_ς
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith only [hc_bd, h2ab, hhs_ς]
    exact ⟨hhs_cc, hc_bd, hb_bd, hc_hs_bd⟩
  · -- Vacuous case `¬ (2 ≤ ρ)`: `ChartCtx` implies `2 ≤ ρ` via `chartCtx_two_le_rho`!
    exact ⟨PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, PosPoly.const 1 one_pos, PosPoly.const 1 one_pos,
      fun _ _ _ _ _ _ _ _ _ _ _ => ⟨fun _ => 0, βmin, by simp, le_rfl,
        fun _ _ _ _ _ _ _ _ hctx => absurd (chartCtx_two_le_rho hctx) hρ⟩⟩

end ThermoBlowup.Dyn.VIIA
