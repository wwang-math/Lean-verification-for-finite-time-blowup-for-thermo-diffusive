/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Track R Item 10, Part 1 (`Canon6b1.lean`):
Rigid Rule-5 canonical formulation of Theorem `mixedreactv4:theorem` (`paper.txt` lines 20064–20208)
instantiated on the ACTUAL complementary differentiated central modal columns
  `M_s(t) = Q_t φ̇_s(t)` (`Canon.MS_in_s`) and `M_amp(t) = Q_t φ̇_amp(t)` (`Canon.MA_in_s`)
embedded into the fixed target domain `(ouDomain ha_s)²` (`X_s²`), together with the ACTUAL
named mixed reaction sources `Canon.hMixedS`, `Canon.hMixedA` in `X_s`.

Every existential binder in `mixedreactv4_theorem_canon` is strictly a constant (`ℝ`/`ℕ`) or a
positivity proof (`ha_s`, `ha_t`), with ZERO hypotheses on `M_t`.
-/
import ThermoBlowup.Canon6
import ThermoBlowup.Wave2_K3
import ThermoBlowup.Wave2_K6
import ThermoBlowup.Wave2_W15

open Real MeasureTheory Set Filter Topology Metric Complex
open ThermoBlowup.CentralSp ThermoBlowup.Wave2
open scoped Real ComplexConjugate InnerProductSpace

namespace ThermoBlowup.Canon

/-! ### Section 1: Named Embeddings `Canon.MS_in_s`, `Canon.MA_in_s` and Sources `Canon.hMixedS`, `Canon.hMixedA` -/

section NamedMixedReact

variable (K K' : ℝ → ℝ → ℝ)

/-- Canonical embedding of an element `U ∈ X_{a_t}²` into `(ouDomain ha_s)²` via its continuous
representative `(ouRep ha_t U.1, ouRep ha_t U.2)` on `[0, ∞)` (returning `0` when outside the
domain). -/
noncomputable def embedDom {a_t a_s : ℝ} (ha_t : 0 < a_t) (ha_s : 0 < a_s)
    (U : H2 a_t) : (ouDomain ha_s).prod (ouDomain ha_s) := by
  classical
  let u : ℝ → ℂ := fun x => ouRep ha_t U.1 x
  let v : ℝ → ℂ := fun x => ouRep ha_t U.2 x
  exact if h : R10.toLpOU a_s u ∈ ouDomain ha_s ∧ R10.toLpOU a_s v ∈ ouDomain ha_s then
    ⟨(R10.toLpOU a_s u, R10.toLpOU a_s v), Submodule.mem_prod.mpr h⟩
  else 0

/-- The actual complementary weak-mode derivative `M_s(t) = Q_t φ̇_s(t)` embedded into the
fixed domain `(ouDomain ha_s)²` at logarithmic parameters `s, t`. -/
noncomputable def MS_in_s (ν s t : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha_s : 0 < Canon.a K K' ν (Real.exp s))
    (ha_t : 0 < Canon.a K K' ν (Real.exp t)) :
    (ouDomain ha_s).prod (ouDomain ha_s) :=
  embedDom ha_t ha_s (Canon.MS K K' ν (Real.exp t) hν1 hν2 ha_t : H2 (Canon.a K K' ν (Real.exp t)))

/-- The actual complementary amplitude-mode derivative `M_amp(t) = Q_t φ̇_amp(t)` embedded into the
fixed domain `(ouDomain ha_s)²` at logarithmic parameters `s, t`. -/
noncomputable def MA_in_s (ν N₀ s t : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha_s : 0 < Canon.a K K' ν (Real.exp s))
    (ha_t : 0 < Canon.a K K' ν (Real.exp t)) :
    (ouDomain ha_s).prod (ouDomain ha_s) :=
  embedDom ha_t ha_s
    (Canon.MA K K' ν N₀ (Real.exp t) hν1 hν2 ha_t : H2 (Canon.a K K' ν (Real.exp t)))

/-- The explicit mixed reaction density `h_{t,s} = ((E_t - E_s) M_u + (F_t - F_s) M_v) / √E_s`
in `X_s = Lp ℂ 2 (ouMeasure a_s)` for an embedded modal column `M ∈ (ouDomain ha_s)²`. -/
noncomputable def mixedReactH (ν s t : ℝ) (ha_s : 0 < Canon.a K K' ν (Real.exp s))
    (M : (ouDomain ha_s).prod (ouDomain ha_s)) :
    Lp ℂ 2 (ouMeasure (Canon.a K K' ν (Real.exp s))) :=
  let Pr_s := Canon.prof K K' ν (Real.exp s)
  let Pr_t := Canon.prof K K' ν (Real.exp t)
  R10.toLpOU (Canon.a K K' ν (Real.exp s)) (fun x =>
    (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) *
      (M : H2 (Canon.a K K' ν (Real.exp s))).1 x +
    (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) *
      (M : H2 (Canon.a K K' ν (Real.exp s))).2 x)

/-- The actual mixed reaction source `h_{t,s} ∈ X_s` for `M_s(t) = Q_t φ̇_s(t)`. -/
noncomputable def hMixedS (ν s t : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha_s : 0 < Canon.a K K' ν (Real.exp s))
    (ha_t : 0 < Canon.a K K' ν (Real.exp t)) :
    Lp ℂ 2 (ouMeasure (Canon.a K K' ν (Real.exp s))) :=
  mixedReactH K K' ν s t ha_s (MS_in_s K K' ν s t hν1 hν2 ha_s ha_t)

/-- The actual mixed reaction source `h_{t,s} ∈ X_s` for `M_amp(t) = Q_t φ̇_amp(t)`. -/
noncomputable def hMixedA (ν N₀ s t : ℝ) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (ha_s : 0 < Canon.a K K' ν (Real.exp s))
    (ha_t : 0 < Canon.a K K' ν (Real.exp t)) :
    Lp ℂ 2 (ouMeasure (Canon.a K K' ν (Real.exp s))) :=
  mixedReactH K K' ν s t ha_s (MA_in_s K K' ν N₀ s t hν1 hν2 ha_s ha_t)

end NamedMixedReact

/-! ### Section 2: Domain Embedding, Classical Neumann, Cold Sobolev, and `X_s²` Transfer Helpers -/

section Helpers

variable {K K' : ℝ → ℝ → ℝ}

/-- When a real element `U ∈ (ouDomain ha_t)²` has `ClassicalNeumann` real components `(u, v)`,
`embedDom ha_t ha_s U` coincides with `(hCN_u.toH ha_s, hCN_v.toH ha_s)` in `(ouDomain ha_s)²`,
and its values and dilations agree a.e. with `ouRep ha_t U` and `x * ouRepD ha_t U`. -/
lemma embedDom_of_classicalNeumann {a_t a_s : ℝ} (ha_t : 0 < a_t) (ha_s : 0 < a_s)
    (U : (ouDomain ha_t).prod (ouDomain ha_t))
    (hU_star : star (U : H2 a_t) = U)
    {u'' v'' : ℝ → ℝ}
    (hCN_u : ClassicalNeumann
      (fun x => (ouRep ha_t (U : H2 a_t).1 x).re)
      (fun x => (ouRepD ha_t (U : H2 a_t).1 x).re) u'')
    (hCN_v : ClassicalNeumann
      (fun x => (ouRep ha_t (U : H2 a_t).2 x).re)
      (fun x => (ouRepD ha_t (U : H2 a_t).2 x).re) v'') :
    let Us := embedDom ha_t ha_s (U : H2 a_t)
    ((Us : H2 a_s).1 : ℝ → ℂ) =ᵐ[ouMeasure a_s] ouRep ha_t (U : H2 a_t).1 ∧
    ((Us : H2 a_s).2 : ℝ → ℂ) =ᵐ[ouMeasure a_s] ouRep ha_t (U : H2 a_t).2 ∧
    ((dilProd ha_s Us).1 : ℝ → ℂ) =ᵐ[ouMeasure a_s]
      (fun x => (x : ℂ) * ouRepD ha_t (U : H2 a_t).1 x) ∧
    ((dilProd ha_s Us).2 : ℝ → ℂ) =ᵐ[ouMeasure a_s]
      (fun x => (x : ℂ) * ouRepD ha_t (U : H2 a_t).2 x) := by
  intro Us
  let U1 : ouDomain ha_t := ⟨(U : H2 a_t).1, (Submodule.mem_prod.mp U.2).1⟩
  let U2 : ouDomain ha_t := ⟨(U : H2 a_t).2, (Submodule.mem_prod.mp U.2).2⟩
  obtain ⟨hre1, hd1⟩ := ouRep_re_of_star ha_t U1 (congrArg Prod.fst hU_star)
  obtain ⟨hre2, hd2⟩ := ouRep_re_of_star ha_t U2 (congrArg Prod.snd hU_star)
  have hae1 : (fun x => ouRep ha_t (U : H2 a_t).1 x) =ᵐ[ouMeasure a_s]
      fun x => ((ouRep ha_t (U : H2 a_t).1 x).re : ℂ) := by
    filter_upwards [ae_ouMeasure_of_pos (b := a_s) fun x hx => hx] with x hx
    exact (hre1 x hx.le).1
  have hae2 : (fun x => ouRep ha_t (U : H2 a_t).2 x) =ᵐ[ouMeasure a_s]
      fun x => ((ouRep ha_t (U : H2 a_t).2 x).re : ℂ) := by
    filter_upwards [ae_ouMeasure_of_pos (b := a_s) fun x hx => hx] with x hx
    exact (hre2 x hx.le).1
  have hm1 : MemLp (fun x => ouRep ha_t (U : H2 a_t).1 x) 2 (ouMeasure a_s) :=
    (memLp_complex (hCN_u.memLp0 ha_s)).ae_eq hae1.symm
  have hm2 : MemLp (fun x => ouRep ha_t (U : H2 a_t).2 x) 2 (ouMeasure a_s) :=
    (memLp_complex (hCN_v.memLp0 ha_s)).ae_eq hae2.symm
  have hto1 : R10.toLpOU a_s (fun x => ouRep ha_t (U : H2 a_t).1 x) = hCN_u.toH ha_s := by
    rw [R10.toLpOU_eq_of_memLp hm1]
    exact Lp.ext (hm1.coeFn_toLp.trans (hae1.trans (memLp_complex (hCN_u.memLp0 ha_s)).coeFn_toLp.symm))
  have hto2 : R10.toLpOU a_s (fun x => ouRep ha_t (U : H2 a_t).2 x) = hCN_v.toH ha_s := by
    rw [R10.toLpOU_eq_of_memLp hm2]
    exact Lp.ext (hm2.coeFn_toLp.trans (hae2.trans (memLp_complex (hCN_v.memLp0 ha_s)).coeFn_toLp.symm))
  have hmem : R10.toLpOU a_s (fun x => ouRep ha_t (U : H2 a_t).1 x) ∈ ouDomain ha_s ∧
      R10.toLpOU a_s (fun x => ouRep ha_t (U : H2 a_t).2 x) ∈ ouDomain ha_s :=
    ⟨hto1 ▸ hCN_u.mem_ouDomain ha_s, hto2 ▸ hCN_v.mem_ouDomain ha_s⟩
  have hUs_eq : Us = ⟨(hCN_u.toH ha_s, hCN_v.toH ha_s),
      Submodule.mem_prod.mpr ⟨hCN_u.mem_ouDomain ha_s, hCN_v.mem_ouDomain ha_s⟩⟩ := by
    apply Subtype.ext
    change (embedDom ha_t ha_s (U : H2 a_t) : H2 a_s) = (hCN_u.toH ha_s, hCN_v.toH ha_s)
    dsimp only [embedDom]
    split_ifs with h'
    · exact Prod.ext hto1 hto2
    · exact absurd hmem h'
  have hdil1 : (dilProd ha_s Us).1 = hCN_u.dilH ha_s := by
    rw [hUs_eq]
    exact Wave2.dilOp_toH_eq_dilH ha_s hCN_u
  have hdil2 : (dilProd ha_s Us).2 = hCN_v.dilH ha_s := by
    rw [hUs_eq]
    exact Wave2.dilOp_toH_eq_dilH ha_s hCN_v
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hUs_eq]
    exact (memLp_complex (hCN_u.memLp0 ha_s)).coeFn_toLp.trans hae1.symm
  · rw [hUs_eq]
    exact (memLp_complex (hCN_v.memLp0 ha_s)).coeFn_toLp.trans hae2.symm
  · rw [hdil1]
    filter_upwards [(memLp_complex (hCN_u.memLpX1 ha_s)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a_s) fun x hx => hx] with x hx1 hx
    unfold ClassicalNeumann.dilH
    rw [hx1, (hd1 x hx).2.1, Complex.ofReal_mul, Complex.ofReal_re]
  · rw [hdil2]
    filter_upwards [(memLp_complex (hCN_v.memLpX1 ha_s)).coeFn_toLp,
      ae_ouMeasure_of_pos (b := a_s) fun x hx => hx] with x hx2 hx
    unfold ClassicalNeumann.dilH
    rw [hx2, (hd2 x hx).2.1, Complex.ofReal_mul, Complex.ofReal_re]

/-- Any real solution `M ∈ (ouDomain ha)²` of `(0 : ℂ) • M - Pr.L ha M = F` with continuous
real forcing `(Fu, Fv)` on `[0, ∞)` and polynomial hot growth of `u, v, u', v', Fu, Fv` on
`[X_cut, ∞)` has `ClassicalNeumann` real components `u, v`. -/
lemma classicalNeumann_of_real_forced_ode {a ν : ℝ} (Pr : CoupledProfile)
    (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (hPEc : Continuous Pr.E) (hPFc : Continuous Pr.F)
    (M : (ouDomain ha).prod (ouDomain ha))
    (hM_star : star (M : H2 a) = M)
    (F : H2 a) (Fu Fv : ℝ → ℝ)
    (hFuc : ContinuousOn Fu (Ici 0)) (hFvc : ContinuousOn Fv (Ici 0))
    (hF1_ae : (F.1 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fu x : ℂ))
    (hF2_ae : (F.2 : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => (Fv x : ℂ))
    (heq : (0 : ℂ) • (M : H2 a) -
      coupledOp ha hν1 hν2 Pr.Vm Pr.Bm (Pr.Cm (ν := ν) (by linarith only [hν1]))
        (Pr.Rm (ν := ν) (by linarith only [hν1])) M = F)
    {X_cut C_hot : ℝ} (_hX1 : 1 ≤ X_cut) (hCh0 : 0 ≤ C_hot)
    (hhot : ∀ x ≥ X_cut,
      |(ouRep ha (M : H2 a).1 x).re| ≤ C_hot * (1 + x) ^ 2 ∧
      |(ouRep ha (M : H2 a).2 x).re| ≤ C_hot * (1 + x) ^ 2 ∧
      |(ouRepD ha (M : H2 a).1 x).re| ≤ C_hot * (1 + x) ^ 2 ∧
      |(ouRepD ha (M : H2 a).2 x).re| ≤ C_hot * (1 + x) ^ 2 ∧
      |Fu x| ≤ C_hot * (1 + x) ^ 2 ∧
      |Fv x| ≤ C_hot * (1 + x) ^ 2) :
    ∃ u'' v'' : ℝ → ℝ,
      ClassicalNeumann
        (fun x => (ouRep ha (M : H2 a).1 x).re)
        (fun x => (ouRepD ha (M : H2 a).1 x).re) u'' ∧
      ClassicalNeumann
        (fun x => (ouRep ha (M : H2 a).2 x).re)
        (fun x => (ouRepD ha (M : H2 a).2 x).re) v'' := by
  have hν0 : 0 < ν := by linarith only [hν1]
  let M1 : ouDomain ha := ⟨(M : H2 a).1, (Submodule.mem_prod.mp M.2).1⟩
  let M2 : ouDomain ha := ⟨(M : H2 a).2, (Submodule.mem_prod.mp M.2).2⟩
  let u : ℝ → ℝ := fun x => (ouRep ha (M : H2 a).1 x).re
  let u' : ℝ → ℝ := fun x => (ouRepD ha (M : H2 a).1 x).re
  let v : ℝ → ℝ := fun x => (ouRep ha (M : H2 a).2 x).re
  let v' : ℝ → ℝ := fun x => (ouRepD ha (M : H2 a).2 x).re
  let u'' : ℝ → ℝ := fun x => (a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x - Fu x) / ν
  let v'' : ℝ → ℝ := fun x => a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x - Fv x
  obtain ⟨hu_ode, hv_ode⟩ := real_coupled_forced_ode Pr ha hν1 hν2 hPEc hPFc M hM_star F Fu Fv
    hFuc hFvc hF1_ae hF2_ae heq
  have hdom1 := ouRep_domain ha M1
  have hdom2 := ouRep_domain ha M2
  have hu_cont : ContinuousOn u (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha M1)).1
  have hv_cont : ContinuousOn v (Ici 0) :=
    Complex.continuous_re.comp_continuousOn (ouRep_spec ha (mem_formDomain_of_ouDomain ha M2)).1
  have hu'_cont : ContinuousOn u' (Ici 0) := Complex.continuous_re.comp_continuousOn hdom1.1
  have hv'_cont : ContinuousOn v' (Ici 0) := Complex.continuous_re.comp_continuousOn hdom2.1
  have hu''_cont : ContinuousOn u'' (Ici 0) := by
    refine (((((continuousOn_const.mul continuousOn_id).mul hu'_cont).add
      (((hPEc.continuousOn.add continuousOn_const).sub continuousOn_const).mul hu_cont)).add
      (hPFc.continuousOn.mul hv_cont)).sub hFuc).div_const ν
  have hv''_cont : ContinuousOn v'' (Ici 0) := by
    refine ((((continuousOn_const.mul continuousOn_id).mul hv'_cont).add
      ((continuousOn_const.sub (continuousOn_const.mul hPFc.continuousOn)).mul hv_cont)).sub
      ((continuousOn_const.mul hPEc.continuousOn).mul hu_cont)).sub hFvc
  have hu'_0 : u' 0 = 0 := by show (ouRepD ha (M1 : Lp ℂ 2 (ouMeasure a)) 0).re = 0; rw [hdom1.2.1]; rfl
  have hv'_0 : v' 0 = 0 := by show (ouRepD ha (M2 : Lp ℂ 2 (ouMeasure a)) 0).re = 0; rw [hdom2.2.1]; rfl
  -- Compact bounds on `Icc 0 X_cut`
  have hsub : Icc (0 : ℝ) X_cut ⊆ Ici 0 := fun _ hx => hx.1
  obtain ⟨Bu, hBu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu_cont.mono hsub)
  obtain ⟨Bv, hBv⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont.mono hsub)
  obtain ⟨Bu', hBu'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu'_cont.mono hsub)
  obtain ⟨Bv', hBv'⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv'_cont.mono hsub)
  obtain ⟨BFu, hBFu⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFuc.mono hsub)
  obtain ⟨BFv, hBFv⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFvc.mono hsub)
  let C_b : ℝ := max C_hot (max (max (max Bu Bv) (max Bu' Bv')) (max BFu BFv)) + 1
  have hCb0 : 0 ≤ C_b := by
    have : 0 ≤ max C_hot (max (max (max Bu Bv) (max Bu' Bv')) (max BFu BFv)) :=
      hCh0.trans (le_max_left _ _)
    linarith only [this]
  have hbd2 : ∀ x > 0,
      |u x| ≤ C_b * (1 + x) ^ 2 ∧ |v x| ≤ C_b * (1 + x) ^ 2 ∧
      |u' x| ≤ C_b * (1 + x) ^ 2 ∧ |v' x| ≤ C_b * (1 + x) ^ 2 ∧
      |Fu x| ≤ C_b * (1 + x) ^ 2 ∧ |Fv x| ≤ C_b * (1 + x) ^ 2 := fun x hx => by
    have h1x : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith only [hx])
    rcases le_or_gt x X_cut with hle | hgt
    · have hmem : x ∈ Icc (0 : ℝ) X_cut := ⟨hx.le, hle⟩
      have h1 : |u x| ≤ Bu := by simpa only [Real.norm_eq_abs] using hBu x hmem
      have h2 : |v x| ≤ Bv := by simpa only [Real.norm_eq_abs] using hBv x hmem
      have h3 : |u' x| ≤ Bu' := by simpa only [Real.norm_eq_abs] using hBu' x hmem
      have h4 : |v' x| ≤ Bv' := by simpa only [Real.norm_eq_abs] using hBv' x hmem
      have h5 : |Fu x| ≤ BFu := by simpa only [Real.norm_eq_abs] using hBFu x hmem
      have h6 : |Fv x| ≤ BFv := by simpa only [Real.norm_eq_abs] using hBFv x hmem
      have hC_ge : ∀ B, B ≤ max (max (max Bu Bv) (max Bu' Bv')) (max BFu BFv) → B ≤ C_b * (1 + x) ^ 2 := fun B hB => by
        have hB' : B ≤ C_b := by
          have := hB.trans (le_max_right C_hot _)
          linarith only [this]
        exact hB'.trans (le_mul_of_one_le_right hCb0 h1x)
      exact ⟨h1.trans (hC_ge _ (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))),
        h2.trans (hC_ge _ (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))),
        h3.trans (hC_ge _ (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))),
        h4.trans (hC_ge _ (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))),
        h5.trans (hC_ge _ ((le_max_left _ _).trans (le_max_right _ _))),
        h6.trans (hC_ge _ ((le_max_right _ _).trans (le_max_right _ _)))⟩
    · have hh := hhot x hgt.le
      have hCh_le : C_hot ≤ C_b := by have := le_max_left C_hot (max (max (max Bu Bv) (max Bu' Bv')) (max BFu BFv)); linarith only [this]
      have hmul : C_hot * (1 + x) ^ 2 ≤ C_b * (1 + x) ^ 2 := mul_le_mul_of_nonneg_right hCh_le (sq_nonneg _)
      exact ⟨hh.1.trans hmul, hh.2.1.trans hmul, hh.2.2.1.trans hmul,
        hh.2.2.2.1.trans hmul, hh.2.2.2.2.1.trans hmul, hh.2.2.2.2.2.trans hmul⟩
  -- Polynomial growth bound for `u, u', u''` and `v, v', v''` with exponent `k = 3`
  have hE_abs : ∀ x, |Pr.E x| ≤ Pr.KE := fun x => by
    rw [abs_of_nonneg (Pr.hE0 x)]; exact Pr.hEb x
  have hF_abs : ∀ x, |Pr.F x| ≤ Pr.KF := fun x => by
    rw [abs_of_nonneg (Pr.hF0 x)]; exact Pr.hFb x
  have hKE0 : 0 ≤ Pr.KE := (Pr.hE0 0).trans (Pr.hEb 0)
  have hKF0 : 0 ≤ Pr.KF := (Pr.hF0 0).trans (Pr.hFb 0)
  have hνi : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 two_pos]; linarith only [hν1]
  let C_tot : ℝ := 2 * (a + Pr.KE + |Pr.μ| + 2 * Pr.KF + 2 * Pr.KE + 2) * C_b + 1
  have hCb_le_tot : C_b ≤ C_tot := by
    have : 2 ≤ 2 * (a + Pr.KE + |Pr.μ| + 2 * Pr.KF + 2 * Pr.KE + 2) := by
      linarith only [ha, hKE0, hKF0, abs_nonneg Pr.μ]
    nlinarith only [this, hCb0]
  have hu''_bd : ∀ x > 0, |u'' x| ≤ C_tot * (1 + x) ^ 3 := fun x hx => by
    obtain ⟨hu, hv, hu', _, hFu, _⟩ := hbd2 x hx
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h23 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
    have hxu' : |a * x * u' x| ≤ a * C_b * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hx]
      calc a * x * |u' x| ≤ a * (1 + x) * (C_b * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only) ha.le) hu' (abs_nonneg _) (by positivity)
        _ = a * C_b * (1 + x) ^ 3 := by ring
    have hEu : |(Pr.E x + 0 - Pr.μ) * u x| ≤ (Pr.KE + |Pr.μ|) * C_b * (1 + x) ^ 3 := by
      rw [add_zero, abs_mul]
      have h1 : |Pr.E x - Pr.μ| ≤ Pr.KE + |Pr.μ| := (abs_sub _ _).trans (add_le_add (hE_abs x) le_rfl)
      calc |Pr.E x - Pr.μ| * |u x| ≤ (Pr.KE + |Pr.μ|) * (C_b * (1 + x) ^ 2) :=
            mul_le_mul h1 hu (abs_nonneg _) (by positivity)
        _ ≤ (Pr.KE + |Pr.μ|) * (C_b * (1 + x) ^ 3) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 hCb0) (by positivity)
        _ = (Pr.KE + |Pr.μ|) * C_b * (1 + x) ^ 3 := by ring
    have hFv_t : |Pr.F x * v x| ≤ Pr.KF * C_b * (1 + x) ^ 3 := by
      rw [abs_mul]
      calc |Pr.F x| * |v x| ≤ Pr.KF * (C_b * (1 + x) ^ 2) := mul_le_mul (hF_abs x) hv (abs_nonneg _) hKF0
        _ ≤ Pr.KF * (C_b * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 hCb0) hKF0
        _ = Pr.KF * C_b * (1 + x) ^ 3 := by ring
    have hFu3 : |Fu x| ≤ C_b * (1 + x) ^ 3 := hFu.trans (mul_le_mul_of_nonneg_left h23 hCb0)
    have hnum : |a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x - Fu x| ≤
        (a + Pr.KE + |Pr.μ| + Pr.KF + 1) * C_b * (1 + x) ^ 3 := by
      have htri : |a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x - Fu x| ≤
          |a * x * u' x| + |(Pr.E x + 0 - Pr.μ) * u x| + |Pr.F x * v x| + |Fu x| := by
        have h1 := abs_sub (a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x) (Fu x)
        have h2 := abs_add_le (a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x) (Pr.F x * v x)
        have h3 := abs_add_le (a * x * u' x) ((Pr.E x + 0 - Pr.μ) * u x)
        linarith only [h1, h2, h3]
      linarith only [htri, hxu', hEu, hFv_t, hFu3]
    show |(a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x - Fu x) / ν| ≤ _
    rw [abs_div, abs_of_pos hν0, div_eq_mul_inv]
    calc |a * x * u' x + (Pr.E x + 0 - Pr.μ) * u x + Pr.F x * v x - Fu x| * ν⁻¹
        ≤ ((a + Pr.KE + |Pr.μ| + Pr.KF + 1) * C_b * (1 + x) ^ 3) * 2 :=
          mul_le_mul hnum hνi (inv_nonneg.mpr hν0.le) (by positivity)
      _ = (2 * (a + Pr.KE + |Pr.μ| + Pr.KF + 1) * C_b) * (1 + x) ^ 3 := by ring
      _ ≤ C_tot * (1 + x) ^ 3 := mul_le_mul_of_nonneg_right (by
          dsimp only [C_tot]; nlinarith only [ha, hKE0, hKF0, abs_nonneg Pr.μ, hCb0]) (by positivity)
  have hv''_bd : ∀ x > 0, |v'' x| ≤ C_tot * (1 + x) ^ 3 := fun x hx => by
    obtain ⟨hu, hv, _, hv', _, hFv⟩ := hbd2 x hx
    have h1x : 1 ≤ 1 + x := by linarith only [hx]
    have h23 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ h1x (by norm_num)
    have hxv' : |a * x * v' x| ≤ a * C_b * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hx]
      calc a * x * |v' x| ≤ a * (1 + x) * (C_b * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only) ha.le) hv' (abs_nonneg _) (by positivity)
        _ = a * C_b * (1 + x) ^ 3 := by ring
    have hFv_t : |(0 - ν⁻¹ * Pr.F x) * v x| ≤ 2 * Pr.KF * C_b * (1 + x) ^ 3 := by
      rw [zero_sub, abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |Pr.F x| * |v x| ≤ (2 * Pr.KF) * (C_b * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul hνi (hF_abs x) (abs_nonneg _) zero_le_two) hv (abs_nonneg _) (by positivity)
        _ ≤ (2 * Pr.KF) * (C_b * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 hCb0) (by positivity)
        _ = 2 * Pr.KF * C_b * (1 + x) ^ 3 := by ring
    have hEu_t : |ν⁻¹ * Pr.E x * u x| ≤ 2 * Pr.KE * C_b * (1 + x) ^ 3 := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hν0)]
      calc ν⁻¹ * |Pr.E x| * |u x| ≤ (2 * Pr.KE) * (C_b * (1 + x) ^ 2) :=
            mul_le_mul (mul_le_mul hνi (hE_abs x) (abs_nonneg _) zero_le_two) hu (abs_nonneg _) (by positivity)
        _ ≤ (2 * Pr.KE) * (C_b * (1 + x) ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23 hCb0) (by positivity)
        _ = 2 * Pr.KE * C_b * (1 + x) ^ 3 := by ring
    have hFv3 : |Fv x| ≤ C_b * (1 + x) ^ 3 := hFv.trans (mul_le_mul_of_nonneg_left h23 hCb0)
    show |a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x - Fv x| ≤ _
    have htri : |a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x - Fv x| ≤
        |a * x * v' x| + |(0 - ν⁻¹ * Pr.F x) * v x| + |ν⁻¹ * Pr.E x * u x| + |Fv x| := by
      have h1 := abs_sub (a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x) (Fv x)
      have h2 := abs_sub (a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x) (ν⁻¹ * Pr.E x * u x)
      have h3 := abs_add_le (a * x * v' x) ((0 - ν⁻¹ * Pr.F x) * v x)
      linarith only [h1, h2, h3]
    have hsum : |a * x * v' x + (0 - ν⁻¹ * Pr.F x) * v x - ν⁻¹ * Pr.E x * u x - Fv x| ≤
        (a + 2 * Pr.KF + 2 * Pr.KE + 1) * C_b * (1 + x) ^ 3 := by linarith only [htri, hxv', hFv_t, hEu_t, hFv3]
    exact hsum.trans (mul_le_mul_of_nonneg_right (by
      dsimp only [C_tot]; nlinarith only [ha, hKE0, hKF0, abs_nonneg Pr.μ, hCb0]) (by positivity))
  refine ⟨u'', v'',
    ⟨fun x hx => (hu_ode x hx).1, fun x hx => (hu_ode x hx).2, hu_cont, hu'_cont, hu''_cont, hu'_0,
      ⟨C_tot, 3, fun x hx => ?_⟩⟩,
    ⟨fun x hx => (hv_ode x hx).1, fun x hx => (hv_ode x hx).2, hv_cont, hv'_cont, hv''_cont, hv'_0,
      ⟨C_tot, 3, fun x hx => ?_⟩⟩⟩
  · have h23 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
    exact ⟨(hbd2 x hx).1.trans (mul_le_mul hCb_le_tot h23 (sq_nonneg _) (by positivity)),
      (hbd2 x hx).2.2.1.trans (mul_le_mul hCb_le_tot h23 (sq_nonneg _) (by positivity)),
      hu''_bd x hx⟩
  · have h23 : (1 + x) ^ 2 ≤ (1 + x) ^ 3 := pow_le_pow_right₀ (by linarith only [hx]) (by norm_num)
    exact ⟨(hbd2 x hx).2.1.trans (mul_le_mul hCb_le_tot h23 (sq_nonneg _) (by positivity)),
      (hbd2 x hx).2.2.2.1.trans (mul_le_mul hCb_le_tot h23 (sq_nonneg _) (by positivity)),
      hv''_bd x hx⟩

/-- Cold Sobolev bound on `(0, 1]` from `formNormSq`:
for every `u ∈ ouDomain ha` and every `x ∈ (0, 1]`,
`‖ouRep ha u x‖ ≤ ‖ouRep ha u 1‖ + exp (a / 4) * √(formNormSq ha u + 1)`. -/
lemma cold_sobolev_of_formNormSq {a : ℝ} (ha : 0 < a) (u : ouDomain ha)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ≤
      ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1‖ +
        Real.exp (a / 4) * √(formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) + 1) := by
  have hdom := ouRep_domain ha u
  have hsub_pos : ∀ t ∈ uIcc x 1, 0 < t := fun t ht => by
    rw [uIcc_of_le hx1] at ht; exact lt_of_lt_of_le hx0 ht.1
  have hderiv : ∀ t ∈ uIcc x 1,
      HasDerivAt (ouRep ha (u : Lp ℂ 2 (ouMeasure a)))
        (ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t) t :=
    fun t ht => hdom.2.2.1 t (hsub_pos t ht)
  have hint : IntervalIntegrable (ouRepD ha (u : Lp ℂ 2 (ouMeasure a))) volume x 1 :=
    (hdom.1.mono (fun t ht => by rw [uIcc_of_le hx1] at ht; exact (lt_of_lt_of_le hx0 ht.1).le)).intervalIntegrable
  have hftc : ∫ t in x..1, ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t =
      ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1 - ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hdiff_le : ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x - ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1‖ ≤
      ∫ t in Ioc x 1, ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ := by
    rw [norm_sub_rev, ← hftc, intervalIntegral.integral_of_le hx1]
    exact norm_integral_le_integral_norm _
  have hD_int : IntegrableOn (fun t => gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) (Ioi 0) := by
    have hm := (ouRepD_L2 ha u).1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha hi).congr_fun (fun t _ => by dsimp only; rw [ouW_eq_gw a t]) measurableSet_Ioi
  have hD_eq : ∫ t in Ioi (0 : ℝ), gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2 =
      formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) := by
    rw [← (ouRepD_L2 ha u).2, integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [smul_eq_mul, ouW_eq_gw a t]
  have hfn0 : 0 ≤ formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) :=
    tsum_nonneg fun n => by positivity
  let c : ℝ := √(formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) + 1)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith only [hfn0])
  have hc_sq : c ^ 2 = formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) + 1 := Real.sq_sqrt (by linarith only [hfn0])
  have hIoc_sub : Ioc x 1 ⊆ Ioi (0 : ℝ) := fun t ht => lt_trans hx0 ht.1
  have hnorm_int : IntegrableOn (fun t => ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖) (Ioc x 1) :=
    (hdom.1.norm.mono (show Icc x 1 ⊆ Ici 0 from fun t ht => (lt_of_lt_of_le hx0 ht.1).le)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hdom_int : IntegrableOn
      (fun t => (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + c))
      (Ioc x 1) :=
    (((hD_int.mono_set hIoc_sub).const_mul c⁻¹).add (integrableOn_const (hs := measure_Ioc_lt_top.ne))).const_mul _
  have hpt : ∀ t ∈ Ioc x 1, ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ≤
      (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + c) := fun t ht => by
    have ht0 : 0 < t := lt_trans hx0 ht.1
    have ht1 : t ≤ 1 := ht.2
    have hsq1 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
    have hexp_le : Real.exp (a * t ^ 2 / 4) ≤ Real.exp (a / 4) :=
      Real.exp_le_exp.mpr (by nlinarith only [ha, hsq1])
    have hexp_cancel : Real.exp (a * t ^ 2 / 4) * Real.exp (-(a * t ^ 2 / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hgw_sq : (Real.exp (-(a * t ^ 2 / 4))) ^ 2 = gw a t := by
      rw [sq, ← Real.exp_add]; unfold gw; congr 1; ring
    have hAM : Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ≤
        (1 / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + c) := by
      have hsq_nn : 0 ≤ (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ / √c - √c) ^ 2 :=
        sq_nonneg _
      have hrc : √c * √c = c := Real.mul_self_sqrt hc0.le
      have hrc0 : 0 < √c := Real.sqrt_pos.mpr hc0
      have hexp_sq : (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ / √c) ^ 2 =
          c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) := by
        rw [div_pow, mul_pow, hgw_sq, Real.sq_sqrt hc0.le]; ring
      have hcross : 2 * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ / √c) * √c =
          2 * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖) := by
        field_simp [hrc0.ne']
      nlinarith only [hsq_nn, hexp_sq, hcross, Real.sq_sqrt hc0.le]
    calc ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖
        = Real.exp (a * t ^ 2 / 4) * (Real.exp (-(a * t ^ 2 / 4)) * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖) := by
          rw [← mul_assoc, hexp_cancel, one_mul]
      _ ≤ Real.exp (a / 4) * ((1 / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + c)) :=
          mul_le_mul hexp_le hAM (by positivity) (Real.exp_pos _).le
      _ = (Real.exp (a / 4) / 2) * (c⁻¹ * (gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + c) := by ring
  have hint_le : ∫ t in Ioc x 1, ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ≤ Real.exp (a / 4) * c := by
    have h1 := setIntegral_mono_on hnorm_int hdom_int measurableSet_Ioc hpt
    rw [integral_const_mul,
      integral_add ((hD_int.mono_set hIoc_sub).const_mul c⁻¹) (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      integral_const_mul, setIntegral_const, Real.volume_real_Ioc_of_le hx1, smul_eq_mul] at h1
    have hmono : ∫ t in Ioc x 1, gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2 ≤
        formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) := by
      rw [← hD_eq]
      exact setIntegral_mono_set hD_int (Eventually.of_forall fun t => mul_nonneg (gw_pos a t).le (sq_nonneg _))
        (Eventually.of_forall hIoc_sub)
    have hlen : (1 - x) * c ≤ c := by nlinarith only [hx0, hc0]
    have hfc : c⁻¹ * formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) ≤ c := by
      have h1' : formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) ≤ c * c := by rw [← sq, hc_sq]; linarith only
      calc c⁻¹ * formNormSq ha (u : Lp ℂ 2 (ouMeasure a)) ≤ c⁻¹ * (c * c) :=
            mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hc0.le)
        _ = c := by field_simp [hc0.ne']
    have htot : c⁻¹ * (∫ t in Ioc x 1, gw a t * ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖ ^ 2) + (1 - x) * c ≤
        2 * c := by
      have := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hc0.le)
      linarith only [this, hfc, hlen]
    calc ∫ t in Ioc x 1, ‖ouRepD ha (u : Lp ℂ 2 (ouMeasure a)) t‖
        ≤ (Real.exp (a / 4) / 2) * (2 * c) :=
          h1.trans (mul_le_mul_of_nonneg_left htot (by positivity))
      _ = Real.exp (a / 4) * c := by ring
  have htri : ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x‖ ≤
      ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1‖ +
        ‖ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x - ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1‖ := by
    have := norm_add_le (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1)
      (ouRep ha (u : Lp ℂ 2 (ouMeasure a)) x - ouRep ha (u : Lp ℂ 2 (ouMeasure a)) 1)
    simpa only [add_sub_cancel] using this
  linarith only [htri, hdiff_le, hint_le]

/-- Transferring an `L²(ouMeasure a_t)` bound plus a `[3, ∞)` polynomial hot envelope to an
`L²(ouMeasure a_s)` bound when `|a_t - a_s| ≤ 1`. -/
lemma norm_in_s_of_t_and_hot {a_s a_t G4 M_L2 M_hot : ℝ}
    (ha_s : 0 < a_s) (ha_t : 0 < a_t) (hdiff : |a_t - a_s| ≤ 1)
    (hG40 : 0 < G4) (hML0 : 0 ≤ M_L2) (hMh0 : 0 ≤ M_hot)
    (hG4 : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(a_s * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(a_s * x ^ 2) / 2) ≤ G4)
    {f : ℝ → ℂ} (Fs : Lp ℂ 2 (ouMeasure a_s)) (Ft : Lp ℂ 2 (ouMeasure a_t))
    (hFs_ae : (Fs : ℝ → ℂ) =ᵐ[ouMeasure a_s] f)
    (hFt_ae : (Ft : ℝ → ℂ) =ᵐ[ouMeasure a_t] f)
    (hFt_bd : ‖Ft‖ ≤ M_L2)
    (hhot : ∀ x ≥ 3, ‖f x‖ ≤ M_hot * (1 + x) ^ 2) :
    ‖Fs‖ ≤ Real.exp (9 / 4) * M_L2 + √G4 * M_hot := by
  have hFs_int : IntegrableOn (fun x => gw a_s x * ‖f x‖ ^ 2) (Ioi 0) := by
    have hm := (Lp.memLp Fs).ae_eq hFs_ae
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha_s hi).congr_fun (fun x _ => by dsimp only; rw [ouW_eq_gw a_s x]) measurableSet_Ioi
  have hFt_int : IntegrableOn (fun x => gw a_t x * ‖f x‖ ^ 2) (Ioi 0) := by
    have hm := (Lp.memLp Ft).ae_eq hFt_ae
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
    exact (integrableOn_ouW_mul ha_t hi).congr_fun (fun x _ => by dsimp only; rw [ouW_eq_gw a_t x]) measurableSet_Ioi
  have hFs_eq : ‖Fs‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a_s x * ‖f x‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    have hae : (fun x => ‖(Fs : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a_s] fun x => ‖f x‖ ^ 2 :=
      hFs_ae.mono fun x hx => by dsimp only; rw [hx]
    rw [integral_congr_ae hae, integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [smul_eq_mul, ouW_eq_gw a_s x]
  have hFt_eq : ‖Ft‖ ^ 2 = ∫ x in Ioi (0 : ℝ), gw a_t x * ‖f x‖ ^ 2 := by
    rw [norm_sq_eq_integral]
    have hae : (fun x => ‖(Ft : ℝ → ℂ) x‖ ^ 2) =ᵐ[ouMeasure a_t] fun x => ‖f x‖ ^ 2 :=
      hFt_ae.mono fun x hx => by dsimp only; rw [hx]
    rw [integral_congr_ae hae, integral_ouMeasure]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ => by rw [smul_eq_mul, ouW_eq_gw a_t x]
  have hG4' : IntegrableOn (fun x : ℝ => gw a_s x * (1 + x) ^ 4) (Ioi 0) := by
    refine hG4.1.congr_fun (fun x _ => ?_) measurableSet_Ioi
    dsimp only; unfold gw; rw [neg_div]; exact mul_comm _ _
  have hG4_val : ∫ x in Ioi (0 : ℝ), gw a_s x * (1 + x) ^ 4 ≤ G4 := by
    have heq : ∫ x in Ioi (0 : ℝ), gw a_s x * (1 + x) ^ 4 =
        ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(a_s * x ^ 2) / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun x _ => by
        unfold gw; rw [neg_div]; exact mul_comm _ _
    rw [heq]; exact hG4.2
  have hdom_int : IntegrableOn (fun x => Real.exp (9 / 2) * (gw a_t x * ‖f x‖ ^ 2) +
      M_hot ^ 2 * (gw a_s x * (1 + x) ^ 4)) (Ioi 0) :=
    (hFt_int.const_mul _).add (hG4'.const_mul _)
  have hpt : ∀ x ∈ Ioi (0 : ℝ), gw a_s x * ‖f x‖ ^ 2 ≤
      Real.exp (9 / 2) * (gw a_t x * ‖f x‖ ^ 2) + M_hot ^ 2 * (gw a_s x * (1 + x) ^ 4) := fun x hx => by
    have hx0 : 0 < x := hx
    rcases le_or_gt x 3 with hle | hgt
    · have hgw_rat : gw a_s x ≤ Real.exp (9 / 2) * gw a_t x := by
        unfold gw
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiff_ub : a_t - a_s ≤ 1 := (abs_le.mp hdiff).2
        have hx2 : x ^ 2 ≤ 9 := by nlinarith only [hx0, hle]
        have h1 : (a_t - a_s) * x ^ 2 ≤ 9 := by nlinarith only [hdiff_ub, hx2, sq_nonneg x]
        linarith only [h1]
      have h1 := mul_le_mul_of_nonneg_right hgw_rat (sq_nonneg ‖f x‖)
      have h2 : 0 ≤ M_hot ^ 2 * (gw a_s x * (1 + x) ^ 4) := by
        have := (gw_pos a_s x).le; positivity
      linarith only [h1, h2]
    · have hf := hhot x hgt.le
      have hf2 : ‖f x‖ ^ 2 ≤ M_hot ^ 2 * (1 + x) ^ 4 := by
        calc ‖f x‖ ^ 2 ≤ (M_hot * (1 + x) ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hf 2
          _ = M_hot ^ 2 * (1 + x) ^ 4 := by ring
      have h1 := mul_le_mul_of_nonneg_left hf2 (gw_pos a_s x).le
      have h2 : 0 ≤ Real.exp (9 / 2) * (gw a_t x * ‖f x‖ ^ 2) := by
        have := (gw_pos a_t x).le; positivity
      linarith only [h1, h2]
  have hsq : ‖Fs‖ ^ 2 ≤ (Real.exp (9 / 4) * M_L2 + √G4 * M_hot) ^ 2 := by
    rw [hFs_eq]
    have h1 := setIntegral_mono_on hFs_int hdom_int measurableSet_Ioi hpt
    rw [integral_add (hFt_int.const_mul _) (hG4'.const_mul _),
      integral_const_mul, integral_const_mul, ← hFt_eq] at h1
    have h2 : ‖Ft‖ ^ 2 ≤ M_L2 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hFt_bd 2
    have h3 : Real.exp (9 / 2) * ‖Ft‖ ^ 2 + M_hot ^ 2 * ∫ x in Ioi (0 : ℝ), gw a_s x * (1 + x) ^ 4 ≤
        Real.exp (9 / 2) * M_L2 ^ 2 + M_hot ^ 2 * G4 :=
      add_le_add (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
        (mul_le_mul_of_nonneg_left hG4_val (sq_nonneg _))
    have hexp_sq : (Real.exp (9 / 4)) ^ 2 = Real.exp (9 / 2) := by
      rw [sq, ← Real.exp_add]; congr 1; norm_num
    have hcross : 0 ≤ 2 * (Real.exp (9 / 4) * M_L2) * (√G4 * M_hot) := by positivity
    have h4 : Real.exp (9 / 2) * M_L2 ^ 2 + M_hot ^ 2 * G4 ≤
        (Real.exp (9 / 4) * M_L2 + √G4 * M_hot) ^ 2 := by
      have hGsq : √G4 ^ 2 = G4 := Real.sq_sqrt hG40.le
      nlinarith only [hexp_sq, hGsq, hcross]
    exact h1.trans (h3.trans h4)
  exact le_of_sq_le_sq hsq (by positivity)

set_option maxHeartbeats 400000 in
/-- `formNormSq` bound on the canonical static eigenmodes `Canon.phiS`, `Canon.phiA` directly from
`CanonCentralEnvAt` (via `CentralSp.spatial_energy_and_dil_at` with zero forcing). -/
lemma eigen_formNormSq_of_bundle {ν N₀ K_strip H : ℝ}
    {K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq : ℝ}
    {k_ld k_W k_H k_sp : ℕ} {β : ℝ} {hν1 : 1 / 2 ≤ ν} {hν2 : ν < 1}
    {ha : 0 < Canon.a K K' ν β} {Ps_dir : ℝ}
    (E : CanonCentralEnvAt K K' (ν := ν) (N₀ := N₀) (K_strip := K_strip) (H := H)
      K_s K_H C_ld C_W C_B C_F C_hot C_cold C_str C_h C_H C_sp N_mode N_D KN Cq
      k_ld k_W k_H k_sp β hν1 hν2 ha Ps_dir)
    (hKs100 : 100 ≤ K_s) (hKH100 : 100 ≤ K_H) (hKH_s : K_s + 200 * (max (H + 5) 9 + 7) ≤ K_H)
    (hKH_50 : 50 * (max (H + 5) 9 + 11) ≤ K_H) (hH6 : 6 ≤ H)
    (hKN0 : 0 ≤ KN) (hNm0 : 0 ≤ N_mode) (hCh0 : 0 ≤ C_h) :
    let a := Canon.a K K' ν β
    let M_base : ℝ := (KN + 1 + N_mode + 3 * C_h + 1) * (a + 1) ^ 22
    let E_eig : ℝ := 500 ^ 2 * (K_H + 100) ^ 2 * (a + 1) ^ 4 * M_base ^ 2
    formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 a).1 ≤ E_eig ∧
    formNormSq ha (Canon.phiS K K' ν β hν1 hν2.le ha : H2 a).2 ≤ E_eig ∧
    formNormSq ha (Canon.phiA K K' ν β hν1 hν2.le ha : H2 a).1 ≤ E_eig ∧
    formNormSq ha (Canon.phiA K K' ν β hν1 hν2.le ha : H2 a).2 ≤ E_eig := by
  intro a M_base E_eig
  have hPsf100 : 100 ≤ Ps_dir := E.hPs100.trans E.hPs_le_dir
  have hPsf0 : 0 < Ps_dir := by linarith only [hPsf100]
  have hT1 : 1 ≤ a + 1 := by linarith only [E.ha800]
  have hT0 : 0 < a + 1 := by linarith only [E.ha800]
  have hKs_le_KH : K_s ≤ K_H := by
    have : (9 : ℝ) ≤ max (H + 5) 9 := le_max_right _ _; linarith only [hKH_s, this]
  have hlogP1 : 1 ≤ Real.log Ps_dir := by
    rw [Real.le_log_iff_exp_le hPsf0]; have := Real.exp_one_lt_d9; linarith only [this, hPsf100]
  have hMbase0 : 0 ≤ M_base := by
    dsimp only [M_base]; exact mul_nonneg (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
  have hfh_hot := CentralSp.directHyp_f_hot_le ha E.ha800 hν1 hν2 E.hDir hPsf100 E.hμ0 E.hμ1
    hKH100 hKH_50 E.hP_xh1 E.hP_xh32
  have hxs_le_xh : xof Ps_dir innerC0 (K_s * Real.log Ps_dir) ≤ xof Ps_dir innerC0 (K_H * Real.log Ps_dir) := by
    unfold xof
    have h1 := mul_le_mul_of_nonneg_right hKs_le_KH (by linarith only [hlogP1] : 0 ≤ Real.log Ps_dir)
    have h2 := div_le_div_of_nonneg_right (show K_s * Real.log Ps_dir - innerC0 ≤ K_H * Real.log Ps_dir - innerC0 by
      linarith only [h1]) hPsf0.le
    linarith only [h2]
  have hP_negH : Ps_dir ^ (-H) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hPsf100]) (by linarith only [hH6])
  have hmode : ∀ (lam : ℝ) (φ : (ouDomain ha).prod (ouDomain ha)),
      |lam| ≤ 1 →
      Canon.L K K' ν β hν1 hν2.le ha φ = (lam : ℂ) • (φ : H2 a) →
      ‖(φ : H2 a)‖ ≤ (KN + 1) * (a + 1) ^ 2 →
      (∀ η : ℝ, |η| ≤ K_s * Real.log Ps_dir →
        ‖ouRep ha (φ : H2 a).1 (xof Ps_dir innerC0 η)‖ + ‖ouRep ha (φ : H2 a).2 (xof Ps_dir innerC0 η)‖ +
        ‖ouRepD ha (φ : H2 a).1 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ +
        ‖ouRepD ha (φ : H2 a).2 (xof Ps_dir innerC0 η) / (Ps_dir : ℂ)‖ ≤ N_mode * (a + 1) ^ 22) →
      (∀ x ≥ xof Ps_dir innerC0 (K_s * Real.log Ps_dir),
        ‖ouRep ha (φ : H2 a).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) ∧
        ‖ouRep ha (φ : H2 a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) ∧
        ‖ouRepD ha (φ : H2 a).1 x‖ ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ)) ∧
        ‖ouRepD ha (φ : H2 a).2 x‖ ≤ C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) →
      formNormSq ha (φ : H2 a).1 ≤ E_eig ∧ formNormSq ha (φ : H2 a).2 ≤ E_eig := by
    intro lam φ hlam1 hφ_eig hφ_n hφ_m hφ_h4
    have hφ_norm_M : ‖(φ : H2 a)‖ ≤ M_base := by
      have hp2 : (a + 1) ^ 2 ≤ (a + 1) ^ 22 := pow_le_pow_right₀ hT1 (by norm_num)
      exact hφ_n.trans (mul_le_mul (by linarith only [hNm0, hCh0]) hp2 (pow_nonneg hT0.le 2)
        (by linarith only [hKN0, hNm0, hCh0]))
    have hφ_strip : ∀ x ∈ Icc (xof Ps_dir innerC0 (-(100 * Real.log Ps_dir)))
        (xof Ps_dir innerC0 (K_H * Real.log Ps_dir)),
        ‖ouRep ha (φ : H2 a).1 x‖ ≤ M_base ∧ ‖ouRep ha (φ : H2 a).2 x‖ ≤ M_base := by
      intro x hx
      rcases le_or_gt x (xof Ps_dir innerC0 (K_s * Real.log Ps_dir)) with hle | hgt
      · let η := innerC0 + Ps_dir * (x - 1)
        have hxη : x = xof Ps_dir innerC0 η := by simp only [η, xof]; field_simp [hPsf0.ne']; ring
        have hη_abs : |η| ≤ K_s * Real.log Ps_dir := by
          rw [abs_le]; constructor
          · have h1 := hx.1; unfold xof at h1
            have h2 : (-(100 * Real.log Ps_dir) - innerC0) / Ps_dir ≤ x - 1 := by linarith only [h1]
            have h3 := (div_le_iff₀ hPsf0).mp h2
            have h4 : 100 * Real.log Ps_dir ≤ K_s * Real.log Ps_dir :=
              mul_le_mul_of_nonneg_right hKs100 (by linarith only [hlogP1])
            simp only [η]; linarith only [h3, h4]
          · unfold xof at hle
            have h2 : x - 1 ≤ (K_s * Real.log Ps_dir - innerC0) / Ps_dir := by linarith only [hle]
            have h3 := (le_div_iff₀ hPsf0).mp h2
            simp only [η]; linarith only [h3]
        have hm := hφ_m η hη_abs; rw [← hxη] at hm
        have hNm_M : N_mode * (a + 1) ^ 22 ≤ M_base :=
          mul_le_mul_of_nonneg_right (by linarith only [hKN0, hCh0]) (pow_nonneg hT0.le 22)
        have h1 : ‖ouRep ha (φ : H2 a).1 x‖ ≤ N_mode * (a + 1) ^ 22 := by
          have hn1 := norm_nonneg (ouRep ha (φ : H2 a).2 x)
          have hn2 := norm_nonneg (ouRepD ha (φ : H2 a).1 x / (Ps_dir : ℂ))
          have hn3 := norm_nonneg (ouRepD ha (φ : H2 a).2 x / (Ps_dir : ℂ))
          generalize N_mode * (a + 1) ^ 22 = R at hm ⊢
          linarith only [hm, hn1, hn2, hn3]
        have h2 : ‖ouRep ha (φ : H2 a).2 x‖ ≤ N_mode * (a + 1) ^ 22 := by
          have hn1 := norm_nonneg (ouRep ha (φ : H2 a).1 x)
          have hn2 := norm_nonneg (ouRepD ha (φ : H2 a).1 x / (Ps_dir : ℂ))
          have hn3 := norm_nonneg (ouRepD ha (φ : H2 a).2 x / (Ps_dir : ℂ))
          generalize N_mode * (a + 1) ^ 22 = R at hm ⊢
          linarith only [hm, hn1, hn2, hn3]
        exact ⟨h1.trans hNm_M, h2.trans hNm_M⟩
      · have hh := hφ_h4 x hgt.le
        have hx32 : x ≤ 3 / 2 := hx.2.trans E.hP_xh32
        have h1x0 : 0 ≤ 1 + x := by linarith only [E.hP_xc_half, hx.1]
        have hsq : (1 + x) ^ (1 / 2 : ℝ) ≤ 2 := by
          have h1 : (1 + x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow h1x0 (by linarith only [hx32]) (by norm_num)
          have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith only [h1, h4]
        have hq4 : (1 + x) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith only [E.hP_xc_half, hx.1]) (by norm_num)).trans hsq
        have h2Ch_M : 2 * C_h * (a + 1) ^ 22 ≤ M_base :=
          mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
        refine ⟨?_, ?_⟩
        · calc ‖ouRep ha (φ : H2 a).1 x‖
              ≤ C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (1 / 2 : ℝ) := hh.1
            _ ≤ C_h * (a + 1) ^ 22 * 1 * 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hP_negH (mul_nonneg hCh0 (pow_nonneg hT0.le 22))) hsq
                  (Real.rpow_nonneg h1x0 _) (mul_nonneg (mul_nonneg hCh0 (pow_nonneg hT0.le 22)) zero_le_one)
            _ = 2 * C_h * (a + 1) ^ 22 := by rw [mul_one, mul_comm (C_h * _), ← mul_assoc]
            _ ≤ M_base := h2Ch_M
        · calc ‖ouRep ha (φ : H2 a).2 x‖
              ≤ C_h * (a + 1) ^ 22 * (1 + x) ^ (1 / 4 : ℝ) := hh.2.1
            _ ≤ C_h * (a + 1) ^ 22 * 2 := mul_le_mul_of_nonneg_left hq4 (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
            _ = 2 * C_h * (a + 1) ^ 22 := by rw [mul_comm (C_h * _), ← mul_assoc]
            _ ≤ M_base := h2Ch_M
    have hφ_hot : ∀ x ≥ xof Ps_dir innerC0 (K_H * Real.log Ps_dir),
        ‖ouRep ha (φ : H2 a).1 x‖ ≤ M_base * Ps_dir ^ (-H) * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖ouRep ha (φ : H2 a).2 x‖ ≤ M_base * (1 + x) ∧
        ‖(x : ℂ) * ouRepD ha (φ : H2 a).1 x‖ ≤ M_base * (1 + x) ^ (5 / 4 : ℝ) ∧
        ‖(x : ℂ) * ouRepD ha (φ : H2 a).2 x‖ ≤ M_base * (1 + x) := by
      intro x hx
      have hh := hφ_h4 x (hxs_le_xh.trans hx)
      have hx0 : 0 ≤ x := by linarith only [E.hP_xh1, hx]
      have h1x : 1 ≤ 1 + x := by linarith only [hx0]
      have h1x0 : 0 < 1 + x := by linarith only [hx0]
      have hCh_M : C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
      have h2Ch_M : 2 * C_h * (a + 1) ^ 22 ≤ M_base :=
        mul_le_mul_of_nonneg_right (by linarith only [hKN0, hNm0, hCh0]) (pow_nonneg hT0.le 22)
      have hx_rpow : x * (1 + x) ^ (-(1 / 2 : ℝ)) ≤ (1 + x) ^ (1 / 2 : ℝ) := by
        have h1 : (1 + x) * (1 + x) ^ (-(1 / 2 : ℝ)) = (1 + x) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' h1x0.le (by norm_num : (1 : ℝ) + -(1 / 2) ≠ 0)]; congr 1; norm_num
        exact (mul_le_mul_of_nonneg_right (by linarith only : x ≤ 1 + x) (Real.rpow_nonneg h1x0.le _)).trans_eq h1
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact hh.1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCh_M (Real.rpow_nonneg hPsf0.le _))
          (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)) (Real.rpow_nonneg h1x0.le _)
          (mul_nonneg hMbase0 (Real.rpow_nonneg hPsf0.le _)))
      · exact hh.2.1.trans (mul_le_mul hCh_M
          ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
          (Real.rpow_nonneg h1x0.le _) hMbase0)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        calc x * ‖ouRepD ha (φ : H2 a).1 x‖
            ≤ x * (C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (1 + x) ^ (-(1 / 2 : ℝ))) := mul_le_mul_of_nonneg_left hh.2.2.1 hx0
          _ = C_h * (a + 1) ^ 22 * Ps_dir ^ (-H) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) ^ 22 = P22; ring
          _ ≤ M_base * 1 * (1 + x) ^ (5 / 4 : ℝ) :=
              mul_le_mul (mul_le_mul hCh_M hP_negH (Real.rpow_nonneg hPsf0.le _) hMbase0)
                (hx_rpow.trans (Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)))
                (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg hMbase0 zero_le_one)
          _ = M_base * (1 + x) ^ (5 / 4 : ℝ) := by rw [mul_one]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
        have hlp : |lam| + Ps_dir ^ (-H) ≤ 2 := by linarith only [hlam1, hP_negH]
        calc x * ‖ouRepD ha (φ : H2 a).2 x‖
            ≤ x * (C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H)) * (1 + x) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left hh.2.2.2 hx0
          _ = (C_h * (a + 1) ^ 22 * (|lam| + Ps_dir ^ (-H))) * (x * (1 + x) ^ (-(1 / 2 : ℝ))) := by
              generalize (a + 1) ^ 22 = P22; ring
          _ ≤ (2 * C_h * (a + 1) ^ 22) * (1 + x) :=
              mul_le_mul (by
                have := mul_le_mul_of_nonneg_left hlp (mul_nonneg hCh0 (pow_nonneg hT0.le 22))
                exact this.trans_eq (by rw [mul_comm (C_h * _), ← mul_assoc]))
                (hx_rpow.trans ((Real.rpow_le_rpow_of_exponent_le h1x (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)))
                (mul_nonneg hx0 (Real.rpow_nonneg h1x0.le _)) (mul_nonneg (mul_nonneg zero_le_two hCh0) (pow_nonneg hT0.le 22))
          _ ≤ M_base * (1 + x) := mul_le_mul_of_nonneg_right h2Ch_M h1x0.le
    have heq0 : (lam : ℂ) • (φ : H2 a) -
        coupledOp ha hν1 hν2.le (Canon.prof K K' ν β).Vm (Canon.prof K K' ν β).Bm
          ((Canon.prof K K' ν β).Cm (ν := ν) (by linarith only [hν1]))
          ((Canon.prof K K' ν β).Rm (ν := ν) (by linarith only [hν1])) φ = 0 := by
      change (lam : ℂ) • (φ : H2 a) - Canon.L K K' ν β hν1 hν2.le ha φ = 0
      rw [hφ_eig, sub_self]
    have hEn := CentralSp.spatial_energy_and_dil_at
      (K_h := K_H) (H := H) (M_W := M_base) (M_h := M_base) (M_ord := 0) (M_φ := M_base)
      (M_Jc := 0) (M_Js := 0) (M_Jh := 0) (J := fun _ => 0)
      (Canon.prof K K' ν β) ha E.ha800 hν1 hν2 E.hDir rfl (fun _ _ => rfl) E.hPr_canon.2.1
      E.hPEc.continuousOn E.hE_pos hPsf100 hKH100 (by linarith only [hH6]) E.hμ0.le E.hμ1 hlam1
      hMbase0 hMbase0 le_rfl hMbase0 le_rfl le_rfl le_rfl
      (by linarith only [E.hP_xc_half]) (E.hP_xc_1.trans E.hP_xh1) E.hP_xh1 E.hP_xh32 E.hlogPs_le E.hP_aT
      E.hCq_strip E.hCq_cold hfh_hot φ φ 0 0
      (by rw [heq0, map_zero, add_zero]) hφ_norm_M hφ_norm_M (by rw [norm_zero])
      (by rw [map_zero]; exact (Lp.coeFn_zero ℂ 2 (ouMeasure a)).mono fun _ h => by rw [h, Pi.zero_apply, Complex.ofReal_zero])
      hφ_strip hφ_hot (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
    have hEtot_le : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
        4800 * M_base ^ 2 + 2 * M_base * 0 + 6 * 0 * (M_base ^ 2 + M_base ^ 2) +
        540 * (K_H + 100) * (a + 1) ^ 3 * 0 * M_base + 144 * 0 * M_base) ≤ E_eig := by
      have hKH1 : 1 ≤ K_H + 100 := by linarith only [hKH100]
      have hKH_sq : K_H + 100 ≤ (K_H + 100) ^ 2 := le_self_pow₀ hKH1 two_ne_zero
      have ha12 : a + 12 + 4800 ≤ 10 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by
        have h1 : a + 12 + 4800 ≤ 10 * (a + 1) := by linarith only [E.ha800]
        have h2 : (a + 1) ≤ (a + 1) ^ 4 := le_self_pow₀ hT1 (by norm_num)
        have h3 : (1 : ℝ) ≤ (K_H + 100) ^ 2 := one_le_pow₀ hKH1
        calc a + 12 + 4800 ≤ 10 * (a + 1) := h1
          _ ≤ 10 * (a + 1) ^ 4 := mul_le_mul_of_nonneg_left h2 (by norm_num)
          _ ≤ 10 * ((K_H + 100) ^ 2 * (a + 1) ^ 4) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (pow_nonneg hT0.le 4) h3) (by norm_num)
          _ = 10 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by ring
      have hmid : 120000 * (K_H + 100) * (a + 1) ^ 4 ≤ 120000 * (K_H + 100) ^ 2 * (a + 1) ^ 4 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKH_sq (by norm_num)) (pow_nonneg hT0.le 4)
      have hcoef : 2 * (a + 12 + 120000 * (K_H + 100) * (a + 1) ^ 4 + 4800) ≤
          500 ^ 2 * (K_H + 100) ^ 2 * (a + 1) ^ 4 := by
        have h0 : 0 ≤ (K_H + 100) ^ 2 * (a + 1) ^ 4 := mul_nonneg (sq_nonneg _) (pow_nonneg hT0.le 4)
        linarith only [ha12, hmid, h0]
      dsimp only [E_eig]
      have hrew : 2 * ((a + 12) * M_base ^ 2 + 120000 * (K_H + 100) * (a + 1) ^ 4 * M_base ^ 2 +
          4800 * M_base ^ 2 + 2 * M_base * 0 + 6 * 0 * (M_base ^ 2 + M_base ^ 2) +
          540 * (K_H + 100) * (a + 1) ^ 3 * 0 * M_base + 144 * 0 * M_base) =
          (2 * (a + 12 + 120000 * (K_H + 100) * (a + 1) ^ 4 + 4800)) * M_base ^ 2 := by
        generalize M_base = Mb
        generalize (a + 1) ^ 4 = A4
        generalize (a + 1) ^ 3 = A3
        ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    exact ⟨hEn.1.trans hEtot_le, hEn.2.1.trans hEtot_le⟩
  have hS := hmode (Canon.lamS K K' ν β) (Canon.phiS K K' ν β hν1 hν2.le ha)
    E.hlamS_le1 E.hφS_eig E.hφS_n E.hφS_m E.hφS_h4
  have hA := hmode (Canon.lamA K K' ν β) (Canon.phiA K K' ν β hν1 hν2.le ha)
    E.hlamA_le1 E.hφA_eig E.hφA_n E.hφA_m E.hφA_h4
  exact ⟨hS.1, hS.2, hA.1, hA.2⟩

/-- Asymmetric-strip generalization of `Wave2.mixedreactv4_h_ts_construct`:
for `0 < K_c ≤ K_h`, `xc = 1 - K_c log P_s / P_s`, `xh = 1 + K_h log P_s / P_s ≤ 2`
with `K_h log P_s / P_s ≤ 1 / a_s`, proves `MemLp hfun 2 (ouMeasure a_s)` and bounds the
explicit `R10.toLpOU a_s hfun` by `(2 Cd √(4 G4 + 128 e K_h + 4) + 1) a_s³ N_M δ`. -/
lemma mixedreact_h_ts_wide
    {as Ps δ xc xh Cd K_c K_h G4 H₁ N_M : ℝ}
    (has24 : 24 ≤ as) (hPs1 : 1 ≤ Ps) (hPs_eq : Ps = Pstar as)
    (hH₁ : 1 ≤ H₁) (hCd0 : 0 < Cd) (hKc0 : 0 < K_c) (hKch : K_c ≤ K_h)
    (hKh_step : K_h * Real.log Ps / Ps ≤ 1 / as) (hxh2 : xh ≤ 2)
    (hxc_def : xc = 1 - K_c * Real.log Ps / Ps)
    (hxh_def : xh = 1 + K_h * Real.log Ps / Ps)
    (hδ0 : 0 ≤ δ) (hNM : 0 ≤ N_M) (hG40 : 0 < G4)
    (hG4_as : IntegrableOn (fun x : ℝ => (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2)) (Ioi 0) volume ∧
      ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2) ≤ G4)
    {α β_c : ℝ → ℝ} (hα_m : Measurable α) (hβ_m : Measurable β_c)
    (hE_all : ∀ x, |α x| ≤ Cd * as ^ 2 * Ps * δ)
    (hF_le2 : ∀ x, x ≤ 2 → |β_c x| ≤ Cd * as ^ 2 * Ps * δ)
    (hCold : ∀ x, 0 ≤ x → x ≤ xc →
      |α x| ≤ Cd * as * Ps ^ (-(1 : ℝ)) * δ ∧ |β_c x| ≤ Cd * as * Ps ^ (-(1 : ℝ)) * δ)
    (hHot : ∀ x, xh ≤ x → x ≤ 2 → |β_c x| ≤ Cd * Ps ^ (-(1 : ℝ)) * δ)
    (hRem : ∀ x, 2 < x → |β_c x| ≤ Cd * Ps ^ (-(3 : ℝ)) * (1 + x) * δ)
    (Mu Mv : Lp ℂ 2 (ouMeasure as))
    (hMc : ∀ᵐ x ∂(ouMeasure as), 0 ≤ x → x ≤ xc → ‖Mu x‖ ≤ N_M * √Ps ∧ ‖Mv x‖ ≤ N_M * √Ps)
    (hMm : ∀ᵐ x ∂(ouMeasure as), xc ≤ x → x ≤ xh → ‖Mu x‖ ≤ N_M ∧ ‖Mv x‖ ≤ N_M)
    (hMh : ∀ᵐ x ∂(ouMeasure as), xh ≤ x →
      ‖Mu x‖ ≤ N_M * Ps ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4) ∧ ‖Mv x‖ ≤ N_M * (1 + x)) :
    let hfun : ℝ → ℂ := fun x => (α x : ℂ) * Mu x + (β_c x : ℂ) * Mv x
    let h_ts : Lp ℂ 2 (ouMeasure as) := R10.toLpOU as hfun
    (∀ᵐ x ∂(ouMeasure as), h_ts x = hfun x) ∧
    ‖h_ts‖ ≤ (2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) + 1) * as ^ 3 * N_M * δ := by
  intro hfun h_ts
  have has0 : 0 < as := by linarith only [has24]
  have has1 : 1 ≤ as := by linarith only [has24]
  have hPs0 : 0 < Ps := by linarith only [hPs1]
  have hKh0 : 0 < K_h := lt_of_lt_of_le hKc0 hKch
  let C : ℝ := 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) + 1
  have hfun_m : AEStronglyMeasurable hfun (ouMeasure as) :=
    ((Complex.continuous_ofReal.measurable.comp hα_m).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable Mu)).add
    ((Complex.continuous_ofReal.measurable.comp hβ_m).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable Mv))
  have hpt_ae : ∀ᵐ x ∂(ouMeasure as),
      ‖hfun x‖ ^ 2 ≤
        (2 * Cd * as ^ 2 * N_M * δ) ^ 2 *
          (4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x) := by
    have hpos_ae : ∀ᵐ x ∂(ouMeasure as), 0 < x :=
      ouMeasure_ac' as (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hpos_ae, hMc, hMm, hMh] with x hxpos hc hm hh
    have hx0 : 0 ≤ x := hxpos.le
    have htri : ‖hfun x‖ ≤ |α x| * ‖Mu x‖ + |β_c x| * ‖Mv x‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1x : 1 ≤ 1 + x := by linarith only [hx0]
    have has_le_sq : as ≤ as ^ 2 := le_self_pow₀ has1 (by norm_num)
    by_cases h1 : x ≤ xc
    · obtain ⟨hαc, hβc⟩ := hCold x hx0 h1
      obtain ⟨hMuc, hMvc⟩ := hc hx0 h1
      have hP_half : Ps ^ (-(1 : ℝ)) * √Ps ≤ 1 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hPs0]
        exact Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
      have hnorm_le : ‖hfun x‖ ≤ 2 * Cd * as ^ 2 * N_M * δ := by
        have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * N_M * δ := by
          calc |α x| * ‖Mu x‖
              ≤ (Cd * as * Ps ^ (-(1 : ℝ)) * δ) * (N_M * √Ps) :=
                mul_le_mul hαc hMuc (norm_nonneg _) (by positivity)
            _ = Cd * as * N_M * δ * (Ps ^ (-(1 : ℝ)) * √Ps) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has_le_sq hCd0.le) hNM) hδ0)
                  hP_half (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ := mul_one _
        have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * N_M * δ := by
          calc |β_c x| * ‖Mv x‖
              ≤ (Cd * as * Ps ^ (-(1 : ℝ)) * δ) * (N_M * √Ps) :=
                mul_le_mul hβc hMvc (norm_nonneg _) (by positivity)
            _ = Cd * as * N_M * δ * (Ps ^ (-(1 : ℝ)) * √Ps) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left has_le_sq hCd0.le) hNM) hδ0)
                  hP_half (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ := mul_one _
        linarith only [htri, hA, hB]
      have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * 1 := by
        rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      have hge1 : 1 ≤ 4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x := by
        have h4 : 1 ≤ (1 + x) ^ 4 := one_le_pow₀ h1x
        have hind : 0 ≤ (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        linarith only [h4, hind]
      exact hsq.trans (mul_le_mul_of_nonneg_left hge1 (sq_nonneg _))
    · by_cases h2 : x ≤ xh
      · have hx_mem : x ∈ Icc xc xh := ⟨le_of_not_ge h1, h2⟩
        obtain ⟨hMum, hMvm⟩ := hm hx_mem.1 hx_mem.2
        have hαm := hE_all x
        have hβm := hF_le2 x (h2.trans hxh2)
        have hnorm_le : ‖hfun x‖ ≤ (2 * Cd * as ^ 2 * N_M * δ) * Ps := by
          have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * Ps * δ * N_M :=
            mul_le_mul hαm hMum (norm_nonneg _) (by positivity)
          have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * Ps * δ * N_M :=
            mul_le_mul hβm hMvm (norm_nonneg _) (by positivity)
          linarith only [htri, hA, hB]
        have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * Ps ^ 2 := by
          calc ‖hfun x‖ ^ 2 ≤ ((2 * Cd * as ^ 2 * N_M * δ) * Ps) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * Ps ^ 2 := by ring
        rw [Set.indicator_of_mem hx_mem]
        have hge : Ps ^ 2 ≤ 4 * (1 + x) ^ 4 + 4 * Ps ^ 2 := by
          have : 0 ≤ (1 + x) ^ 4 := by positivity
          linarith only [this, sq_nonneg Ps]
        exact hsq.trans (mul_le_mul_of_nonneg_left hge (sq_nonneg _))
      · have hx_xh : xh ≤ x := le_of_not_ge h2
        obtain ⟨hMuh, hMvh⟩ := hh hx_xh
        have hαh := hE_all x
        have hPH1 : Ps * Ps ^ (-H₁) ≤ 1 := by
          calc Ps * Ps ^ (-H₁) = Ps ^ (1 : ℝ) * Ps ^ (-H₁) := by rw [Real.rpow_one]
            _ = Ps ^ ((1 : ℝ) + -H₁) := (Real.rpow_add hPs0 _ _).symm
            _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by linarith only [hH₁])
        have h1x54 : (1 + x) ^ ((5 : ℝ) / 4) ≤ (1 + x) ^ 2 := by
          rw [show (1 + x) ^ 2 = (1 + x) ^ (2 : ℝ) by norm_cast]
          exact Real.rpow_le_rpow_of_exponent_le h1x (by norm_num)
        have hA : |α x| * ‖Mu x‖ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
          calc |α x| * ‖Mu x‖
              ≤ (Cd * as ^ 2 * Ps * δ) * (N_M * Ps ^ (-H₁) * (1 + x) ^ ((5 : ℝ) / 4)) :=
                mul_le_mul hαh hMuh (norm_nonneg _) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ * (Ps * Ps ^ (-H₁)) * (1 + x) ^ ((5 : ℝ) / 4) := by ring
            _ ≤ Cd * as ^ 2 * N_M * δ * 1 * (1 + x) ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hPH1 (by positivity)) h1x54
                  (by positivity) (by positivity)
            _ = Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by ring
        have hB : |β_c x| * ‖Mv x‖ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
          rcases le_or_gt x 2 with hx2 | hx2
          · have hβh := hHot x hx_xh hx2
            have hP_le1 : Ps ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
            have has_ge1 : 1 ≤ as ^ 2 := one_le_pow₀ has1
            have h1x_le : 1 + x ≤ (1 + x) ^ 2 := by nlinarith only [h1x]
            calc |β_c x| * ‖Mv x‖
                ≤ (Cd * Ps ^ (-(1 : ℝ)) * δ) * (N_M * (1 + x)) :=
                  mul_le_mul hβh hMvh (norm_nonneg _) (by positivity)
              _ = Cd * Ps ^ (-(1 : ℝ)) * N_M * δ * (1 + x) := by ring
              _ ≤ Cd * 1 * N_M * δ * (1 + x) ^ 2 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le1 hCd0.le) hNM) hδ0)
                    h1x_le (by positivity) (by positivity)
              _ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCd0.le has_ge1) hNM) hδ0)
                    (sq_nonneg _)
          · have hβr := hRem x hx2
            have hP_le1 : Ps ^ (-(3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hPs1 (by norm_num)
            have has_ge1 : 1 ≤ as ^ 2 := one_le_pow₀ has1
            calc |β_c x| * ‖Mv x‖
                ≤ (Cd * Ps ^ (-(3 : ℝ)) * (1 + x) * δ) * (N_M * (1 + x)) :=
                  mul_le_mul hβr hMvh (norm_nonneg _) (by positivity)
              _ = Cd * Ps ^ (-(3 : ℝ)) * N_M * δ * (1 + x) ^ 2 := by ring
              _ ≤ Cd * 1 * N_M * δ * (1 + x) ^ 2 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP_le1 hCd0.le) hNM) hδ0)
                    (sq_nonneg _)
              _ ≤ Cd * as ^ 2 * N_M * δ * (1 + x) ^ 2 := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCd0.le has_ge1) hNM) hδ0)
                    (sq_nonneg _)
        have hnorm_le : ‖hfun x‖ ≤ (2 * Cd * as ^ 2 * N_M * δ) * (1 + x) ^ 2 := by linarith only [htri, hA, hB]
        have hsq : ‖hfun x‖ ^ 2 ≤ (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * (1 + x) ^ 4 := by
          calc ‖hfun x‖ ^ 2 ≤ ((2 * Cd * as ^ 2 * N_M * δ) * (1 + x) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
            _ = (2 * Cd * as ^ 2 * N_M * δ) ^ 2 * (1 + x) ^ 4 := by ring
        have hind : 0 ≤ (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x :=
          Set.indicator_nonneg (fun _ _ => by positivity) x
        have hge : (1 + x) ^ 4 ≤ 4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x := by
          have : 0 ≤ (1 + x) ^ 4 := by positivity
          linarith only [this, hind]
        exact hsq.trans (mul_le_mul_of_nonneg_left hge (sq_nonneg _))
  have hstrip_int : Integrable (fun x : ℝ => (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x) (ouMeasure as) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have hcont : ContinuousOn (fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))) (Icc xc xh) :=
      (by fun_prop : Continuous fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))).continuousOn
    have hi : IntegrableOn (fun x : ℝ => 4 * Ps ^ 2 * Real.exp (-(as * x ^ 2 / 2))) (Icc xc xh) volume :=
      hcont.integrableOn_Icc
    have hi' : IntegrableOn (fun x : ℝ => (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x *
        Real.exp (-(as * x ^ 2 / 2))) (Ioi 0) volume := by
      have h1 : Integrable (fun x : ℝ => (Icc xc xh).indicator
          (fun y => 4 * Ps ^ 2 * Real.exp (-(as * y ^ 2 / 2))) x) volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr hi
      refine h1.integrableOn.congr_fun (fun x _ => ?_) measurableSet_Ioi
      by_cases hx : x ∈ Icc xc xh
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    refine hi'.congr_fun (fun x _ => ?_) measurableSet_Ioi
    simp only [ouW, ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_comm]
  have hpoly_int : Integrable (fun x : ℝ => 4 * (1 + x) ^ 4) (ouMeasure as) := by
    rw [ouMeasure, integrable_withDensity_iff (measurable_ouDensity as) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine IntegrableOn.congr_fun (hG4_as.1.const_mul 4) (fun x _ => ?_) measurableSet_Ioi
    simp only [ouW, ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have e : -(as * x ^ 2) / 2 = -(as * x ^ 2 / 2) := by ring
    rw [e]; ring
  let K_dom : ℝ := (2 * Cd * as ^ 2 * N_M * δ) ^ 2
  have hdom_int : Integrable (fun x : ℝ =>
      K_dom * (4 * (1 + x) ^ 4 + (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x)) (ouMeasure as) :=
    (hpoly_int.add hstrip_int).const_mul K_dom
  have hnorm_sq_int : Integrable (fun x : ℝ => ‖hfun x‖ ^ 2) (ouMeasure as) := by
    refine hdom_int.mono' (hfun_m.norm.pow 2) ?_
    filter_upwards [hpt_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hmemLp : MemLp hfun 2 (ouMeasure as) :=
    (memLp_two_iff_integrable_sq_norm hfun_m).mpr hnorm_sq_int
  have h_ts_eq : h_ts = hmemLp.toLp hfun := R10.toLpOU_eq_of_memLp hmemLp
  have hh_ae : ∀ᵐ x ∂(ouMeasure as), h_ts x = hfun x := by
    rw [h_ts_eq]; exact hmemLp.coeFn_toLp
  have hpoly_val : ∫ x, 4 * (1 + x) ^ 4 ∂(ouMeasure as) ≤ 4 * G4 := by
    rw [integral_ouMeasure]
    have heq : ∫ x in Ioi (0 : ℝ), ouW as x • (4 * (1 + x) ^ 4) =
        4 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ 4 * Real.exp (-(as * x ^ 2) / 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      simp only [ouW, smul_eq_mul]
      have e : -(as * x ^ 2) / 2 = -(as * x ^ 2 / 2) := by ring
      rw [e]; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hG4_as.2 (by norm_num)
  have hstrip_val : ∫ x, (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x ∂(ouMeasure as) ≤
      128 * Real.exp 1 * K_h * as ^ 2 := by
    rw [integral_ouMeasure]
    have hKc_step : K_c * Real.log Ps / Ps ≤ K_h * Real.log Ps / Ps :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKch (Real.log_nonneg hPs1)) hPs0.le
    have hxc_pos : 0 < xc := by
      have h1 : 1 / as ≤ 1 / 24 := by rw [div_le_div_iff₀ has0 (by norm_num)]; linarith only [has24]
      linarith only [hxc_def, hKc_step, hKh_step, h1]
    have hsub : Icc xc xh ⊆ Ioi (0 : ℝ) := fun x hx => lt_of_lt_of_le hxc_pos hx.1
    have heq : ∫ x in Ioi (0 : ℝ),
        ouW as x • (Icc xc xh).indicator (fun _ => 4 * Ps ^ 2) x =
        4 * Ps ^ 2 * ∫ x in Icc xc xh, Real.exp (-(as * x ^ 2 / 2)) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Icc,
        ← integral_indicator measurableSet_Ioi]
      congr 1; ext x
      by_cases hx : x ∈ Icc xc xh
      · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        simp only [ouW, smul_eq_mul]; ring
      · by_cases hx0 : x ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hx0, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, smul_zero]
        · rw [Set.indicator_of_notMem hx0, Set.indicator_of_notMem hx]
    have hbig_sub : Icc xc xh ⊆ Icc (1 - K_h * Real.log Ps / Ps) (1 + K_h * Real.log Ps / Ps) :=
      Icc_subset_Icc (by linarith only [hxc_def, hKc_step]) (by linarith only [hxh_def])
    have hbig_int : IntegrableOn (fun x : ℝ => Real.exp (-(as * x ^ 2 / 2)))
        (Icc (1 - K_h * Real.log Ps / Ps) (1 + K_h * Real.log Ps / Ps)) :=
      (by fun_prop : Continuous fun x : ℝ => Real.exp (-(as * x ^ 2 / 2))).continuousOn.integrableOn_Icc
    have hmono := setIntegral_mono_set hbig_int
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall hbig_sub)
    rw [heq]
    have hst := Wave2.ouMeasure_strip_le has24 hKh0 (by rwa [← hPs_eq])
    rw [← hPs_eq] at hst
    calc 4 * Ps ^ 2 * ∫ x in Icc xc xh, Real.exp (-(as * x ^ 2 / 2))
        ≤ 4 * Ps ^ 2 * ∫ x in Icc (1 - K_h * Real.log Ps / Ps) (1 + K_h * Real.log Ps / Ps),
            Real.exp (-(as * x ^ 2 / 2)) := mul_le_mul_of_nonneg_left hmono (by positivity)
      _ ≤ 4 * Ps ^ 2 * (32 * Real.exp 1 * K_h * as ^ 2 / Ps ^ 2) := mul_le_mul_of_nonneg_left hst (by positivity)
      _ = 128 * Real.exp 1 * K_h * as ^ 2 := by field_simp [hPs0.ne']; ring
  have hnorm_hts : ‖h_ts‖ ≤ C * as ^ 3 * N_M * δ := by
    have hsq_eq : ‖h_ts‖ ^ 2 = ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as) := by
      rw [norm_sq_eq_integral]
      exact integral_congr_ae (hh_ae.mono fun x hx => by dsimp only; rw [hx])
    have hint_le : ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as) ≤
        K_dom * (4 * G4 + 128 * Real.exp 1 * K_h * as ^ 2) := by
      have h1 := integral_mono_ae hnorm_sq_int hdom_int hpt_ae
      rw [integral_const_mul, integral_add hpoly_int hstrip_int] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hpoly_val hstrip_val) (sq_nonneg _))
    have hfactor : 4 * G4 + 128 * Real.exp 1 * K_h * as ^ 2 ≤
        (4 * G4 + 128 * Real.exp 1 * K_h + 4) * as ^ 2 := by
      have has2 : 1 ≤ as ^ 2 := one_le_pow₀ has1
      nlinarith only [hG40, has2]
    have hsq_le : ‖h_ts‖ ^ 2 ≤ (C * as ^ 3 * N_M * δ) ^ 2 := by
      rw [hsq_eq]
      calc ∫ x, ‖hfun x‖ ^ 2 ∂(ouMeasure as)
          ≤ K_dom * ((4 * G4 + 128 * Real.exp 1 * K_h + 4) * as ^ 2) :=
            hint_le.trans (mul_le_mul_of_nonneg_left hfactor (sq_nonneg _))
        _ = (2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) * as ^ 3 * N_M * δ) ^ 2 := by
            simp only [K_dom, mul_pow,
              Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 4 * G4 + 128 * Real.exp 1 * K_h + 4)]
            ring
        _ ≤ (C * as ^ 3 * N_M * δ) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            have hleC : 2 * Cd * √(4 * G4 + 128 * Real.exp 1 * K_h + 4) ≤ C := by dsimp only [C]; linarith only
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hleC (by positivity)) hNM) hδ0
    exact le_of_sq_le_sq hsq_le (by positivity)
  exact ⟨hh_ae, hnorm_hts⟩

/-- Exact operator-difference factorization in `X_s²` (`mixedreactv4:factorization`). -/
lemma mixedreact_op_identity {as at' ν : ℝ} (ha_s : 0 < as)
    (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (Pr_s Pr_t : CoupledProfile)
    (hEs_pos : ∀ x, 0 < Pr_s.E x)
    (M_t : (ouDomain ha_s).prod (ouDomain ha_s))
    (h_ts : Lp ℂ 2 (ouMeasure as))
    (hh_ae : ∀ᵐ x ∂(ouMeasure as),
      h_ts x =
        (((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * (M_t : H2 as).1 x +
        (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * (M_t : H2 as).2 x) :
    coupledOpFixedSpace ha_s hν1 hν2 Pr_t at' M_t - Pr_s.L ha_s hν1 hν2 M_t =
      ((at' - as : ℝ) : ℂ) • (-dilProd ha_s M_t) +
      ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • ((M_t : H2 as).1, (0 : Lp ℂ 2 (ouMeasure as))) +
      R10.burnSource (a := as) ν Pr_s h_ts := by
  have hν0 : 0 < ν := by linarith only [hν1]
  let Mu : Lp ℂ 2 (ouMeasure as) := (M_t : H2 as).1
  let Mv : Lp ℂ 2 (ouMeasure as) := (M_t : H2 as).2
  have hfst_diff :
      (Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) + (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv) =
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu + (-(Pr_s.SE.op h_ts)) := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add (Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv),
      Lp.coeFn_sub (Pr_t.Vm.op Mu) (Pr_s.Vm.op Mu),
      Lp.coeFn_sub (Pr_t.Bm.op Mv) (Pr_s.Bm.op Mv),
      Pr_t.Vm.op_ae Mu, Pr_s.Vm.op_ae Mu, Pr_t.Bm.op_ae Mv, Pr_s.Bm.op_ae Mv,
      Lp.coeFn_add (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu) (-(Pr_s.SE.op h_ts)),
      Lp.coeFn_smul (((Pr_t.μ - Pr_s.μ : ℝ) : ℂ)) Mu,
      Lp.coeFn_neg (Pr_s.SE.op h_ts),
      Pr_s.SE.op_ae h_ts, hh_ae] with x ha1 hs1 hs2 htV hsV htB hsB ha2 hsm hneg hSE hhx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at ha1 hs1 hs2 ha2 hsm hneg
    rw [ha1, hs1, hs2, htV, hsV, htB, hsB, ha2, hsm, hneg, hSE, hhx]
    have hsq_ne : (√(Pr_s.E x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hEs_pos x)).ne'
    change ((Pr_t.μ - Pr_t.E x : ℝ) : ℂ) * Mu x - ((Pr_s.μ - Pr_s.E x : ℝ) : ℂ) * Mu x +
        (((-Pr_t.F x : ℝ) : ℂ) * Mv x - ((-Pr_s.F x : ℝ) : ℂ) * Mv x) =
      ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) * Mu x +
        -((√(Pr_s.E x) : ℂ) * ((((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * Mu x +
          (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * Mv x))
    push_cast; field_simp [hsq_ne]; ring
  have hsnd_diff :
      ((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu) + ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv) =
        ((ν : ℂ)⁻¹) • (Pr_s.SE.op h_ts) := by
    apply Lp.ext
    filter_upwards [
      Lp.coeFn_add ((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu)
        ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv),
      Lp.coeFn_sub ((Pr_t.Cm hν0).op Mu) ((Pr_s.Cm hν0).op Mu),
      Lp.coeFn_sub ((Pr_t.Rm hν0).op Mv) ((Pr_s.Rm hν0).op Mv),
      (Pr_t.Cm hν0).op_ae Mu, (Pr_s.Cm hν0).op_ae Mu,
      (Pr_t.Rm hν0).op_ae Mv, (Pr_s.Rm hν0).op_ae Mv,
      Lp.coeFn_smul ((ν : ℂ)⁻¹) (Pr_s.SE.op h_ts),
      Pr_s.SE.op_ae h_ts, hh_ae] with x ha1 hs1 hs2 htC hsC htR hsR hsm hSE hhx
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha1 hs1 hs2 hsm
    rw [ha1, hs1, hs2, htC, hsC, htR, hsR, hsm, hSE, hhx]
    have hsq_ne : (√(Pr_s.E x) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (hEs_pos x)).ne'
    change ((ν⁻¹ * Pr_t.E x : ℝ) : ℂ) * Mu x - ((ν⁻¹ * Pr_s.E x : ℝ) : ℂ) * Mu x +
        (((ν⁻¹ * Pr_t.F x : ℝ) : ℂ) * Mv x - ((ν⁻¹ * Pr_s.F x : ℝ) : ℂ) * Mv x) =
      (ν : ℂ)⁻¹ * ((√(Pr_s.E x) : ℂ) *
        ((((Pr_t.E x - Pr_s.E x) / √(Pr_s.E x) : ℝ) : ℂ) * Mu x +
          (((Pr_t.F x - Pr_s.F x) / √(Pr_s.E x) : ℝ) : ℂ) * Mv x))
    push_cast; field_simp [hsq_ne]
  refine Prod.ext ?_ ?_
  · change (commonOp ha_s hν1 hν2 Pr_t.Vm.f Pr_t.Vm.meas Pr_t.Vm.K0 Pr_t.Vm.bound
        ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩ + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (commonOp ha_s hν1 hν2 Pr_s.Vm.f Pr_s.Vm.meas Pr_s.Vm.K0 Pr_s.Vm.bound
        ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩ + Pr_s.Bm.op Mv) =
      ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).1) + ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • Mu +
        (-(Pr_s.SE.op h_ts))
    simp only [commonOp]
    change (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_t.Vm.op Mu + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_s.Vm.op Mu + Pr_s.Bm.op Mv) = _
    have hsub :
        (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_t.Vm.op Mu + Pr_t.Bm.op Mv -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).1) -
      (hermOp ha_s ((lamUnit hν1 hν2 : (lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)ˣ) :
            lp (fun _ : ℕ => ℂ) 2 →L[ℂ] lp (fun _ : ℕ => ℂ) 2)
          (ouGen ha_s ⟨Mu, (Submodule.mem_prod.mp M_t.2).1⟩) + Pr_s.Vm.op Mu + Pr_s.Bm.op Mv) =
        ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).1) +
          ((Pr_t.Vm.op Mu - Pr_s.Vm.op Mu) + (Pr_t.Bm.op Mv - Pr_s.Bm.op Mv)) := by
      rw [smul_neg]; abel
    rw [hsub, hfst_diff]; abel
  · change (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
        ((Pr_t.Cm hν0).op Mu + (Pr_t.Rm hν0).op Mv) -
        ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).2) -
      (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
        ((Pr_s.Cm hν0).op Mu + (Pr_s.Rm hν0).op Mv)) =
      ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).2) +
        ((Pr_t.μ - Pr_s.μ : ℝ) : ℂ) • (0 : Lp ℂ 2 (ouMeasure as)) +
        ((ν : ℂ)⁻¹) • (Pr_s.SE.op h_ts)
    have hsub :
        (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
          ((Pr_t.Cm hν0).op Mu + (Pr_t.Rm hν0).op Mv) -
          ((at' - as : ℝ) : ℂ) • (dilProd ha_s M_t).2) -
        (ouGen ha_s ⟨Mv, (Submodule.mem_prod.mp M_t.2).2⟩ +
          ((Pr_s.Cm hν0).op Mu + (Pr_s.Rm hν0).op Mv)) =
        ((at' - as : ℝ) : ℂ) • (-(dilProd ha_s M_t).2) +
          (((Pr_t.Cm hν0).op Mu - (Pr_s.Cm hν0).op Mu) +
           ((Pr_t.Rm hν0).op Mv - (Pr_s.Rm hν0).op Mv)) := by
      rw [smul_neg]; abel
    rw [hsub, hsnd_diff, smul_zero, add_zero]

/-- Pointwise algebraic identity of `mixedreactv4:factorization`. -/
lemma mixedreact_pt_identity {ν as at' μs μt Es Et Fs Ft : ℝ}
    (hν : ν ≠ 0) (hEs : 0 < Es) (x u v u' v' u'' v'' : ℂ) :
    let hpt : ℂ := (((Et - Es) / √Es : ℝ) : ℂ) * u + (((Ft - Fs) / √Es : ℝ) : ℂ) * v
    ((ν : ℂ) * u'' - (at' : ℂ) * (x : ℂ) * u' + ((μt - Et : ℝ) : ℂ) * u - (Ft : ℂ) * v) -
      ((ν : ℂ) * u'' - (as : ℂ) * (x : ℂ) * u' + ((μs - Es : ℝ) : ℂ) * u - (Fs : ℂ) * v) =
      ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * u') + ((μt - μs : ℝ) : ℂ) * u + (-(√Es : ℂ) * hpt) ∧
    (v'' - (at' : ℂ) * (x : ℂ) * v' + ((Et / ν : ℝ) : ℂ) * u + ((Ft / ν : ℝ) : ℂ) * v) -
      (v'' - (as : ℂ) * (x : ℂ) * v' + ((Es / ν : ℝ) : ℂ) * u + ((Fs / ν : ℝ) : ℂ) * v) =
      ((at' - as : ℝ) : ℂ) * (-(x : ℂ) * v') + (((1 / ν) * √Es : ℝ) : ℂ) * hpt := by
  have hsq_ne : (√Es : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hEs).ne'
  have hνc : (ν : ℂ) ≠ 0 := by exact_mod_cast hν
  constructor <;> (push_cast; field_simp [hsq_ne, hνc]; ring)

end Helpers

end ThermoBlowup.Canon
