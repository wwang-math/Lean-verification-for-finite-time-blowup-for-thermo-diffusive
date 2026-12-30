import ThermoBlowup.ExactKappa
import ThermoBlowup.FinalCols1
import ThermoBlowup.RegFamily
import ThermoBlowup.DynStmtR5

/-!
# Lemma `uc8:kappa` for a named profile family in the form `uc8_kappa_statement'`

* `opDot_phi_named`: `𝓛̇φ_i` is the class of the pointwise expression `linOpDotPtU/V`;
* `uc8_kappa_smooth`: `|ϰ_j| ≤ N(a)P` for the connection coefficient `SmoothModes.kapConn` of the exact equations;
* **`uc8_kappa_named`**: the statement `uc8_kappa_statement'`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The derivative of the real column is the (real) value of `ouRepD`. -/
lemma ouRepD_phi {β a : ℝ} {D : ProfileCoupledData ν β a} (S : FiveModeData ν β a ω D) (i : ModeIdx) {x : ℝ}
    (hx : 0 < x) : ouRepD D.ha (S.phi i : H2Space a).1 x = ((deriv (S.phiU i) x : ℝ) : ℂ) ∧
      ouRepD D.ha (S.phi i : H2Space a).2 x = ((deriv (S.phiV i) x : ℝ) : ℂ) := by
  have key : ∀ {g : ℝ → ℝ} {G : ℝ → ℂ} {z : ℂ}, (∀ x, 0 ≤ x → G x = (g x : ℂ)) → HasDerivAt G z x →
      z = ((deriv g x : ℝ) : ℂ) := by
    intro g G z hr hd
    have h1 : HasDerivAt g z.re x := by
      have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with t ht
      show g t = Complex.reCLM (G t)
      rw [hr t ht.le]; rfl
    have h2 : HasDerivAt G ((z.re : ℝ) : ℂ) x := by
      refine h1.ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hx] with t ht using hr t ht.le
    rw [h1.deriv]
    exact hd.unique h2
  obtain ⟨d1, d2⟩ := phi_deriv S i x hx
  exact ⟨key (fun x hx => (ouRep_phi S i hx).1) d1, key (fun x hx => (ouRep_phi S i hx).2) d2⟩

lemma rep_add' {a : ℝ} {U V : HSpace a} {u v : ℝ → ℂ} (hU : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u)
    (hV : (V : ℝ → ℂ) =ᵐ[ouMeasure a] v) :
    ((U + V : HSpace a) : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => u x + v x := by
  filter_upwards [Lp.coeFn_add U V, hU, hV] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]

/-- An element with a.e. representative `u` is the class of `u`. -/
lemma eq_toLpOU {a : ℝ} {U : HSpace a} {u : ℝ → ℂ} (h : (U : ℝ → ℂ) =ᵐ[ouMeasure a] u) :
    U = R10.toLpOU a u := by
  have hm : MemLp u 2 (ouMeasure a) := (memLp_congr_ae h).mp (Lp.memLp U)
  exact Lp.ext (h.trans (toLpOU_ae hm).symm)

set_option maxHeartbeats 1000000 in
/-- **`𝓛̇φ_i` pointwise**: the parameter derivative of the realized operator applied to a column is the class of
`ȧDφ + μ̇E₁₁φ + 𝖡̇φ` with the pointwise parameter derivatives of the profile. -/
theorem opDot_phi_named (h : IsNamed PF lam) : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β → ∀ i : ModeIdx,
    opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi i)) =
      (R10.toLpOU (refA ν β) (fun x => (linOpDotPtU ν β ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i) x : ℂ)),
        R10.toLpOU (refA ν β)
          (fun x => (linOpDotPtV ν β ((PF.five β hβ).phiU i) ((PF.five β hβ).phiV i) x : ℂ))) := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨β₄, h4⟩ := react_density_family
  obtain ⟨β₅, h5⟩ := opDot_split_family
  obtain ⟨βs, hβs, -, ⟨-, -, j3, -⟩, -⟩ := h.rc9_reg_family
  refine ⟨max (max β₄ β₅) (βs + 1), fun β hβ hb i => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨b4, b5⟩, b6⟩ := hb
  have ha := (PF.coupled β hβ).ha
  obtain ⟨Hd, hHd⟩ : ∃ Hd : ℝ → ℂ, Hd = fun x => hDensC ν β
    (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).1 x)
    (ouRep (PF.coupled β hβ).ha ((PF.five β hβ).phi i : H2Space (refA ν β)).2 x) x := ⟨_, rfl⟩
  obtain ⟨hHm, -⟩ := h4 β b4 ν hνI (PF.coupled β hβ) 801 le_rfl ((PF.five β hβ).phi i) Hd hHd
  have hsplit := h5 ν hνI β b5 (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi i))
    (R10.toLpOU (refA ν β) Hd) (by
      refine (toLpOU_ae hHm).trans (ae_of_all _ fun x => ?_)
      rw [hHd]; rfl)
  rw [dom0ToDom_dom0OfDom, dom0Incl_dom0OfDom] at hsplit
  -- the parameter derivatives of the reaction
  have dE : ∀ x, 0 < x → refDot (fun β' => profEvalE ν β' x) β =
      famEw canonK canonK' ν β x * wDot canonK canonK' ν β x := by
    intro x hx
    have h1 := j3.2.1 β (by linarith) x hx.le
    have e1 : (fun β' => profEvalE ν β' x) = fun β' => Real.exp (Dyn.profW ν β' x) := rfl
    have e2 : (fun t => Dyn.profW ν t x) = fun b => asmW canonK canonK' b ν (mZero canonK canonK' b ν) x := by
      funext b; unfold Dyn.profW; rw [abs_of_pos hx]
    unfold refDot
    rw [e1, h1.exp.deriv, e2]
    unfold famEw wDot Dyn.profW
    rw [abs_of_pos hx]; ring
  have dR : ∀ x, 0 < x → refDot (fun β' => profEvalE ν β' x * Dyn.profF ν β' x) β =
      ν * rDot canonK canonK' ν β x := by
    intro x hx
    unfold refDot rDot
    have e1 : (fun b => 1 / ν * Real.exp (asmW canonK canonK' b ν (mZero canonK canonK' b ν) x) *
        asmF canonK canonK' b ν (mZero canonK canonK' b ν) x) =
        fun β' => ν⁻¹ * (profEvalE ν β' x * Dyn.profF ν β' x) := by
      funext b; unfold profEvalE Dyn.profW Dyn.profF; rw [abs_of_pos hx, one_div]; ring
    rw [e1, deriv_const_mul_field]
    field_simp
  -- the values
  obtain ⟨o1, o2⟩ := Submodule.mem_prod.mp ((PF.five β hβ).phi i).2
  have r1 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, o1⟩)).2.1
  have r2 := (ouRep_spec ha (mem_formDomain_of_ouDomain ha ⟨_, o2⟩)).2.1
  have d1 := dilOp_ae ha ⟨_, o1⟩
  have d2 := dilOp_ae ha ⟨_, o2⟩
  have hs : ∀ x, 0 < x → ((√((PF.coupled β hβ).prof.E x) : ℝ) : ℂ) * Hd x =
      ((refDot (fun β' => profEvalE ν β' x) β * (PF.five β hβ).phiU i x +
        refDot (fun β' => profEvalE ν β' x * Dyn.profF ν β' x) β * (PF.five β hβ).phiV i x : ℝ) : ℂ) := by
    intro x hx
    have e1 : (PF.coupled β hβ).prof.E x = famEw canonK canonK' ν β x := by
      rw [(PF.coupled β hβ).hE_eq]; unfold profE famEw; rw [max_eq_left hx.le]
    have e2 : ((√(famEw canonK canonK' ν β x) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Real.exp_pos _)).ne'
    rw [e1, hHd, dE x hx, dR x hx]
    show _ * hDensC ν β _ _ x = _
    unfold hDensC
    rw [(ouRep_phi (PF.five β hβ) i hx.le).1, (ouRep_phi (PF.five β hβ) i hx.le).2, mul_div_cancel₀ _ e2]
    push_cast; ring
  have q1 := (PF.coupled β hβ).prof.SE.op_ae (R10.toLpOU (refA ν β) Hd)
  have q2 := toLpOU_ae hHm
  -- the two components as functions
  obtain ⟨T, hT⟩ : ∃ T : HSpace (refA ν β), T =
      ((PF.coupled β hβ).prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) (R10.toLpOU (refA ν β) Hd) := ⟨_, rfl⟩
  have rT : (T : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] fun x => ((√((PF.coupled β hβ).prof.E x) : ℝ) : ℂ) * Hd x := by
    rw [hT]
    filter_upwards [q1, q2] with x h1 h2
    rw [h1, h2]; rfl
  obtain ⟨A, hA⟩ : ∃ A, A = β * deriv (refA ν) β := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = β * deriv (refMu ν) β := ⟨_, rfl⟩
  rw [← hA, ← hM] at hsplit
  have e1 : (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi i))).1 =
      ((-A : ℝ) : ℂ) • _root_.ThermoBlowup.dilOp ha ⟨_, o1⟩ +
        (M : ℂ) • ((PF.five β hβ).phi i : H2Space (refA ν β)).1 + (-1 : ℂ) • T := by
    rw [hsplit, hT, Complex.ofReal_neg, neg_one_smul]; rfl
  have e2 : (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi i))).2 =
      ((-A : ℝ) : ℂ) • _root_.ThermoBlowup.dilOp ha ⟨_, o2⟩ + (M : ℂ) • (0 : HSpace (refA ν β)) + ((ν : ℂ)⁻¹) • T := by
    rw [hsplit, hT, Complex.ofReal_neg]; rfl
  rw [smul_zero, add_zero] at e2
  refine Prod.ext (eq_toLpOU ?_) (eq_toLpOU ?_)
  · rw [e1]
    filter_upwards [rep_add' (rep_add' (rep_smul ((-A : ℝ) : ℂ) d1) (rep_smul (M : ℂ) r1)) (rep_smul (-1 : ℂ) rT),
      ae_pos_ouMeasure (refA ν β)] with x h1 hx
    rw [h1, hs x hx]
    have h2 := (ouRepD_phi (PF.five β hβ) i hx).1
    have h3 := (ouRep_phi (PF.five β hβ) i hx.le).1
    rw [h2, h3]
    unfold linOpDotPtU dilOp
    have h4 : refDot (refA ν) β = A := by rw [hA]; rfl
    have h5 : refDot (refMu ν) β = M := by rw [hM]; rfl
    rw [h4, h5]
    push_cast; ring
  · rw [e2]
    filter_upwards [rep_add' (rep_smul ((-A : ℝ) : ℂ) d2) (rep_smul ((ν : ℂ)⁻¹) rT),
      ae_pos_ouMeasure (refA ν β)] with x h1 hx
    rw [h1, hs x hx]
    have h2 := (ouRepD_phi (PF.five β hβ) i hx).2
    rw [h2]
    unfold linOpDotPtV dilOp
    have h4 : refDot (refA ν) β = A := by rw [hA]; rfl
    rw [h4]
    push_cast; ring

/-- `(uc8:kappa)` for the connection coefficient of the exact equations, in every `C¹` normalization. -/
theorem uc8_kappa_smooth : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
    ∀ G : SmoothModes PF lam, ∃ (C : ℝ) (n : ℕ), 1 ≤ C ∧ ∃ β₁ : ℝ, ∀ β, β₁ < β → ∀ h₀ : βmin ≤ β,
      ∀ j : ModeIdx, (j = .frame1 ∨ j = .frame2) → ‖G.kapConn j h₀‖ ≤ C * refA ν β ^ n * Dyn.refP ν β := by
  obtain ⟨ε, hε, h1⟩ := kappa_bound_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h G => ?_⟩
  obtain ⟨C, n, hC, β₁, h2⟩ := h1 hL1 hL2 h
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  refine ⟨2 * C, n, by linarith, max (max β₁ G.βs) βa, fun β hβ h₀ j hj => ?_⟩
  simp only [max_lt_iff] at hβ
  obtain ⟨⟨b1, b2⟩, ba⟩ := hβ
  obtain ⟨ha5, haP⟩ := hβa β ba.le ν hνI
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨u1, u2⟩ := h2 β h₀ b1.le j hj
  have hg : ((G.g j β : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (G.g_ne j β)
  have e1 : G.phi j h₀ = (G.g j β : ℂ) • ((PF.five β h₀).phi j : H2Space (refA ν β)) := G.phi_eq j h₀ b2
  have e2 : G.phiD j h₀ = (G.g j β : ℂ) • dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi j) :=
    dom0Incl_injective _ (by rw [map_smul, dom0Incl_dom0OfDom]; exact e1)
  have e3 : pinH ω ν β (refA ν β) ((PF.five β h₀).phi j : H2Space (refA ν β)) = 1 := by
    rw [pinH_eq_pinX (PF.coupled β h₀).ha PF.hwPin hP0 ((PF.five β h₀).phi j).2]
    exact pin_frame (PF.five β h₀) hj
  unfold SmoothModes.kapConn
  rw [e1, e2, map_smul, map_smul, map_smul, map_smul, map_smul, e3, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
    ← mul_add, mul_div_cancel_left₀ _ hg]
  refine (norm_add_le _ _).trans ?_
  have u2' : ‖pinH ω ν β (refA ν β) (G.redS j h₀ (opDot (PF.coupled β h₀)
      (dom0OfDom (PF.coupled β h₀).ha ((PF.five β h₀).phi j))))‖ ≤ C * refA ν β ^ n * Dyn.refP ν β := u2
  linarith

set_option maxHeartbeats 1000000 in
/-- **Lemma `uc8:kappa`** for every profile family with the named eigenvalues. -/
theorem uc8_kappa_named : ∃ ε_star : ℝ, 0 < ε_star ∧ ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε_star →
    ∀ {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}, IsNamed PF lam →
      uc8_kappa_statement' PF := by
  obtain ⟨ε, hε, h1⟩ := kappa_bound_family
  refine ⟨ε, hε, fun {ν} hL1 hL2 {ω βmin PF lam} h _ _ Np ch Cf cf ηh Ht _ _ _ _ => ?_⟩
  obtain ⟨C, n, hC, β₁, h2⟩ := h1 hL1 hL2 h
  have hω := PF.hwPin
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  refine ⟨1, one_pos, fun _ _ _ => ?_⟩
  obtain ⟨β₂, h3⟩ := opDot_phi_named h
  obtain ⟨βa, hβa⟩ := refA_lt_refP
  obtain ⟨β₃, h4⟩ := h.columns_classical
  obtain ⟨β₄, h5⟩ := pinH_C1 hνI hω
  obtain ⟨N, hN⟩ := exists_posPoly_ge (2 * C) n
  refine ⟨N, max βmin (max (max β₁ β₂) (max (max (βa + 1) β₃) (β₄ + 1))), le_max_left _ _,
    fun β hβ hb _ j hj _ => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨-, ⟨b1, b2⟩, ⟨ba, b3⟩, b4⟩ := hb
  obtain ⟨ha5, haP⟩ := hβa β (by linarith) ν hνI
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hj' : j = .frame1 ∨ j = .frame2 := by unfold frameModes at hj; simpa using hj
  obtain ⟨u1, u2⟩ := h2 β hβ b1 j hj'
  obtain ⟨cu, cv⟩ := h4 β hβ b3 j
  have hφX := phi_eq_toX2 (PF.five β hβ) j
  -- the derivative of the pin
  have hd : ((refDot (fun β' => pinFnAt ω ν β' ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j)) β : ℝ) : ℂ) =
      ellDot ω ν β ((PF.five β hβ).phi j : H2Space (refA ν β)) := by
    have g1 : HasDerivAt (fun β' => pinH ω ν β' (refA ν β))
        (deriv (fun β' => pinH ω ν β' (refA ν β)) β) β :=
      (((h5 β (by linarith)).2 (refA ν β) ha0).differentiableAt one_ne_zero).hasDerivAt
    have g2 : HasDerivAt (fun β' => pinH ω ν β' (refA ν β) ((PF.five β hβ).phi j : H2Space (refA ν β)))
        (deriv (fun β' => pinH ω ν β' (refA ν β)) β ((PF.five β hβ).phi j : H2Space (refA ν β))) β :=
      (((ContinuousLinearMap.apply ℂ ℂ ((PF.five β hβ).phi j : H2Space (refA ν β))).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt β g1
    have g3 : (fun β' => ((pinFnAt ω ν β' ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j) : ℝ) : ℂ)) =ᶠ[𝓝 β]
        fun β' => pinH ω ν β' (refA ν β) ((PF.five β hβ).phi j : H2Space (refA ν β)) := by
      filter_upwards [lt_mem_nhds (show β₄ < β by linarith)] with t ht
      rw [hφX, pinH_toX2 ha0 hω (h5 t ht).1 cu cv]
    have g4 := g2.congr_of_eventuallyEq g3
    have g5 : HasDerivAt (fun β' => pinFnAt ω ν β' ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j))
        (deriv (fun β' => pinH ω ν β' (refA ν β)) β ((PF.five β hβ).phi j : H2Space (refA ν β))).re β :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt β g4
    have g6 := g5.ofReal_comp.unique g4
    unfold refDot
    rw [g5.deriv, Complex.ofReal_mul, g6]
    show _ = (((β : ℝ) : ℂ) • deriv (fun β' => pinH ω ν β' (refA ν β)) β) _
    rw [smul_apply, smul_eq_mul]
  -- the reduced resolvent maps into the domain
  have hS := sphere_sub (PF.five β hβ) j
  obtain ⟨hm, -⟩ := cauchyRes_T (PF.coupled β hβ).hres ((PF.five β hβ).hrad_pos j) hS
    ((PF.coupled β hβ).hres_diff.continuousOn.mono hS) (z := ((PF.five β hβ).eig j : ℂ))
    (by rw [dist_self]; exact (PF.five β hβ).hrad_pos j)
    (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j)))
  rw [pinH_eq_pinX (PF.coupled β hβ).ha hω hP0 hm] at u2
  unfold uc8Kappa
  dsimp only
  rw [pinCoeff_frame (PF.five β hβ) hj, div_one, ← h3 β hβ b2 j]
  have v1 : |refDot (fun β' => pinFnAt ω ν β' ((PF.five β hβ).phiU j) ((PF.five β hβ).phiV j)) β| ≤
      C * refA ν β ^ n * Dyn.refP ν β := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hd]; exact u1
  have v2 : |(R10.pinX (PF.coupled β hβ).ha ω (Dyn.refP ν β) (profW' ν β) ((PF.five β hβ).reducedRes j
      (opDot (PF.coupled β hβ) (dom0OfDom (PF.coupled β hβ).ha ((PF.five β hβ).phi j))))).re| ≤
      C * refA ν β ^ n * Dyn.refP ν β := (Complex.abs_re_le_norm _).trans u2
  have v3 : 2 * C * refA ν β ^ n * Dyn.refP ν β ≤ N.eval (refA ν β) * Dyn.refP ν β :=
    mul_le_mul_of_nonneg_right (hN _ ha0.le) hP0.le
  refine (abs_add_le _ _).trans ?_
  linarith

end Family

end ThermoBlowup.Dyn.Final
