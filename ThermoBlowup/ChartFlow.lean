import ThermoBlowup.ChartCalc
import ThermoBlowup.DynStmtR6

/-!
# The physical flow in the chart variables

* `reflT F`: the extension `F(−τ) := 2F(0) − F(τ)` of a function of `(τ, X)`, `τ ≥ 0`, which is `C¹` at `τ = 0`;
* `FlowC1`: a parametric field `F(θ; τ, X)` on `|τ| < τ_max(θ)` with continuous first derivatives;
  `flowC1_refl`: the reflected physical flow is one;
* `XC1.phys`: the composition `F(θ; τ(p), λ(p)x)`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn

/-- The odd reflection in time about the initial value. -/
noncomputable def reflT (F : ℝ → ℝ → ℝ) (τ X : ℝ) : ℝ := F (max τ 0) X + (F 0 X - F (max (-τ) 0) X)

lemma reflT_of_nonneg {F : ℝ → ℝ → ℝ} {τ : ℝ} (h : 0 ≤ τ) (X : ℝ) : reflT F τ X = F τ X := by
  unfold reflT; rw [max_eq_left h, max_eq_right (by linarith)]; ring

lemma reflT_of_neg {F : ℝ → ℝ → ℝ} {τ : ℝ} (h : τ ≤ 0) (X : ℝ) : reflT F τ X = 2 * F 0 X - F (-τ) X := by
  unfold reflT; rw [max_eq_right h, max_eq_left (by linarith)]; ring

variable {Θ : Type*} [TopologicalSpace Θ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The domain `|τ| < τ_max(θ)`. -/
def flowDom (τmax : Θ → EReal) : Set (Θ × ℝ × ℝ) := {q | ((|q.2.1| : ℝ) : EReal) < τmax q.1}

/-- A field `F(θ; τ, X)` on `|τ| < τ_max(θ)` that is continuous with its first derivatives in `τ` and `X`. -/
structure FlowC1 (τmax : Θ → EReal) (F Ft Fx : Θ → ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOn (fun q : Θ × ℝ × ℝ => F q.1 q.2.1 q.2.2) (flowDom τmax)
  contT : ContinuousOn (fun q : Θ × ℝ × ℝ => Ft q.1 q.2.1 q.2.2) (flowDom τmax)
  contX : ContinuousOn (fun q : Θ × ℝ × ℝ => Fx q.1 q.2.1 q.2.2) (flowDom τmax)
  derT : ∀ θ τ X, ((|τ| : ℝ) : EReal) < τmax θ → HasDerivAt (fun t => F θ t X) (Ft θ τ X) τ
  derX : ∀ θ τ X, ((|τ| : ℝ) : EReal) < τmax θ → HasDerivAt (F θ τ) (Fx θ τ X) X

lemma isOpen_absLt (T : EReal) : IsOpen {τ : ℝ | ((|τ| : ℝ) : EReal) < T} :=
  isOpen_lt (continuous_coe_real_ereal.comp continuous_abs) continuous_const

/-- **The flow composed with the chart variables**: `F(θ; τ(p), λ(p)x)`. -/
lemma XC1.phys {Ω : Set (Θ × E)} {τmax : Θ → EReal} {F Ft Fx : Θ → ℝ → ℝ → ℝ} (h : FlowC1 τmax F Ft Fx)
    {t l : Θ → E → ℝ} {t' l' : Θ → E → E →L[ℝ] ℝ} (ht : SC1 Ω t t') (hl : SC1 Ω l l')
    (hm : ∀ q ∈ Ω, ((|t q.1 q.2| : ℝ) : EReal) < τmax q.1) :
    XC1 Ω (fun θ p x => F θ (t θ p) (l θ p * x))
      (fun θ p x => Ft θ (t θ p) (l θ p * x) • t' θ p + Fx θ (t θ p) (l θ p * x) • (x • l' θ p)) := by
  have cl : ContinuousOn (fun q : (Θ × E) × ℝ => l q.1.1 q.1.2 * q.2) (Ω ×ˢ Ici 0) :=
    (hl.cont.comp continuousOn_fst (mapsFst' Ω)).mul continuousOn_snd
  have ct : ContinuousOn (fun q : (Θ × E) × ℝ => t q.1.1 q.1.2) (Ω ×ˢ Ici 0) :=
    ht.cont.comp continuousOn_fst (mapsFst' Ω)
  have hc : ContinuousOn (fun q : (Θ × E) × ℝ => ((q.1.1, (t q.1.1 q.1.2, l q.1.1 q.1.2 * q.2)) : Θ × ℝ × ℝ))
      (Ω ×ˢ Ici 0) :=
    (continuous_fst.comp continuous_fst).continuousOn.prodMk (ct.prodMk cl)
  have hmap : MapsTo (fun q : (Θ × E) × ℝ => ((q.1.1, (t q.1.1 q.1.2, l q.1.1 q.1.2 * q.2)) : Θ × ℝ × ℝ))
      (Ω ×ˢ Ici 0) (flowDom τmax) := fun q hq => hm q.1 hq.1
  refine ⟨h.cont.comp hc hmap, fun q hq x _ => ?_, ?_⟩
  · -- the composition for a fixed parameter
    set S : Set (ℝ × ℝ) := {τ : ℝ | ((|τ| : ℝ) : EReal) < τmax q.1} ×ˢ univ with hS
    have hSo : IsOpen S := (isOpen_absLt _).prod isOpen_univ
    have cs : ContinuousOn (fun z : ℝ × ℝ => ((q.1, z) : Θ × ℝ × ℝ)) S := by fun_prop
    have ms : MapsTo (fun z : ℝ × ℝ => ((q.1, z) : Θ × ℝ × ℝ)) S (flowDom τmax) := fun z hz => hz.1
    have hF := ThermoBlowup.hasFDerivAt_uncurry_of_partials (U := F q.1) (Ut := Ft q.1) (Ux := Fx q.1) hSo
      (fun z hz => h.derT q.1 z.1 z.2 hz.1) (fun z hz => h.derX q.1 z.1 z.2 hz.1)
      (h.contT.comp cs ms) (h.contX.comp cs ms) (p := (t q.1 q.2, l q.1 q.2 * x)) ⟨hm q hq, mem_univ _⟩
    have hp : HasFDerivAt (fun p => (t q.1 p, l q.1 p * x)) ((t' q.1 q.2).prod (x • l' q.1 q.2)) q.2 :=
      (ht.der q hq).prodMk ((hl.der q hq).mul_const x)
    have hc := hF.comp q.2 hp
    refine hc.congr_fderiv ?_
    ext v
    simp
  · refine ((h.contT.comp hc hmap).smul (ht.contD.comp continuousOn_fst (mapsFst' Ω))).add
      ((h.contX.comp hc hmap).smul (continuousOn_snd.smul (hl.contD.comp continuousOn_fst (mapsFst' Ω))))

/-- Continuity of `g(r(τ), X, θ)` on `|τ| < τ_max(θ)`. -/
lemma flow_comp {Q : Set (Fin 4 → ℝ)} {τmax : (Fin 4 → ℝ) → EReal} {g : ℝ × ℝ × (Fin 4 → ℝ) → ℝ}
    (hg : ContinuousOn g {p | p.2.2 ∈ Q ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2}) {r : ℝ → ℝ} (hr : Continuous r)
    (h : ∀ (τ : ℝ) (T : EReal), ((|τ| : ℝ) : EReal) < T → 0 ≤ r τ ∧ ((r τ : ℝ) : EReal) < T) :
    ContinuousOn (fun q : {θ // θ ∈ Q} × ℝ × ℝ => g (r q.2.1, q.2.2, (q.1 : Fin 4 → ℝ)))
      (flowDom (Θ := {θ // θ ∈ Q}) fun θ => τmax θ) := by
  have hc : Continuous (fun q : {θ // θ ∈ Q} × ℝ × ℝ => ((r q.2.1, q.2.2, (q.1 : Fin 4 → ℝ)) : ℝ × ℝ × (Fin 4 → ℝ))) :=
    (hr.comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_snd).prodMk (continuous_subtype_val.comp continuous_fst))
  exact ContinuousOn.comp (g := g) hg hc.continuousOn fun q hq =>
    ⟨q.1.2, (h q.2.1 _ hq).1, (h q.2.1 _ hq).2⟩

/-- **The reflected flow** of a parametric family that is smooth on `[0, τ_max(θ)) × ℝ` and whose first derivatives are
continuous in all variables. -/
theorem flowC1_refl {Q : Set (Fin 4 → ℝ)} {τmax : (Fin 4 → ℝ) → EReal} {G : (Fin 4 → ℝ) → ℝ → ℝ → ℝ}
    (hG : ∀ θ ∈ Q, ContDiffOn ℝ ∞ (Function.uncurry (G θ)) {p : ℝ × ℝ | 0 ≤ p.1 ∧ (p.1 : EReal) < τmax θ})
    (c0 : ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => G p.2.2 p.1 p.2.1)
      {p | p.2.2 ∈ Q ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2})
    (c1 : ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dSpace (G p.2.2) p.1 p.2.1)
      {p | p.2.2 ∈ Q ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2})
    (ct : ContinuousOn (fun p : ℝ × ℝ × (Fin 4 → ℝ) => dTimeOn (G p.2.2) p.1 p.2.1)
      {p | p.2.2 ∈ Q ∧ 0 ≤ p.1 ∧ (p.1 : EReal) < τmax p.2.2}) :
    FlowC1 (Θ := {θ // θ ∈ Q}) (fun θ => τmax θ) (fun θ => reflT (G θ)) (fun θ τ X => dTimeOn (G θ) |τ| X)
      (fun θ τ X => reflT (dSpace (G θ)) τ X) := by
  -- the three shifted times stay in the domain
  have hz : ∀ {τ : ℝ} {T : EReal}, ((|τ| : ℝ) : EReal) < T → ((0 : ℝ) : EReal) < T ∧ ((max τ 0 : ℝ) : EReal) < T ∧
      ((max (-τ) 0 : ℝ) : EReal) < T := fun {τ T} h => by
    refine ⟨lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (abs_nonneg τ)) h,
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (max_le (le_abs_self τ) (abs_nonneg τ))) h,
      lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (max_le (neg_le_abs τ) (abs_nonneg τ))) h⟩
  have r1 := fun (g : ℝ × ℝ × (Fin 4 → ℝ) → ℝ) hg => flow_comp (Q := Q) (τmax := τmax) (g := g) hg
    (r := fun τ => max τ 0) (by fun_prop) fun τ T h => ⟨le_max_right _ _, (hz h).2.1⟩
  have r2 := fun (g : ℝ × ℝ × (Fin 4 → ℝ) → ℝ) hg => flow_comp (Q := Q) (τmax := τmax) (g := g) hg
    (r := fun τ => max (-τ) 0) (by fun_prop) fun τ T h => ⟨le_max_right _ _, (hz h).2.2⟩
  have r3 := fun (g : ℝ × ℝ × (Fin 4 → ℝ) → ℝ) hg => flow_comp (Q := Q) (τmax := τmax) (g := g) hg
    (r := fun _ => 0) continuous_const fun τ T h => ⟨le_rfl, (hz h).1⟩
  -- derivatives of the family itself
  have dX : ∀ θ ∈ Q, ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X, HasDerivAt (G θ τ) (dSpace (G θ) τ X) X := by
    intro θ hθ τ h1 h2 X
    have h3 : ContDiffOn ℝ ∞ (fun X : ℝ => Function.uncurry (G θ) (τ, X)) univ :=
      (hG θ hθ).comp (contDiff_prodMk_right τ).contDiffOn fun X _ => ⟨h1, h2⟩
    exact ((contDiffOn_univ.mp h3).differentiable (by simp) X).hasDerivAt
  have dT : ∀ θ ∈ Q, ∀ τ : ℝ, 0 ≤ τ → (τ : EReal) < τmax θ → ∀ X,
      HasDerivWithinAt (fun t => G θ t X) (dTimeOn (G θ) τ X) (Ici 0) τ := by
    intro θ hθ τ h1 h2 X
    have h3 : DifferentiableWithinAt ℝ (fun t : ℝ => Function.uncurry (G θ) (t, X))
        {t : ℝ | 0 ≤ t ∧ (t : EReal) < τmax θ} τ := by
      have h6 : DifferentiableWithinAt ℝ (fun t : ℝ => (t, X)) {t : ℝ | 0 ≤ t ∧ (t : EReal) < τmax θ} τ :=
        (differentiableAt_id.prodMk (differentiableAt_const X)).differentiableWithinAt
      exact DifferentiableWithinAt.comp (g := Function.uncurry (G θ)) (f := fun t : ℝ => (t, X)) τ
        ((hG θ hθ).differentiableOn (by simp) (τ, X) ⟨h1, h2⟩) h6 fun t ht => ht
    have h4 : {t : ℝ | 0 ≤ t ∧ (t : EReal) < τmax θ} ∈ 𝓝[Ici 0] τ := by
      have h5 : {t : ℝ | (t : EReal) < τmax θ} ∈ 𝓝 τ :=
        (isOpen_lt continuous_coe_real_ereal continuous_const).mem_nhds h2
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h5] with t a b using ⟨a, b⟩
    exact (h3.mono_of_mem_nhdsWithin h4).hasDerivWithinAt
  refine ⟨?_, ?_, ?_, fun θ τ X h => ?_, fun θ τ X h => ?_⟩
  · exact (r1 _ c0).add ((r3 _ c0).sub (r2 _ c0))
  · exact flow_comp ct (r := fun τ => |τ|) continuous_abs fun τ T h => ⟨abs_nonneg _, h⟩
  · exact (r1 _ c1).add ((r3 _ c1).sub (r2 _ c1))
  · rcases lt_trichotomy τ 0 with h0 | h0 | h0
    · have h1 : HasDerivAt (fun t => G θ t X) (dTimeOn (G θ) (-τ) X) (-τ) :=
        (dT θ θ.2 (-τ) (by linarith) (by rwa [← abs_of_neg h0]) X).hasDerivAt (Ici_mem_nhds (by linarith))
      have h2 : HasDerivAt (fun t => 2 * G θ 0 X - G θ (-t) X) (dTimeOn (G θ) |τ| X) τ := by
        have h3 := (h1.comp τ (hasDerivAt_neg τ)).const_sub (2 * G θ 0 X)
        rw [abs_of_neg h0]
        exact h3.congr_deriv (by ring)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds h0] with t ht using reflT_of_neg ht.le X
    · subst h0
      have h0' : ((0 : ℝ) : EReal) < τmax θ := (hz h).1
      have h1 := dT θ θ.2 0 le_rfl h0' X
      rw [abs_zero]
      have hr : HasDerivWithinAt (fun t => reflT (G θ) t X) (dTimeOn (G θ) 0 X) (Ici 0) 0 :=
        h1.congr (fun t ht => reflT_of_nonneg ht X) (reflT_of_nonneg le_rfl X)
      have hl : HasDerivWithinAt (fun t => reflT (G θ) t X) (dTimeOn (G θ) 0 X) (Iic 0) 0 := by
        have h2 : HasDerivWithinAt (fun t : ℝ => G θ (-t) X) (-dTimeOn (G θ) 0 X) (Iic 0) 0 := by
          have h3 : HasDerivWithinAt (fun t => G θ t X) (dTimeOn (G θ) 0 X) (Ici 0) (-0) := by rwa [neg_zero]
          have h4 := h3.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
            (fun t (ht : t ∈ Iic (0 : ℝ)) => show (0 : ℝ) ≤ -t by linarith [mem_Iic.mp ht])
          exact h4.congr_deriv (by ring)
        have h5 := h2.const_sub (2 * G θ 0 X)
        rw [neg_neg] at h5
        exact h5.congr (fun t ht => reflT_of_neg ht X) (reflT_of_neg le_rfl X)
      have := hl.union hr
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · have h1 : HasDerivAt (fun t => G θ t X) (dTimeOn (G θ) τ X) τ :=
        (dT θ θ.2 τ h0.le (by rwa [← abs_of_pos h0]) X).hasDerivAt (Ici_mem_nhds h0)
      rw [abs_of_pos h0]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds h0] with t ht using reflT_of_nonneg ht.le X
  · have hz' := hz h
    exact (dX θ θ.2 _ (le_max_right _ _) hz'.2.1 X).add ((dX θ θ.2 0 le_rfl hz'.1 X).sub
      (dX θ θ.2 _ (le_max_right _ _) hz'.2.2 X))

end ThermoBlowup.ChartC1
