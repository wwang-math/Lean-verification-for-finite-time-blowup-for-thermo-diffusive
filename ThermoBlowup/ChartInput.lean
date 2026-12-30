import ThermoBlowup.ChartSigma
import ThermoBlowup.ExactKappa

/-!
# The regularity inputs of Proposition `rc9:chart`

* `aug_phase`: `∂_hU = −DV + (1 − χ)F_a + 2bF_a` pointwise;
* `refl_fields`: for `τ < 0` the reflected field satisfies `U(τ) + U(−τ) = 2U(0)`;
* `ChartPart2`: the regularity clause (2) of `Need.ChartInputs` for one parametric flow;
* **`chart_part2`**: it holds beyond a threshold in `β`, on boxes on which the chart velocity is defined.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- **The phase derivative of the field `U`**: `∂_hU = −DV + (1 − χ)F_a + 2bF_a`. -/
theorem aug_phase : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {ρ : ℕ} {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
    ∀ {F T : ℝ → ℝ → ℝ} (z : ChartState) (x : ℝ), β₁ ≤ z.β →
      DifferentiableAt ℝ (F z.τ) (z.lam ρ * x) → DifferentiableAt ℝ (T z.τ) (z.lam ρ * x) →
      HasDerivAt (fun t => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).augUu ν ρ χ F x)
        (-Dyn.dilOp (z.cutVu ν ρ χ F) x + (1 - χ (z.lam ρ * x)) * refFaU ν z.β x + 2 * z.b * refFaU ν z.β x) 0 ∧
      HasDerivAt (fun t => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).augUv ν ρ χ T x)
        (-Dyn.dilOp (z.cutVv ν ρ χ T) x + (1 - χ (z.lam ρ * x)) * refFaV ν z.β x + 2 * z.b * refFaV ν z.β x) 0 := by
  obtain ⟨βp, hprof⟩ := profile_derivs
  refine ⟨βp, fun ν hν ρ χ hχ F T z x hβ hF hT => ?_⟩
  obtain ⟨pf, -, pw, -⟩ := hprof z.β hβ ν hν x
  obtain ⟨X₀, hX₀⟩ : ∃ X₀, X₀ = z.lam ρ * x := ⟨_, rfl⟩
  have hlin : HasDerivAt (fun t : ℝ => z.h + t) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add z.h
  have hl0 : Real.exp ((calW z.β - chartB ρ z.β z.K) / 2 + (z.h + 0)) = z.lam ρ := by rw [add_zero]; rfl
  have dl : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).lam ρ) (z.lam ρ) 0 := by
    have h := (hlin.const_add ((calW z.β - chartB ρ z.β z.K) / 2)).exp
    refine h.congr_deriv ?_
    rw [mul_one]; exact hl0
  have db : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).b) (1 + 2 * z.b) 0 := by
    have h := (((hlin.const_mul 2).exp).sub_const 1).div_const 2
    refine h.congr_deriv ?_
    rw [add_zero]; unfold ChartState.b; ring
  have dW : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).Wh) 2 0 := by
    have h := (hlin.const_mul 2).const_add (calW z.β)
    exact h.congr_deriv (by ring)
  have dlx : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).lam ρ * x) (z.lam ρ * x) 0 :=
    dl.mul_const x
  have el : (⟨z.β, z.K, z.h + 0, z.k, z.τ⟩ : ChartState).lam ρ = z.lam ρ := by rw [add_zero]
  have eb : (⟨z.β, z.K, z.h + 0, z.k, z.τ⟩ : ChartState).b = z.b := by rw [add_zero]
  have eW : (⟨z.β, z.K, z.h + 0, z.k, z.τ⟩ : ChartState).Wh = z.Wh := by rw [add_zero]
  have dF : HasDerivAt (fun t : ℝ => F z.τ ((⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).lam ρ * x))
      (deriv (F z.τ) (z.lam ρ * x) * (z.lam ρ * x)) 0 :=
    HasDerivAt.comp (h₂ := F z.τ) 0 (by rw [el]; exact hF.hasDerivAt) dlx
  have dT : HasDerivAt (fun t : ℝ => T z.τ ((⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).lam ρ * x))
      (deriv (T z.τ) (z.lam ρ * x) * (z.lam ρ * x)) 0 :=
    HasDerivAt.comp (h₂ := T z.τ) 0 (by rw [el]; exact hT.hasDerivAt) dlx
  have hlinx : HasDerivAt (fun w : ℝ => z.lam ρ * w) (z.lam ρ) x := by
    simpa using (hasDerivAt_id x).const_mul (z.lam ρ)
  have dχ : HasDerivAt (fun w : ℝ => χ (z.lam ρ * w)) (deriv χ (z.lam ρ * x) * z.lam ρ) x :=
    HasDerivAt.comp (h₂ := χ) x ((hχ.differentiable two_ne_zero _).hasDerivAt) hlinx
  constructor
  · -- fuel
    have du : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).rawZu ν ρ F x)
        (z.q * ν * (deriv (F z.τ) (z.lam ρ * x) * (z.lam ρ * x))) 0 :=
      (dF.const_mul (z.q * ν)).sub_const (Dyn.profF ν z.β x)
    have h := aug_time_deriv (χ := χ) (x := x) hχ dl du db (hasDerivAt_const (0 : ℝ) (refFaU ν z.β x))
    refine HasDerivAt.congr_deriv h ?_
    have d1 : HasDerivAt (z.rawZu ν ρ F) (z.q * ν * (deriv (F z.τ) (z.lam ρ * x) * z.lam ρ) - Dyn.profF' ν z.β x) x :=
      ((HasDerivAt.comp (h₂ := F z.τ) x hF.hasDerivAt hlinx).const_mul (z.q * ν)).sub pf
    have d2 : deriv (z.cutVu ν ρ χ F) x = _ := (dχ.mul d1).deriv
    have e1 : (⟨z.β, z.K, z.h + 0, z.k, z.τ⟩ : ChartState).rawZu ν ρ F x = z.rawZu ν ρ F x := by rw [add_zero]
    rw [el, eb, e1]
    unfold Dyn.dilOp
    rw [d2]
    unfold refFaU
    ring
  · -- temperature
    have dv : HasDerivAt (fun t : ℝ => (⟨z.β, z.K, z.h + t, z.k, z.τ⟩ : ChartState).rawZv ν ρ T x)
        (z.q * (deriv (T z.τ) (z.lam ρ * x) * (z.lam ρ * x)) + 2) 0 :=
      (((dT.sub_const (z.Theta ρ)).const_mul z.q).sub_const (Dyn.profW ν z.β x)).add dW
    have h := aug_time_deriv (χ := χ) (x := x) hχ dl dv db (hasDerivAt_const (0 : ℝ) (refFaV ν z.β x))
    refine HasDerivAt.congr_deriv h ?_
    have d1 : HasDerivAt (z.rawZv ν ρ T) (z.q * (deriv (T z.τ) (z.lam ρ * x) * z.lam ρ) - Dyn.profW' ν z.β x) x :=
      ((((HasDerivAt.comp (h₂ := T z.τ) x hT.hasDerivAt hlinx).sub_const (z.Theta ρ)).const_mul z.q).sub pw).add_const
        z.Wh
    have d2 : deriv (z.cutVv ν ρ χ T) x = _ := (dχ.mul d1).deriv
    have e1 : (⟨z.β, z.K, z.h + 0, z.k, z.τ⟩ : ChartState).rawZv ν ρ T x = z.rawZv ν ρ T x := by rw [add_zero]
    rw [el, eb, e1]
    unfold Dyn.dilOp
    rw [d2]
    unfold refFaV
    ring

/-! ### Reflection -/

/-- The state at time zero and the state at the reflected time. -/
def pZero (p : PV) : PV := ((p.1.1, p.1.2.1, p.1.2.2.1, 0), p.2)

/-- The state at the reflected time. -/
def pNeg (p : PV) : PV := ((p.1.1, p.1.2.1, p.1.2.2.1, -p.1.2.2.2), p.2)

lemma reflT_fun {F : ℝ → ℝ → ℝ} {τ : ℝ} (h : 0 ≤ τ) : reflT F τ = F τ := funext fun X => reflT_of_nonneg h X

section Refl

variable (ν : ℝ) (ρ : ℕ) (χ : ℝ → ℝ) (F T : ℝ → ℝ → ℝ)

/-- For `τ ≥ 0` the reflected flow gives the same fields. -/
lemma refl_pos (z : ChartState) (h : 0 ≤ z.τ) :
    z.augUu ν ρ χ (reflT F) = z.augUu ν ρ χ F ∧ z.augUv ν ρ χ (reflT T) = z.augUv ν ρ χ T := by
  constructor
  · funext x; unfold ChartState.augUu ChartState.cutVu ChartState.rawZu; rw [reflT_fun h]
  · funext x; unfold ChartState.augUv ChartState.cutVv ChartState.rawZv; rw [reflT_fun h]

/-- For `τ ≤ 0`: `U(τ) + U(−τ) = 2U(0)`. -/
lemma refl_neg (p : PV) (h : p.1.2.2.2 ≤ 0) (x : ℝ) :
    (st p).augUu ν ρ χ (reflT F) x + 1 * (st (pNeg p)).augUu ν ρ χ F x =
      (st (pZero p)).augUu ν ρ χ F x + 1 * (st (pZero p)).augUu ν ρ χ F x ∧
    (st p).augUv ν ρ χ (reflT T) x + 1 * (st (pNeg p)).augUv ν ρ χ T x =
      (st (pZero p)).augUv ν ρ χ T x + 1 * (st (pZero p)).augUv ν ρ χ T x := by
  have e1 : reflT F (st p).τ ((st p).lam ρ * x) = 2 * F 0 ((st p).lam ρ * x) - F (-p.1.2.2.2) ((st p).lam ρ * x) :=
    reflT_of_neg h _
  have e2 : reflT T (st p).τ ((st p).lam ρ * x) = 2 * T 0 ((st p).lam ρ * x) - T (-p.1.2.2.2) ((st p).lam ρ * x) :=
    reflT_of_neg h _
  constructor
  · unfold ChartState.augUu ChartState.cutVu ChartState.rawZu
    rw [e1]
    show χ ((st p).lam ρ * x) * ((st p).q * ν * (2 * F 0 ((st p).lam ρ * x) - F (-p.1.2.2.2) ((st p).lam ρ * x)) -
        Dyn.profF ν p.1.1 x) + (st p).b * refFaU ν p.1.1 x +
        1 * (χ ((st p).lam ρ * x) * ((st p).q * ν * F (-p.1.2.2.2) ((st p).lam ρ * x) - Dyn.profF ν p.1.1 x) +
          (st p).b * refFaU ν p.1.1 x) =
      χ ((st p).lam ρ * x) * ((st p).q * ν * F 0 ((st p).lam ρ * x) - Dyn.profF ν p.1.1 x) +
        (st p).b * refFaU ν p.1.1 x +
        1 * (χ ((st p).lam ρ * x) * ((st p).q * ν * F 0 ((st p).lam ρ * x) - Dyn.profF ν p.1.1 x) +
          (st p).b * refFaU ν p.1.1 x)
    ring
  · unfold ChartState.augUv ChartState.cutVv ChartState.rawZv
    rw [e2]
    show χ ((st p).lam ρ * x) * ((st p).q * (2 * T 0 ((st p).lam ρ * x) - T (-p.1.2.2.2) ((st p).lam ρ * x) -
        (st p).Theta ρ) - Dyn.profW ν p.1.1 x + (st p).Wh) + (st p).b * refFaV ν p.1.1 x +
        1 * (χ ((st p).lam ρ * x) * ((st p).q * (T (-p.1.2.2.2) ((st p).lam ρ * x) - (st p).Theta ρ) -
          Dyn.profW ν p.1.1 x + (st p).Wh) + (st p).b * refFaV ν p.1.1 x) =
      χ ((st p).lam ρ * x) * ((st p).q * (T 0 ((st p).lam ρ * x) - (st p).Theta ρ) - Dyn.profW ν p.1.1 x +
        (st p).Wh) + (st p).b * refFaV ν p.1.1 x +
        1 * (χ ((st p).lam ρ * x) * ((st p).q * (T 0 ((st p).lam ρ * x) - (st p).Theta ρ) - Dyn.profW ν p.1.1 x +
          (st p).Wh) + (st p).b * refFaV ν p.1.1 x)
    ring

end Refl

/-! ### Restriction -/

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}
  {Θ : Type} [TopologicalSpace Θ]

lemma XC1.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' : Set (Θ × E)} {g : Θ → E → ℝ → ℝ}
    {g' : Θ → E → ℝ → E →L[ℝ] ℝ} (h : XC1 Ω g g') (hs : Ω' ⊆ Ω) : XC1 Ω' g g' :=
  ⟨h.cont.mono (prod_mono hs Subset.rfl), fun q hq => h.der q (hs hq), h.contD.mono (prod_mono hs Subset.rfl)⟩

lemma LocPoly.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω Ω' : Set (Θ × E)} {g : Θ → E → ℝ → ℝ}
    {g' : Θ → E → ℝ → E →L[ℝ] ℝ} (h : LocPoly Ω g g') (hs : Ω' ⊆ Ω) : LocPoly Ω' g g' := fun q hq =>
  let ⟨A, k, hA, h1⟩ := h q (hs hq)
  ⟨A, k, hA, h1.filter_mono (nhdsWithin_mono q hs)⟩

lemma SC1.congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Θ × E)} {f g : Θ → E → F} {f' : Θ → E → E →L[ℝ] F} (hs : SecOpen Ω) (h : SC1 Ω f f')
    (e : ∀ q ∈ Ω, g q.1 q.2 = f q.1 q.2) : SC1 Ω g f' :=
  ⟨h.cont.congr e, fun q hq => (h.der q hq).congr_of_eventuallyEq (by
    filter_upwards [hs q hq] with p hp using e (q.1, p) hp), h.contD⟩

lemma pZero_mem {β₁ : ℝ} {τmax : Θ → EReal} {q : Θ × PV} (hq : q ∈ chartDom β₁ τmax) :
    (q.1, pZero q.2) ∈ chartDom β₁ τmax :=
  ⟨hq.1, hq.2.1, by
    show ((|(0 : ℝ)| : ℝ) : EReal) < τmax q.1
    rw [abs_zero]
    exact lt_of_le_of_lt (by exact_mod_cast abs_nonneg _) hq.2.2⟩

lemma pNeg_mem {β₁ : ℝ} {τmax : Θ → EReal} {q : Θ × PV} (hq : q ∈ chartDom β₁ τmax) :
    (q.1, pNeg q.2) ∈ chartDom β₁ τmax :=
  ⟨hq.1, hq.2.1, by
    show ((|-q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1
    rw [abs_neg]; exact hq.2.2⟩

/-! ### The extended functionals -/

/-- The extension to `τ < 0` used in `rc9:chart`. -/
noncomputable def reflOf (g : Θ → PV → ℝ) (θ : Θ) (p : PV) : ℝ :=
  if 0 ≤ p.1.2.2.2 then g θ p else 2 * g θ (pZero p) - g θ (pNeg p)

/-- `σ(U)` on the chart, as in `rc9:chart`. -/
noncomputable def sigRaw (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : Θ → ℝ → ℝ → ℝ) (θ : Θ) (p : PV) : ℝ :=
  if hβ : βmin ≤ p.1.1 then
    (PF.five p.1.1 hβ).sigmaFn ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) else 0

/-- `ℓ(R)` on the chart, as in `rc9:chart`. -/
noncomputable def pinRaw' (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : Θ → ℝ → ℝ → ℝ) (θ : Θ) (p : PV) : ℝ :=
  if hβ : βmin ≤ p.1.1 then
    pinFnAt ω ν p.1.1 ((st p).remRu PF ρ χ (F θ) (T θ) hβ) ((st p).remRv PF ρ χ (F θ) (T θ) hβ) else 0

/-- **The extension of `σ(U)` is `σ(U)` of the reflected flow.** -/
lemma reflOf_sig [FirstCountableTopology Θ] {ρ : ℕ} {χ : ℝ → ℝ} {F T : Θ → ℝ → ℝ → ℝ} {β₁ : ℝ} (hβ₁ : βmin ≤ β₁) {τmax : Θ → EReal}
    {Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ}
    (jU : XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu)
    (lU : LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu)
    (jV : XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv)
    (lV : LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv) :
    ∀ q ∈ chartDom β₁ τmax, reflOf (sigRaw PF ρ χ F T) q.1 q.2 =
      sigmaE PF ρ χ (fun θ => reflT (F θ)) (fun θ => reflT (T θ)) q.1 q.2 := by
  intro q hq
  have hβ : βmin ≤ q.2.1.1 := hβ₁.trans hq.1.le
  have mem : ∀ p : PV, (q.1, p) ∈ chartDom β₁ τmax →
      InL2 ((st p).augUu ν ρ χ (reflT (F q.1))) ∧ InL2 ((st p).augUv ν ρ χ (reflT (T q.1))) := fun p hp =>
    ⟨fun b hb => (memLp_of_locPoly jU lU hb hp).1, fun b hb => (memLp_of_locPoly jV lV hb hp).1⟩
  unfold reflOf
  rw [sigmaE_eq hβ]
  split_ifs with h0
  · obtain ⟨e1, e2⟩ := refl_pos ν ρ χ (F q.1) (T q.1) (st q.2) h0
    unfold sigRaw
    rw [dite_eq_left hβ, e1, e2]
  · have h0' : q.2.1.2.2.2 ≤ 0 := le_of_lt (not_le.mp h0)
    obtain ⟨m1, m2⟩ := mem q.2 hq
    obtain ⟨z1, z2⟩ := mem (pZero q.2) (pZero_mem hq)
    obtain ⟨n1, n2⟩ := mem (pNeg q.2) (pNeg_mem hq)
    obtain ⟨a1, a2⟩ := refl_pos ν ρ χ (F q.1) (T q.1) (st (pZero q.2)) le_rfl
    obtain ⟨b1, b2⟩ := refl_pos ν ρ χ (F q.1) (T q.1) (st (pNeg q.2)) (by
      show 0 ≤ -q.2.1.2.2.2; linarith)
    rw [a1] at z1; rw [a2] at z2; rw [b1] at n1; rw [b2] at n2
    have k1 := sigmaFn_lin (PF.five q.2.1.1 hβ) m1 m2 n1 n2 1
    have k2 := sigmaFn_lin (PF.five q.2.1.1 hβ) z1 z2 z1 z2 1
    have e1 := funext fun x => (refl_neg ν ρ χ (F q.1) (T q.1) q.2 h0' x).1
    have e2 := funext fun x => (refl_neg ν ρ χ (F q.1) (T q.1) q.2 h0' x).2
    rw [e1, e2, k2] at k1
    have r1 : sigRaw PF ρ χ F T q.1 (pZero q.2) = (PF.five q.2.1.1 hβ).sigmaFn ((st (pZero q.2)).augUu ν ρ χ (F q.1))
        ((st (pZero q.2)).augUv ν ρ χ (T q.1)) := dite_eq_left hβ
    have r2 : sigRaw PF ρ χ F T q.1 (pNeg q.2) = (PF.five q.2.1.1 hβ).sigmaFn ((st (pNeg q.2)).augUu ν ρ χ (F q.1))
        ((st (pNeg q.2)).augUv ν ρ χ (T q.1)) := dite_eq_left hβ
    rw [r1, r2]
    linarith

set_option maxHeartbeats 1000000 in
/-- **The extension of `ℓ(R)` is `ℓ(R)` of the reflected flow.** -/
lemma reflOf_pin [FirstCountableTopology Θ] {ρ : ℕ} {χ : ℝ → ℝ} {F T : Θ → ℝ → ℝ → ℝ} {β₁ : ℝ} (hβ₁ : βmin ≤ β₁)
    (hpin : ∀ β, β₁ < β → ∀ (c : ℝ) (u u' v v' : ℝ → ℝ), ContinuousOn v (Icc (1 / 2) 2) →
      ContinuousOn v' (Icc (1 / 2) 2) → pinFnAt ω ν β (fun x => u x + c * u' x) (fun x => v x + c * v' x) =
        pinFnAt ω ν β u v + c * pinFnAt ω ν β u' v')
    (hcol : ∀ β (hβ : βmin ≤ β), β₁ < β → ∀ i, ContinuousOn ((PF.five β hβ).phiV i) (Ici 0)) {τmax : Θ → EReal}
    {Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ}
    (jU : XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu)
    (lU : LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (reflT (F θ)) x) Uu)
    (jV : XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv)
    (lV : LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) Uv) :
    ∀ q ∈ chartDom β₁ τmax, reflOf (pinRaw' PF ρ χ F T) q.1 q.2 =
      pinRE PF ρ χ (fun θ => reflT (F θ)) (fun θ => reflT (T θ)) q.1 q.2 := by
  have hI : Icc (1 / 2 : ℝ) 2 ⊆ Ici 0 := fun x hx => le_trans (by norm_num) hx.1
  have cont : ∀ q ∈ chartDom β₁ τmax, ContinuousOn ((st q.2).augUv ν ρ χ (reflT (T q.1))) (Icc (1 / 2) 2) :=
    fun q hq => (XC1.sect (f := fun θ p x => (st p).augUv ν ρ χ (reflT (T θ)) x) jV.cont hq).mono hI
  -- the value at nonnegative times
  have key : ∀ q ∈ chartDom β₁ τmax, 0 ≤ q.2.1.2.2.2 → pinRaw' PF ρ χ F T q.1 q.2 =
      pinFnAt ω ν q.2.1.1 ((st q.2).augUu ν ρ χ (F q.1)) ((st q.2).augUv ν ρ χ (T q.1)) - sigRaw PF ρ χ F T q.1 q.2 := by
    intro q hq h0
    have hβ : βmin ≤ q.2.1.1 := hβ₁.trans hq.1.le
    have c0 := cont q hq
    rw [(refl_pos ν ρ χ (F q.1) (T q.1) (st q.2) h0).2] at c0
    have cw := (hcol _ hβ hq.1 .weak).mono hI
    have ca := (hcol _ hβ hq.1 .amp).mono hI
    unfold pinRaw' sigRaw
    rw [dite_eq_left hβ, dite_eq_left hβ]
    obtain ⟨S, hS⟩ : ∃ S, S = PF.five q.2.1.1 hβ := ⟨_, rfl⟩
    obtain ⟨qw, hqw⟩ : ∃ qw, qw = (st q.2).modeQ PF ρ χ (F q.1) (T q.1) hβ .weak := ⟨_, rfl⟩
    obtain ⟨qa, hqa⟩ : ∃ qa, qa = (st q.2).modeQ PF ρ χ (F q.1) (T q.1) hβ .amp := ⟨_, rfl⟩
    have eu : (st q.2).remRu PF ρ χ (F q.1) (T q.1) hβ = fun x =>
        (fun x => (st q.2).augUu ν ρ χ (F q.1) x + (-qw) * S.phiU .weak x) x + (-qa) * S.phiU .amp x := by
      funext x; unfold ChartState.remRu; rw [← hqw, ← hqa, hS]; show _ = _; ring_nf; rfl
    have ev : (st q.2).remRv PF ρ χ (F q.1) (T q.1) hβ = fun x =>
        (fun x => (st q.2).augUv ν ρ χ (T q.1) x + (-qw) * S.phiV .weak x) x + (-qa) * S.phiV .amp x := by
      funext x; unfold ChartState.remRv; rw [← hqw, ← hqa, hS]; show _ = _; ring_nf; rfl
    rw [← hS] at cw ca
    have h1 := hpin _ hq.1 (-qa) (fun x => (st q.2).augUu ν ρ χ (F q.1) x + (-qw) * S.phiU .weak x) (S.phiU .amp)
      (fun x => (st q.2).augUv ν ρ χ (T q.1) x + (-qw) * S.phiV .weak x) (S.phiV .amp)
      (c0.add (continuousOn_const.mul cw)) ca
    have h2 := hpin _ hq.1 (-qw) ((st q.2).augUu ν ρ χ (F q.1)) (S.phiU .weak) ((st q.2).augUv ν ρ χ (T q.1))
      (S.phiV .weak) c0 cw
    rw [eu, ev]
    refine h1.trans ?_
    rw [h2, ← VIIB.pinCoeff_eq_pinFnAt, ← VIIB.pinCoeff_eq_pinFnAt]
    have es : S.sigmaFn ((st q.2).augUu ν ρ χ (F q.1)) ((st q.2).augUv ν ρ χ (T q.1)) =
        S.pinCoeff .weak * qw + S.pinCoeff .amp * qa := by rw [hS, hqw, hqa]; rfl
    rw [← hS, es]; ring
  intro q hq
  have hβ : βmin ≤ q.2.1.1 := hβ₁.trans hq.1.le
  have hs := reflOf_sig (PF := PF) hβ₁ jU lU jV lV q hq
  unfold pinRE
  rw [← hs]
  unfold reflOf
  split_ifs with h0
  · obtain ⟨e1, e2⟩ := refl_pos ν ρ χ (F q.1) (T q.1) (st q.2) h0
    rw [key q hq h0, e1, e2]
  · have h0' : q.2.1.2.2.2 ≤ 0 := le_of_lt (not_le.mp h0)
    have kz : pinRaw' PF ρ χ F T q.1 (pZero q.2) = pinFnAt ω ν q.2.1.1 ((st (pZero q.2)).augUu ν ρ χ (F q.1))
        ((st (pZero q.2)).augUv ν ρ χ (T q.1)) - sigRaw PF ρ χ F T q.1 (pZero q.2) := by
      have h := key (q.1, pZero q.2) (pZero_mem hq) le_rfl
      dsimp only at h
      rw [show (pZero q.2).1.1 = q.2.1.1 from rfl] at h
      exact h
    have kn : pinRaw' PF ρ χ F T q.1 (pNeg q.2) = pinFnAt ω ν q.2.1.1 ((st (pNeg q.2)).augUu ν ρ χ (F q.1))
        ((st (pNeg q.2)).augUv ν ρ χ (T q.1)) - sigRaw PF ρ χ F T q.1 (pNeg q.2) := by
      have h := key (q.1, pNeg q.2) (pNeg_mem hq) (by show 0 ≤ -q.2.1.2.2.2; linarith)
      dsimp only at h
      rw [show (pNeg q.2).1.1 = q.2.1.1 from rfl] at h
      exact h
    have c1 := cont q hq
    have cz : ContinuousOn ((st (pZero q.2)).augUv ν ρ χ (reflT (T q.1))) (Icc (1 / 2) 2) :=
      cont (q.1, pZero q.2) (pZero_mem hq)
    have cn : ContinuousOn ((st (pNeg q.2)).augUv ν ρ χ (reflT (T q.1))) (Icc (1 / 2) 2) :=
      cont (q.1, pNeg q.2) (pNeg_mem hq)
    rw [(refl_pos ν ρ χ (F q.1) (T q.1) (st (pZero q.2)) le_rfl).2] at cz
    rw [(refl_pos ν ρ χ (F q.1) (T q.1) (st (pNeg q.2)) (by show 0 ≤ -q.2.1.2.2.2; linarith)).2] at cn
    have k1 := hpin _ hq.1 1 ((st q.2).augUu ν ρ χ (reflT (F q.1))) ((st (pNeg q.2)).augUu ν ρ χ (F q.1)) _ _ c1 cn
    have k2 := hpin _ hq.1 1 ((st (pZero q.2)).augUu ν ρ χ (F q.1)) ((st (pZero q.2)).augUu ν ρ χ (F q.1)) _ _ cz cz
    have e1 := funext fun x => (refl_neg ν ρ χ (F q.1) (T q.1) q.2 h0' x).1
    have e2 := funext fun x => (refl_neg ν ρ χ (F q.1) (T q.1) q.2 h0' x).2
    rw [e1, e2, k2] at k1
    rw [kz, kn]
    linarith

end ThermoBlowup.ChartC1
