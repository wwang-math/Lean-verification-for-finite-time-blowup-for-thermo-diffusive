import ThermoBlowup.ChartPhase
import ThermoBlowup.ExactProjected

/-!
# The constraint functional on the chart

* `psiFn_beta`, `sigmaFn_beta`: the rows `ψ_{i,β}(u, v)`, `σ_β(u, v)` as functions of `β` for a fixed pair;
* `sigmaE`, `pinRE`: `σ_β(U)` and `ℓ_β(R)` for a parametric field on the chart, `C¹` in the chart variables;
* `sigma_line`: the derivative of `σ_β(U)` in a direction `v`: `(v_β/β)·σ̇(U) + σ(∂_vU)`.
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- Square integrable with respect to every Gaussian weight. -/
def InL2 (u : ℝ → ℝ) : Prop := ∀ b : ℝ, 0 < b → MemLp (fun x => ((u x : ℝ) : ℂ)) 2 (ouMeasure b)

lemma InL2.add_mul {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) (c : ℝ) : InL2 fun x => u x + c * v x :=
  fun b hb => memLp_add_mul c (hu b hb) (hv b hb)

lemma InL2.add {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) : InL2 fun x => u x + v x :=
  fun b hb => by simpa using hu.add_mul hv 1 b hb

lemma InL2.sub {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) : InL2 fun x => u x - v x :=
  fun b hb => by simpa [sub_eq_add_neg] using hu.add_mul hv (-1) b hb

lemma InL2.zero : InL2 fun _ => 0 := fun b _ => by simp

lemma InL2.const_mul {u : ℝ → ℝ} (hu : InL2 u) (c : ℝ) : InL2 fun x => c * u x :=
  fun b hb => by simpa using InL2.zero.add_mul hu c b hb

lemma InL2.congr {u v : ℝ → ℝ} (hu : InL2 u) (h : ∀ x, 0 < x → v x = u x) : InL2 v := fun b hb =>
  (hu b hb).ae_eq (by filter_upwards [ae_pos_ouMeasure b] with x hx; rw [h x hx])

lemma InL2.of_poly {u : ℝ → ℝ} (h : ContinuousOn u (Ici 0)) {C : ℝ} {k : ℕ}
    (hC : ∀ x, 0 < x → |u x| ≤ C * (1 + x) ^ k) : InL2 u := fun _ hb =>
  memLp_complex (memLp_of_poly_growth hb (aestronglyMeasurable_ouMeasure_of_continuousOn h) hC)

lemma InL2.of_classical {u u₁ u₂ : ℝ → ℝ} (h : ClassicalNeumann u u₁ u₂) : InL2 u :=
  fun _ hb => memLp_complex (h.memLp0 hb)

section Lin

variable {ν β a : ℝ} {ω : ℝ → ℝ} {D : ProfileCoupledData ν β a}

lemma psiFn_eq (S : FiveModeData ν β a ω D) (i : ModeIdx) (u v : ℝ → ℝ) :
    S.psiFn i u v = (S.psi i (toX2 a u v)).re := rfl

/-- The rows are linear. -/
lemma psiFn_lin (S : FiveModeData ν β a ω D) (i : ModeIdx) {u v u' v' : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v)
    (hu' : InL2 u') (hv' : InL2 v') (c : ℝ) :
    S.psiFn i (fun x => u x + c * u' x) (fun x => v x + c * v' x) = S.psiFn i u v + c * S.psiFn i u' v' := by
  have ha := D.ha
  rw [psiFn_eq, toX2_add_smul c (hu a ha) (hv a ha) (hu' a ha) (hv' a ha), map_add, map_smul, Complex.add_re,
    smul_eq_mul, Complex.re_ofReal_mul]
  rfl

/-- The constraint functional is linear. -/
lemma sigmaFn_lin (S : FiveModeData ν β a ω D) {u v u' v' : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v)
    (hu' : InL2 u') (hv' : InL2 v') (c : ℝ) :
    S.sigmaFn (fun x => u x + c * u' x) (fun x => v x + c * v' x) = S.sigmaFn u v + c * S.sigmaFn u' v' := by
  unfold FiveModeData.sigmaFn
  rw [psiFn_lin S _ hu hv hu' hv', psiFn_lin S _ hu hv hu' hv']
  ring

lemma psiFn_congr_pos (S : FiveModeData ν β a ω D) (i : ModeIdx) {u v u' v' : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → u x = u' x) (h2 : ∀ x, 0 < x → v x = v' x) : S.psiFn i u v = S.psiFn i u' v' := by
  rw [psiFn_eq, psiFn_eq, toX2_congr_pos h1 h2]

lemma sigmaFn_congr_pos (S : FiveModeData ν β a ω D) {u v u' v' : ℝ → ℝ}
    (h1 : ∀ x, 0 < x → u x = u' x) (h2 : ∀ x, 0 < x → v x = v' x) : S.sigmaFn u v = S.sigmaFn u' v' := by
  unfold FiveModeData.sigmaFn
  rw [psiFn_congr_pos S _ h1 h2, psiFn_congr_pos S _ h1 h2]

end Lin

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}
  {Θ : Type} [TopologicalSpace Θ] [FirstCountableTopology Θ]

/-! ### The rows as functions of `β` -/

/-- The moving functional on the fixed space is the row `ψ_{i,β}`. -/
lemma Psi_eq (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) (i : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (hb : G.βs < β₀) : ∀ᶠ β in 𝓝 β₀, ∀ hβ : βmin ≤ β, ∀ {u v : ℝ → ℝ}, InL2 u → InL2 v →
      (G.Ψ i β₀ h₀ β (toX2 (refA ν β₀) u v)).re = (PF.five β hβ).psiFn i u v := by
  filter_upwards [G.Ψ_rep i β₀ h₀ hb] with β q hβ u v hu hv
  have a1 := (PF.coupled β₀ h₀).ha
  have a2 := (PF.coupled β hβ).ha
  rw [q hβ _ _ (sameFn_toX2 (hu _ a1) (hv _ a1) (hu _ a2) (hv _ a2)), hg, Complex.ofReal_one, inv_one, one_mul]
  rfl

/-- **The rows `ψ_{i,β}(u, v)` are differentiable in `β`** for a fixed pair `(u, v)`. -/
lemma psiFn_beta (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) (i : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (hb : G.βs < β₀) {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) :
    HasDerivAt (fun β => if h : βmin ≤ β then (PF.five β h).psiFn i u v else 0)
      (deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re β₀ := by
  have h1 := hasDerivAt_clm_apply (G.hasDerivAt_Ψ i h₀ hb) (hasDerivAt_const β₀ (toX2 (refA ν β₀) u v))
  rw [map_zero, add_zero] at h1
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt β₀ h1
  refine HasDerivAt.congr_of_eventuallyEq h2 ?_
  filter_upwards [Psi_eq G hg i h₀ hb, Ioi_mem_nhds hb] with β q hβ
  have hm : βmin ≤ β := G.hβs.trans (le_of_lt hβ)
  rw [dite_eq_left hm]
  exact (q hm hu hv).symm

lemma psiDotFn_eq (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) (i : ModeIdx) {β₀ : ℝ} (h₀ : βmin ≤ β₀)
    (hb : G.βs < β₀) {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) :
    psiDotFn PF β₀ i u v = β₀ * (deriv (G.Ψ i β₀ h₀) β₀ (toX2 (refA ν β₀) u v)).re := by
  unfold psiDotFn refDot
  rw [(psiFn_beta G hg i h₀ hb hu hv).deriv]

/-- The pin coefficient `c_i(β)`, extended by zero. -/
noncomputable def cE (PF : ProfileFamily ν ω βmin) (i : ModeIdx) (β : ℝ) : ℝ :=
  if hβ : βmin ≤ β then (PF.five β hβ).pinCoeff i else 0

/-- **`σ̇(u, v) = Σ (ċ_iψ_i + c_iψ̇_i)(u, v)`.** -/
lemma sigmaDotFn_eq (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {β₀ : ℝ} (h₀ : βmin ≤ β₀) (hb : G.βs < β₀)
    (hc : ∀ i, DifferentiableAt ℝ (cE PF i) β₀) {u v : ℝ → ℝ} (hu : InL2 u) (hv : InL2 v) :
    sigmaDotFn PF β₀ u v =
      β₀ * deriv (cE PF .weak) β₀ * (PF.five β₀ h₀).psiFn .weak u v +
        (PF.five β₀ h₀).pinCoeff .weak * psiDotFn PF β₀ .weak u v +
      (β₀ * deriv (cE PF .amp) β₀ * (PF.five β₀ h₀).psiFn .amp u v +
        (PF.five β₀ h₀).pinCoeff .amp * psiDotFn PF β₀ .amp u v) := by
  have h1 := ((hc .weak).hasDerivAt.mul (psiFn_beta G hg .weak h₀ hb hu hv)).add
    ((hc .amp).hasDerivAt.mul (psiFn_beta G hg .amp h₀ hb hu hv))
  have h2 : (fun β => if h : βmin ≤ β then (PF.five β h).sigmaFn u v else 0) =
      cE PF .weak * (fun β => if h : βmin ≤ β then (PF.five β h).psiFn .weak u v else 0) +
        cE PF .amp * fun β => if h : βmin ≤ β then (PF.five β h).psiFn .amp u v else 0 := by
    funext β
    simp only [Pi.add_apply, Pi.mul_apply]
    unfold cE
    split_ifs with h
    · rfl
    · ring
  unfold sigmaDotFn
  rw [psiDotFn_eq G hg _ h₀ hb hu hv, psiDotFn_eq G hg _ h₀ hb hu hv]
  unfold refDot
  rw [h2, h1.deriv]
  have e1 : ∀ i, cE PF i β₀ = (PF.five β₀ h₀).pinCoeff i := fun i => by unfold cE; rw [dite_eq_left h₀]
  simp only [dite_eq_left h₀, e1]
  ring

/-! ### The functionals on the chart -/

/-- `q_i = ψ_{i,β}(U)` on the chart, extended by zero. -/
noncomputable def modeE (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : Θ → ℝ → ℝ → ℝ) (i : ModeIdx)
    (θ : Θ) (p : PV) : ℝ :=
  if hβ : βmin ≤ p.1.1 then (st p).modeQ PF ρ χ (F θ) (T θ) hβ i else 0

/-- `σ_β(U)` on the chart, extended by zero. -/
noncomputable def sigmaE (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : Θ → ℝ → ℝ → ℝ)
    (θ : Θ) (p : PV) : ℝ :=
  cE PF .weak p.1.1 * modeE PF ρ χ F T .weak θ p + cE PF .amp p.1.1 * modeE PF ρ χ F T .amp θ p

/-- `ℓ_β(R) = ℓ_β(U) − σ_β(U)` on the chart. -/
noncomputable def pinRE (PF : ProfileFamily ν ω βmin) (ρ : ℕ) (χ : ℝ → ℝ) (F T : Θ → ℝ → ℝ → ℝ)
    (θ : Θ) (p : PV) : ℝ :=
  pinFnAt ω ν p.1.1 ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) - sigmaE PF ρ χ F T θ p

lemma sigmaE_eq {ρ : ℕ} {χ : ℝ → ℝ} {F T : Θ → ℝ → ℝ → ℝ} {θ : Θ} {p : PV} (hβ : βmin ≤ p.1.1) :
    sigmaE PF ρ χ F T θ p =
      (PF.five p.1.1 hβ).sigmaFn ((st p).augUu ν ρ χ (F θ)) ((st p).augUv ν ρ χ (T θ)) := by
  unfold sigmaE cE modeE
  simp only [dite_eq_left hβ]
  rfl

/-- **The derivative of `q_i` in a direction `v`**: `v_β(∂_βψ_{i,β})(U) + ψ_{i,β}(∂_vU)`. -/
theorem mode_line (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} {χ : ℝ → ℝ} {F T : Θ → ℝ → ℝ → ℝ}
    {Ω : Set (Θ × PV)} (hs : SecOpen Ω) (hΩ : ∀ q ∈ Ω, G.βs < q.2.1.1) {Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ}
    (jU : XC1 Ω (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu)
    (lU : LocPoly Ω (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu)
    (jV : XC1 Ω (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv)
    (lV : LocPoly Ω (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv) (i : ModeIdx) :
    ∀ q ∈ Ω, ∀ hβ : βmin ≤ q.2.1.1, ∀ v : PV,
      HasDerivAt (fun t : ℝ => modeE PF ρ χ F T i q.1 (q.2 + t • v))
        (v.1.1 * (deriv (G.Ψ i q.2.1.1 hβ) q.2.1.1 (toX2 (refA ν q.2.1.1) ((st q.2).augUu ν ρ χ (F q.1))
          ((st q.2).augUv ν ρ χ (T q.1)))).re +
          (PF.five q.2.1.1 hβ).psiFn i (fun x => Uu q.1 q.2 x v) (fun x => Uv q.1 q.2 x v)) 0 := by
  intro q hq hβ v
  have hb := hΩ q hq
  have ha := (PF.coupled q.2.1.1 hβ).ha
  obtain ⟨D, hD, eD⟩ := toX2_C1 hs jU lU jV lV ha
  have l1 : HasDerivAt (fun t : ℝ => q.2 + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q.2
  have e0 : q.2 + (0 : ℝ) • v = q.2 := by rw [zero_smul, add_zero]
  -- the field and the row along the line
  have l2 : HasDerivAt (fun t : ℝ => toX2 (refA ν q.2.1.1) ((st (q.2 + t • v)).augUu ν ρ χ (F q.1))
      ((st (q.2 + t • v)).augUv ν ρ χ (T q.1))) (D q.1 q.2 v) 0 := by
    have h := hD.der q hq
    have h' : HasFDerivAt (fun p => toX2 (refA ν q.2.1.1) ((st p).augUu ν ρ χ (F q.1)) ((st p).augUv ν ρ χ (T q.1)))
        (D q.1 q.2) (q.2 + (0 : ℝ) • v) := by rw [e0]; exact h
    exact h'.comp_hasDerivAt (f := fun t : ℝ => q.2 + t • v) (0 : ℝ) l1
  have l3 : HasDerivAt (fun t : ℝ => G.Ψ i q.2.1.1 hβ (q.2.1.1 + t * v.1.1))
      (v.1.1 • deriv (G.Ψ i q.2.1.1 hβ) q.2.1.1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => q.2.1.1 + t * v.1.1) v.1.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1.1).const_add q.2.1.1
    have h2 : HasDerivAt (G.Ψ i q.2.1.1 hβ) (deriv (G.Ψ i q.2.1.1 hβ) q.2.1.1) (q.2.1.1 + 0 * v.1.1) := by
      rw [zero_mul, add_zero]; exact G.hasDerivAt_Ψ i hβ hb
    exact HasDerivAt.scomp (h := fun t : ℝ => q.2.1.1 + t * v.1.1) (0 : ℝ) h2 h1
  have l4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_clm_apply l3 l2)
  have hev : (fun t : ℝ => modeE PF ρ χ F T i q.1 (q.2 + t • v)) =ᶠ[𝓝 0]
      Complex.reCLM ∘ fun t : ℝ => G.Ψ i q.2.1.1 hβ (q.2.1.1 + t * v.1.1)
        (toX2 (refA ν q.2.1.1) ((st (q.2 + t • v)).augUu ν ρ χ (F q.1)) ((st (q.2 + t • v)).augUv ν ρ χ (T q.1))) := by
    have c1 : Tendsto (fun t : ℝ => q.2 + t • v) (𝓝 0) (𝓝 q.2) := by
      have h := l1.continuousAt.tendsto; rwa [e0] at h
    have c2 : Tendsto (fun t : ℝ => q.2.1.1 + t * v.1.1) (𝓝 0) (𝓝 q.2.1.1) := by
      have h : ContinuousAt (fun t : ℝ => q.2.1.1 + t * v.1.1) 0 := by fun_prop
      have h' := h.tendsto; rwa [zero_mul, add_zero] at h'
    filter_upwards [c1.eventually (hs q hq), c2.eventually (Psi_eq G hg i hβ hb), c2.eventually (Ioi_mem_nhds hb)]
      with t h1 h2 h3
    have hm : βmin ≤ (q.2 + t • v).1.1 := G.hβs.trans (le_of_lt h3)
    have i1 : InL2 ((st (q.2 + t • v)).augUu ν ρ χ (F q.1)) := fun b hb => (memLp_of_locPoly jU lU hb h1).1
    have i2 : InL2 ((st (q.2 + t • v)).augUv ν ρ χ (T q.1)) := fun b hb => (memLp_of_locPoly jV lV hb h1).1
    unfold modeE
    rw [dite_eq_left hm]
    exact (h2 hm i1 i2).symm
  refine (l4.congr_of_eventuallyEq hev).congr_deriv ?_
  have h5 := (Psi_eq G hg i hβ hb).self_of_nhds hβ (u := fun x => Uu q.1 q.2 x v) (v := fun x => Uv q.1 q.2 x v)
    (fun b hb => (memLp_of_locPoly jU lU hb hq).2 v) (fun b hb => (memLp_of_locPoly jV lV hb hq).2 v)
  rw [eD q hq v, e0]
  simp only [zero_mul, add_zero, Complex.reCLM_apply, Complex.add_re, smul_apply]
  rw [h5]
  congr 1
  rw [Complex.real_smul, Complex.re_ofReal_mul]

/-- **The derivative of `σ_β(U)` in a direction `v`**: `(v_β/β)σ̇(U) + σ_β(∂_vU)`. -/
theorem sigma_line (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} {χ : ℝ → ℝ} {F T : Θ → ℝ → ℝ → ℝ}
    {Ω : Set (Θ × PV)} (hs : SecOpen Ω) (hΩ : ∀ q ∈ Ω, G.βs < q.2.1.1)
    (hc : ∀ q ∈ Ω, ∀ i, DifferentiableAt ℝ (cE PF i) q.2.1.1) {Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ}
    (jU : XC1 Ω (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu)
    (lU : LocPoly Ω (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu)
    (jV : XC1 Ω (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv)
    (lV : LocPoly Ω (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv) :
    ∀ q ∈ Ω, ∀ hβ : βmin ≤ q.2.1.1, 0 < q.2.1.1 → ∀ (v : PV) (e : ℝ), v.1.1 = q.2.1.1 * e →
      HasDerivAt (fun t : ℝ => sigmaE PF ρ χ F T q.1 (q.2 + t • v))
        (e * sigmaDotFn PF q.2.1.1 ((st q.2).augUu ν ρ χ (F q.1)) ((st q.2).augUv ν ρ χ (T q.1)) +
          (PF.five q.2.1.1 hβ).sigmaFn (fun x => Uu q.1 q.2 x v) (fun x => Uv q.1 q.2 x v)) 0 := by
  intro q hq hβ hβ0 v e hv
  have hb := hΩ q hq
  have i1 : InL2 ((st q.2).augUu ν ρ χ (F q.1)) := fun b hb => (memLp_of_locPoly jU lU hb hq).1
  have i2 : InL2 ((st q.2).augUv ν ρ χ (T q.1)) := fun b hb => (memLp_of_locPoly jV lV hb hq).1
  have e0 : q.2 + (0 : ℝ) • v = q.2 := by rw [zero_smul, add_zero]
  have dc : ∀ i, HasDerivAt (fun t : ℝ => cE PF i (q.2 + t • v).1.1) (deriv (cE PF i) q.2.1.1 * v.1.1) 0 := by
    intro i
    have h1 : HasDerivAt (fun t : ℝ => q.2.1.1 + t * v.1.1) v.1.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1.1).const_add q.2.1.1
    have h2 : HasDerivAt (cE PF i) (deriv (cE PF i) q.2.1.1) (q.2.1.1 + 0 * v.1.1) := by
      rw [zero_mul, add_zero]; exact (hc q hq i).hasDerivAt
    exact HasDerivAt.comp (h₂ := cE PF i) (h := fun t : ℝ => q.2.1.1 + t * v.1.1) 0 h2 h1
  have dq := fun i => mode_line G hg hs hΩ jU lU jV lV i q hq hβ v
  refine (((dc .weak).mul (dq .weak)).add ((dc .amp).mul (dq .amp))).congr_deriv ?_
  rw [e0, sigmaDotFn_eq G hg hβ hb (hc q hq) i1 i2, psiDotFn_eq G hg _ hβ hb i1 i2, psiDotFn_eq G hg _ hβ hb i1 i2, hv]
  have e1 : ∀ i, cE PF i q.2.1.1 = (PF.five q.2.1.1 hβ).pinCoeff i := fun i => by unfold cE; rw [dite_eq_left hβ]
  have e2 : ∀ i, modeE PF ρ χ F T i q.1 q.2 = (PF.five q.2.1.1 hβ).psiFn i ((st q.2).augUu ν ρ χ (F q.1))
      ((st q.2).augUv ν ρ χ (T q.1)) := fun i => by unfold modeE; rw [dite_eq_left hβ]; rfl
  unfold FiveModeData.sigmaFn
  rw [e1, e1, e2, e2]
  ring

/-- **`σ_β(U)` and `ℓ_β(R)` are `C¹` in the chart variables**, continuously in the parameter. -/
theorem sigma_pin_C1 (h : IsNamed PF lam) (G : SmoothModes PF lam) (hg : ∀ i β, G.g i β = 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ β₂, β₁ ≤ β₂ → G.βs ≤ β₂ →
      (∀ β, β₂ < β → ∀ i, DifferentiableAt ℝ (cE PF i) β) ∧
      ∀ {Θ : Type} [TopologicalSpace Θ] [FirstCountableTopology Θ]
      {τmax : Θ → EReal} {F Ft Fx T Tt Tx : Θ → ℝ → ℝ → ℝ}, FlowC1 τmax F Ft Fx → FlowC1 τmax T Tt Tx →
      ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ → ∃ s' l' : Θ → PV → PV →L[ℝ] ℝ,
        SC1 (chartDom β₂ τmax) (sigmaE PF ρ χ F T) s' ∧ SC1 (chartDom β₂ τmax) (pinRE PF ρ χ F T) l' := by
  have hν : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨PF.hν1, PF.hν2.le⟩
  obtain ⟨β₁, hβ₁, h1⟩ := mode_C1 G hg hρ
  obtain ⟨β₃, hβ₃, h3⟩ := pinCoeff_C1 h G hg
  obtain ⟨β₄, hβ₄, h4⟩ := pinU_C1 PF.hwPin hν hρ
  refine ⟨max β₁ (max β₃ β₄), lt_of_lt_of_le hβ₁ (le_max_left _ _), fun β₂ hb hbs => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨b1, b3, b4⟩ := hb
  have hc : ∀ i, ContDiffOn ℝ 1 (cE PF i) (Ioi β₂) := fun i => h3 β₂ b3 hbs i
  refine ⟨fun β hβ i => ((hc i).contDiffAt (Ioi_mem_nhds hβ)).differentiableAt one_ne_zero, ?_⟩
  intro Θ _ _ τmax F Ft Fx T Tt Tx hF hT R χ hχ
  choose fm hfm using fun i => h1 β₂ b1 hbs hF hT hχ i
  obtain ⟨fp, hfp⟩ := h4 hF hT hχ
  have hV : IsOpen {p : PV | β₂ < p.1.1} := isOpen_lt continuous_const (by fun_prop)
  have hcp : ∀ i, ContDiffOn ℝ 1 (fun p : PV => cE PF i p.1.1) {p : PV | β₂ < p.1.1} := fun i =>
    (hc i).comp cd_β.contDiffOn fun p hp => hp
  have hcS := fun i => SC1.of_contDiffOn (Θ := Θ) (Ω := chartDom β₂ τmax) hV (hcp i) fun q hq => hq.1
  have hσ := ((hcS .weak).mul (hfm .weak)).add ((hcS .amp).mul (hfm .amp))
  exact ⟨_, _, hσ, (hfp.mono (chartDom_mono b4 τmax)).sub hσ⟩

end ThermoBlowup.ChartC1
