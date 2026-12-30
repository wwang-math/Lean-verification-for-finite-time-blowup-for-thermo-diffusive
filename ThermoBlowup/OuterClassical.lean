/-
# Classical eigenfunctions and the outer boundedness argument (Lemma `outerrowsv4:C1`)

* **The thermal operator acts classically**: for `u ∈ D(A₁)` with `A₁u = g` a.e., `g` continuous on
  `[0, ∞)`, the flux is `m(x)ŷ'(x) = ∫_0^x mg` and `ŷ'' = axŷ' + g` on `(0, ∞)`. In particular the
  thermal component of an eigenvector of the coupled operator `𝓛` (with continuous coupling
  coefficients) is a classical solution of `v'' - axv' = λv - γu - ρv`.
* **Boundedness of outer eigenfunctions** (the comparison step of Lemma `outerrowsv4:C1`): a real
  classical solution of a cooperative `2 × 2` system on `[R, ∞)` for which the constant vector
  `(1, 1)` is a strict supersolution (positive row sums) and `(g, g)` a supersolution, and which is
  `o(g)` along a sequence `Rₙ → ∞`, is bounded by its values at `R`. The comparison is applied to
  the absolute values directly (`coop_comparison`), which is the role of the Kato inequalities in
  the paper for real solutions.
-/
import ThermoBlowup.HermiteIdent
import ThermoBlowup.CoopComparison

open Real MeasureTheory Set Filter Topology

namespace ThermoBlowup

/-! ### The thermal operator on classical functions -/

section Thermal

variable {a : ℝ}

/-- **The thermal flux for `A₁u = g`**: `m(x)ŷ'(x) = ∫_0^x mg`. -/
theorem ouGen_flux_of_ae (ha : 0 < a) (u : ouDomain ha) {g : ℝ → ℂ}
    (hae : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : 0 ≤ x) :
    (ouW a x : ℂ) * ouRepD ha u x = ∫ t in (0 : ℝ)..x, (ouW a t : ℂ) * g t := by
  obtain ⟨-, -, -, hflux⟩ := ouRep_domain ha u
  rw [hflux x hx, ← setIntegral_ouMeasure_Ioc hx]
  exact integral_congr_ae (ae_restrict_of_ae hae)

/-- **The thermal operator acts classically**: if `A₁u = g` a.e. with `g` continuous on `[0, ∞)`,
then `ŷ'' = axŷ' + g` on `(0, ∞)`. -/
theorem ouGen_classical (ha : 0 < a) (u : ouDomain ha) {g : ℝ → ℂ} (hg : ContinuousOn g (Ici 0))
    (hae : (ouGen ha u : ℝ → ℂ) =ᵐ[ouMeasure a] g) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha u) (((a * x : ℝ) : ℂ) * ouRepD ha u x + g x) x := by
  have hgc : ContinuousOn (fun t => (ouW a t : ℂ) * g t) (Ici 0) :=
    ((Complex.continuous_ofReal.comp (continuous_ouW a)).continuousOn).mul hg
  have hΦ := intervalIntegral.integral_hasDerivAt_right
    ((hgc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx.le)
    ((hgc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hgc.continuousAt (Ici_mem_nhds hx))
  have hW := (hasDerivAt_ouW_inv a x).ofReal_comp
  have hprod := hW.fun_mul hΦ
  have heq : ouRepD ha u =ᶠ[𝓝 x] fun t => (((ouW a t)⁻¹ : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..t, (ouW a s : ℂ) * g s := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    rw [← ouGen_flux_of_ae ha u hae (le_of_lt ht), Complex.ofReal_inv, ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ouW_pos a t).ne'), one_mul]
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [← ouGen_flux_of_ae ha u hae hx.le]
  have hw : (ouW a x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ouW_pos a x).ne'
  push_cast
  field_simp

/-- **The thermal component of an eigenvector of `𝓛` is classical**: if `𝓛(u, v) = λ(u, v)` and
the coupling coefficients `γ, ρ` are continuous, the representative `v̂` satisfies
`v̂'' = axv̂' + λv̂ - γû - ρv̂` on `(0, ∞)`. -/
theorem coupled_thermal_classical (ha : 0 < a) {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1)
    (Vm β γ ρ : Mult) (hγc : Continuous γ.f) (hρc : Continuous ρ.f)
    (w : (ouDomain ha).prod (ouDomain ha)) {lam : ℂ}
    (hw : coupledOp ha hν1 hν2 Vm β γ ρ w =
      lam • (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a))) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2)
      (((a * x : ℝ) : ℂ) * ouRepD ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x +
        (lam * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x -
          (γ.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).1 x -
          (ρ.f x : ℂ) * ouRep ha (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)).2 x)) x := by
  set W := (w : Lp ℂ 2 (ouMeasure a) × Lp ℂ 2 (ouMeasure a)) with hW
  set v : ouDomain ha := ⟨W.2, (Submodule.mem_prod.mp w.2).2⟩ with hv
  have h2 := congrArg Prod.snd hw
  simp only [coupledOp, blockOp, Prod.snd_add, couplingOp_apply, Prod.smul_snd] at h2
  have hgen : ouGen ha v = lam • W.2 - γ.op W.1 - ρ.op W.2 := by
    rw [← h2]; abel
  have hf1 := mem_formDomain_of_ouDomain ha ⟨W.1, (Submodule.mem_prod.mp w.2).1⟩
  have hf2 := mem_formDomain_of_ouDomain ha v
  have hae : (ouGen ha v : ℝ → ℂ) =ᵐ[ouMeasure a] fun t => lam * ouRep ha W.2 t -
      (γ.f t : ℂ) * ouRep ha W.1 t - (ρ.f t : ℂ) * ouRep ha W.2 t := by
    rw [hgen]
    filter_upwards [Lp.coeFn_sub (lam • W.2 - γ.op W.1) (ρ.op W.2),
      Lp.coeFn_sub (lam • W.2) (γ.op W.1), Lp.coeFn_smul lam W.2, γ.op_ae W.1, ρ.op_ae W.2,
      (ouRep_spec ha hf1).2.1, (ouRep_spec ha hf2).2.1] with t h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, h6, h7]
  have hg : ContinuousOn (fun t => lam * ouRep ha W.2 t - (γ.f t : ℂ) * ouRep ha W.1 t -
      (ρ.f t : ℂ) * ouRep ha W.2 t) (Ici 0) := by
    have c1 := (ouRep_spec ha hf1).1
    have c2 := (ouRep_spec ha hf2).1
    exact ((continuousOn_const.mul c2).sub
      ((Complex.continuous_ofReal.comp hγc).continuousOn.mul c1)).sub
      ((Complex.continuous_ofReal.comp hρc).continuousOn.mul c2)
  exact ouGen_classical ha v hg hae hx

end Thermal

/-! ### Boundedness of the outer eigenfunctions -/

section Outer

/-- **Lemma `outerrowsv4:C1`, boundedness on `[R, ∞)`**: let `(y₁, y₂)` be a real classical
solution of the cooperative system `yᵢ'' + bᵢyᵢ' - cᵢyᵢ + eᵢyⱼ = 0` on `(R, ∞)` with `|eᵢ| ≤ dᵢ`,
for which `(1, 1)` is a strict supersolution (`dᵢ < cᵢ`: positive row sums) and `(g, g)` is a
supersolution (`g'' + bᵢg' - cᵢg + dᵢg ≤ 0`, `g > 0`). If `|y₁(R)|, |y₂(R)| ≤ A` and
`(|y₁| + |y₂|)/g → 0` along a sequence `Rₙ → ∞`, then `|y₁|, |y₂| ≤ A` on `[R, ∞)`. -/
theorem outer_bounded {R A : ℝ} {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ g : ℝ → ℝ} {U : Set ℝ}
    (hA : 0 ≤ A) (hU : IsOpen U) (hRU : Ici R ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x) (hy₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x) (hy₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₂) x)
    (hg : ∀ x ∈ U, DifferentiableAt ℝ g x) (hg' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv g) x)
    (heq₁ : ∀ x ∈ Ioi R, deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = 0)
    (heq₂ : ∀ x ∈ Ioi R, deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = 0)
    (he₁ : ∀ x ∈ Ioi R, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioi R, |e₂ x| ≤ d₂ x)
    (hrow₁ : ∀ x ∈ Ioi R, d₁ x < c₁ x) (hrow₂ : ∀ x ∈ Ioi R, d₂ x < c₂ x)
    (hgpos : ∀ x ∈ Ici R, 0 < g x)
    (hG₁ : ∀ x ∈ Ioi R, deriv (deriv g) x + b₁ x * deriv g x - c₁ x * g x + d₁ x * g x ≤ 0)
    (hG₂ : ∀ x ∈ Ioi R, deriv (deriv g) x + b₂ x * deriv g x - c₂ x * g x + d₂ x * g x ≤ 0)
    (hR₁ : |y₁ R| ≤ A) (hR₂ : |y₂ R| ≤ A) {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop)
    (hlim : Tendsto (fun n => (|y₁ (Rn n)| + |y₂ (Rn n)|) / g (Rn n)) atTop (𝓝 0)) :
    ∀ x, R ≤ x → |y₁ x| ≤ A ∧ |y₂ x| ≤ A := by
  intro x hx
  -- for every `ε > 0`, `|yᵢ(x)| ≤ A + εg(x)`
  have key : ∀ ε : ℝ, 0 < ε → |y₁ x| ≤ A + ε * g x ∧ |y₂ x| ≤ A + ε * g x := by
    intro ε hε
    obtain ⟨n, hn1, hn2⟩ := ((hRn.eventually (eventually_ge_atTop (x + 1))).and
      (hlim.eventually (gt_mem_nhds hε))).exists
    set T := Rn n with hT
    have hxT : x ≤ T := by linarith
    have hRT : R ≤ T := hx.trans hxT
    have hgT := hgpos T hRT
    have hsmall : |y₁ T| + |y₂ T| < ε * g T := by
      rwa [div_lt_iff₀ hgT] at hn2
    have hsub : Icc R T ⊆ U := fun t ht => hRU ht.1
    have hIoo : ∀ t ∈ Ioo R T, t ∈ Ioi R := fun t ht => ht.1
    have hB : ∀ t ∈ U, DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) t :=
      fun t _ => differentiableAt_const _
    have hB' : ∀ t ∈ Ioo R T, DifferentiableAt ℝ (deriv (fun _ : ℝ => (1 : ℝ))) t := by
      intro t _; simp only [deriv_const']; exact differentiableAt_const _
    have hd1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := by funext t; simp
    have hMB₁ : ∀ t ∈ Ioo R T, deriv (deriv (fun _ : ℝ => (1 : ℝ))) t +
        b₁ t * deriv (fun _ : ℝ => (1 : ℝ)) t - c₁ t * 1 + d₁ t * 1 < 0 := by
      intro t ht; rw [hd1]; simp only [deriv_const', mul_zero, add_zero, mul_one]
      linarith [hrow₁ t (hIoo t ht)]
    have hMB₂ : ∀ t ∈ Ioo R T, deriv (deriv (fun _ : ℝ => (1 : ℝ))) t +
        b₂ t * deriv (fun _ : ℝ => (1 : ℝ)) t - c₂ t * 1 + d₂ t * 1 < 0 := by
      intro t ht; rw [hd1]; simp only [deriv_const', mul_zero, add_zero, mul_one]
      linarith [hrow₂ t (hIoo t ht)]
    have hgR := hgpos R (mem_Ici.mpr le_rfl)
    have hc := coop_comparison (R := R) (T := T) (C := A) (ε := ε) (U := U)
      (B₁ := fun _ => 1) (B₂ := fun _ => 1) (G₁ := g) (G₂ := g)
      hA hε.le hU hsub hy₁ (fun t ht => hy₁' t (hIoo t ht)) hy₂ (fun t ht => hy₂' t (hIoo t ht))
      hB hB' hB hB' hg (fun t ht => hg' t (hIoo t ht)) hg (fun t ht => hg' t (hIoo t ht))
      (fun t ht => heq₁ t (hIoo t ht)) (fun t ht => heq₂ t (hIoo t ht))
      (fun t ht => he₁ t (hIoo t ht)) (fun t ht => he₂ t (hIoo t ht))
      (fun _ _ => one_pos) (fun _ _ => one_pos) hMB₁ hMB₂
      (fun t ht => hG₁ t (hIoo t ht)) (fun t ht => hG₂ t (hIoo t ht))
      (by nlinarith [abs_nonneg (y₁ R)]) (by nlinarith [abs_nonneg (y₂ R)])
      (by nlinarith [abs_nonneg (y₁ T), abs_nonneg (y₂ T)])
      (by nlinarith [abs_nonneg (y₁ T), abs_nonneg (y₂ T)]) x ⟨hx, hxT⟩
    simp only [mul_one] at hc
    exact hc
  constructor
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hgpos x hx
    obtain ⟨h1, -⟩ := key (δ / (2 * g x)) (by positivity)
    have : δ / (2 * g x) * g x = δ / 2 := by field_simp
    linarith
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hgpos x hx
    obtain ⟨-, h2⟩ := key (δ / (2 * g x)) (by positivity)
    have : δ / (2 * g x) * g x = δ / 2 := by field_simp
    linarith

end Outer

end ThermoBlowup
