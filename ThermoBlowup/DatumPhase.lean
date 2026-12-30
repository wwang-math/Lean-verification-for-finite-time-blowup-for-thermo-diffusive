import ThermoBlowup.DatumFields
import ThermoBlowup.ExactCentral

/-!
# The phase derivative of the constraint at the initial datum

* `sigma_bound`: `|σ(u, v)| ≤ N(a)P⁻¹‖(u, v)‖_{X²}` for the final family;
* `datum_dil`: `DV₀ = Dz + Dω`, with `‖DV₀‖_{X²} ≤ N(a)√PΔ₀ + P^{−H}` and `‖V₀‖_{X²} ≤ N(a)PΔ₀ + P^{−H}`;
* **`datum_transversality`**: `∂_hG ≥ 1/2` at the datum (paper, proof of Proposition `rc9:chart` (b)).
-/

open Set Filter Topology MeasureTheory
open scoped Real

namespace ThermoBlowup.Datum

open ThermoBlowup.Dyn ThermoBlowup.DynCold ThermoBlowup.ChartC1 ThermoBlowup.Terminal ThermoBlowup.Dyn.Final
open ThermoBlowup.Exact

/-- `N(a)Δ → 0`, `Δ = M₀(a)β^{1−p}`. -/
lemma ev_deltaScale {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) (M₀ N : PosPoly) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ β in atTop, 0 < deltaScale M₀ ρ (refA ν β) β ∧ N.eval (refA ν β) * deltaScale M₀ ρ (refA ν β) β ≤ η := by
  have hρ1 : (1 : ℝ) < ρ := by exact_mod_cast (by omega : 1 < ρ)
  have hp : 0 < pExp ρ - 1 := by linarith [one_lt_pExp hρ1]
  filter_upwards [ev_poly hν (N.mul M₀) hp hη, ev_scales hν] with β hβ ⟨b1, b2, b3, _⟩
  have ha0 : 0 ≤ refA ν β := by linarith
  have e : 1 - pExp ρ = -(pExp ρ - 1) := by ring
  unfold deltaScale
  rw [e]
  refine ⟨mul_pos (M₀.eval_pos ha0) (Real.rpow_pos_of_pos (by linarith) _), ?_⟩
  rw [PosPoly.eval_mul] at hβ
  linarith

/-- **`|σ(u, v)| ≤ N(a)P⁻¹‖(u, v)‖`** for the final family, with the bounds `‖ψ_i‖ ≤ N(a)`, `|c_i| ≤ N(a)/P`. -/
theorem sigma_bound {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) : ∃ N : PosPoly, ∀ᶠ β in atTop, ∀ hβ : Φ.β₁ ≤ β,
    (∀ i ∈ centralModes, ‖(Φ.PF.five β hβ).psi i‖ ≤ N.eval (refA ν β) ∧
      |(Φ.PF.five β hβ).pinCoeff i| ≤ N.eval (refA ν β) / Dyn.refP ν β) ∧
    ∀ u v : ℝ → ℝ, L2a (refA ν β) u → L2a (refA ν β) v →
      |(Φ.PF.five β hβ).sigmaFn u v| ≤ N.eval (refA ν β) / Dyn.refP ν β * x2Norm (refA ν β) u v := by
  obtain ⟨N1, h1⟩ := pinCoeff_central_le Φ
  obtain ⟨C, n, hC, β₁, h2⟩ := central_common Φ.isNamed
  obtain ⟨N2, hN2⟩ := exists_posPoly_ge C n
  obtain ⟨N3, hN3⟩ : ∃ N3 : PosPoly, N3 = N1.add N2 := ⟨_, rfl⟩
  refine ⟨N3.add ((PosPoly.const 2 two_pos).mul (N3.mul N3)), ?_⟩
  filter_upwards [h1, eventually_ge_atTop β₁, ev_scales (hνI Φ)] with β q1 q2 ⟨s1, s2, s3, s4, s5, _⟩ hβ
  have ha0 : 0 ≤ refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨-, -, cb, -⟩ := h2 β hβ q2 _ rfl
  have hN0 : 0 ≤ N3.eval (refA ν β) := N3.eval_nonneg ha0
  have e3 : N3.eval (refA ν β) = N1.eval (refA ν β) + N2.eval (refA ν β) := by rw [hN3, PosPoly.eval_add]
  have n1 := N1.eval_nonneg ha0
  have n2 := N2.eval_nonneg ha0
  have hψ : ∀ i ∈ centralModes, ‖(Φ.PF.five β hβ).psi i‖ ≤ N3.eval (refA ν β) := by
    intro i hi
    have h3 := hN2 (refA ν β) ha0
    simp only [centralModes, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact cb.psi_le.trans (by linarith)
    · exact cb.psi_le'.trans (by linarith)
  have hc : ∀ i ∈ centralModes, |(Φ.PF.five β hβ).pinCoeff i| ≤ N3.eval (refA ν β) / Dyn.refP ν β := fun i hi =>
    (q1 hβ i hi).trans (div_le_div_of_nonneg_right (by linarith) hP0.le)
  rw [PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const]
  have hNN : 0 ≤ 2 * (N3.eval (refA ν β) * N3.eval (refA ν β)) := by positivity
  refine ⟨fun i hi => ⟨(hψ i hi).trans (by linarith), (hc i hi).trans (div_le_div_of_nonneg_right (by linarith) hP0.le)⟩,
    fun u v hu hv => ?_⟩
  refine (VIIA.abs_sigmaFn_le_of_bounds (Φ.PF.five β hβ) hc hψ hu hv).trans ?_
  have hx := x2Norm_nonneg (refA ν β) u v
  apply mul_le_mul_of_nonneg_right _ hx
  have e : 2 * (N3.eval (refA ν β) / Dyn.refP ν β) * N3.eval (refA ν β) =
      2 * (N3.eval (refA ν β) * N3.eval (refA ν β)) / Dyn.refP ν β := by ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hP0.le

/-- `ε_* ≤ 8N(a)` on the parameter box. -/
lemma epsStar_le {ν β : ℝ} {ρ : ℕ} {M₀ Np N Pf Pamp : PosPoly} {eig1 c1 c2 : ℝ} {α : Fin 4 → ℝ}
    (hPf : 1 ≤ Pf.coeff 0) (hPamp : 1 ≤ Pamp.coeff 0) (ha : 0 ≤ refA ν β) (hP : 1 ≤ Dyn.refP ν β)
    (hΔ : 0 < deltaScale M₀ ρ (refA ν β) β) (hω : 0 ≤ omega0 ρ) (h1 : c1 = 1) (h2 : c2 = 1)
    (hϖ : frameVarpi ν β eig1 Np ≤ Dyn.refP ν β ^ omega0 ρ)
    (hα : InAlphaRange ρ M₀ Pf Pamp (refA ν β) (Dyn.refP ν β) β α) :
    0 ≤ alphaEpsStar ν β ρ M₀ Np N eig1 c1 c2 α ∧ alphaEpsStar ν β ρ M₀ Np N eig1 c1 c2 α ≤ 8 * N.eval (refA ν β) := by
  have hP0 : 0 < Dyn.refP ν β := by linarith
  obtain ⟨Δ, hΔe⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β) β := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = N.eval (refA ν β) := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact N.eval_nonneg ha
  have hrf := Pf.recip_le_one hPf ha
  have hra := Pamp.recip_le_one hPamp ha
  have hrf0 := (Pf.recip_pos ha).le
  have hra0 := (Pamp.recip_pos ha).le
  have hϖ0 : 0 ≤ frameVarpi ν β eig1 Np :=
    Real.rpow_nonneg (mul_nonneg (Np.eval_nonneg ha) hP0.le) _
  have hPω : 0 < Dyn.refP ν β ^ (-omega0 ρ) := Real.rpow_pos_of_pos hP0 _
  have hPω1 : Dyn.refP ν β ^ (-omega0 ρ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP (by linarith)
  have hϖ1 : Dyn.refP ν β ^ (-omega0 ρ) * frameVarpi ν β eig1 Np ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hϖ hPω.le).trans (le_of_eq ?_)
    rw [← Real.rpow_add hP0, neg_add_cancel, Real.rpow_zero]
  obtain ⟨a0, a1, a2, a3⟩ := hα
  unfold deltaFlat at a0 a1
  rw [← hΔe] at a0 a1 a2 a3 hΔ
  have t0 : |α 0| * (n * frameVarpi ν β eig1 Np * |c1|) ≤ 2 * n * Δ := by
    rw [h1, abs_one, mul_one]
    calc |α 0| * (n * frameVarpi ν β eig1 Np) ≤ 2 * (Δ * Dyn.refP ν β ^ (-omega0 ρ)) * (n * frameVarpi ν β eig1 Np) :=
          mul_le_mul_of_nonneg_right a0 (mul_nonneg hn0 hϖ0)
      _ = 2 * n * Δ * (Dyn.refP ν β ^ (-omega0 ρ) * frameVarpi ν β eig1 Np) := by ring
      _ ≤ 2 * n * Δ * 1 := mul_le_mul_of_nonneg_left hϖ1 (by positivity)
      _ = 2 * n * Δ := mul_one _
  have t1 : |α 1| * (n * |c2|) ≤ 2 * n * Δ := by
    rw [h2, abs_one, mul_one]
    calc |α 1| * n ≤ 2 * (Δ * Dyn.refP ν β ^ (-omega0 ρ)) * n := mul_le_mul_of_nonneg_right a1 hn0
      _ = 2 * n * Δ * Dyn.refP ν β ^ (-omega0 ρ) := by ring
      _ ≤ 2 * n * Δ * 1 := mul_le_mul_of_nonneg_left hPω1 (by positivity)
      _ = 2 * n * Δ := mul_one _
  have t2 : |α 2| * (n * Dyn.refP ν β) ≤ 2 * n * Δ := by
    calc |α 2| * (n * Dyn.refP ν β) ≤ 2 * Pf.recip (refA ν β) * Δ / Dyn.refP ν β * (n * Dyn.refP ν β) :=
          mul_le_mul_of_nonneg_right a2 (mul_nonneg hn0 hP0.le)
      _ = 2 * n * Δ * Pf.recip (refA ν β) := by field_simp
      _ ≤ 2 * n * Δ * 1 := mul_le_mul_of_nonneg_left hrf (by positivity)
      _ = 2 * n * Δ := mul_one _
  have t3 : |α 3| * (n / Dyn.refP ν β) ≤ 2 * n * Δ := by
    calc |α 3| * (n / Dyn.refP ν β) ≤ 2 * Pamp.recip (refA ν β) * Dyn.refP ν β * Δ * (n / Dyn.refP ν β) :=
          mul_le_mul_of_nonneg_right a3 (div_nonneg hn0 hP0.le)
      _ = 2 * n * Δ * Pamp.recip (refA ν β) := by field_simp
      _ ≤ 2 * n * Δ * 1 := mul_le_mul_of_nonneg_left hra (by positivity)
      _ = 2 * n * Δ := mul_one _
  unfold alphaEpsStar colScale
  dsimp only
  rw [← hΔe, ← hn]
  constructor
  · have := mul_nonneg hn0 hϖ0
    positivity
  · rw [inv_mul_le_iff₀ hΔ]
    linarith

section Z

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin)

/-- The truncated perturbation is smooth and vanishes beyond `X_c + 1`. -/
lemma familyZ_smooth (C : CutsData) {β₀ : ℝ} (hβ₀ : βmin ≤ β₀)
    (hcol : ∀ i : ModeIdx, ContDiff ℝ 1 ((PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ 1 ((PF.five β₀ hβ₀).chiV i))
    (α : Fin 4 → ℝ) : ContDiff ℝ 1 (familyZ PF C β₀ hβ₀ α).1 ∧ ContDiff ℝ 1 (familyZ PF C β₀ hβ₀ α).2 := by
  have k1 : ContDiff ℝ 1 (kappa1Cutoff C.Xc) := by
    exact_mod_cast contDiff_infty.mp (isKappa1_kappa1Cutoff C.Xc).1 1
  have k2 : ContDiff ℝ 1 (kappa2Cutoff (C.Kf * Real.log (Dyn.refP ν β₀))) := by
    exact_mod_cast contDiff_infty.mp (isKappa2_kappa2Cutoff (C.Kf * Real.log (Dyn.refP ν β₀))).1 1
  have k3 : ContDiff ℝ 1 fun x : ℝ => kappa2Cutoff (C.Kf * Real.log (Dyn.refP ν β₀)) (innerC0 + Dyn.refP ν β₀ * (x - 1)) :=
    k2.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have s : ∀ {g : ModeIdx → ℝ → ℝ}, (∀ i, ContDiff ℝ 1 (g i)) → ContDiff ℝ 1 fun x =>
      α 0 * g .frame1 x + α 1 * g .frame2 x + α 2 * g .fast x + α 3 * g .amp x := fun hg =>
    (((contDiff_const.mul (hg .frame1)).add (contDiff_const.mul (hg .frame2))).add
      (contDiff_const.mul (hg .fast))).add (contDiff_const.mul (hg .amp))
  exact ⟨(k1.mul k3).mul (s fun i => (hcol i).1), k1.mul (s fun i => (hcol i).2)⟩

/-- A continuous function that vanishes beyond a point lies in every Gaussian space. -/
lemma inL2_of_compact {u : ℝ → ℝ} (hu : ContinuousOn u (Ici 0)) {X₀ : ℝ} (h0 : ∀ x, X₀ < x → u x = 0) : InL2 u := by
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max X₀ 0)).exists_bound_of_continuousOn
    (hu.mono fun x hx => hx.1)
  refine InL2.of_poly (C := |A|) (k := 0) hu fun x hx => ?_
  rw [pow_zero, mul_one]
  rcases le_or_gt x X₀ with h2 | h2
  · exact (hA x ⟨hx.le, h2.trans (le_max_left _ _)⟩).trans (le_abs_self A)
  · rw [h0 x h2, abs_zero]; exact abs_nonneg _

/-- `z` and `Dz` lie in every Gaussian space. -/
lemma familyZ_inL2 (C : CutsData) {β₀ : ℝ} (hβ₀ : βmin ≤ β₀)
    (hcol : ∀ i : ModeIdx, ContDiff ℝ 1 ((PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ 1 ((PF.five β₀ hβ₀).chiV i))
    (α : Fin 4 → ℝ) : InL2 (familyZ PF C β₀ hβ₀ α).1 ∧ InL2 (familyZ PF C β₀ hβ₀ α).2 ∧
      InL2 (Dyn.dilOp (familyZ PF C β₀ hβ₀ α).1) ∧ InL2 (Dyn.dilOp (familyZ PF C β₀ hβ₀ α).2) := by
  obtain ⟨s1, s2⟩ := familyZ_smooth PF C hβ₀ hcol α
  have z1 : ∀ x, C.Xc + 1 < x → (familyZ PF C β₀ hβ₀ α).1 x = 0 := fun x hx =>
    VIIC.familyZ_far_fuel_zero PF C β₀ hβ₀ α hx.le
  have z2 : ∀ x, C.Xc + 1 < x → (familyZ PF C β₀ hβ₀ α).2 x = 0 := fun x hx =>
    VIIC.familyZ_far_temp_zero PF C β₀ hβ₀ α hx.le
  have d : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → (∀ x, C.Xc + 1 < x → g x = 0) → InL2 (Dyn.dilOp g) := by
    intro g hg h0
    refine inL2_of_compact (X₀ := C.Xc + 1) ((continuous_id.mul (hg.continuous_deriv le_rfl)).neg).continuousOn fun x hx => ?_
    have h1 : g =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using h0 y hy
    unfold Dyn.dilOp
    rw [h1.deriv_eq, deriv_const, mul_zero, neg_zero]
  exact ⟨inL2_of_compact s1.continuous.continuousOn z1, inL2_of_compact s2.continuous.continuousOn z2, d s1 z1, d s2 z2⟩

end Z

/-! ### The norms of `V₀` and `DV₀` -/

lemma L2a.integrable {a : ℝ} {u v : ℝ → ℝ} (hu : L2a a u) (hv : L2a a v) :
    IntegrableOn (fun x => (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) := by
  have h : (fun x : ℝ => (u x ^ 2 + v x ^ 2) * gw a x) = fun x => u x ^ 2 * gw a x + v x ^ 2 * gw a x := by
    funext x; ring
  rw [h]
  exact (VIIA.integrableOn_sq_mul_gw_of_memLp hu).add (VIIA.integrableOn_sq_mul_gw_of_memLp hv)

/-- The triangle inequality. -/
lemma x2_add {a : ℝ} {u v u' v' : ℝ → ℝ} (hu : L2a a u) (hv : L2a a v) (hu' : L2a a u') (hv' : L2a a v') :
    x2Norm a (fun x => u x + u' x) (fun x => v x + v' x) ≤ x2Norm a u v + x2Norm a u' v' := by
  have h1 : L2a a fun x => u x + u' x := by
    have h := memLp_add_mul 1 hu hu'
    simp only [one_mul] at h
    exact h
  have h2 : L2a a fun x => v x + v' x := by
    have h := memLp_add_mul 1 hv hv'
    simp only [one_mul] at h
    exact h
  exact VIIA.x2Norm_add_le (L2a.integrable hu hv) (L2a.integrable hu' hv') (L2a.integrable h1 h2)

/-- Monotonicity. -/
lemma x2_mono {a : ℝ} {u v u' v' : ℝ → ℝ} (hu : L2a a u) (hv : L2a a v) (hu' : L2a a u') (hv' : L2a a v')
    (h1 : ∀ x, 0 < x → |u x| ≤ |u' x|) (h2 : ∀ x, 0 < x → |v x| ≤ |v' x|) : x2Norm a u v ≤ x2Norm a u' v' := by
  unfold x2Norm
  refine Real.sqrt_le_sqrt (setIntegral_mono_on (L2a.integrable hu hv) (L2a.integrable hu' hv') measurableSet_Ioi
    fun x hx => ?_)
  apply mul_le_mul_of_nonneg_right _ (gw_pos a x).le
  exact add_le_add (sq_le_sq.mpr (h1 x hx)) (sq_le_sq.mpr (h2 x hx))

section Dil

variable {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : ProfileFamily ν wPin βmin) (ρ : ℕ) (C : CutsData) {χ : ℝ → ℝ}
  (hχ : IsPhysCutoff C.R χ) (hν0 : 0 < ν) {β₀ K₀ : ℝ} (hβ₀ : βmin ≤ β₀) (hβ : 0 < β₀) (hK : 0 < K₀) (α : Fin 4 → ℝ) (k : ℝ)

include hν0 hβ hK hχ

/-- **`DV₀ = Dz + Dω`** on `(0, ∞)`. -/
lemma datum_dil (hXi : C.Xc + 1 ≤ (yD PF K₀ hβ₀ α k).Xi ρ C.R) (hf : Differentiable ℝ (Dyn.profF ν β₀))
    (hw : Differentiable ℝ (Dyn.profW ν β₀)) (hz1 : Differentiable ℝ (familyZ PF C β₀ hβ₀ α).1)
    (hz2 : Differentiable ℝ (familyZ PF C β₀ hβ₀ α).2) {x : ℝ} (hx : 0 < x) :
    Dyn.dilOp ((yD PF K₀ hβ₀ α k).cutVu ν ρ χ (fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X)) x =
      Dyn.dilOp (familyZ PF C β₀ hβ₀ α).1 x + Dyn.dilOp (omU ν ρ χ (yD PF K₀ hβ₀ α k)) x ∧
    Dyn.dilOp ((yD PF K₀ hβ₀ α k).cutVv ν ρ χ (fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X)) x =
      Dyn.dilOp (familyZ PF C β₀ hβ₀ α).2 x + Dyn.dilOp (omV ν ρ χ (yD PF K₀ hβ₀ α k)) x := by
  have dχ : Differentiable ℝ χ := by
    have : ContDiff ℝ 1 χ := by exact_mod_cast contDiff_infty.mp hχ.1 1
    exact this.differentiable one_ne_zero
  have eβ : (yD PF K₀ hβ₀ α k).β = β₀ := rfl
  have d1 : Differentiable ℝ (omU ν ρ χ (yD PF K₀ hβ₀ α k)) := by
    unfold omU; rw [eβ]; fun_prop
  have d2 : Differentiable ℝ (omV ν ρ χ (yD PF K₀ hβ₀ α k)) := by
    unfold omV ChartState.yh; rw [eβ]; fun_prop
  have e1 : (yD PF K₀ hβ₀ α k).cutVu ν ρ χ (fun _ X => familyF0 PF ρ C χ β₀ K₀ hβ₀ α X) =ᶠ[𝓝 x]
      fun x => (familyZ PF C β₀ hβ₀ α).1 x + omU ν ρ χ (yD PF K₀ hβ₀ α k) x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (datum_cut PF ρ C hχ hν0 hβ₀ hβ hK α k hXi (le_of_lt ht)).1
  have e2 : (yD PF K₀ hβ₀ α k).cutVv ν ρ χ (fun _ X => familyT0 PF ρ C χ β₀ K₀ hβ₀ α X) =ᶠ[𝓝 x]
      fun x => (familyZ PF C β₀ hβ₀ α).2 x + omV ν ρ χ (yD PF K₀ hβ₀ α k) x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (datum_cut PF ρ C hχ hν0 hβ₀ hβ hK α k hXi (le_of_lt ht)).2
  unfold Dyn.dilOp
  rw [e1.deriv_eq, e2.deriv_eq, deriv_fun_add (hz1 x) (d1 x), deriv_fun_add (hz2 x) (d2 x)]
  constructor <;> ring

end Dil

set_option maxHeartbeats 1000000 in
/-- **The size of the datum**: `|b₀| ≤ N(a)Δ₀`, `‖V₀‖ ≤ N(a)PΔ₀ + P^{−H}`, `‖DV₀‖ ≤ N(a)√PΔ₀ + P^{−H}` and
`‖(1 − χ(λ₀·))F_a‖ ≤ P^{−H}` in `X²`, uniformly on the parameter box. -/
theorem datum_norms {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) {H : ℝ} (hH : 0 ≤ H) :
    ∃ N : PosPoly, ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ (k : ℝ) (y : ChartState) (F T : ℝ → ℝ → ℝ),
      y = yD Φ.PF K₀ hβ₀ α k → (F = fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      (T = fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) →
      0 < deltaScale M₀ ρ (refA ν β₀) β₀ ∧ |y.h| ≤ 1 ∧ y.b = familyB0 Φ.PF β₀ hβ₀ α ∧
      |y.b| ≤ N.eval (refA ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ ∧
      C.Xc + 1 ≤ y.Xi ρ C.R ∧
      (InL2 (y.cutVu ν ρ χ F) ∧ InL2 (y.cutVv ν ρ χ T) ∧ x2Norm (refA ν β₀) (y.cutVu ν ρ χ F) (y.cutVv ν ρ χ T) ≤
        N.eval (refA ν β₀) * Dyn.refP ν β₀ * deltaScale M₀ ρ (refA ν β₀) β₀ + Dyn.refP ν β₀ ^ (-H)) ∧
      (InL2 (Dyn.dilOp (y.cutVu ν ρ χ F)) ∧ InL2 (Dyn.dilOp (y.cutVv ν ρ χ T)) ∧
        x2Norm (refA ν β₀) (Dyn.dilOp (y.cutVu ν ρ χ F)) (Dyn.dilOp (y.cutVv ν ρ χ T)) ≤
          N.eval (refA ν β₀) * √(Dyn.refP ν β₀) * deltaScale M₀ ρ (refA ν β₀) β₀ + Dyn.refP ν β₀ ^ (-H)) ∧
      (InL2 (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x) ∧ InL2 (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x) ∧
        x2Norm (refA ν β₀) (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x)
          (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x) ≤ Dyn.refP ν β₀ ^ (-H)) := by
  have hν := hνI Φ
  have hν0 : 0 < ν := by linarith [hν.1]
  obtain ⟨Cbd, N, Ninit, Np, βad, -, -, had⟩ := hAdm Φ.two_thirds_lt Φ.hν2 hρ hp hχ hK2 M₀ Pf Pamp hPf hPamp
  have hω : 0 < omega0 ρ := by
    have := one_lt_pExp (by exact_mod_cast (by omega : 1 < ρ) : (1 : ℝ) < ρ)
    unfold omega0; linarith
  obtain ⟨β₂, -, h2⟩ := columns_contDiff Φ.PF
  have hKp : 0 < C.Kplus := lt_of_lt_of_le C.hKminus_pos C.hKmp
  refine ⟨N.add ((PosPoly.const 8 (by norm_num)).mul (N.mul N)) |>.add (PosPoly.const 1 one_pos), ?_⟩
  filter_upwards [eventually_ge_atTop βad, eventually_ge_atTop β₂, frameVarpi_frame1_le Φ Np hω,
    ev_deltaScale hν hρ M₀ (N.add (PosPoly.const 1 one_pos)) (η := 1 / 8) (by norm_num), ev_scales hν,
    tail_small hν hρ C.hR_pos hKp hχ hH, annulus_envelope hν hρ (R := C.R) (Kplus := C.Kplus) (Xc := C.Xc) C.hR_pos hKp]
    with β₀ q1 q2 q3 ⟨hΔ, q4⟩ ⟨s1, s2, s3, s4, s5, _⟩ q5 q6 hβ₀ K₀ hK1 hK2' α hα k y F T hy hF hT
  have hβ0 : 0 < β₀ := by linarith
  have hK0 : 0 < K₀ := lt_of_lt_of_le C.hKminus_pos hK1
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have ha1 : 0 < refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = N.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔe⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β₀) β₀ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact N.eval_nonneg ha0
  obtain ⟨-, hα'⟩ := had β₀ K₀ hβ₀ q1 hK1 hK2'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hb, -, -, -, hDz, -, hz⟩ := hα' α hα
  rw [PosPoly.eval_add, PosPoly.eval_const, ← hn, ← hΔe] at q4
  rw [← hΔe] at hΔ
  have eN : (N.add ((PosPoly.const 8 (by norm_num)).mul (N.mul N)) |>.add (PosPoly.const 1 one_pos)).eval (refA ν β₀) =
      n + 8 * (n * n) + 1 := by
    rw [PosPoly.eval_add, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_mul, PosPoly.eval_const, PosPoly.eval_const,
      ← hn]
  rw [eN, ← hΔe]
  -- the phase
  have hb1 : |familyB0 Φ.PF β₀ hβ₀ α| ≤ (n + 1) * Δ := by
    rw [← hn, ← hΔe] at hb
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ hΔ.le)
    have h1 := mul_le_mul_of_nonneg_left (Pamp.recip_le_one hPamp ha0) hn0
    linarith
  have hb2 : |familyB0 Φ.PF β₀ hβ₀ α| ≤ 1 / 8 := hb1.trans q4
  obtain ⟨b, hbe⟩ : ∃ b, b = familyB0 Φ.PF β₀ hβ₀ α := ⟨_, rfl⟩
  rw [← hbe] at hb1 hb2
  have hb3 := abs_le.mp hb2
  have hpos : 0 < 1 + 2 * b := by linarith
  have hyh : y.h = Real.log (1 + 2 * b) / 2 := by rw [hy, hbe]; rfl
  have hyb : y.b = b := by
    unfold ChartState.b
    rw [hyh, mul_div_cancel₀ _ (two_ne_zero), Real.exp_log hpos]; ring
  have hh1 : |y.h| ≤ 1 := by
    rw [hyh, abs_div, abs_two]
    have h1 : Real.log (1 + 2 * b) ≤ 1 := (Real.log_le_sub_one_of_pos hpos).trans (by linarith)
    have h2 : -1 ≤ Real.log (1 + 2 * b) := by
      have h3 := Real.one_sub_inv_le_log_of_pos hpos
      have h4 : (1 + 2 * b)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hpos two_pos]; linarith
      linarith
    have h3 : |Real.log (1 + 2 * b)| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
    linarith
  -- the radius
  have hXi : C.Xc + 1 ≤ y.Xi ρ C.R := by
    have h1 := (q6 K₀ hK0 hK2' y.h hh1).1
    have h2 : (⟨β₀, K₀, y.h, 0, 0⟩ : ChartState).Xi ρ C.R = y.Xi ρ C.R := by rw [hy]; rfl
    rwa [h2] at h1
  -- the tail
  obtain ⟨⟨t1, t2, t3⟩, ⟨t4, t5, t6⟩, t7⟩ := q5 K₀ hK0 hK2' y.h hh1 k 0 y (by rw [hy]; rfl)
  -- the perturbation
  obtain ⟨c1, c2, -, -, c3⟩ := h2 β₀ hβ₀ q2
  have hcol : ∀ i : ModeIdx, ContDiff ℝ 1 ((Φ.PF.five β₀ hβ₀).chiU i) ∧ ContDiff ℝ 1 ((Φ.PF.five β₀ hβ₀).chiV i) := fun i =>
    ⟨by exact_mod_cast contDiff_infty.mp (c3 i).2.2.1 1, by exact_mod_cast contDiff_infty.mp (c3 i).2.2.2 1⟩
  have hf : Differentiable ℝ (Dyn.profF ν β₀) :=
    (show ContDiff ℝ 1 (Dyn.profF ν β₀) by exact_mod_cast contDiff_infty.mp c1 1).differentiable one_ne_zero
  have hw : Differentiable ℝ (Dyn.profW ν β₀) :=
    (show ContDiff ℝ 1 (Dyn.profW ν β₀) by exact_mod_cast contDiff_infty.mp c2 1).differentiable one_ne_zero
  obtain ⟨s1', s2'⟩ := familyZ_smooth Φ.PF C hβ₀ hcol α
  obtain ⟨z1, z2, z3, z4⟩ := familyZ_inL2 Φ.PF C hβ₀ hcol α
  have hcutV : ∀ x, 0 ≤ x → y.cutVu ν ρ χ F x = (familyZ Φ.PF C β₀ hβ₀ α).1 x + omU ν ρ χ y x ∧
      y.cutVv ν ρ χ T x = (familyZ Φ.PF C β₀ hβ₀ α).2 x + omV ν ρ χ y x := by
    intro x hx
    have h := datum_cut Φ.PF ρ C hχ hν0 hβ₀ hβ0 hK0 α k (by rw [← hy]; exact hXi) hx
    rw [← hy, ← hF, ← hT] at h
    exact h
  have hdilV : ∀ x, 0 < x → Dyn.dilOp (y.cutVu ν ρ χ F) x = Dyn.dilOp (familyZ Φ.PF C β₀ hβ₀ α).1 x +
        Dyn.dilOp (omU ν ρ χ y) x ∧
      Dyn.dilOp (y.cutVv ν ρ χ T) x = Dyn.dilOp (familyZ Φ.PF C β₀ hβ₀ α).2 x + Dyn.dilOp (omV ν ρ χ y) x := by
    intro x hx
    have h := datum_dil Φ.PF ρ C hχ hν0 hβ₀ hβ0 hK0 α k (by rw [← hy]; exact hXi) hf hw
      (s1'.differentiable one_ne_zero) (s2'.differentiable one_ne_zero) hx
    rw [← hy, ← hF, ← hT] at h
    exact h
  have hP0H : 0 < Dyn.refP ν β₀ ^ (-H) := Real.rpow_pos_of_pos hP0 _
  refine ⟨hΔ, hh1, by rw [hyb, hbe], ?_, hXi, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, t7⟩
  · rw [hyb]
    refine hb1.trans (mul_le_mul_of_nonneg_right ?_ hΔ.le)
    have : 0 ≤ n * n := mul_nonneg hn0 hn0
    linarith
  · exact InL2.congr (z1.add t1) fun x hx => (hcutV x hx.le).1
  · exact InL2.congr (z2.add t2) fun x hx => (hcutV x hx.le).2
  · rw [VIIA.x2Norm_congr_Ioi (fun x hx => hcutV x (le_of_lt hx))]
    refine (x2_add (z1 _ ha1) (z2 _ ha1) (t1 _ ha1) (t2 _ ha1)).trans (add_le_add ?_ t3)
    rw [← hn, ← hΔe] at hz
    refine hz.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0.le) hΔ.le)
    have : 0 ≤ n * n := mul_nonneg hn0 hn0
    linarith
  · exact InL2.congr (z3.add t4) fun x hx => (hdilV x hx).1
  · exact InL2.congr (z4.add t5) fun x hx => (hdilV x hx).2
  · rw [VIIA.x2Norm_congr_Ioi hdilV]
    refine (x2_add (z3 _ ha1) (z4 _ ha1) (t4 _ ha1) (t5 _ ha1)).trans (add_le_add ?_ t6)
    -- `‖Dz‖ ≤ ‖(1 + x)Dz‖`
    have w1 : ∀ {g : ℝ → ℝ}, ContDiff ℝ 1 g → (∀ x, C.Xc + 1 < x → g x = 0) → InL2 fun x => (1 + x) * Dyn.dilOp g x := by
      intro g hg h0
      refine inL2_of_compact (X₀ := C.Xc + 1) ((continuous_const.add continuous_id).mul
        (continuous_id.mul (hg.continuous_deriv le_rfl)).neg).continuousOn fun x hx => ?_
      have h1 : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Ioi_mem_nhds hx] with y hy using h0 y hy
      unfold Dyn.dilOp
      rw [h1.deriv_eq, deriv_const, mul_zero, neg_zero, mul_zero]
    have u1 := w1 s1' fun x hx => VIIC.familyZ_far_fuel_zero Φ.PF C β₀ hβ₀ α hx.le
    have u2 := w1 s2' fun x hx => VIIC.familyZ_far_temp_zero Φ.PF C β₀ hβ₀ α hx.le
    have w2 : ∀ g : ℝ → ℝ, ∀ x, 0 < x → |g x| ≤ |(1 + x) * g x| := by
      intro g x hx
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + x)]
      exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)
    refine (x2_mono (z3 _ ha1) (z4 _ ha1) (u1 _ ha1) (u2 _ ha1) (w2 _) (w2 _)).trans ?_
    obtain ⟨e0, e1⟩ := epsStar_le (N := N) (Np := Np) hPf hPamp ha0 hP1 (by rw [← hΔe]; exact hΔ) hω.le
      ((Φ.PF.five β₀ hβ₀).hnorm_frame1) ((Φ.PF.five β₀ hβ₀).hnorm_frame2) (q3 hβ₀) hα
    refine hDz.trans ?_
    rw [← hn, ← hΔe]
    rw [← hn] at e1
    apply mul_le_mul_of_nonneg_right _ hΔ.le
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left e1 hn0
    refine h1.trans ?_
    have : n * (8 * n) = 8 * (n * n) := by ring
    linarith

/-- **The transversality of the datum**: `∂_hG(y₀) ≥ 1/2`. -/
theorem datum_transversality {ν : ℝ} {wPin : ℝ → ℝ} (Φ : FinalData ν wPin) {ρ : ℕ} (hρ : 2 ≤ ρ) (hp : pExp ρ < ν⁻¹)
    (C : CutsData) {χ : ℝ → ℝ} (hχ : IsPhysCutoff C.R χ) (hK2 : CutsK2 Φ.PF C)
    (hAdm : rc9_admissible_statement' Φ.PF ρ C χ) (M₀ Pf Pamp : PosPoly) (hPf : 1 ≤ Pf.coeff 0)
    (hPamp : 1 ≤ Pamp.coeff 0) :
    ∀ᶠ β₀ in atTop, ∀ hβ₀ : Φ.β₁ ≤ β₀, ∀ K₀, C.Kminus ≤ K₀ → K₀ ≤ C.Kplus → ∀ α : Fin 4 → ℝ,
      InAlphaRange ρ M₀ Pf Pamp (refA ν β₀) (Dyn.refP ν β₀) β₀ α → ∀ k : ℝ,
      1 / 2 ≤ (yD Φ.PF K₀ hβ₀ α k).dPhaseG Φ.PF ρ χ (fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X)
        (fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) hβ₀ := by
  have hν := hνI Φ
  obtain ⟨N, h1⟩ := datum_norms Φ hρ hp C hχ hK2 hAdm M₀ Pf Pamp hPf hPamp (H := 1) zero_le_one
  obtain ⟨Nσ, h2⟩ := sigma_bound Φ
  obtain ⟨NH, h3⟩ := PF.profileHypH1_H9_unif
  obtain ⟨β₃, h3'⟩ := h3 C
  obtain ⟨β₄, h4⟩ := refFa_memLp hν
  filter_upwards [h1, h2, eventually_ge_atTop β₃, eventually_gt_atTop β₄,
    ev_deltaScale hν hρ M₀ (N.mul ((Nσ.mul NH).add (PosPoly.const 1 one_pos))) (η := 1 / 32) (by norm_num),
    ev_deltaScale hν hρ M₀ (Nσ.mul N) (η := 1 / 32) (by norm_num),
    ev_poly hν Nσ (κ := 1) one_pos (η := 1 / 32) (by norm_num), ev_scales hν] with β₀ q1 q2 q3 q4 ⟨hΔ, q5⟩ ⟨_, q6⟩ q7
    ⟨s1, s2, s3, s4, s5, _⟩ hβ₀ K₀ hK1 hK2' α hα k
  obtain ⟨-, -, -, hb, -, -, ⟨d1, d2, d3⟩, ⟨g1, g2, g3⟩⟩ := q1 hβ₀ K₀ hK1 hK2' α hα k _ _ _ rfl rfl rfl
  obtain ⟨-, hσ⟩ := q2 hβ₀
  obtain ⟨y, hy⟩ : ∃ y, y = yD Φ.PF K₀ hβ₀ α k := ⟨_, rfl⟩
  rw [← hy] at hb d1 d2 d3 g1 g2 g3
  have hβ0 : 0 < β₀ := by linarith
  have ha0 : 0 ≤ refA ν β₀ := by linarith
  have ha1 : 0 < refA ν β₀ := by linarith
  have hP1 : 1 ≤ Dyn.refP ν β₀ := by linarith
  have hP0 : 0 < Dyn.refP ν β₀ := by linarith
  obtain ⟨f1, f2, -, -⟩ := h4 β₀ q4 (refA ν β₀) ha1
  have hFa : x2Norm (refA ν β₀) (refFaU ν β₀) (refFaV ν β₀) ≤ NH.eval (refA ν β₀) * Dyn.refP ν β₀ := by
    obtain ⟨-, -, -, -, -, -, ⟨h7, -, -⟩, -, -⟩ := h3' β₀ q3 ν hν
    have e1 := x2Norm_nonneg (refA ν β₀) (refF0U ν β₀) (refF0V ν β₀)
    have e2 := x2Norm_nonneg (refA ν β₀) (refSdotU ν β₀) (refSdotV ν β₀)
    linarith
  obtain ⟨n, hn⟩ : ∃ n, n = N.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nσ.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = NH.eval (refA ν β₀) := ⟨_, rfl⟩
  obtain ⟨Δ, hΔe⟩ : ∃ Δ, Δ = deltaScale M₀ ρ (refA ν β₀) β₀ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact N.eval_nonneg ha0
  have hm0 : 0 ≤ m := by rw [hm]; exact Nσ.eval_nonneg ha0
  have hw0 : 0 ≤ w := by rw [hw]; exact NH.eval_nonneg ha0
  rw [PosPoly.eval_mul, PosPoly.eval_add, PosPoly.eval_mul, PosPoly.eval_const, ← hn, ← hm, ← hw, ← hΔe] at q5
  rw [PosPoly.eval_mul, ← hm, ← hn, ← hΔe] at q6
  rw [← hm] at q7 hσ
  rw [← hw] at hFa
  rw [← hn, ← hΔe] at hb d3
  rw [← hΔe] at hΔ
  have hmP : m / Dyn.refP ν β₀ ≤ 1 / 32 := by
    refine le_trans ?_ q7
    rw [Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hβ0 s5) hm0
  have hmP0 : 0 ≤ m / Dyn.refP ν β₀ := div_nonneg hm0 hP0.le
  have hPinv : Dyn.refP ν β₀ ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by norm_num)
  have hPinv0 : 0 ≤ Dyn.refP ν β₀ ^ (-(1 : ℝ)) := Real.rpow_nonneg hP0.le _
  -- the three pairings
  have r1 : |(Φ.PF.five β₀ hβ₀).sigmaFn (Dyn.dilOp (y.cutVu ν ρ χ fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X))
      (Dyn.dilOp (y.cutVv ν ρ χ fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X))| ≤ 1 / 16 := by
    refine (hσ _ _ (d1 _ ha1) (d2 _ ha1)).trans ((mul_le_mul_of_nonneg_left d3 hmP0).trans ?_)
    have hs : √(Dyn.refP ν β₀) ≤ Dyn.refP ν β₀ := by
      rw [Real.sqrt_le_left hP0.le]; nlinarith
    have e1 : m / Dyn.refP ν β₀ * (n * √(Dyn.refP ν β₀) * Δ) ≤ m * n * Δ := by
      have : m / Dyn.refP ν β₀ * (n * √(Dyn.refP ν β₀) * Δ) = m * n * Δ * (√(Dyn.refP ν β₀) / Dyn.refP ν β₀) := by
        ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one hP0).mpr hs)
    have e2 : m / Dyn.refP ν β₀ * Dyn.refP ν β₀ ^ (-(1 : ℝ)) ≤ 1 / 32 := by
      calc m / Dyn.refP ν β₀ * Dyn.refP ν β₀ ^ (-(1 : ℝ)) ≤ 1 / 32 * 1 := mul_le_mul hmP hPinv hPinv0 (by norm_num)
        _ = 1 / 32 := mul_one _
    rw [mul_add]; linarith
  have r2 : |(Φ.PF.five β₀ hβ₀).sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ m * w := by
    refine (hσ _ _ f1 f2).trans ((mul_le_mul_of_nonneg_left hFa hmP0).trans (le_of_eq ?_))
    field_simp
  have r3 : |(Φ.PF.five β₀ hβ₀).sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x)
      (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x)| ≤ 1 / 32 := by
    refine (hσ _ _ (g1 _ ha1) (g2 _ ha1)).trans ((mul_le_mul_of_nonneg_left g3 hmP0).trans ?_)
    calc m / Dyn.refP ν β₀ * Dyn.refP ν β₀ ^ (-(1 : ℝ)) ≤ 1 / 32 * 1 := mul_le_mul hmP hPinv hPinv0 (by norm_num)
      _ = 1 / 32 := mul_one _
  have hb2 : |y.b| ≤ 1 / 32 := by
    refine hb.trans (le_trans ?_ q5)
    apply mul_le_mul_of_nonneg_right _ hΔ.le
    exact le_mul_of_one_le_right hn0 (by linarith [mul_nonneg hm0 hw0])
  have r4 : |2 * y.b * (Φ.PF.five β₀ hβ₀).sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ 1 / 16 := by
    rw [abs_mul, abs_mul, abs_two]
    have e1 : |y.b| * |(Φ.PF.five β₀ hβ₀).sigmaFn (refFaU ν β₀) (refFaV ν β₀)| ≤ n * Δ * (m * w) :=
      mul_le_mul hb r2 (abs_nonneg _) (by positivity)
    have e2 : n * Δ * (m * w) ≤ n * (m * w + 1) * Δ := by nlinarith [mul_nonneg hn0 hΔ.le]
    nlinarith
  have hA : y.A = 1 + 2 * y.b := by unfold ChartState.A ChartState.b; ring
  have eβ : y.β = β₀ := by rw [hy]; rfl
  have goal : y.dPhaseG Φ.PF ρ χ (fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X)
      (fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X) (by rw [eβ]; exact hβ₀) =
      y.A + (Φ.PF.five β₀ hβ₀).sigmaFn (Dyn.dilOp (y.cutVu ν ρ χ fun _ X => familyF0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X))
        (Dyn.dilOp (y.cutVv ν ρ χ fun _ X => familyT0 Φ.PF ρ C χ β₀ K₀ hβ₀ α X)) -
        2 * y.b * (Φ.PF.five β₀ hβ₀).sigmaFn (refFaU ν β₀) (refFaV ν β₀) -
        (Φ.PF.five β₀ hβ₀).sigmaFn (fun x => (1 - χ (y.lam ρ * x)) * refFaU ν β₀ x)
          (fun x => (1 - χ (y.lam ρ * x)) * refFaV ν β₀ x) := by
    subst hy; rfl
  have r1' := abs_le.mp r1
  have r3' := abs_le.mp r3
  have r4' := abs_le.mp r4
  have hb2' := abs_le.mp hb2
  subst hy
  refine le_trans ?_ (le_of_eq goal.symm)
  rw [hA]
  linarith

end ThermoBlowup.Datum
