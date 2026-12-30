/-
Copyright (c) 2026. All rights reserved.

# Lemma `coldtrajv5:raw` for the constructed family

The raw equations `(coldtrajv5:u)`, `(coldtrajv5:v)`, `(coldtrajv5:fullfuel)` and the fuel cap,
with the reference profile `(f, w₀)` of the constructed family at the chart parameter `β(s)`.
The physical solution lives on the whole line, so the reference profile is used through its even
extension `y ↦ f(|y|)`; it solves the steady equations on all of `ℝ` because of the Neumann
conditions `f'(0) = w₀'(0) = 0` (`steady_even`).

The hypotheses are those of the paper: a nonnegative classical physical solution of
`F_τ = νF_XX − Fe^{T^ρ}`, `T_τ = T_XX + Fe^{T^ρ}`, and the chart
`q = ρΘ^{ρ−1}`, `B = Θ^ρ`, `λ² = e^{𝒲 − B + 2h}`, `τ_s = λ²`, `−λ_s/λ = a_eff`, `q_s/q = ε`,
`e = β_s/β`, with `A = e^{2h} = 1 + 2b`, `c = 2ab − h_s`, `a_eff = a + c`, `ε = e + Aμ`.
The chart identity `B_s − 𝒲_s = 2aA` is not needed (it follows from the others), and `𝒲` may be
any function differentiable at `s`.
-/
import ThermoBlowup.ColdRaw
import ThermoBlowup.AmpFamilyG
import ThermoBlowup.FuelValueDeriv
import ThermoBlowup.ThermalValueDeriv
import ThermoBlowup.HeatGradient
import ThermoBlowup.MaxPrinciple

open Real Set Filter Topology

namespace ThermoBlowup

/-! ### Even and odd extensions -/

/-- The even extension `y ↦ g |y|`. -/
noncomputable def evenExt (g : ℝ → ℝ) (y : ℝ) : ℝ := g |y|

/-- The odd extension: `g y` for `y ≥ 0` and `−g(−y)` for `y < 0`. -/
noncomputable def oddExt (g : ℝ → ℝ) (y : ℝ) : ℝ := if 0 ≤ y then g y else -g (-y)

lemma oddExt_of_nonneg {g : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) : oddExt g y = g y := by
  simp [oddExt, hy]

lemma oddExt_of_neg {g : ℝ → ℝ} {y : ℝ} (hy : y < 0) : oddExt g y = -g (-y) := by
  simp [oddExt, not_le.mpr hy]

lemma oddExt_of_nonpos {g : ℝ → ℝ} (h0 : g 0 = 0) {y : ℝ} (hy : y ≤ 0) :
    oddExt g y = -g (-y) := by
  rcases hy.lt_or_eq with h | h
  · exact oddExt_of_neg h
  · subst h; simp [oddExt, h0]

lemma mul_oddExt (g : ℝ → ℝ) (y : ℝ) : y * oddExt g y = |y| * g |y| := by
  rcases le_or_gt 0 y with h | h
  · rw [oddExt_of_nonneg h, abs_of_nonneg h]
  · rw [oddExt_of_neg h, abs_of_neg h]; ring

/-- **The even extension is differentiable everywhere** when `g'(0) = 0`. -/
lemma evenExt_hasDerivAt {g g' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt g (g' t) t)
    (h0 : g' 0 = 0) (y : ℝ) : HasDerivAt (evenExt g) (oddExt g' y) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h1 : HasDerivAt (fun t => g (-t)) (g' (-y) * (-1)) y :=
      (hd (-y) (by linarith)).comp y (hasDerivAt_neg y)
    have heq : evenExt g =ᶠ[𝓝 y] fun t => g (-t) := by
      filter_upwards [eventually_lt_nhds hy] with t ht
      simp only [evenExt, abs_of_neg ht]
    rw [oddExt_of_neg hy]
    convert h1.congr_of_eventuallyEq heq using 1; ring
  · subst hy
    have hR : HasDerivWithinAt (evenExt g) 0 (Ici 0) 0 := by
      have h := (hd 0 le_rfl).hasDerivWithinAt (s := Ici 0)
      rw [h0] at h
      exact h.congr_of_mem (fun t ht => by simp [evenExt, abs_of_nonneg (mem_Ici.mp ht)])
        self_mem_Ici
    have hL : HasDerivWithinAt (evenExt g) 0 (Iic 0) 0 := by
      have h1 : HasDerivAt (fun t => g (-t)) (g' (-0) * (-1)) 0 :=
        (hd (-0) (by norm_num)).comp 0 (hasDerivAt_neg 0)
      rw [neg_zero, h0, zero_mul] at h1
      exact h1.hasDerivWithinAt.congr_of_mem
        (fun t ht => by simp [evenExt, abs_of_nonpos (mem_Iic.mp ht)]) self_mem_Iic
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    rw [oddExt_of_nonneg le_rfl, h0]
    exact h
  · have heq : evenExt g =ᶠ[𝓝 y] g := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      simp only [evenExt, abs_of_pos ht]
    rw [oddExt_of_nonneg hy.le]
    exact (hd y hy.le).congr_of_eventuallyEq heq

/-- **The odd extension is differentiable everywhere** when `g'(0) = 0`; its derivative is the
even extension of `g''`. -/
lemma oddExt_hasDerivAt {g' g'' : ℝ → ℝ} (hd : ∀ t, 0 ≤ t → HasDerivAt g' (g'' t) t)
    (h0 : g' 0 = 0) (y : ℝ) : HasDerivAt (oddExt g') (g'' |y|) y := by
  rcases lt_trichotomy y 0 with hy | hy | hy
  · have h1 : HasDerivAt (fun t => -g' (-t)) (-(g'' (-y) * (-1))) y :=
      ((hd (-y) (by linarith)).comp y (hasDerivAt_neg y)).neg
    have heq : oddExt g' =ᶠ[𝓝 y] fun t => -g' (-t) := by
      filter_upwards [eventually_lt_nhds hy] with t ht
      exact oddExt_of_neg ht
    rw [abs_of_neg hy]
    convert h1.congr_of_eventuallyEq heq using 1; ring
  · subst hy
    have hR : HasDerivWithinAt (oddExt g') (g'' 0) (Ici 0) 0 :=
      (hd 0 le_rfl).hasDerivWithinAt.congr_of_mem
        (fun t ht => oddExt_of_nonneg (mem_Ici.mp ht)) self_mem_Ici
    have hL : HasDerivWithinAt (oddExt g') (g'' 0) (Iic 0) 0 := by
      have h1 : HasDerivAt (fun t => -g' (-t)) (-(g'' (-0) * (-1))) 0 :=
        ((hd (-0) (by norm_num)).comp 0 (hasDerivAt_neg 0)).neg
      rw [neg_zero, show -(g'' 0 * -1) = g'' 0 by ring] at h1
      exact h1.hasDerivWithinAt.congr_of_mem
        (fun t ht => oddExt_of_nonpos h0 (mem_Iic.mp ht)) self_mem_Iic
    have h := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
    rw [abs_zero]
    exact h
  · have heq : oddExt g' =ᶠ[𝓝 y] g' := by
      filter_upwards [eventually_gt_nhds hy] with t ht
      exact oddExt_of_nonneg ht.le
    rw [abs_of_pos hy]
    exact (hd y hy.le).congr_of_eventuallyEq heq

/-! ### The steady equations for the even extension -/

/-- The second derivative of the fuel profile, from the steady fuel equation. -/
noncomputable def steadyF2 (a μ ν : ℝ) (f f' w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (a * t * f' t - (μ - Real.exp (w t)) * f t) / ν

/-- The second derivative of the thermal profile, from the steady thermal equation. -/
noncomputable def steadyW2 (a ν : ℝ) (f w w' : ℝ → ℝ) (t : ℝ) : ℝ :=
  a * t * w' t - 1 / ν * Real.exp (w t) * f t + 2 * a

/-- **The even extension of a steady profile solves the steady equations on all of `ℝ`**:
`νf'' − ayf' = (e^w − μ)f` and `w'' − ayw' = 2a − ν⁻¹e^wf` at every `y`, with `f = f(|·|)`,
`f' = oddExt f'`, `f'' = steadyF2(|y|)` and likewise for `w`. -/
theorem steady_even {a μ ν : ℝ} {f f' w w' : ℝ → ℝ} (hS : SteadyProfile a μ ν f f' w w')
    (hν : 0 < ν) (y : ℝ) :
    HasDerivAt (evenExt f) (oddExt f' y) y ∧
    HasDerivAt (oddExt f') (steadyF2 a μ ν f f' w |y|) y ∧
    HasDerivAt (evenExt w) (oddExt w' y) y ∧
    HasDerivAt (oddExt w') (steadyW2 a ν f w w' |y|) y ∧
    ν * steadyF2 a μ ν f f' w |y| - a * y * oddExt f' y =
      (Real.exp (evenExt w y) - μ) * evenExt f y ∧
    steadyW2 a ν f w w' |y| - a * y * oddExt w' y =
      2 * a - 1 / ν * Real.exp (evenExt w y) * evenExt f y := by
  refine ⟨evenExt_hasDerivAt (fun t ht => (hS.ode t ht).1) hS.nf y,
    oddExt_hasDerivAt (fun t ht => (hS.ode t ht).2.1) hS.nf y,
    evenExt_hasDerivAt (fun t ht => (hS.ode t ht).2.2.1) hS.nw y,
    oddExt_hasDerivAt (fun t ht => (hS.ode t ht).2.2.2) hS.nw y, ?_, ?_⟩
  · have e1 : a * y * oddExt f' y = a * (|y| * f' |y|) := by rw [mul_assoc, mul_oddExt]
    rw [e1]
    simp only [steadyF2, evenExt]
    field_simp
    ring
  · have e1 : a * y * oddExt w' y = a * (|y| * w' |y|) := by rw [mul_assoc, mul_oddExt]
    rw [e1]
    simp only [steadyW2, evenExt]
    ring

/-! ### The raw equations at a point, for a general reference profile -/

lemma coprod_smul_id_eq (a b : ℝ) :
    (a • ContinuousLinearMap.id ℝ ℝ).coprod (b • ContinuousLinearMap.id ℝ ℝ) =
      a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ := by
  refine ContinuousLinearMap.ext fun p => ?_
  simp

/-- The point facts of a classical solution used by the chart: joint differentiability, the first
spatial derivative near the point, the second spatial derivative, and the equation. -/
lemma classical_point_facts {ν τmax : ℝ} {g : ℝ → ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν g F₀ T₀ τmax F T) {τ₀ X₀ : ℝ} (hτ : τ₀ ∈ Ioo 0 τmax) :
    (HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      (dTime F τ₀ X₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dSpace F τ₀ X₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ₀, X₀) ∧
      (∀ X, HasDerivAt (F τ₀) (dSpace F τ₀ X) X) ∧
      HasDerivAt (dSpace F τ₀) (dSpace2 F τ₀ X₀) X₀ ∧
      dTime F τ₀ X₀ = ν * dSpace2 F τ₀ X₀ - F τ₀ X₀ * g (T τ₀ X₀)) ∧
    (HasFDerivAt (fun p : ℝ × ℝ => T p.1 p.2)
      (dTime T τ₀ X₀ • ContinuousLinearMap.fst ℝ ℝ ℝ +
        dSpace T τ₀ X₀ • ContinuousLinearMap.snd ℝ ℝ ℝ) (τ₀, X₀) ∧
      (∀ X, HasDerivAt (T τ₀) (dSpace T τ₀ X) X) ∧
      HasDerivAt (dSpace T τ₀) (dSpace2 T τ₀ X₀) X₀ ∧
      dTime T τ₀ X₀ = dSpace2 T τ₀ X₀ + F τ₀ X₀ * g (T τ₀ X₀)) := by
  have hS : IsOpen (Ioo 0 τmax ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hp : (τ₀, X₀) ∈ Ioo 0 τmax ×ˢ (univ : Set ℝ) := ⟨hτ, mem_univ _⟩
  refine ⟨⟨?_, ?_, ?_, hsol.pde_F τ₀ hτ X₀⟩, ⟨?_, ?_, ?_, hsol.pde_T τ₀ hτ X₀⟩⟩
  · have h := hasFDerivAt_uncurry_of_partials (U := F) (Ut := dTime F) (Ux := dSpace F) hS
      (fun p hp => (hsol.diffTime_F p.1 hp.1 p.2).hasDerivAt)
      (fun p hp => ((hsol.contDiffSpace_F p.1 hp.1).differentiable two_ne_zero p.2).hasDerivAt)
      hsol.contDeriv_F.1 hsol.contDeriv_F.2.1 hp
    rw [coprod_smul_id_eq] at h
    exact h
  · exact fun X => ((hsol.contDiffSpace_F τ₀ hτ).differentiable two_ne_zero X).hasDerivAt
  · exact ((hsol.contDiffSpace_F τ₀ hτ).differentiable_deriv_two X₀).hasDerivAt
  · have h := hasFDerivAt_uncurry_of_partials (U := T) (Ut := dTime T) (Ux := dSpace T) hS
      (fun p hp => (hsol.diffTime_T p.1 hp.1 p.2).hasDerivAt)
      (fun p hp => ((hsol.contDiffSpace_T p.1 hp.1).differentiable two_ne_zero p.2).hasDerivAt)
      hsol.contDeriv_T.1 hsol.contDeriv_T.2.1 hp
    rw [coprod_smul_id_eq] at h
    exact h
  · exact fun X => ((hsol.contDiffSpace_T τ₀ hτ).differentiable two_ne_zero X).hasDerivAt
  · exact ((hsol.contDiffSpace_T τ₀ hτ).differentiable_deriv_two X₀).hasDerivAt

/-- The reaction factor `e^{v + Q_B(y_h + v)}`, `Q_B(z) = B[(1 + z/(ρB))^ρ − 1] − z`. -/
noncomputable def rawExp (ρ B yh v : ℝ) : ℝ :=
  Real.exp (v + (B * ((1 + (yh + v) / (ρ * B)) ^ ρ - 1) - (yh + v)))

/-- **The raw equations at a point** (`coldtrajv5:raw`), for a reference profile `(f, w)` that
satisfies the steady equations at `(s, x)` and `f_s = eḟ`, `w_s = eẇ`. With
`f + u = (q/L)F(τ, λx)`, `v = q(T(τ, λx) − Θ) − w + 𝒲 + 2h`, `y_h = w − 𝒲 − 2h`,
`𝔑 = E{(f + u)e^{v + Q_B(y_h + v)} − f}`: equations `(coldtrajv5:fullfuel)`, `(coldtrajv5:u)` and
`(coldtrajv5:v)` hold at `(s, x)`. -/
theorem coldtraj_raw_point {ν L ρ τmax : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ}
    (hsol : IsClassicalSolution ν (fun t => Real.exp (t ^ ρ)) F₀ T₀ τmax F T)
    (hL : 0 < L) (hνL : ν * L = 1) (hρ : 0 < ρ)
    {τ lam q Θ W h : ℝ → ℝ} {f w u v : ℝ → ℝ → ℝ} {f' w' : ℝ → ℝ}
    {s x e Θs Ws hs aeff ε b c A a μ fdot wdot fxx wxx : ℝ}
    (hΘ0 : ∀ σ, 0 < Θ σ) (hqdef : ∀ σ, q σ = ρ * Θ σ ^ (ρ - 1))
    (hchart : ∀ σ, lam σ ^ 2 = Real.exp (W σ - Θ σ ^ ρ + 2 * h σ)) (hlam0 : 0 < lam s)
    (hτ : HasDerivAt τ (lam s ^ 2) s) (hτs : τ s ∈ Ioo 0 τmax)
    (hlam : HasDerivAt lam (-(aeff * lam s)) s) (hq : HasDerivAt q (ε * q s) s)
    (hΘ : HasDerivAt Θ Θs s) (hW : HasDerivAt W Ws s) (hh : HasDerivAt h hs s)
    (hA : A = 1 + 2 * b) (hc : c = 2 * a * b - hs) (haeff : aeff = a + c)
    (hε : ε = e + A * μ)
    (hfx : ∀ᶠ y in 𝓝 x, HasDerivAt (f s) (f' y) y) (hfxx : HasDerivAt f' fxx x)
    (hwx : ∀ᶠ y in 𝓝 x, HasDerivAt (w s) (w' y) y) (hwxx : HasDerivAt w' wxx x)
    (hfprof : ν * fxx - a * x * f' x = (Real.exp (w s x) - μ) * f s x)
    (hwprof : wxx - a * x * w' x = 2 * a - L * Real.exp (w s x) * f s x)
    (hfs : HasDerivAt (fun σ => f σ x) (e * fdot) s)
    (hws : HasDerivAt (fun σ => w σ x) (e * wdot) s)
    (hu : ∀ σ y, u σ y = q σ / L * F (τ σ) (lam σ * y) - f σ y)
    (hv : ∀ σ y, v σ y = q σ * (T (τ σ) (lam σ * y) - Θ σ) - w σ y + W σ + 2 * h σ)
    (hT0 : 0 ≤ T (τ s) (lam s * x)) :
    (∃ Φx : ℝ → ℝ, ∃ Φxx : ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => f s y + u s y) (Φx y) y) ∧
      HasDerivAt Φx Φxx x ∧
      HasDerivAt (fun σ => f σ x + u σ x)
        (ν * Φxx - aeff * x * Φx x +
          (ε - Real.exp (w s x) * rawExp ρ (Θ s ^ ρ) (w s x - W s - 2 * h s) (v s x)) *
            (f s x + u s x)) s) ∧
    (∃ ux : ℝ → ℝ, ∃ uxx : ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt (u s) (ux y) y) ∧ HasDerivAt ux uxx x ∧
      HasDerivAt (fun σ => u σ x)
        (ν * uxx - aeff * x * ux x + ε * u s x + e * (f s x - fdot) + 2 * μ * b * f s x +
          c * (-(x * f' x)) -
          Real.exp (w s x) * ((f s x + u s x) *
            rawExp ρ (Θ s ^ ρ) (w s x - W s - 2 * h s) (v s x) - f s x)) s) ∧
    (∃ vx : ℝ → ℝ, ∃ vxx : ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt (v s) (vx y) y) ∧ HasDerivAt vx vxx x ∧
      HasDerivAt (fun σ => v σ x)
        (vxx - aeff * x * vx x + ε * v s x + c * (-(x * w' x) - 2) +
          ε * (w s x - W s - 2 * h s) - e * wdot +
          L * (Real.exp (w s x) * ((f s x + u s x) *
            rawExp ρ (Θ s ^ ρ) (w s x - W s - 2 * h s) (v s x) - f s x))) s) := by
  have hL0 : L ≠ 0 := hL.ne'
  have hν : ν = 1 / L := by field_simp; linarith
  obtain ⟨⟨hFd, hFX, hFXX, hpdeF⟩, ⟨hTd, hTX, hTXX, hpdeT⟩⟩ :=
    classical_point_facts (X₀ := lam s * x) hsol hτs
  set R := Real.exp (T (τ s) (lam s * x) ^ ρ) with hRdef
  -- the chart scalars
  have hΘs0 := hΘ0 s
  have hq0 : 0 < q s := by rw [hqdef]; exact mul_pos hρ (Real.rpow_pos_of_pos hΘs0 _)
  have hqΘ : q s * Θ s = ρ * Θ s ^ ρ := by
    rw [hqdef, mul_assoc, ← Real.rpow_add_one hΘs0.ne']; congr 2; ring
  have hB : HasDerivAt (fun σ => Θ σ ^ ρ) (Θs * ρ * Θ s ^ (ρ - 1)) s :=
    hΘ.rpow_const (Or.inl hΘs0.ne')
  have hqΘs : q s * Θs = Θs * ρ * Θ s ^ (ρ - 1) := by rw [hqdef]; ring
  -- the reaction exponent
  set yh := w s x - W s - 2 * h s with hyh
  have hTform : T (τ s) (lam s * x) = Θ s + (yh + v s x) / q s := by
    rw [hv, hyh]; field_simp; ring
  have hreact : lam s ^ 2 * R = Real.exp (w s x) * rawExp ρ (Θ s ^ ρ) yh (v s x) := by
    rw [hRdef, rawExp]
    exact reaction_exponent_identity hΘs0 hρ rfl hqΘ hTform hT0 (hchart s) hyh
  -- the full fuel equation for `Φ = (q/L)F(τ, λx)`
  obtain ⟨hΦx, hΦxx, hΦs⟩ := rescaled_fuel_equation (F := F) (FX := dSpace F) (L := L) (ν := ν)
    (R := R) hτ hlam hq hFd (Eventually.of_forall hFX) hFXX hpdeF
  have hfu : ∀ σ y, f σ y + u σ y = q σ / L * F (τ σ) (lam σ * y) := fun σ y => by
    rw [hu]; ring
  have hΦ : (fun σ => f σ x + u σ x) = fun σ => q σ / L * F (τ σ) (lam σ * x) := by
    funext σ; exact hfu σ x
  have hΦy : (fun y => f s y + u s y) = fun y => q s / L * F (τ s) (lam s * y) := by
    funext y; exact hfu s y
  refine ⟨⟨fun y => q s / L * lam s * dSpace F (τ s) (lam s * y),
    q s / L * lam s ^ 2 * dSpace2 F (τ s) (lam s * x), ?_, hΦxx, ?_⟩, ?_, ?_⟩
  · rw [hΦy]; exact hΦx
  · rw [hΦ, hfu s x, ← hreact]; exact hΦs
  · -- the fuel perturbation
    have hfull : _ := hΦs
    have hUeq := rescaled_u_equation (Φ := fun σ y => q σ / L * F (τ σ) (lam σ * y)) (f := f)
      (s := s) (x := x) (ν := ν) (aeff := aeff) (a := a) (ε := ε) (e := e) (fdot := fdot) (μ := μ)
      (b := b) (c := c) (E := Real.exp (w s x)) (K := lam s ^ 2 * R)
      (Φx := q s / L * lam s * dSpace F (τ s) (lam s * x))
      (Φxx := q s / L * lam s ^ 2 * dSpace2 F (τ s) (lam s * x)) (fx := f' x) (fxx := fxx)
      hfull hfs rfl hfprof (by rw [hε, hA]; ring) (by rw [haeff]; ring)
    refine ⟨fun y => q s / L * lam s * dSpace F (τ s) (lam s * y) - f' y,
      q s / L * lam s ^ 2 * dSpace2 F (τ s) (lam s * x) - fxx, ?_, hΦxx.sub hfxx, ?_⟩
    · filter_upwards [hΦx, hfx] with y h1 h2
      have e1 : u s = fun y => q s / L * F (τ s) (lam s * y) - f s y := by funext y; exact hu s y
      rw [e1]; exact h1.sub h2
    · have e1 : (fun σ => u σ x) = fun σ => q σ / L * F (τ σ) (lam σ * x) - f σ x := by
        funext σ; exact hu σ x
      rw [e1]
      convert hUeq using 1
      have e2 : lam s ^ 2 * R * (q s / L * F (τ s) (lam s * x)) - Real.exp (w s x) * f s x =
          Real.exp (w s x) * ((f s x + u s x) * rawExp ρ (Θ s ^ ρ) yh (v s x) - f s x) := by
        rw [hreact, ← hfu s x]; ring
      rw [e2, hu s x]
  · -- the temperature perturbation
    have hVeq := rescaled_v_equation (T := T) (TX := dSpace T) (w₀ := w) (τ := τ) (lam := lam)
      (q := q) (Θ := Θ) (W := W) (h := h) (B := fun σ => Θ σ ^ ρ) (w₀' := w') (s := s) (x := x)
      (aeff := aeff) (a := a) (ε := ε) (L := L) (Rr := R) (Fval := F (τ s) (lam s * x))
      (Φ := q s / L * F (τ s) (lam s * x)) (fval := f s x) (E := Real.exp (w s x))
      (K := lam s ^ 2 * R) (e := e) (w0dot := wdot) (w0xx := wxx) (c := c)
      hlam0.ne' hτ hlam hq hΘ hW hh hB hqΘs (Eventually.of_forall hchart) hTd
      (Eventually.of_forall hTX) hTXX hpdeT (by field_simp) rfl hws hwx hwxx hwprof
      (by rw [haeff]; ring)
    obtain ⟨hvx, hvxx, hvs⟩ := hVeq
    have e1 : v s = fun y => q s * (T (τ s) (lam s * y) - Θ s) - w s y + W s + 2 * h s := by
      funext y; exact hv s y
    have e2 : (fun σ => v σ x) =
        fun σ => q σ * (T (τ σ) (lam σ * x) - Θ σ) - w σ x + W σ + 2 * h σ := by
      funext σ; exact hv σ x
    refine ⟨fun y => q s * lam s * dSpace T (τ s) (lam s * y) - w' y,
      q s * lam s ^ 2 * dSpace2 T (τ s) (lam s * x) - wxx, ?_, hvxx, ?_⟩
    · rw [e1]; exact hvx
    · rw [e2]
      convert hvs using 1
      have e3 : lam s ^ 2 * R * (q s / L * F (τ s) (lam s * x)) - Real.exp (w s x) * f s x =
          Real.exp (w s x) * ((f s x + u s x) * rawExp ρ (Θ s ^ ρ) yh (v s x) - f s x) := by
        rw [hreact, ← hfu s x]; ring
      rw [e3, hv s x]

/-! ### The constructed family as the reference profile -/

variable {K K' : ℝ → ℝ → ℝ}

/-- The reference fuel profile of the constructed family at parameter `β`, evenly extended to the
whole line. -/
noncomputable def refF (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ → ℝ :=
  evenExt (asmF K K' β ν (mZero K K' β ν))

/-- The spatial derivative of `refF` (the odd extension of the profile's `f'`). -/
noncomputable def refF' (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ → ℝ :=
  oddExt (asmF' K K' β ν (mZero K K' β ν))

/-- The reference thermal profile `w₀` of the constructed family, evenly extended. -/
noncomputable def refW (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ → ℝ :=
  evenExt (asmW K K' β ν (mZero K K' β ν))

/-- The spatial derivative of `refW`. -/
noncomputable def refW' (K K' : ℝ → ℝ → ℝ) (ν β : ℝ) : ℝ → ℝ :=
  oddExt (asmW' K K' β ν (mZero K K' β ν))

/-- **Lemma `coldtrajv5:raw` for the constructed family.** Let `(F, T)` be a nonnegative classical
physical solution of `F_τ = νF_XX − Fe^{T^ρ}`, `T_τ = T_XX + Fe^{T^ρ}` (`ν = L⁻¹`), and let the
chart obey `q = ρΘ^{ρ−1}`, `B = Θ^ρ`, `λ² = e^{𝒲 − B + 2h}`, `τ_s = λ²`, `−λ_s/λ = a_eff`,
`q_s/q = ε`, `β_s = eβ`, with `A = e^{2h} = 1 + 2b`, `c = 2ab − h_s`, `a_eff = a + c`,
`ε = e + Aμ`, where `a = a(β(s))`, `μ = μ(β(s))` are the family's parameters and the reference
profile `(f, w₀)` is the constructed profile at `β(s)` (evenly extended). Define the raw
perturbations by `F(τ, λx) = (L/q)(f + u)`, `T(τ, λx) = Θ + (w₀ − 𝒲 + v − 2h)/q`. Then at every
`(s, x)` with `β(s)` large, `(coldtrajv5:fullfuel)`, `(coldtrajv5:u)` and `(coldtrajv5:v)` hold
with `ḟ = β∂_βf`, `ẇ₀ = β∂_βw₀`, `𝔑 = E{(f + u)e^{v + Q_B(y_h + v)} − f}`; and if the physical
fuel is at most `F_*`, `β = Kq` and `K ≥ K_− > 0`, then `0 ≤ f + u ≤ F_*L⁻¹K_−⁻¹β`. -/
theorem coldtraj_raw_family (hF : ColdFamily K K') :
    ∃ β₁ > 0, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {L ρ τmax : ℝ} {F₀ T₀ : ℝ → ℝ} {F T : ℝ → ℝ → ℝ},
      IsClassicalSolution ν (fun t => Real.exp (t ^ ρ)) F₀ T₀ τmax F T → ν * L = 1 → 0 < ρ →
      ∀ {β τ lam q Θ W h : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} {s x e Θs Ws hs aeff ε b c A : ℝ},
      (∀ σ, 0 < Θ σ) → (∀ σ, q σ = ρ * Θ σ ^ (ρ - 1)) →
      (∀ σ, lam σ ^ 2 = Real.exp (W σ - Θ σ ^ ρ + 2 * h σ)) → 0 < lam s →
      β₁ ≤ β s → HasDerivAt β (e * β s) s →
      HasDerivAt τ (lam s ^ 2) s → τ s ∈ Ioo 0 τmax →
      HasDerivAt lam (-(aeff * lam s)) s → HasDerivAt q (ε * q s) s →
      HasDerivAt Θ Θs s → HasDerivAt W Ws s → HasDerivAt h hs s →
      A = Real.exp (2 * h s) → A = 1 + 2 * b → c = 2 * famA K K' ν (β s) * b - hs →
      aeff = famA K K' ν (β s) + c → ε = e + A * famMu K K' ν (β s) →
      (∀ σ y, u σ y = q σ / L * F (τ σ) (lam σ * y) - refF K K' ν (β σ) y) →
      (∀ σ y, v σ y = q σ * (T (τ σ) (lam σ * y) - Θ σ) - refW K K' ν (β σ) y + W σ +
        2 * h σ) →
      0 ≤ T (τ s) (lam s * x) →
      (∃ Φx : ℝ → ℝ, ∃ Φxx : ℝ,
        (∀ᶠ y in 𝓝 x, HasDerivAt (fun y => refF K K' ν (β s) y + u s y) (Φx y) y) ∧
        HasDerivAt Φx Φxx x ∧
        HasDerivAt (fun σ => refF K K' ν (β σ) x + u σ x)
          (ν * Φxx - aeff * x * Φx x +
            (ε - Real.exp (refW K K' ν (β s) x) *
              rawExp ρ (Θ s ^ ρ) (refW K K' ν (β s) x - W s - 2 * h s) (v s x)) *
              (refF K K' ν (β s) x + u s x)) s) ∧
      (∃ ux : ℝ → ℝ, ∃ uxx : ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt (u s) (ux y) y) ∧
        HasDerivAt ux uxx x ∧
        HasDerivAt (fun σ => u σ x)
          (ν * uxx - aeff * x * ux x + ε * u s x +
            e * (refF K K' ν (β s) x - β s * deriv (fun β' => refF K K' ν β' x) (β s)) +
            2 * famMu K K' ν (β s) * b * refF K K' ν (β s) x +
            c * (-(x * refF' K K' ν (β s) x)) -
            Real.exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (Θ s ^ ρ) (refW K K' ν (β s) x - W s - 2 * h s) (v s x) -
              refF K K' ν (β s) x)) s) ∧
      (∃ vx : ℝ → ℝ, ∃ vxx : ℝ, (∀ᶠ y in 𝓝 x, HasDerivAt (v s) (vx y) y) ∧
        HasDerivAt vx vxx x ∧
        HasDerivAt (fun σ => v σ x)
          (vxx - aeff * x * vx x + ε * v s x + c * (-(x * refW' K K' ν (β s) x) - 2) +
            ε * (refW K K' ν (β s) x - W s - 2 * h s) -
            e * (β s * deriv (fun β' => refW K K' ν β' x) (β s)) +
            L * (Real.exp (refW K K' ν (β s) x) * ((refF K K' ν (β s) x + u s x) *
              rawExp ρ (Θ s ^ ρ) (refW K K' ν (β s) x - W s - 2 * h s) (v s x) -
              refF K K' ν (β s) x))) s) ∧
      (∀ {Kc Km Fstar : ℝ}, β s = Kc * q s → 0 < Km → Km ≤ Kc →
        0 ≤ F (τ s) (lam s * x) → F (τ s) (lam s * x) ≤ Fstar →
        0 ≤ refF K K' ν (β s) x + u s x ∧
          refF K K' ν (β s) x + u s x ≤ Fstar / (L * Km) * β s) := by
  obtain ⟨βS, hS⟩ := steady_profile_family hF
  obtain ⟨βf, hβf, hfv⟩ := fuel_value_param hF
  obtain ⟨βw, hβw, hwv⟩ := thermal_value_param hF
  refine ⟨max (max βS 1) (max βf βw), lt_of_lt_of_le one_pos
    (le_trans (le_max_right _ _) (le_max_left _ _)), fun ν hν L ρ τmax F₀ T₀ F T hsol hνL hρ
    β τ lam q Θ W h u v s x e Θs Ws hs aeff ε b c A hΘ0 hqdef hchart hlam0 hβ1 hβ hτ hτs hlam
    hq hΘ hW hh hA1 hA hc haeff hε hu hv hT0 => ?_⟩
  simp only [max_le_iff] at hβ1
  obtain ⟨⟨hβS, -⟩, hβf', hβw'⟩ := hβ1
  have hν0 : 0 < ν := by linarith [hν.1]
  have hL : 0 < L := by
    by_contra hL
    have hL' : L ≤ 0 := not_lt.mp hL
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hν0.le hL']
  have hSP := hS (β s) hβS ν hν
  have hE := steady_even hSP hν0
  -- the parameter derivatives
  have hfd := hfv (β s) hβf' ν hν |x| (abs_nonneg x)
  have hwd := hwv (β s) hβw' ν hν |x| (abs_nonneg x)
  set Df := ν + ∫ t in (0 : ℝ)..|x|, deriv (fun β => asmF' K K' β ν (mZero K K' β ν) t) (β s)
    with hDf
  set Dw := deriv (fun β => asmW K K' β ν (mZero K K' β ν) 0) (β s) +
    ∫ t in (0 : ℝ)..|x|, deriv (fun β => asmW' K K' β ν (mZero K K' β ν) t) (β s) with hDw
  have hfd' : HasDerivAt (fun β' => refF K K' ν β' x) Df (β s) := hfd
  have hwd' : HasDerivAt (fun β' => refW K K' ν β' x) Dw (β s) := hwd
  have hfs : HasDerivAt (fun σ => refF K K' ν (β σ) x)
      (e * (β s * deriv (fun β' => refF K K' ν β' x) (β s))) s := by
    rw [hfd'.deriv]
    have : HasDerivAt (fun σ => refF K K' ν (β σ) x) (Df * (e * β s)) s := hfd'.comp s hβ
    convert this using 1; ring
  have hws : HasDerivAt (fun σ => refW K K' ν (β σ) x)
      (e * (β s * deriv (fun β' => refW K K' ν β' x) (β s))) s := by
    rw [hwd'.deriv]
    have : HasDerivAt (fun σ => refW K K' ν (β σ) x) (Dw * (e * β s)) s := hwd'.comp s hβ
    convert this using 1; ring
  have hLν : 1 / ν = L := by field_simp; linarith
  have hwprof := (hE x).2.2.2.2.2
  rw [hLν] at hwprof
  have main := coldtraj_raw_point (f := fun σ => refF K K' ν (β σ))
    (w := fun σ => refW K K' ν (β σ)) (f' := refF' K K' ν (β s)) (w' := refW' K K' ν (β s))
    (a := famA K K' ν (β s)) (μ := famMu K K' ν (β s)) hsol hL hνL hρ hΘ0 hqdef hchart hlam0 hτ
    hτs hlam hq hΘ hW hh hA hc haeff hε
    (Eventually.of_forall fun y => (hE y).1) (hE x).2.1
    (Eventually.of_forall fun y => (hE y).2.2.1) (hE x).2.2.2.1
    (hE x).2.2.2.2.1 hwprof hfs hws hu hv hT0
  refine ⟨main.1, main.2.1, main.2.2, fun {Kc Km Fstar} hβq hKm hKc hF0 hFs => ?_⟩
  have hfu : refF K K' ν (β s) x + u s x = q s / L * F (τ s) (lam s * x) := by rw [hu]; ring
  have hq0 : 0 < q s := by
    rw [hqdef]; exact mul_pos hρ (Real.rpow_pos_of_pos (hΘ0 s) _)
  rw [hfu]
  refine ⟨by positivity, ?_⟩
  have hFs0 : 0 ≤ Fstar := hF0.trans hFs
  exact fuel_cap_chain hL hq0 hKm hKc hβq (by field_simp) hFs hFs0

end ThermoBlowup
