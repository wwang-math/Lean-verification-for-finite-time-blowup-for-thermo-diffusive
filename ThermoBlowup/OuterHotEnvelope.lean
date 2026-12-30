/-
Copyright (c) 2026. All rights reserved.

# The hot cooperative envelope of the outer columns (`outerdiagv4:moments`)

* `coop_envelope_halfline`: for a real cooperative `2 × 2` system on `[R, ∞)`, a positive strict
  supersolution `B`, a positive growth supersolution `G` and a sequence `R_n → ∞` along which
  `|yᵢ(R_n)|/Gᵢ(R_n) → 0`, the bounds `|yᵢ(R)| ≤ Bᵢ(R)` propagate to `|yᵢ| ≤ Bᵢ` on `[R, ∞)`
  (compare with `B + εG` on `[R, R_n]` by `coop_comparison`, then `n → ∞`, `ε → 0`).
* `outer_hot_envelope`: the barriers of the paper, `Q₀ = (A(1 + x)^{1/4}, C_v)` and
  `Q_G = Q₀e^{3a(x² - x_h²)/8}`, are strict, respectively growth, supersolutions of the
  cooperative Kato system `u'' - (ax/ν)u' - ((E + λ - μ)/ν)u + (Ef/ν)v = 0`,
  `v'' - axv' - (λ - r)v + LEu = 0` on `x ≥ x_h ≥ 1` when `ax_h² ≥ 6`, `0 < ν ≤ 1`, `λ > μ`,
  `fC_v ≤ A(1 + x)^{1/4}/2` and `LEA(1 + x)^{1/4} + rC_v < λC_v`; hence the physical tail
  `(outerdiagv4:physicaltail)` `|u| ≤ A(1 + x)^{1/4}`, `|v| ≤ C_v` on `[x_h, ∞)`.
-/
import ThermoBlowup.OuterClassical

open Real Set Filter Topology

namespace ThermoBlowup

/-- **The cooperative envelope on a half-line.** -/
theorem coop_envelope_halfline {R : ℝ} {y₁ y₂ b₁ b₂ c₁ c₂ e₁ e₂ d₁ d₂ B₁ B₂ G₁ G₂ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hRU : Ici R ⊆ U)
    (hy₁ : ∀ x ∈ U, DifferentiableAt ℝ y₁ x) (hy₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₁) x)
    (hy₂ : ∀ x ∈ U, DifferentiableAt ℝ y₂ x) (hy₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv y₂) x)
    (hB₁ : ∀ x ∈ U, DifferentiableAt ℝ B₁ x) (hB₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv B₁) x)
    (hB₂ : ∀ x ∈ U, DifferentiableAt ℝ B₂ x) (hB₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv B₂) x)
    (hG₁ : ∀ x ∈ U, DifferentiableAt ℝ G₁ x) (hG₁' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv G₁) x)
    (hG₂ : ∀ x ∈ U, DifferentiableAt ℝ G₂ x) (hG₂' : ∀ x ∈ Ioi R, DifferentiableAt ℝ (deriv G₂) x)
    (heq₁ : ∀ x ∈ Ioi R, deriv (deriv y₁) x + b₁ x * deriv y₁ x - c₁ x * y₁ x + e₁ x * y₂ x = 0)
    (heq₂ : ∀ x ∈ Ioi R, deriv (deriv y₂) x + b₂ x * deriv y₂ x - c₂ x * y₂ x + e₂ x * y₁ x = 0)
    (he₁ : ∀ x ∈ Ioi R, |e₁ x| ≤ d₁ x) (he₂ : ∀ x ∈ Ioi R, |e₂ x| ≤ d₂ x)
    (hBpos₁ : ∀ x ∈ Ici R, 0 < B₁ x) (hBpos₂ : ∀ x ∈ Ici R, 0 < B₂ x)
    (hGpos₁ : ∀ x ∈ Ici R, 0 < G₁ x) (hGpos₂ : ∀ x ∈ Ici R, 0 < G₂ x)
    (hMB₁ : ∀ x ∈ Ioi R, deriv (deriv B₁) x + b₁ x * deriv B₁ x - c₁ x * B₁ x + d₁ x * B₂ x < 0)
    (hMB₂ : ∀ x ∈ Ioi R, deriv (deriv B₂) x + b₂ x * deriv B₂ x - c₂ x * B₂ x + d₂ x * B₁ x < 0)
    (hMG₁ : ∀ x ∈ Ioi R, deriv (deriv G₁) x + b₁ x * deriv G₁ x - c₁ x * G₁ x + d₁ x * G₂ x ≤ 0)
    (hMG₂ : ∀ x ∈ Ioi R, deriv (deriv G₂) x + b₂ x * deriv G₂ x - c₂ x * G₂ x + d₂ x * G₁ x ≤ 0)
    (hR₁ : |y₁ R| ≤ B₁ R) (hR₂ : |y₂ R| ≤ B₂ R) {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop)
    (hlim₁ : Tendsto (fun n => |y₁ (Rn n)| / G₁ (Rn n)) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun n => |y₂ (Rn n)| / G₂ (Rn n)) atTop (𝓝 0)) :
    ∀ x, R ≤ x → |y₁ x| ≤ B₁ x ∧ |y₂ x| ≤ B₂ x := by
  intro x hx
  have key : ∀ ε : ℝ, 0 < ε → |y₁ x| ≤ B₁ x + ε * G₁ x ∧ |y₂ x| ≤ B₂ x + ε * G₂ x := by
    intro ε hε
    obtain ⟨n, hn1, hn2, hn3⟩ := ((hRn.eventually (eventually_ge_atTop (x + 1))).and
      ((hlim₁.eventually (gt_mem_nhds hε)).and (hlim₂.eventually (gt_mem_nhds hε)))).exists
    set T := Rn n with hT
    have hxT : x ≤ T := by linarith
    have hRT : R ≤ T := hx.trans hxT
    have hG₁T := hGpos₁ T hRT
    have hG₂T := hGpos₂ T hRT
    have hs₁ : |y₁ T| < ε * G₁ T := by rwa [div_lt_iff₀ hG₁T] at hn2
    have hs₂ : |y₂ T| < ε * G₂ T := by rwa [div_lt_iff₀ hG₂T] at hn3
    have hsub : Icc R T ⊆ U := fun t ht => hRU ht.1
    have hIoo : ∀ t ∈ Ioo R T, t ∈ Ioi R := fun t ht => ht.1
    have hc := coop_comparison (R := R) (T := T) (C := 1) (ε := ε) (U := U)
      (B₁ := B₁) (B₂ := B₂) (G₁ := G₁) (G₂ := G₂)
      zero_le_one hε.le hU hsub hy₁ (fun t ht => hy₁' t (hIoo t ht))
      hy₂ (fun t ht => hy₂' t (hIoo t ht))
      hB₁ (fun t ht => hB₁' t (hIoo t ht)) hB₂ (fun t ht => hB₂' t (hIoo t ht))
      hG₁ (fun t ht => hG₁' t (hIoo t ht)) hG₂ (fun t ht => hG₂' t (hIoo t ht))
      (fun t ht => heq₁ t (hIoo t ht)) (fun t ht => heq₂ t (hIoo t ht))
      (fun t ht => he₁ t (hIoo t ht)) (fun t ht => he₂ t (hIoo t ht))
      (fun t ht => hBpos₁ t ht.1) (fun t ht => hBpos₂ t ht.1)
      (fun t ht => hMB₁ t (hIoo t ht)) (fun t ht => hMB₂ t (hIoo t ht))
      (fun t ht => hMG₁ t (hIoo t ht)) (fun t ht => hMG₂ t (hIoo t ht))
      (by have := hGpos₁ R (mem_Ici.mpr le_rfl); nlinarith)
      (by have := hGpos₂ R (mem_Ici.mpr le_rfl); nlinarith)
      (by have := hBpos₁ T hRT; nlinarith)
      (by have := hBpos₂ T hRT; nlinarith) x ⟨hx, hxT⟩
    simp only [one_mul] at hc
    exact hc
  constructor
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hGpos₁ x hx
    obtain ⟨h1, -⟩ := key (δ / (2 * G₁ x)) (by positivity)
    have : δ / (2 * G₁ x) * G₁ x = δ / 2 := by field_simp
    linarith
  · refine le_of_forall_pos_lt_add fun δ hδ => ?_
    have hgx := hGpos₂ x hx
    obtain ⟨-, h2⟩ := key (δ / (2 * G₂ x)) (by positivity)
    have : δ / (2 * G₂ x) * G₂ x = δ / 2 := by field_simp
    linarith

/-! ### The explicit hot barriers -/

/-- `p₀ = (1 + x)^{1/4}` and its derivatives for `x > -1`. -/
lemma p0_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / 4 : ℝ)) ((1 + x) ^ (1 / 4 : ℝ) / (4 * (1 + x))) x := by
  have h1x : 0 < 1 + x := by linarith
  have := ((hasDerivAt_id' x).const_add 1).rpow_const (p := (1 / 4 : ℝ)) (Or.inl h1x.ne')
  convert this using 1
  rw [Real.rpow_sub_one h1x.ne']
  field_simp

lemma p0d_hasDerivAt {x : ℝ} (hx : -1 < x) :
    HasDerivAt (fun x : ℝ => (1 + x) ^ (1 / 4 : ℝ) / (4 * (1 + x)))
      (-(3 / 16) * (1 + x) ^ (1 / 4 : ℝ) / (1 + x) ^ 2) x := by
  have h1x : 0 < 1 + x := by linarith
  have h2 : HasDerivAt (fun x : ℝ => 4 * (1 + x)) 4 x := by
    simpa using ((hasDerivAt_id' x).const_add 1).const_mul (4 : ℝ)
  have := (p0_hasDerivAt hx).div h2 (by positivity)
  convert this using 1
  field_simp
  ring

/-- The scalar parts of the barrier verification. -/
lemma hot_barrier_B1 {A p p' p'' x a ν E f lm Cv : ℝ} (hA : 0 < A) (hp : 0 < p) (hp' : 0 ≤ p')
    (hp'' : p'' ≤ 0) (hx : 0 ≤ x) (ha : 0 ≤ a) (hν : 0 < ν) (hE : 0 ≤ E) (hf : 0 ≤ f)
    (hlm : 0 < lm) (hfC : f * Cv ≤ A * p / 2) :
    A * p'' + -(a * x / ν) * (A * p') - (E + lm) / ν * (A * p) + E * f / ν * Cv < 0 := by
  have h1 : A * p'' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le hp''
  have h2 : 0 ≤ a * x / ν * (A * p') := by positivity
  have h3 : E * f / ν * Cv ≤ E / ν * (A * p / 2) := by
    have := mul_le_mul_of_nonneg_left hfC (div_nonneg hE hν.le)
    calc E * f / ν * Cv = E / ν * (f * Cv) := by ring
      _ ≤ E / ν * (A * p / 2) := this
  have h4 : 0 < lm / ν * (A * p) := by positivity
  have h5 : (E + lm) / ν * (A * p) = E / ν * (A * p) + lm / ν * (A * p) := by ring
  have h6 : 0 ≤ E / ν * (A * p / 2) := by positivity
  nlinarith

/-- **The physical hot tail of the outer columns** (`outerdiagv4:physicaltail`). -/
theorem outer_hot_envelope {u v E f r : ℝ → ℝ} {xh a ν lam μ L A Cv : ℝ} {U : Set ℝ}
    (hU : IsOpen U) (hRU : Ici xh ⊆ U) (hxh : 1 ≤ xh) (ha : 6 ≤ a)
    (hν : 0 < ν) (hν1 : ν ≤ 1) (hA : 0 < A) (hCv : 0 < Cv) (hlm : μ < lam) (hL : 0 ≤ L)
    (hu : ∀ x ∈ U, DifferentiableAt ℝ u x) (hu' : ∀ x ∈ Ioi xh, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ U, DifferentiableAt ℝ v x) (hv' : ∀ x ∈ Ioi xh, DifferentiableAt ℝ (deriv v) x)
    (hequ : ∀ x ∈ Ioi xh, deriv (deriv u) x + -(a * x / ν) * deriv u x -
      (E x + lam - μ) / ν * u x + E x * f x / ν * v x = 0)
    (heqv : ∀ x ∈ Ioi xh, deriv (deriv v) x + -(a * x) * deriv v x -
      (lam - r x) * v x + L * E x * u x = 0)
    (hE : ∀ x ∈ Ioi xh, 0 ≤ E x) (hf : ∀ x ∈ Ioi xh, 0 ≤ f x)
    (hfC : ∀ x ∈ Ioi xh, f x * Cv ≤ A * (1 + x) ^ (1 / 4 : ℝ) / 2)
    (hrow : ∀ x ∈ Ioi xh, L * E x * (A * (1 + x) ^ (1 / 4 : ℝ)) + r x * Cv < lam * Cv)
    (hRu : |u xh| ≤ A * (1 + xh) ^ (1 / 4 : ℝ)) (hRv : |v xh| ≤ Cv)
    {Rn : ℕ → ℝ} (hRn : Tendsto Rn atTop atTop)
    (hlimu : Tendsto (fun n => |u (Rn n)| / (A * (1 + Rn n) ^ (1 / 4 : ℝ) *
      Real.exp (3 * a * (Rn n ^ 2 - xh ^ 2) / 8))) atTop (𝓝 0))
    (hlimv : Tendsto (fun n => |v (Rn n)| / (Cv * Real.exp (3 * a * (Rn n ^ 2 - xh ^ 2) / 8)))
      atTop (𝓝 0)) :
    ∀ x, xh ≤ x → |u x| ≤ A * (1 + x) ^ (1 / 4 : ℝ) ∧ |v x| ≤ Cv := by
  have ha0 : 0 ≤ a := by linarith
  -- the barrier functions and their derivatives
  set p : ℝ → ℝ := fun x => (1 + x) ^ (1 / 4 : ℝ) with hpdef
  set p1 : ℝ → ℝ := fun x => (1 + x) ^ (1 / 4 : ℝ) / (4 * (1 + x)) with hp1def
  set gg : ℝ → ℝ := fun x => 3 * a * (x ^ 2 - xh ^ 2) / 8 with hgdef
  have hgd : ∀ x, HasDerivAt gg (3 * a * x / 4) x := by
    intro x
    have := (((hasDerivAt_pow 2 x).sub_const (xh ^ 2)).const_mul (3 * a)).div_const 8
    convert this using 1; simp; ring
  have hgdd : ∀ x, HasDerivAt (fun x => 3 * a * x / 4) (3 * a / 4) x := by
    intro x
    have := ((hasDerivAt_id' x).const_mul (3 * a)).div_const 4
    convert this using 1; simp
  -- the region
  have hpos : ∀ x ∈ Ici xh, -1 < x := fun x hx => by have : xh ≤ x := hx; linarith
  -- restrict to the open set `U ∩ Ioi (-1)`
  set V : Set ℝ := U ∩ Ioi (-1) with hV
  have hVo : IsOpen V := hU.inter isOpen_Ioi
  have hRV : Ici xh ⊆ V := fun x hx => ⟨hRU hx, hpos x hx⟩
  have hpd : ∀ x ∈ V, HasDerivAt p (p1 x) x := fun x hx => p0_hasDerivAt hx.2
  have hp1d : ∀ x ∈ V, HasDerivAt p1 (-(3 / 16) * p x / (1 + x) ^ 2) x := fun x hx =>
    p0d_hasDerivAt hx.2
  -- derivative identities on `V`
  have hdp : ∀ x ∈ V, deriv (fun x => A * p x) =ᶠ[𝓝 x] fun x => A * p1 x := by
    intro x hx
    filter_upwards [hVo.mem_nhds hx] with y hy
    exact ((hpd y hy).const_mul A).deriv
  have hB₁d : ∀ x ∈ V, deriv (fun x => A * p x) x = A * p1 x := fun x hx =>
    ((hpd x hx).const_mul A).deriv
  have hB₁dd : ∀ x ∈ V, deriv (deriv (fun x => A * p x)) x = A * (-(3 / 16) * p x / (1 + x) ^ 2) :=
    fun x hx => by
      rw [(hdp x hx).deriv_eq]
      exact ((hp1d x hx).const_mul A).deriv
  -- `G₁ = A p e^g`
  have hG₁d : ∀ x ∈ V, HasDerivAt (fun x => A * p x * Real.exp (gg x))
      (A * (p1 x + p x * (3 * a * x / 4)) * Real.exp (gg x)) x := by
    intro x hx
    exact (((hpd x hx).const_mul A).fun_mul (hgd x).exp).congr_deriv (by ring)
  have hG₁dd : ∀ x ∈ V, HasDerivAt (fun x => A * (p1 x + p x * (3 * a * x / 4)) * Real.exp (gg x))
      (A * ((-(3 / 16) * p x / (1 + x) ^ 2 + (p1 x * (3 * a * x / 4) + p x * (3 * a / 4))) +
        (p1 x + p x * (3 * a * x / 4)) * (3 * a * x / 4)) * Real.exp (gg x)) x := by
    intro x hx
    have h1 := ((hp1d x hx).fun_add ((hpd x hx).fun_mul (hgdd x))).const_mul A
    exact (h1.fun_mul (hgd x).exp).congr_deriv (by ring)
  have hdG₁ : ∀ x ∈ V, deriv (fun x => A * p x * Real.exp (gg x)) =ᶠ[𝓝 x]
      fun x => A * (p1 x + p x * (3 * a * x / 4)) * Real.exp (gg x) := by
    intro x hx
    filter_upwards [hVo.mem_nhds hx] with y hy
    exact (hG₁d y hy).deriv
  -- `G₂ = C_v e^g`
  have hG₂d : ∀ x, HasDerivAt (fun x => Cv * Real.exp (gg x)) (Cv * (Real.exp (gg x) *
      (3 * a * x / 4))) x := fun x => ((hgd x).exp).const_mul Cv
  have hG₂dd : ∀ x, HasDerivAt (fun x => Cv * (Real.exp (gg x) * (3 * a * x / 4)))
      (Cv * (Real.exp (gg x) * (3 * a * x / 4) * (3 * a * x / 4) + Real.exp (gg x) * (3 * a / 4))) x :=
    fun x => ((((hgd x).exp).fun_mul (hgdd x)).const_mul Cv).congr_deriv (by ring)
  have hdG₂ : deriv (fun x => Cv * Real.exp (gg x)) =
      fun x => Cv * (Real.exp (gg x) * (3 * a * x / 4)) := by
    funext y; exact (hG₂d y).deriv
  have hMB₁ : ∀ x ∈ Ioi xh, deriv (deriv (fun x => A * p x)) x + -(a * x / ν) * deriv (fun x => A * p x) x -
      (E x + lam - μ) / ν * (A * p x) + E x * f x / ν * Cv < 0 := by
    intro x hx
    have hxV := hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)))
    have hx1 : 1 ≤ x := le_trans hxh (le_of_lt hx)
    have h1x : 0 < 1 + x := by linarith
    rw [hB₁dd x hxV, hB₁d x hxV]
    have hp0 : 0 < p x := Real.rpow_pos_of_pos h1x _
    have hp1 : 0 ≤ p1 x := by simp only [hp1def]; positivity
    have hp2 : -(3 / 16) * p x / (1 + x) ^ 2 ≤ 0 := by
      have : 0 ≤ 3 / 16 * p x / (1 + x) ^ 2 := by positivity
      linarith [show -(3 / 16) * p x / (1 + x) ^ 2 = -(3 / 16 * p x / (1 + x) ^ 2) by ring]
    have := hot_barrier_B1 (A := A) (p := p x) (p' := p1 x) (p'' := -(3 / 16) * p x / (1 + x) ^ 2)
      (x := x) (a := a) (ν := ν) (E := E x) (f := f x) (lm := lam - μ) (Cv := Cv) hA hp0 hp1 hp2
      (by linarith) ha0 hν (hE x hx) (hf x hx) (by linarith) (hfC x hx)
    have e : (E x + lam - μ) / ν * (A * p x) = (E x + (lam - μ)) / ν * (A * p x) := by ring
    linarith

  have hMB₂ : ∀ x ∈ Ioi xh, deriv (deriv (fun _ : ℝ => Cv)) x + -(a * x) * deriv (fun _ : ℝ => Cv) x -
      (lam - r x) * Cv + L * E x * (A * p x) < 0 := by
    intro x hx
    simp only [deriv_const', mul_zero, add_zero]
    have := hrow x hx
    nlinarith

  have hMG₁ : ∀ x ∈ Ioi xh, deriv (deriv (fun x => A * p x * Real.exp (gg x))) x +
      -(a * x / ν) * deriv (fun x => A * p x * Real.exp (gg x)) x -
      (E x + lam - μ) / ν * (A * p x * Real.exp (gg x)) +
      E x * f x / ν * (Cv * Real.exp (gg x)) ≤ 0 := by
    intro x hx
    have hxV := hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx)))
    have hx1 : 1 ≤ x := le_trans hxh (le_of_lt hx)
    have h1x : 0 < 1 + x := by linarith
    rw [(hdG₁ x hxV).deriv_eq, (hG₁dd x hxV).deriv, (hG₁d x hxV).deriv]
    have hp0 : 0 < p x := Real.rpow_pos_of_pos h1x _
    have hp1e : p1 x = p x / (4 * (1 + x)) := rfl
    have he := Real.exp_pos (gg x)
    -- the strict part of the first row
    have hp1 : 0 ≤ p1 x := by rw [hp1e]; positivity
    have hp2 : -(3 / 16) * p x / (1 + x) ^ 2 ≤ 0 := by
      have : 0 ≤ 3 / 16 * p x / (1 + x) ^ 2 := by positivity
      linarith [show -(3 / 16) * p x / (1 + x) ^ 2 = -(3 / 16 * p x / (1 + x) ^ 2) by ring]
    have hstrict := hot_barrier_B1 (A := A) (p := p x) (p' := p1 x)
      (p'' := -(3 / 16) * p x / (1 + x) ^ 2) (x := x) (a := a) (ν := ν) (E := E x) (f := f x)
      (lm := lam - μ) (Cv := Cv) hA hp0 hp1 hp2 (by linarith) ha0 hν (hE x hx) (hf x hx)
      (by linarith) (hfC x hx)
    -- the extra terms from the exponential are nonpositive
    have hax : 6 * x ≤ a * x ^ 2 := by
      have h1 : 6 * x ≤ 6 * x ^ 2 := by nlinarith
      have h2 : 6 * x ^ 2 ≤ a * x ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
      linarith
    have hextra : 2 * (3 * a * x / 4) * (A * p1 x) +
        (3 * a / 4 + (3 * a * x / 4) ^ 2 - a * x / ν * (3 * a * x / 4)) * (A * p x) ≤ 0 := by
      have hpx : p1 x ≤ p x / 4 := by
        rw [hp1e, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have hν' : a * x / ν * (3 * a * x / 4) ≥ 3 * a ^ 2 * x ^ 2 / 4 := by
        have : a * x / ν * (3 * a * x / 4) = 3 * a ^ 2 * x ^ 2 / 4 / ν := by field_simp
        rw [this, ge_iff_le, le_div_iff₀ hν]
        have : 0 ≤ 3 * a ^ 2 * x ^ 2 / 4 := by positivity
        nlinarith
      have h1 : 2 * (3 * a * x / 4) * (A * p1 x) ≤ 2 * (3 * a * x / 4) * (A * (p x / 4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hpx hA.le
      have h2 : (3 * a / 4 + (3 * a * x / 4) ^ 2 - a * x / ν * (3 * a * x / 4)) ≤
          3 * a / 4 - 3 * a ^ 2 * x ^ 2 / 16 := by nlinarith
      have h3 : (3 * a / 4 + (3 * a * x / 4) ^ 2 - a * x / ν * (3 * a * x / 4)) * (A * p x) ≤
          (3 * a / 4 - 3 * a ^ 2 * x ^ 2 / 16) * (A * p x) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : 2 * (3 * a * x / 4) * (A * (p x / 4)) +
          (3 * a / 4 - 3 * a ^ 2 * x ^ 2 / 16) * (A * p x) =
          3 * a / 16 * (A * p x) * (2 * x + 4 - a * x ^ 2) := by
        ring
      have h5 : 3 * a / 16 * (A * p x) * (2 * x + 4 - a * x ^ 2) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
        linarith
      linarith
    have hsum : (A * ((-(3 / 16) * p x / (1 + x) ^ 2 + (p1 x * (3 * a * x / 4) + p x * (3 * a / 4))) +
          (p1 x + p x * (3 * a * x / 4)) * (3 * a * x / 4)) * Real.exp (gg x)) +
        -(a * x / ν) * (A * (p1 x + p x * (3 * a * x / 4)) * Real.exp (gg x)) -
        (E x + lam - μ) / ν * (A * p x * Real.exp (gg x)) +
        E x * f x / ν * (Cv * Real.exp (gg x)) =
        Real.exp (gg x) * ((A * (-(3 / 16) * p x / (1 + x) ^ 2) + -(a * x / ν) * (A * p1 x) -
          (E x + (lam - μ)) / ν * (A * p x) + E x * f x / ν * Cv) +
          (2 * (3 * a * x / 4) * (A * p1 x) +
            (3 * a / 4 + (3 * a * x / 4) ^ 2 - a * x / ν * (3 * a * x / 4)) * (A * p x))) := by
      ring
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos he.le (by linarith)

  have hMG₂ : ∀ x ∈ Ioi xh, deriv (deriv (fun x => Cv * Real.exp (gg x))) x +
      -(a * x) * deriv (fun x => Cv * Real.exp (gg x)) x - (lam - r x) * (Cv * Real.exp (gg x)) +
      L * E x * (A * p x * Real.exp (gg x)) ≤ 0 := by
    intro x hx
    have hx1 : 1 ≤ x := le_trans hxh (le_of_lt hx)
    rw [hdG₂, (hG₂dd x).deriv]
    beta_reduce
    have he := Real.exp_pos (gg x)
    have hax : 4 ≤ a * x ^ 2 := by
      have h1 : 1 ≤ x ^ 2 := by nlinarith
      have h2 : 6 * 1 ≤ a * x ^ 2 := mul_le_mul ha h1 zero_le_one ha0
      linarith
    have hrw := hrow x hx
    have hsum : Cv * (Real.exp (gg x) * (3 * a * x / 4) * (3 * a * x / 4) +
          Real.exp (gg x) * (3 * a / 4)) + -(a * x) * (Cv * (Real.exp (gg x) * (3 * a * x / 4))) -
        (lam - r x) * (Cv * Real.exp (gg x)) + L * E x * (A * p x * Real.exp (gg x)) =
        Real.exp (gg x) * ((L * E x * (A * p x) + r x * Cv - lam * Cv) +
          Cv * (3 * a / 4 - 3 * a ^ 2 * x ^ 2 / 16)) := by ring
    rw [hsum]
    apply mul_nonpos_of_nonneg_of_nonpos he.le
    have : Cv * (3 * a / 4 - 3 * a ^ 2 * x ^ 2 / 16) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hCv.le
      nlinarith
    linarith

  -- apply the envelope theorem
  have hres := coop_envelope_halfline (R := xh) (U := V) (y₁ := u) (y₂ := v)
    (b₁ := fun x => -(a * x / ν)) (b₂ := fun x => -(a * x))
    (c₁ := fun x => (E x + lam - μ) / ν) (c₂ := fun x => lam - r x)
    (e₁ := fun x => E x * f x / ν) (e₂ := fun x => L * E x)
    (d₁ := fun x => E x * f x / ν) (d₂ := fun x => L * E x)
    (B₁ := fun x => A * p x) (B₂ := fun _ => Cv)
    (G₁ := fun x => A * p x * Real.exp (gg x)) (G₂ := fun x => Cv * Real.exp (gg x))
    hVo hRV (fun x hx => hu x hx.1) hu' (fun x hx => hv x hx.1) hv'
    (fun x hx => ((hpd x hx).const_mul A).differentiableAt)
    (fun x hx => by
      rw [(hdp x (hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx))))).differentiableAt_iff]
      exact ((hp1d x (hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx))))).const_mul A).differentiableAt)
    (fun _ _ => differentiableAt_const _)
    (fun x _ => by simp only [deriv_const']; exact differentiableAt_const _)
    (fun x hx => (hG₁d x hx).differentiableAt)
    (fun x hx => by
      rw [(hdG₁ x (hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx))))).differentiableAt_iff]
      exact (hG₁dd x (hRV (mem_Ici.mpr (le_of_lt (mem_Ioi.mp hx))))).differentiableAt)
    (fun x _ => (hG₂d x).differentiableAt)
    (fun x _ => by rw [hdG₂]; exact (hG₂dd x).differentiableAt)
    hequ heqv
    (fun x hx => le_of_eq (abs_of_nonneg (by have := hE x hx; have := hf x hx; positivity)))
    (fun x hx => le_of_eq (abs_of_nonneg (by have := hE x hx; positivity)))
    (fun x hx => mul_pos hA (Real.rpow_pos_of_pos (by linarith [hpos x hx]) _))
    (fun _ _ => hCv)
    (fun x hx => mul_pos (mul_pos hA (Real.rpow_pos_of_pos (by linarith [hpos x hx]) _))
      (Real.exp_pos _))
    (fun _ _ => mul_pos hCv (Real.exp_pos _))
    hMB₁ hMB₂ hMG₁ hMG₂ (by simpa [hpdef] using hRu) hRv hRn (by simpa [hpdef, hgdef] using hlimu)
    (by simpa [hgdef] using hlimv)
  intro x hx
  simpa [hpdef] using hres x hx

end ThermoBlowup
