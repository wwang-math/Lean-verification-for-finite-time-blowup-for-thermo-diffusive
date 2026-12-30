import ThermoBlowup.ChartFlow

/-!
# The localized fields as `C¹` functions of the chart variables

`V = χ(λx)Z` and `U = V + bF_a` as functions of the chart variables `p = ((β, K, k, τ), h)` and of the parameter `θ` of the
physical flow (Proposition `rc9:chart`(a)): continuous in `(θ, p, x)`, `C¹` in `p`, with locally uniform polynomial bounds in `x`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real ContDiff

namespace ThermoBlowup.ChartC1

open ThermoBlowup.Dyn ThermoBlowup.Reg ThermoBlowup.Exact ThermoBlowup.Modes

/-- The chart variables `((β, K, k, τ), h)`. -/
abbrev PV := (ℝ × ℝ × ℝ × ℝ) × ℝ

/-- The chart state with the variables `p`. -/
def st (p : PV) : ChartState := ⟨p.1.1, p.1.2.1, p.2, p.1.2.2.1, p.1.2.2.2⟩

/-- `β > 1`, `K > 0`. -/
def V₀ : Set PV := {p | 1 < p.1.1 ∧ 0 < p.1.2.1}

lemma isOpen_V₀ : IsOpen V₀ := by
  have h1 : IsOpen {p : PV | 1 < p.1.1} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {p : PV | 0 < p.1.2.1} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

section Scalars

variable {n : WithTop ℕ∞}

lemma cd_β : ContDiff ℝ n fun p : PV => p.1.1 := contDiff_fst.comp contDiff_fst
lemma cd_K : ContDiff ℝ n fun p : PV => p.1.2.1 := (contDiff_fst.comp contDiff_snd).comp contDiff_fst
lemma cd_k : ContDiff ℝ n fun p : PV => p.1.2.2.1 :=
  ((contDiff_fst.comp contDiff_snd).comp contDiff_snd).comp contDiff_fst
lemma cd_τ : ContDiff ℝ n fun p : PV => p.1.2.2.2 :=
  ((contDiff_snd.comp contDiff_snd).comp contDiff_snd).comp contDiff_fst
lemma cd_h : ContDiff ℝ n fun p : PV => p.2 := contDiff_snd

/-- **The chart scalars are smooth functions of the chart variables.** -/
lemma scalars_contDiffOn {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ContDiffOn ℝ 1 (fun p => (st p).q) V₀ ∧ ContDiffOn ℝ 1 (fun p => (st p).lam ρ) V₀ ∧
    ContDiffOn ℝ 1 (fun p => (st p).Theta ρ) V₀ ∧ ContDiffOn ℝ 1 (fun p => (st p).Wh) V₀ ∧
    ContDiffOn ℝ 1 (fun p => (st p).b) V₀ ∧ ContDiffOn ℝ 1 (fun p => (st p).B ρ) V₀ ∧
    ContDiffOn ℝ 1 (fun p => (st p).A) V₀ := by
  have hρ0 : (0 : ℝ) < ρ := by exact_mod_cast (by omega : 0 < ρ)
  have hβ : ContDiffOn ℝ 1 (fun p : PV => p.1.1) V₀ := cd_β.contDiffOn
  have hK : ContDiffOn ℝ 1 (fun p : PV => p.1.2.1) V₀ := cd_K.contDiffOn
  have hh : ContDiffOn ℝ 1 (fun p : PV => p.2) V₀ := cd_h.contDiffOn
  have hr : ContDiffOn ℝ 1 (fun p : PV => p.1.1 / ((ρ : ℝ) * p.1.2.1)) V₀ :=
    hβ.div (contDiffOn_const.mul hK) fun p hp => (mul_pos hρ0 hp.2).ne'
  have hr0 : ∀ p ∈ V₀, p.1.1 / ((ρ : ℝ) * p.1.2.1) ≠ 0 := fun p hp =>
    (div_pos (by linarith [hp.1]) (mul_pos hρ0 hp.2)).ne'
  have hB : ContDiffOn ℝ 1 (fun p => (st p).B ρ) V₀ := hr.rpow_const_of_ne hr0
  have hΘ : ContDiffOn ℝ 1 (fun p => (st p).Theta ρ) V₀ := hr.rpow_const_of_ne hr0
  have hl : ContDiffOn ℝ 1 (fun p : PV => Real.log p.1.1) V₀ := hβ.log fun p hp => by linarith [hp.1]
  have hW : ContDiffOn ℝ 1 (fun p : PV => calW p.1.1) V₀ := by
    have hll : ContDiffOn ℝ 1 (fun p : PV => Real.log (Real.log p.1.1)) V₀ :=
      hl.log fun p hp => (Real.log_pos hp.1).ne'
    exact (contDiffOn_const.mul hl).add (contDiffOn_const.mul hll)
  have h2h : ContDiffOn ℝ 1 (fun p : PV => 2 * p.2) V₀ := contDiffOn_const.mul hh
  refine ⟨hβ.div hK fun p hp => hp.2.ne', ?_, hΘ, hW.add h2h, (h2h.exp.sub contDiffOn_const).div_const 2, hB, h2h.exp⟩
  exact (((hW.sub hB).div_const 2).add hh).exp

end Scalars

variable {Θ : Type*} [TopologicalSpace Θ]

/-- The domain of the chart variables: `β > β₁`, `K > 0`, `|τ| < τ_max(θ)`. -/
def chartDom (β₁ : ℝ) (τmax : Θ → EReal) : Set (Θ × PV) :=
  {q | β₁ < q.2.1.1 ∧ 0 < q.2.1.2.1 ∧ ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1}

lemma chartDom_mono {β₁ β₂ : ℝ} (h : β₁ ≤ β₂) (τmax : Θ → EReal) : chartDom β₂ τmax ⊆ chartDom β₁ τmax :=
  fun _ hq => ⟨lt_of_le_of_lt h hq.1, hq.2⟩

lemma secOpen_chartDom (β₁ : ℝ) (τmax : Θ → EReal) : SecOpen (chartDom β₁ τmax) := by
  intro q hq
  have h1 : IsOpen {p : PV | β₁ < p.1.1} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {p : PV | 0 < p.1.2.1} := isOpen_lt continuous_const (by fun_prop)
  have h3 : IsOpen {p : PV | ((|p.1.2.2.2| : ℝ) : EReal) < τmax q.1} :=
    (isOpen_absLt (τmax q.1)).preimage (by fun_prop : Continuous fun p : PV => p.1.2.2.2)
  exact (h1.inter (h2.inter h3)).mem_nhds hq

/-- The derivative of a field with locally uniform support vanishes outside the support. -/
lemma supp_of_zero {Ω : Set (Θ × PV)} {g : Θ → PV → ℝ → ℝ} {g' : Θ → PV → ℝ → PV →L[ℝ] ℝ} (hg : XC1 Ω g g')
    {q : Θ × PV} (hq : q ∈ Ω) {x : ℝ} (hx : 0 ≤ x) (h : ∀ᶠ p in 𝓝 q.2, g q.1 p x = 0) : g' q.1 q.2 x = 0 := by
  have h1 := hg.der q hq x hx
  have h2 : HasFDerivAt (fun p => g q.1 p x) (0 : PV →L[ℝ] ℝ) q.2 :=
    (hasFDerivAt_const (0 : ℝ) q.2).congr_of_eventuallyEq h
  exact h1.unique h2

set_option maxHeartbeats 1000000 in
/-- **The fields `V`, `U` in the chart variables**: continuous in `(θ, p, x)` with their derivative in `p`, and locally
uniformly polynomially bounded in `x`. -/
theorem field_C1 {ν : ℝ} (hν : ν ∈ Icc (1 / 2 : ℝ) 1) {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ β₁ : ℝ, 1 < β₁ ∧ ∀ {Θ : Type} [TopologicalSpace Θ] {τmax : Θ → EReal} {F Ft Fx T Tt Tx : Θ → ℝ → ℝ → ℝ},
      FlowC1 τmax F Ft Fx → FlowC1 τmax T Tt Tx → ∀ {R : ℝ} {χ : ℝ → ℝ}, IsPhysCutoff R χ →
      ∃ Vu Vv Uu Uv : Θ → PV → ℝ → PV →L[ℝ] ℝ,
        (XC1 (chartDom β₁ τmax) (fun θ p x => (st p).cutVu ν ρ χ (F θ) x) Vu ∧
          LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).cutVu ν ρ χ (F θ) x) Vu) ∧
        (XC1 (chartDom β₁ τmax) (fun θ p x => (st p).cutVv ν ρ χ (T θ) x) Vv ∧
          LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).cutVv ν ρ χ (T θ) x) Vv) ∧
        (XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu ∧
          LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUu ν ρ χ (F θ) x) Uu) ∧
        (XC1 (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv ∧
          LocPoly (chartDom β₁ τmax) (fun θ p x => (st p).augUv ν ρ χ (T θ) x) Uv) ∧
        ∀ q₀ ∈ chartDom β₁ τmax, ∃ X₀ : ℝ, ∀ᶠ q in 𝓝[chartDom β₁ τmax] q₀, ∀ x, X₀ < x →
          (st q.2).cutVu ν ρ χ (F q.1) x = 0 ∧ (st q.2).cutVv ν ρ χ (T q.1) x = 0 := by
  obtain ⟨β₂, hf, -, hw, -⟩ := profile_joint hν
  obtain ⟨C, β₃, hC, hbd, jU, jV, -⟩ := scaling_column_C1 hν
  obtain ⟨β₄, -, hloc⟩ := scale_locally_bounded hν
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, β₁ = max (max β₂ β₃) (max β₄ 2) := ⟨_, rfl⟩
  refine ⟨β₁, by rw [hβ₁]; exact lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro Θ _ τmax F Ft Fx T Tt Tx hF hT R χ hχ
  obtain ⟨Ω, hΩ⟩ : ∃ Ω, Ω = chartDom β₁ τmax := ⟨_, rfl⟩
  rw [← hΩ]
  have hlarge : ∀ q ∈ Ω, β₂ < q.2.1.1 ∧ β₃ < q.2.1.1 ∧ β₄ < q.2.1.1 ∧ 1 < q.2.1.1 ∧ q.2 ∈ V₀ ∧
      ((|q.2.1.2.2.2| : ℝ) : EReal) < τmax q.1 := by
    intro q hq
    rw [hΩ] at hq
    have h1 := hq.1
    rw [hβ₁] at h1
    simp only [max_lt_iff] at h1
    exact ⟨h1.1.1, h1.1.2, h1.2.1, by linarith [h1.2.2], ⟨by linarith [h1.2.2], hq.2.1⟩, hq.2.2⟩
  have hV : ∀ q ∈ Ω, q.2 ∈ V₀ := fun q hq => (hlarge q hq).2.2.2.2.1
  have hs : SecOpen Ω := by rw [hΩ]; exact secOpen_chartDom β₁ τmax
  obtain ⟨cq, cl, cΘ, cW, cb, -, -⟩ := scalars_contDiffOn hρ
  -- scalar functions
  have sβ := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_univ (cd_β (n := 1)).contDiffOn fun _ _ => mem_univ _
  have sτ := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_univ (cd_τ (n := 1)).contDiffOn fun _ _ => mem_univ _
  have sq := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_V₀ cq hV
  have sl := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_V₀ cl hV
  have sΘ := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_V₀ cΘ hV
  have sW := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_V₀ cW hV
  have sb := SC1.of_contDiffOn (Θ := Θ) (Ω := Ω) isOpen_V₀ cb hV
  have sν : SC1 Ω (fun (_ : Θ) (_ : PV) => ν) (fun _ _ => 0) := SC1.const ν
  -- fields
  have hχ1 : ContDiff ℝ 1 χ := hχ.1.of_le (by exact_mod_cast le_top)
  have jχ := XC1.cut hχ1 sl
  have jF := XC1.phys hF sτ sl fun q hq => (hlarge q hq).2.2.2.2.2
  have jT := XC1.phys hT sτ sl fun q hq => (hlarge q hq).2.2.2.2.2
  have jf := XC1.param hf sβ fun q hq => (hlarge q hq).1
  have jw := XC1.param hw sβ fun q hq => (hlarge q hq).1
  have jFu := XC1.param jU sβ fun q hq => (hlarge q hq).2.1
  have jFv := XC1.param jV sβ fun q hq => (hlarge q hq).2.1
  have jVu := jχ.mul (((XC1.scalar (sq.mul sν)).mul jF).sub jf)
  have jVv := jχ.mul ((((XC1.scalar sq).mul (jT.sub (XC1.scalar sΘ))).sub jw).add (XC1.scalar sW))
  -- the common support
  have hsupp : ∀ q₀ ∈ Ω, ∃ X₀ : ℝ, 0 ≤ X₀ ∧ ∀ᶠ q in 𝓝[Ω] q₀, ∀ x, X₀ < x →
      ∀ᶠ p in 𝓝 q.2, χ ((st p).lam ρ * x) = 0 := by
    intro q₀ h₀
    have hl0 : 0 < (st q₀.2).lam ρ := Real.exp_pos _
    refine ⟨4 * |R| / (st q₀.2).lam ρ, by positivity, ?_⟩
    have h1 : ∀ᶠ q in 𝓝[Ω] q₀, (st q₀.2).lam ρ / 2 < (st q.2).lam ρ :=
      (sl.cont q₀ h₀).eventually (lt_mem_nhds (by show (st q₀.2).lam ρ / 2 < (st q₀.2).lam ρ; linarith))
    filter_upwards [h1, self_mem_nhdsWithin] with q a hq x hx
    have h2 : ContinuousAt (fun p => (st p).lam ρ) q.2 := cl.continuousOn.continuousAt (isOpen_V₀.mem_nhds (hV q hq))
    filter_upwards [h2.eventually (lt_mem_nhds a)] with p hp
    rw [div_lt_iff₀ hl0] at hx
    have hx0 : 0 < x := by
      by_contra h0
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h0) hl0.le
      linarith [abs_nonneg R]
    have h3 := mul_lt_mul_of_pos_right hp hx0
    exact (cutoff_far hχ (by linarith)).1
  have hz : ∀ {g : Θ → PV → ℝ → ℝ} {g' : Θ → PV → ℝ → PV →L[ℝ] ℝ}, XC1 Ω g g' →
      (∀ θ p x, χ ((st p).lam ρ * x) = 0 → g θ p x = 0) → LocPoly Ω g g' := by
    intro g g' hg h0
    refine LocPoly.of_support hg fun q₀ h₀ => ?_
    obtain ⟨X₀, hX0, h1⟩ := hsupp q₀ h₀
    refine ⟨X₀, ?_⟩
    filter_upwards [h1, self_mem_nhdsWithin] with q a hq x hx
    have h2 : ∀ᶠ p in 𝓝 q.2, g q.1 p x = 0 := (a x hx).mono fun p hp => h0 q.1 p x hp
    exact ⟨h2.self_of_nhds, supp_of_zero hg hq (hX0.trans hx.le) h2⟩
  have lVu := hz jVu fun θ p x h => by show χ ((st p).lam ρ * x) * _ = 0; rw [h, zero_mul]
  have lVv := hz jVv fun θ p x h => by show χ ((st p).lam ρ * x) * _ = 0; rw [h, zero_mul]
  -- the scaling column
  have hFb : ∀ q₀ ∈ Ω, ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ q in 𝓝[Ω] q₀, ∀ x, 0 ≤ x →
      |refFaU ν q.2.1.1 x| + |refFaV ν q.2.1.1 x| + |refFaDotU ν q.2.1.1 x| + |refFaDotV ν q.2.1.1 x| ≤
        A * (1 + x) ^ 3 := by
    intro q₀ h₀
    obtain ⟨A, hA, h1⟩ := hloc q₀.2.1.1 (hlarge q₀ h₀).2.2.1 C 7 3
    refine ⟨A, hA, ?_⟩
    have h2 : Tendsto (fun q : Θ × PV => q.2.1.1) (𝓝[Ω] q₀) (𝓝 q₀.2.1.1) := sβ.cont q₀ h₀
    filter_upwards [h2.eventually h1, self_mem_nhdsWithin] with q a hq x hx
    exact (hbd q.2.1.1 (hlarge q hq).2.1 x hx).trans (mul_le_mul_of_nonneg_right a (by positivity))
  have hnβ : ∀ q ∈ Ω, ‖fderiv ℝ (fun p : PV => p.1.1) q.2‖ ≤ 1 := by
    intro q _
    have e : fderiv ℝ (fun p : PV => p.1.1) q.2 =
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ) ℝ) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ × ℝ) ℝ)).hasFDerivAt.fderiv
    rw [e]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 := ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ × ℝ)
    have h2 := ContinuousLinearMap.norm_fst_le ℝ (ℝ × ℝ × ℝ × ℝ) ℝ
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hdot : ∀ {q : Θ × PV}, q ∈ Ω → ∀ (φ : ℝ → ℝ → ℝ) (x : ℝ),
      ‖deriv (fun r => φ r x) q.2.1.1 • fderiv ℝ (fun p : PV => p.1.1) q.2‖ ≤ |refDot (fun r => φ r x) q.2.1.1| := by
    intro q hq φ x
    have h1 := (hlarge q hq).2.2.2.1
    rw [norm_smul, Real.norm_eq_abs]
    unfold refDot
    rw [abs_mul, abs_of_pos (by linarith : 0 < q.2.1.1)]
    calc |deriv (fun r => φ r x) q.2.1.1| * ‖fderiv ℝ (fun p : PV => p.1.1) q.2‖
        ≤ |deriv (fun r => φ r x) q.2.1.1| * 1 := mul_le_mul_of_nonneg_left (hnβ q hq) (abs_nonneg _)
      _ = 1 * |deriv (fun r => φ r x) q.2.1.1| := by ring
      _ ≤ q.2.1.1 * |deriv (fun r => φ r x) q.2.1.1| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg _)
  have lFu : LocPoly Ω (fun _ p x => refFaU ν p.1.1 x)
      (fun _ p x => deriv (fun r => refFaU ν r x) p.1.1 • fderiv ℝ (fun p : PV => p.1.1) p) := by
    intro q₀ h₀
    obtain ⟨A, hA, h1⟩ := hFb q₀ h₀
    refine ⟨A, 3, hA, ?_⟩
    filter_upwards [h1, self_mem_nhdsWithin] with q a hq x hx
    have h2 := a x hx
    have p1 := abs_nonneg (refFaU ν q.2.1.1 x)
    have p2 := abs_nonneg (refFaV ν q.2.1.1 x)
    have p3 := abs_nonneg (refFaDotU ν q.2.1.1 x)
    have p4 := abs_nonneg (refFaDotV ν q.2.1.1 x)
    refine ⟨by linarith, (hdot hq (refFaU ν) x).trans ?_⟩
    show |refFaDotU ν q.2.1.1 x| ≤ _
    linarith
  have lFv : LocPoly Ω (fun _ p x => refFaV ν p.1.1 x)
      (fun _ p x => deriv (fun r => refFaV ν r x) p.1.1 • fderiv ℝ (fun p : PV => p.1.1) p) := by
    intro q₀ h₀
    obtain ⟨A, hA, h1⟩ := hFb q₀ h₀
    refine ⟨A, 3, hA, ?_⟩
    filter_upwards [h1, self_mem_nhdsWithin] with q a hq x hx
    have h2 := a x hx
    have p1 := abs_nonneg (refFaU ν q.2.1.1 x)
    have p2 := abs_nonneg (refFaV ν q.2.1.1 x)
    have p3 := abs_nonneg (refFaDotU ν q.2.1.1 x)
    have p4 := abs_nonneg (refFaDotV ν q.2.1.1 x)
    refine ⟨by linarith, (hdot hq (refFaV ν) x).trans ?_⟩
    show |refFaDotV ν q.2.1.1 x| ≤ _
    linarith
  have jb := XC1.scalar sb
  have lb := LocPoly.scalar sb
  refine ⟨_, _, _, _, ⟨jVu, lVu⟩, ⟨jVv, lVv⟩, ⟨jVu.add (jb.mul jFu), lVu.add (lb.mul lFu)⟩,
    ⟨jVv.add (jb.mul jFv), lVv.add (lb.mul lFv)⟩, fun q₀ h₀ => ?_⟩
  obtain ⟨X₀, hX0, h1⟩ := hsupp q₀ h₀
  refine ⟨X₀, h1.mono fun q a x hx => ?_⟩
  have h2 := (a x hx).self_of_nhds
  exact ⟨by show χ ((st q.2).lam ρ * x) * _ = 0; rw [h2, zero_mul], by
    show χ ((st q.2).lam ρ * x) * _ = 0; rw [h2, zero_mul]⟩

end ThermoBlowup.ChartC1
