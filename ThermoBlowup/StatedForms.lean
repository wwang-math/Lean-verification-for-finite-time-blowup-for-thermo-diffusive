import ThermoBlowup.DynV1
import ThermoBlowup.ElementaryTools
import ThermoBlowup.HotTailAsymptotics
import ThermoBlowup.ThmBFamilyM
import ThermoBlowup.DirectRowsHot
import ThermoBlowup.ColdDepthFacts

/-!
# Three results in the form of the paper

The main estimates of these results are proved in other modules. Here they are put together in the form in which the paper states
them.

* `rc9_fuelid`, `rc9_fuelid_family`: Lemma `rc9:fuelid`, as an identity between functions, for a general reference fuel and for
  the constructed family;
* `htail_asymptotics_stated`: Lemma `htail:asymptotics` on `[R, ∞)` with the hypotheses and conclusions in `O`- and `o`-form;
* `directv4_cor239_family`: Corollary `directv4:cor:239` for the constructed family, for every pair of rows with the spectral
  bounds of the corollary.
-/

open Real Set Filter Topology MeasureTheory Asymptotics

namespace ThermoBlowup.Stated

/-! ### Lemma `rc9:fuelid` -/

/-- **Lemma `rc9:fuelid` (exact identity), as stated**: if `A_νf = (E − μ)f` with `A_ν = ν∂² − ax∂` and `f ≠ 0`, then for every
`C²` function `w` and every `λ`, `(λ − μ + E − A_ν)(fw) = f[λw − νw″ + (ax − 2νf′/f)w′]`. -/
theorem rc9_fuelid {ν a μ : ℝ} {f E w : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hf0 : ∀ x, f x ≠ 0)
    (hA : ∀ x, ν * deriv (deriv f) x - a * x * deriv f x = (E x - μ) * f x) (hw : ContDiff ℝ 2 w) (lam x : ℝ) :
    (lam - μ + E x) * (f x * w x) -
        (ν * deriv (deriv fun y => f y * w y) x - a * x * deriv (fun y => f y * w y) x) =
      f x * (lam * w x - ν * deriv (deriv w) x + (a * x - 2 * ν * deriv f x / f x) * deriv w x) := by
  have hfd : ∀ y, HasDerivAt f (deriv f y) y := fun y => (hf.differentiable (by norm_num) y).hasDerivAt
  have hwd : ∀ y, HasDerivAt w (deriv w y) y := fun y => (hw.differentiable (by norm_num) y).hasDerivAt
  have h2' : (1 : WithTop ℕ∞) + 1 = 2 := by norm_num
  have hf1 : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (by rw [h2']; exact hf)
  have hw1 : ContDiff ℝ 1 (deriv w) := ContDiff.deriv' (by rw [h2']; exact hw)
  have hfd2 : HasDerivAt (deriv f) (deriv (deriv f) x) x := (hf1.differentiable (by norm_num) x).hasDerivAt
  have hwd2 : HasDerivAt (deriv w) (deriv (deriv w) x) x := (hw1.differentiable (by norm_num) x).hasDerivAt
  have h1 : (deriv fun y => f y * w y) = fun y => deriv f y * w y + f y * deriv w y :=
    funext fun y => ((hfd y).fun_mul (hwd y)).deriv
  have h2 : deriv (deriv fun y => f y * w y) x =
      deriv (deriv f) x * w x + 2 * deriv f x * deriv w x + f x * deriv (deriv w) x := by
    rw [h1, ((hfd2.fun_mul (hwd x)).fun_add ((hfd x).fun_mul hwd2)).deriv]; ring
  rw [h2, h1]
  exact fuelid (hf0 x) (hA x)

/-! ### Lemma `htail:asymptotics` -/

/-- A continuous function on `[r, ∞)` that is `O(h)` at infinity, `h > 0` continuous, is bounded by `Ch` on `[r, ∞)`. -/
lemma bound_of_isBigO {g h : ℝ → ℝ} {r : ℝ} (hg : ContinuousOn g (Ici r)) (hh : ContinuousOn h (Ici r))
    (hpos : ∀ x ≥ r, 0 < h x) (hO : g =O[atTop] h) : ∃ C : ℝ, 0 < C ∧ ∀ x ≥ r, |g x| ≤ C * h x := by
  obtain ⟨c, hc⟩ := hO.bound
  obtain ⟨X, hX⟩ := eventually_atTop.mp hc
  have hsub : Icc r (max r X) ⊆ Ici r := fun x hx => hx.1
  have hq : ContinuousOn (fun x => |g x| / h x) (Icc r (max r X)) :=
    ((hg.mono hsub).abs).div (hh.mono hsub) fun x hx => (hpos x hx.1).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hq).bddAbove
  refine ⟨max (max c M) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun x hx => ?_⟩
  have h0 := hpos x hx
  rcases le_total x (max r X) with h1 | h1
  · have h2 := hM ⟨x, ⟨hx, h1⟩, rfl⟩
    rw [div_le_iff₀ h0] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) h0.le)
  · have h2 := hX x ((le_max_right _ _).trans h1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) h0.le)

set_option maxHeartbeats 1600000 in
/-- **Lemma `htail:asymptotics`, as stated.** Fix `a, ν, L > 0` and `0 < p = μ/a < 1`. Let `f > 0` and `w` be `C²` on `[R, ∞)`
(continuous on `[R, ∞)`, twice differentiable on `(R, ∞)`) and solve `νf″ − axf′ + (μ − e^w)f = 0`,
`w″ − axw′ + Le^wf − 2a = 0`. If `f` and `w` have at most polynomial growth and `e^w = O(x^{−2})`, there are `A, B > 0` with
`f = Ax^p(1 + (B − νp(p − 1))/(2a)·x^{−2} + o(x^{−2}))`, `w = log B − 2log x − LAB/(a(2 − p))·x^{p−2} + o(x^{p−2})` and
`e^wf = ABx^{p−2}(1 + o(1))`. In particular `f` is eventually increasing and unbounded, and `f/x^p` is decreasing on the
positive part of `[R, ∞)`. -/
theorem htail_asymptotics_stated {a ν μ L R : ℝ} (ha : 0 < a) (hν : 0 < ν) (hp0 : 0 < μ / a) (hp1 : μ / a < 1) (hL : 0 < L)
    {f f' f'' w w' w'' : ℝ → ℝ} (hfc : ContinuousOn f (Ici R)) (hwc : ContinuousOn w (Ici R))
    (hf : ∀ x > R, HasDerivAt f (f' x) x) (hf' : ∀ x > R, HasDerivAt f' (f'' x) x)
    (hw : ∀ x > R, HasDerivAt w (w' x) x) (hw' : ∀ x > R, HasDerivAt w' (w'' x) x)
    (hfode : ∀ x > R, ν * f'' x - a * x * f' x + (μ - exp (w x)) * f x = 0)
    (hwode : ∀ x > R, w'' x - a * x * w' x + L * exp (w x) * f x - 2 * a = 0)
    (hfpos : ∀ x ≥ R, 0 < f x) (hfpoly : ∃ N : ℕ, f =O[atTop] fun x => x ^ N) (hwpoly : ∃ N : ℕ, w =O[atTop] fun x => x ^ N)
    (hE : (fun x => exp (w x)) =O[atTop] fun x => (x ^ 2)⁻¹) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      (fun x => f x / (A * x ^ (μ / a)) - (1 + (B - ν * (μ / a) * (μ / a - 1)) / (2 * a) * (x ^ 2)⁻¹)) =o[atTop]
        (fun x => (x ^ 2)⁻¹) ∧
      (fun x => w x - (log B - 2 * log x - L * A * B / (a * (2 - μ / a)) * x ^ (μ / a - 2))) =o[atTop]
        (fun x => x ^ (μ / a - 2)) ∧
      (fun x => exp (w x) * f x) ~[atTop] (fun x => A * B * x ^ (μ / a - 2)) ∧
      (∀ᶠ x in atTop, 0 < f' x) ∧ Tendsto f atTop atTop ∧
      StrictAntiOn (fun x => f x / x ^ (μ / a)) (Ici R ∩ Ioi 0) := by
  have hμ : 0 < μ := by have := mul_pos hp0 ha; rwa [div_mul_cancel₀ _ ha.ne'] at this
  have hμa : μ < a := by rwa [div_lt_one ha] at hp1
  obtain ⟨N₁, hN₁⟩ := hfpoly
  obtain ⟨N₂, hN₂⟩ := hwpoly
  -- the theorem of `HotTailAsymptotics.lean` on `[r, ∞)` for every `r > max R 0`
  have key : ∀ r, R < r → 0 < r → ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
      Tendsto (fun x => x ^ 2 * (f x / (A * x ^ (μ / a)) - 1)) atTop
        (𝓝 ((B - ν * (μ / a) * (μ / a - 1)) / (2 * a))) ∧
      Tendsto (fun x => x ^ (2 - μ / a) * (w x - (log B - 2 * log x))) atTop
        (𝓝 (-(L * A * B / (a * (2 - μ / a))))) ∧
      Tendsto (fun x => exp (w x) * f x / (A * B * x ^ (μ / a - 2))) atTop (𝓝 1) ∧
      StrictAntiOn (fun x => f x / x ^ (μ / a)) (Ici r) ∧
      (∀ᶠ x in atTop, 0 < f' x) ∧ Tendsto f atTop atTop := fun r hRr hr0 =>
    htail_asymptotics (a := a) (ν := ν) (μ := μ) (L := L) (R := r) (f := f) (f' := f') (f'' := f'') (w := w) (w' := w')
      (w'' := w'') ha hν hμ hμa hL hr0
      (fun x hx => hf x (hRr.trans_le hx)) (fun x hx => hf' x (hRr.trans_le hx)) (fun x hx => hw x (hRr.trans_le hx))
      (fun x hx => hw' x (hRr.trans_le hx)) (fun x hx => hfode x (hRr.trans_le hx)) (fun x hx => hwode x (hRr.trans_le hx))
      (fun x hx => hfpos x (hRr.le.trans hx))
      (by
        obtain ⟨C, hC, h⟩ := bound_of_isBigO (r := r) (hfc.mono (Ici_subset_Ici.mpr hRr.le)) (by fun_prop)
          (fun x hx => pow_pos (hr0.trans_le hx) N₁) hN₁
        refine ⟨C, N₁, fun x hx => (le_abs_self _).trans ((h x hx).trans ?_)⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0.le.trans hx) (by linarith) _) hC.le)
      (by
        obtain ⟨C, hC, h⟩ := bound_of_isBigO (r := r) (hwc.mono (Ici_subset_Ici.mpr hRr.le)) (by fun_prop)
          (fun x hx => pow_pos (hr0.trans_le hx) N₂) hN₂
        refine ⟨C, N₂, fun x hx => (h x hx).trans ?_⟩
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hr0.le.trans hx) (by linarith) _) hC.le)
      (by
        obtain ⟨C, hC, h⟩ := bound_of_isBigO (r := r) (g := fun x => exp (w x)) (h := fun x => (x ^ 2)⁻¹)
          ((hwc.mono (Ici_subset_Ici.mpr hRr.le)).rexp)
          ((continuousOn_pow 2).inv₀ fun x hx => (pow_pos (hr0.trans_le hx) 2).ne')
          (fun x hx => inv_pos.mpr (pow_pos (hr0.trans_le hx) 2)) hE
        refine ⟨C, fun x hx => (le_abs_self _).trans ((h x hx).trans (le_of_eq ?_))⟩
        rw [div_eq_mul_inv])
  obtain ⟨r, hr, hr0⟩ : ∃ r, R < r ∧ 0 < r := ⟨max R 0 + 1, by linarith [le_max_left R 0], by linarith [le_max_right R 0]⟩
  obtain ⟨A, B, hA, hB, h1, h2, h3, -, h5, h6⟩ := key r hr hr0
  refine ⟨A, B, hA, hB, ?_, ?_, ?_, h5, h6, ?_⟩
  · rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop 0] with x hx h0
      exact absurd h0 (inv_ne_zero (pow_pos hx 2).ne'))]
    have h7 := h1.sub_const ((B - ν * (μ / a) * (μ / a - 1)) / (2 * a))
    rw [sub_self] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have hx2 : x ^ 2 * (x ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_pos hx 2).ne'
    rw [div_inv_eq_mul]
    linear_combination ((B - ν * (μ / a) * (μ / a - 1)) / (2 * a)) * hx2
  · rw [isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop 0] with x hx h0
      exact absurd h0 (rpow_pos_of_pos hx _).ne')]
    have h7 := h2.sub_const (-(L * A * B / (a * (2 - μ / a))))
    rw [sub_self] at h7
    refine h7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    have e1 : x ^ (μ / a - 2) = (x ^ (2 - μ / a))⁻¹ := by rw [← rpow_neg hx.le]; congr 1; ring
    have h8 : x ^ (2 - μ / a) ≠ 0 := (rpow_pos_of_pos hx _).ne'
    rw [e1, div_inv_eq_mul]
    have e2 : x ^ (2 - μ / a) * (x ^ (2 - μ / a))⁻¹ = 1 := mul_inv_cancel₀ h8
    linear_combination (-(L * A * B / (a * (2 - μ / a)))) * e2
  · rw [isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop 0] with x hx
      exact (mul_pos (mul_pos hA hB) (rpow_pos_of_pos hx _)).ne')]
    exact h3
  · have hanti : ∀ r, R < r → 0 < r → StrictAntiOn (fun x => f x / x ^ (μ / a)) (Ici r) := fun r hr hr0 => by
      obtain ⟨_, _, _, _, _, _, _, h7, _⟩ := key r hr hr0
      exact h7
    intro x hx y hy hxy
    rcases eq_or_lt_of_le (mem_Ici.mp hx.1) with h7 | h7
    · -- `x = R > 0`
      obtain ⟨z, hz1, hz2⟩ := exists_between hxy
      have hx0 : 0 < x := hx.2
      have h8 := hanti z (by rw [h7]; exact hz1) (hx0.trans hz1) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hz2.le) hz2
      refine lt_of_lt_of_le h8 ?_
      have hcq : ContinuousWithinAt (fun t => f t / t ^ (μ / a)) (Ioi x) x := by
        refine ContinuousWithinAt.div ?_ ?_ (rpow_pos_of_pos hx0 _).ne'
        · exact (hfc x hx.1).mono fun t ht => mem_Ici.mpr ((mem_Ici.mp hx.1).trans (le_of_lt (mem_Ioi.mp ht)))
        · exact (continuousAt_rpow_const x _ (Or.inl hx0.ne')).continuousWithinAt
      refine ge_of_tendsto hcq ?_
      filter_upwards [Ioo_mem_nhdsGT hz1] with t ht
      exact (hanti t (by rw [h7]; exact ht.1) (hx0.trans ht.1) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht.2.le) ht.2).le
    · exact hanti x h7 hx.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hxy.le) hxy

/-- **Lemma `rc9:fuelid` for the constructed family**: with the reference fuel `f`, `E = e^w`, `a`, `μ` of the family, for all
large `β`, uniformly in `ν ∈ [1/2, 1]`, for every `C²` function `w` on the line, every `λ` and every `x`. -/
theorem rc9_fuelid_family : ∃ β₀ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₀, ∀ w : ℝ → ℝ, ContDiff ℝ 2 w → ∀ lam x : ℝ,
    let f := Dyn.profF ν β
    let a := Dyn.refA ν β
    let μ := Dyn.refMu ν β
    let E := Dyn.profEvalE ν β
    let A := fun (g : ℝ → ℝ) (y : ℝ) => ν * deriv (deriv g) y - a * y * deriv g y
    (lam - μ + E x) * (f x * w x) - A (fun y => f y * w y) x =
      f x * (lam * w x - ν * deriv (deriv w) x + (a * x - 2 * ν * deriv f x / f x) * deriv w x) := by
  obtain ⟨β₁, -, h1⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨β₂, h2⟩ := ProfileC1.assemblev3_theorem Dyn.canonColdFamily
  refine ⟨max β₁ β₂, fun ν hν β hβ w hw lam x => ?_⟩
  have hν0 : ν ≠ 0 := by have := hν.1; linarith
  obtain ⟨hode, hfs, -⟩ := h1 ν hν β ((le_max_left _ _).trans hβ)
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := h2 ν hν
  obtain ⟨-, -, -, -, hpos, -⟩ := h3 β ((le_max_right _ _).trans hβ)
  have hf0 : ∀ y, Dyn.profF ν β y ≠ 0 := fun y => by
    have h4 : Dyn.profF ν β y = Dyn.profF ν β |y| := by
      rcases abs_choice y with h | h
      · rw [h]
      · rw [h, Dyn.V.profF_even]
    rw [h4, Dyn.V.profF_eq_pc1 (abs_nonneg y)]
    exact (hpos _ (abs_nonneg y)).ne'
  have hd1 : deriv (Dyn.profF ν β) = Dyn.profF' ν β := funext fun y => (hode y).1.deriv
  refine rc9_fuelid (f := Dyn.profF ν β) (E := Dyn.profEvalE ν β) (by exact_mod_cast contDiff_infty.mp hfs 2) hf0 (fun y => ?_)
    hw lam x
  rw [hd1, (hode y).2.1.deriv]
  unfold Dyn.profEvalE
  field_simp
  ring

/-! ### Corollary `directv4:cor:239` -/

/-- **Corollary `directv4:cor:239` for the constructed family.** Fix `ν ∈ [1/2, 1)` and a polynomial `N₁(a) = c₁(a + 1)^{k₁}`.
There are `K, k` such that for all large `β`, with the true scale `P` (`νP²/2 = max E`): if `ψ_s, ψ_μ` are nonzero real left
eigenrows of the frozen operator (Hypotheses `directv4:hyp:E`) with real eigenvalues `|λ_s| ≤ N₁(a)/P`, `|λ_μ| ≤ N₁(a)μ` and
`‖ψ_s‖ + ‖ψ_μ‖ ≤ N₁(a)`, then `‖C_r^*ψ_s‖_{L²(m)} ≤ K(a + 1)^k/P` and `‖C_r^*ψ_μ‖_{L²(m)} ≤ K(a + 1)^kμ`. (The normalization
`ψ_i(φ_j) = δ_{ij}` of the paper enters only through the bound of the norms.) -/
theorem directv4_cor239_family {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1)
    {c₁ : ℝ} (hc₁ : 0 ≤ c₁) (k₁ : ℕ) :
    ∃ (Kb : ℝ) (k : ℕ), 0 ≤ Kb ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ P : ℝ, 0 < P ∧
      (∀ x, 0 ≤ x → rowE K K' ν β x ≤ ν * P ^ 2 / 2) ∧ (∃ ξm, 0 ≤ ξm ∧ rowE K K' ν β ξm = ν * P ^ 2 / 2) ∧
      ∀ (ha : 0 < (mZero K K' β ν).2.2.2.1) (Pr Pr' : CoupledProfile) (lamS lamM : ℝ)
        (ψs ψm : (Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) →L[ℂ] ℂ),
        HypERow K K' ν β hν1 hν2 ha Pr lamS ψs → ψs ≠ 0 → HypERow K K' ν β hν1 hν2 ha Pr' lamM ψm → ψm ≠ 0 →
        |lamS| ≤ c₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ / P →
        |lamM| ≤ c₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ * famMu K K' ν β →
        ‖ψs‖ + ‖ψm‖ ≤ c₁ * ((mZero K K' β ν).2.2.2.1 + 1) ^ k₁ →
        (∃ wu wv : ouDomain ha, RowDensities ha ψs wu wv ∧
          √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowE K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x) ^ 2) ≤
            Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k / P) ∧
        ∃ wu wv : ouDomain ha, RowDensities ha ψm wu wv ∧
          √(∫ x in Ioi 0, gw (mZero K K' β ν).2.2.2.1 x * rowE K K' ν β x * (-rowRe ha wu x + ν⁻¹ * rowRe ha wv x) ^ 2) ≤
            Kb * ((mZero K K' β ν).2.2.2.1 + 1) ^ k * famMu K K' ν β := by
  have hν0 : 0 < ν := by linarith
  obtain ⟨Kb, hKb, β₁, h1⟩ := directv4_thmB_family hF hν1 hν2 (M := 100) le_rfl
  obtain ⟨Kc, hKc, β₂, h2⟩ := directv4_thmB_c_family hF hν1 hν2 (M := 100) le_rfl (c₀ := c₁ + 1) (by linarith) k₁
  obtain ⟨β₃, h3⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨(Kb * (c₁ + 1) + Kc) * c₁, 20 + 2 * k₁, by positivity, max (max β₁ β₂) β₃, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3⟩ := hβ
  obtain ⟨P, hP, hP1, hP2, h5⟩ := h1 β b1
  obtain ⟨P', hP', hP1', hP2', h6⟩ := h2 β b2
  refine ⟨P, hP, hP1, hP2, fun ha Pr Pr' lamS lamM ψs ψm hs hs0 hm hm0 hlS hlM hψ => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = (mZero K K' β ν).2.2.2.1 + 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith
  have hA0 : 0 < A := by linarith
  rw [← hA] at hlS hlM hψ ⊢
  have hns := norm_nonneg ψs
  have hnm := norm_nonneg ψm
  have hAk : 1 ≤ A ^ k₁ := one_le_pow₀ hA1
  constructor
  · obtain ⟨wu, wv, hd, -, -, h7⟩ := h5 ha Pr lamS ψs hs hs0
    rw [← hA] at h7
    refine ⟨wu, wv, hd, h7.trans ?_⟩
    have h8 : |lamS| + 1 / P ≤ (c₁ + 1) * A ^ k₁ / P := by
      have : 1 / P ≤ A ^ k₁ / P := div_le_div_of_nonneg_right hAk hP.le
      have e : (c₁ + 1) * A ^ k₁ / P = c₁ * A ^ k₁ / P + A ^ k₁ / P := by ring
      rw [e]; linarith
    have h9 : A ^ 18 ≤ A ^ 20 := pow_le_pow_right₀ hA1 (by norm_num)
    calc Kb * A ^ 18 * (|lamS| + 1 / P) * ‖ψs‖
        ≤ Kb * A ^ 20 * ((c₁ + 1) * A ^ k₁ / P) * (c₁ * A ^ k₁) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h9 hKb) h8 (by positivity) (by positivity)) (by linarith)
            hns (by positivity)
      _ = Kb * (c₁ + 1) * c₁ * A ^ (20 + 2 * k₁) / P := by rw [pow_add, pow_mul', sq]; ring
      _ ≤ (Kb * (c₁ + 1) + Kc) * c₁ * A ^ (20 + 2 * k₁) / P := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc₁) (by positivity))
            hP.le
          linarith
  · have hμ : 0 ≤ famMu K K' ν β := (h3 β b3 ν ⟨hν1, hν2.le⟩).hmu.le
    have hlM' : |lamM - famMu K K' ν β| ≤ (c₁ + 1) * A ^ k₁ * famMu K K' ν β := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hμ]
      have : famMu K K' ν β ≤ A ^ k₁ * famMu K K' ν β := le_mul_of_one_le_left hμ hAk
      calc _ ≤ c₁ * A ^ k₁ * famMu K K' ν β + A ^ k₁ * famMu K K' ν β := add_le_add hlM this
        _ = _ := by ring
    rw [hA] at hlM'
    obtain ⟨wu, wv, hd, -, h7⟩ := h6 ha Pr' lamM ψm hm hm0 hlM'
    rw [← hA] at h7
    refine ⟨wu, wv, hd, h7.trans ?_⟩
    calc Kc * A ^ (20 + k₁) * famMu K K' ν β * ‖ψm‖
        ≤ Kc * A ^ (20 + k₁) * famMu K K' ν β * (c₁ * A ^ k₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = Kc * c₁ * A ^ (20 + 2 * k₁) * famMu K K' ν β := by
          have e : A ^ (20 + 2 * k₁) = A ^ (20 + k₁) * A ^ k₁ := by rw [← pow_add]; congr 1; ring
          rw [e]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc₁) (by positivity)) hμ
          have : 0 ≤ Kb * (c₁ + 1) := by positivity
          linarith

end ThermoBlowup.Stated
