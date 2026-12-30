/-
# Parameter differentiation at a fixed cut (Lemma `matchv3:parameter-C1`)

Hold `Z` fixed and let the regional matching map depend on `β`: a map `F : V5 × ℝ → V5` whose
slice at `β₀` is the matching map `G̃` of `MatchClosure.lean`, jointly `C¹` (strictly
differentiable at the zero), with `β ∂_β F = -e₄ + R_β` at fixed `y`.

* `branch_of_strictFDeriv`: the inverse function theorem (Mathlib's `HasStrictFDerivAt.localInverse`
  applied to `(y, β) ↦ (F(y, β), β)`) gives a branch `y(β)` of zeros through `(y₀, β₀)`, which
  contains every zero near `(y₀, β₀)` and is differentiable at `β₀`.
* `branch_velocity`: forward substitution in the differentiated matching equations. With a dot
  for `β d/dβ`, `|λ̇| + |ṡ| + |η̇_z| ≤ 13 err`, `|ȧ + 1/Λ_a| ≤ 5 err`, `|θ̇ - w_*'(a) ȧ| ≤ 3Z err`,
  where `err = ρ + 100CεZ⁵` and `|R_β| ≤ ρ` (the paper's `O(εZ⁵)` and `O(εZ⁶)`).
* `parameter_C1`: the lemma. In particular `19/10 ≤ ȧ ≤ 21/10` and `|θ̇| ≤ 3C_w + 1` once
  `err` is small, and `chain_bound` gives the statements for coefficients `μ(a, η_z)`.
-/
import ThermoBlowup.MatchClosure

open Real Set Filter Topology Metric

namespace ThermoBlowup

/-! ### The inverse function theorem in the form of a branch of zeros -/

/-- **A branch of zeros.** If `F : E × ℝ → E` is strictly differentiable at a zero `(y₀, β₀)`
and `‖v‖ ≤ K‖∂_y F v‖`, there is a branch `β ↦ y(β)` of zeros through `y₀`, containing every
zero near `(y₀, β₀)`, differentiable at `β₀` with `F'(yd, 1) = 0`. -/
theorem branch_of_strictFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E × ℝ → E} {F' : E × ℝ →L[ℝ] E} {y₀ : E} {β₀ K : ℝ}
    (hF : HasStrictFDerivAt F F' (y₀, β₀)) (h0 : F (y₀, β₀) = 0)
    (hinj : ∀ v : E, ‖v‖ ≤ K * ‖F' (v, 0)‖) :
    ∃ yb : ℝ → E, ∃ yd : E, yb β₀ = y₀ ∧ (∀ᶠ β in 𝓝 β₀, F (yb β, β) = 0) ∧
      (∀ᶠ p in 𝓝 (y₀, β₀), F p = 0 → p.1 = yb p.2) ∧ HasDerivAt yb yd β₀ ∧ F' (yd, 1) = 0 := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set Φ' : E × ℝ →L[ℝ] E × ℝ := F'.prod (ContinuousLinearMap.snd ℝ E ℝ) with hΦ'
  have hΦ : HasStrictFDerivAt (fun p : E × ℝ => (F p, p.2)) Φ' (y₀, β₀) :=
    hF.prodMk hasStrictFDerivAt_snd
  have hinjΦ : Function.Injective Φ' := by
    intro p q hpq
    have hp' : Φ' (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have h1 : F' (p - q) = 0 := congrArg Prod.fst hp'
    have h2 : (p - q).2 = 0 := congrArg Prod.snd hp'
    have h3 : ((p - q).1, (0 : ℝ)) = p - q := by ext <;> simp [h2]
    have h4 := hinj (p - q).1
    rw [h3, h1, norm_zero, mul_zero] at h4
    have h5 : (p - q).1 = 0 := norm_le_zero_iff.mp h4
    have h6 : p - q = 0 := by
      ext
      · exact h5
      · exact h2
    exact sub_eq_zero.mp h6
  have hker : (Φ' : E × ℝ →ₗ[ℝ] E × ℝ).ker = ⊥ := LinearMap.ker_eq_bot.mpr hinjΦ
  have hrange : (Φ' : E × ℝ →ₗ[ℝ] E × ℝ).range = ⊤ :=
    LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinjΦ)
  set e := ContinuousLinearEquiv.ofBijective Φ' hker hrange with he_def
  have he : (e : E × ℝ →L[ℝ] E × ℝ) = Φ' := ContinuousLinearEquiv.coe_ofBijective _ _ _
  have hΦe : HasStrictFDerivAt (fun p : E × ℝ => (F p, p.2)) (e : E × ℝ →L[ℝ] E × ℝ) (y₀, β₀) := by
    rw [he]; exact hΦ
  set Ψ := hΦe.localInverse (fun p : E × ℝ => (F p, p.2)) e (y₀, β₀) with hΨ
  have hΦ0 : (F (y₀, β₀), (y₀, β₀).2) = ((0 : E), β₀) := by simp [h0]
  -- the branch
  refine ⟨fun β => (Ψ (0, β)).1, (e.symm ((0 : E), (1 : ℝ))).1, ?_, ?_, ?_, ?_, ?_⟩
  · have := hΦe.localInverse_apply_image
    rw [hΦ0] at this
    simp only [hΨ, this]
  · have hR := hΦe.eventually_right_inverse
    rw [hΦ0] at hR
    have hc : Tendsto (fun β : ℝ => ((0 : E), β)) (𝓝 β₀) (𝓝 ((0 : E), β₀)) :=
      (continuous_const.prodMk continuous_id).tendsto β₀
    filter_upwards [hc.eventually hR] with β hβ
    have h1 : F (Ψ (0, β)) = 0 := congrArg Prod.fst hβ
    have h2 : (Ψ (0, β)).2 = β := congrArg Prod.snd hβ
    have h3 : ((Ψ (0, β)).1, β) = Ψ (0, β) := by ext <;> simp [h2]
    show F ((Ψ (0, β)).1, β) = 0
    rw [h3]; exact h1
  · filter_upwards [hΦe.eventually_left_inverse] with p hp hFp
    have hp' : Ψ (0, p.2) = p := by
      have h := hp
      simp only [hFp] at h
      exact h
    show p.1 = (Ψ (0, p.2)).1
    rw [hp']
  · have hD := hΦe.to_localInverse
    rw [hΦ0] at hD
    have hline : HasDerivAt (fun β : ℝ => ((0 : E), β)) ((0 : E), (1 : ℝ)) β₀ :=
      (hasDerivAt_const β₀ (0 : E)).prodMk (hasDerivAt_id β₀)
    have h1 := hD.hasFDerivAt.comp_hasDerivAt β₀ hline
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := Ψ (0, β₀))).comp_hasDerivAt β₀ h1
    exact h2
  · have h1 : Φ' (e.symm ((0 : E), (1 : ℝ))) = ((0 : E), (1 : ℝ)) := by
      rw [← he]; exact e.apply_symm_apply _
    have h2 : F' (e.symm ((0 : E), (1 : ℝ))) = 0 := congrArg Prod.fst h1
    have h3 : (e.symm ((0 : E), (1 : ℝ))).2 = 1 := congrArg Prod.snd h1
    have h4 : ((e.symm ((0 : E), (1 : ℝ))).1, (1 : ℝ)) = e.symm ((0 : E), (1 : ℝ)) := by
      ext <;> simp [h3]
    rw [h4]; exact h2

/-! ### Derivatives along lines -/

/-- Projections of a curve in `V5`. -/
lemma hasDerivAt_comp5 {α : ℝ → V5} {v : V5} {t : ℝ} (h : HasDerivAt α v t) :
    HasDerivAt (fun t => (α t).1) v.1 t ∧ HasDerivAt (fun t => (α t).2.1) v.2.1 t ∧
      HasDerivAt (fun t => (α t).2.2.1) v.2.2.1 t ∧ HasDerivAt (fun t => (α t).2.2.2.1) v.2.2.2.1 t ∧
      HasDerivAt (fun t => (α t).2.2.2.2) v.2.2.2.2 t := by
  have h1 : HasDerivAt (fun t => (α t).1) v.1 t :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t h
  have h2 : HasDerivAt (fun t => (α t).2) v.2 t :=
    (hasFDerivAt_snd (𝕜 := ℝ) (p := α t)).comp_hasDerivAt t h
  have h21 : HasDerivAt (fun t => (α t).2.1) v.2.1 t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2)).comp_hasDerivAt t h2
    exact this
  have h22 : HasDerivAt (fun t => (α t).2.2) v.2.2 t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2)).comp_hasDerivAt t h2
    exact this
  have h221 : HasDerivAt (fun t => (α t).2.2.1) v.2.2.1 t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2.2)).comp_hasDerivAt t h22
    exact this
  have h222 : HasDerivAt (fun t => (α t).2.2.2) v.2.2.2 t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2.2)).comp_hasDerivAt t h22
    exact this
  have h2221 : HasDerivAt (fun t => (α t).2.2.2.1) v.2.2.2.1 t := by
    have := (hasFDerivAt_fst (𝕜 := ℝ) (p := (α t).2.2.2)).comp_hasDerivAt t h222
    exact this
  have h2222 : HasDerivAt (fun t => (α t).2.2.2.2) v.2.2.2.2 t := by
    have := (hasFDerivAt_snd (𝕜 := ℝ) (p := (α t).2.2.2)).comp_hasDerivAt t h222
    exact this
  exact ⟨h1, h21, h221, h2221, h2222⟩

lemma hasDerivAt_line (y w : V5) : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y

namespace MatchInputs

variable (M : MatchInputs)

/-- The leading map `G̃₀`, componentwise. -/
def lead1 (y : V5) : ℝ := y.1 - 1
def lead2 (y : V5) : ℝ := y.1 * (y.2.1 - M.c₀) + M.c₀
noncomputable def lead3 (y : V5) : ℝ := M.Z * (log (M.hh y) - log (M.mm y))
noncomputable def lead4 (y : V5) : ℝ := log y.1 - M.Λ y.2.2.2.1 y.2.2.1
noncomputable def lead5 (y : V5) : ℝ :=
  y.2.2.2.2 - M.thc / M.Z - (M.ws y.2.2.2.1 - M.ws M.ac) / M.Z + (y.1 - 1) + y.1 * y.2.1 / M.Z -
    2 * log y.1 / M.Z

end MatchInputs

namespace MatchHyp

variable {M : MatchInputs}

/-- **The derivative of the leading map along a line**, componentwise. -/
lemma lead_derivs (H : MatchHyp M) {y w : V5} (hy : y ∈ M.box) {Λ' : ℝ × ℝ →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y.2.2.2.1, y.2.2.1)) :
    HasDerivAt (fun t : ℝ => MatchInputs.lead1 (y + t • w)) w.1 0 ∧
    HasDerivAt (fun t : ℝ => M.lead2 (y + t • w)) (w.1 * (y.2.1 - M.c₀) + y.1 * w.2.1) 0 ∧
    HasDerivAt (fun t : ℝ => M.lead3 (y + t • w))
      (M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y)) 0 ∧
    HasDerivAt (fun t : ℝ => M.lead4 (y + t • w)) (w.1 / y.1 - Λ' (w.2.2.2.1, w.2.2.1)) 0 ∧
    HasDerivAt (fun t : ℝ => M.lead5 (y + t • w))
      (w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 + (w.1 * y.2.1 + y.1 * w.2.1) / M.Z -
        2 * (w.1 / y.1) / M.Z) 0 := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := hasDerivAt_comp5 (hasDerivAt_line y w)
  have e0 : y + (0 : ℝ) • w = y := by simp
  obtain ⟨hl1, _⟩ := H.lam_bounds hy
  have hl0 : y.1 ≠ 0 := by linarith
  have hl0' : (y + (0 : ℝ) • w).1 ≠ 0 := by rw [e0]; exact hl0
  obtain ⟨hh1, _⟩ := H.hh_bounds hy
  obtain ⟨hm1, _⟩ := H.mm_bounds hy
  have hZ0 := H.Z_pos
  have hh0 : M.hh y ≠ 0 := by nlinarith
  have hm0 : M.mm y ≠ 0 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact d1.sub_const 1
  · have := (d1.fun_mul (d2.sub_const M.c₀)).add_const M.c₀
    convert this using 1
    · rfl
    · rw [e0]
  · have g1 : HasDerivAt (fun t : ℝ => (y + t • w).2.2.1 + M.Z) w.2.2.1 0 := d3.add_const M.Z
    have g1' := g1.log (by rw [e0]; simpa [MatchInputs.hh] using hh0)
    have g2 : HasDerivAt (fun t : ℝ => M.c₀ / (y + t • w).1 + M.Z + (y + t • w).2.1)
        (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) 0 := by
      have k1 := (hasDerivAt_const (0 : ℝ) M.c₀).fun_div d1 hl0'
      have k2 := (k1.add_const M.Z).fun_add d2
      convert k2 using 1
      rw [e0]
      field_simp
      ring
    have g2' := g2.log (by rw [e0]; simpa [MatchInputs.mm] using hm0)
    have g3 := (g1'.fun_sub g2').const_mul M.Z
    convert g3 using 1
    · rfl
    · rw [e0]
      simp [MatchInputs.hh, MatchInputs.mm]
  · have g1 := d1.log hl0'
    have g2 : HasDerivAt (fun t : ℝ => ((y + t • w).2.2.2.1, (y + t • w).2.2.1))
        (w.2.2.2.1, w.2.2.1) 0 := d4.prodMk d3
    have hΛ0 : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ'
        ((y + (0 : ℝ) • w).2.2.2.1, (y + (0 : ℝ) • w).2.2.1) := by rw [e0]; exact hΛ
    have g3 : HasDerivAt (fun t : ℝ => M.Λ (y + t • w).2.2.2.1 (y + t • w).2.2.1)
        (Λ' (w.2.2.2.1, w.2.2.1)) 0 := by
      have := hΛ0.comp_hasDerivAt (0 : ℝ) g2
      exact this
    have := g1.fun_sub g3
    convert this using 1
    · rfl
    · rw [e0]
  · have ha := H.a_mem hy
    have hw0 : HasDerivAt M.ws (M.ws' y.2.2.2.1) ((y + (0 : ℝ) • w).2.2.2.1) := by
      rw [e0]; exact H.hw _ ha
    have g1 : HasDerivAt (fun t : ℝ => M.ws (y + t • w).2.2.2.1)
        (M.ws' y.2.2.2.1 * w.2.2.2.1) 0 := by
      have := hw0.comp (0 : ℝ) d4
      exact this
    have g2 := d1.log hl0'
    have g3 := ((((((d5.sub_const (M.thc / M.Z)).fun_sub
      ((g1.sub_const (M.ws M.ac)).div_const M.Z)).fun_add (d1.sub_const 1)).fun_add
      ((d1.fun_mul d2).div_const M.Z))).fun_sub ((g2.const_mul 2).div_const M.Z))
    convert g3 using 1
    · rfl
    · rw [e0]

/-- A derivative bound from a Lipschitz bound on the difference of two functions. -/
lemma abs_deriv_sub_le {φ ψ : ℝ → ℝ} {a b K : ℝ} (hφ : HasDerivAt φ a 0) (hψ : HasDerivAt ψ b 0)
    (hK : 0 ≤ K) (hlip : ∀ᶠ t in 𝓝 (0 : ℝ), |(φ t - ψ t) - (φ 0 - ψ 0)| ≤ K * |t|) :
    |a - b| ≤ K := by
  have h := hφ.fun_sub hψ
  have := h.le_of_lip' hK (by
    filter_upwards [hlip] with t ht
    simpa [Real.norm_eq_abs] using ht)
  simpa [Real.norm_eq_abs] using this

/-- **The derivative of `G̃` along `w` is that of `G̃₀` up to `5CεZ⁵‖w‖`**, componentwise. -/
lemma deriv_errs (H : MatchHyp M) {y : V5} (hy : y ∈ interior M.box) {L : V5 →L[ℝ] V5}
    (hL : HasFDerivAt M.Gt L y) {Λ' : ℝ × ℝ →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y.2.2.2.1, y.2.2.1)) (w : V5) :
    |(L w).1 - w.1| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ ∧
    |(L w).2.1 - (w.1 * (y.2.1 - M.c₀) + y.1 * w.2.1)| ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ ∧
    |(L w).2.2.1 - M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y)| ≤
      5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ ∧
    |(L w).2.2.2.1 - (w.1 / y.1 - Λ' (w.2.2.2.1, w.2.2.1))| ≤
      5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ ∧
    |(L w).2.2.2.2 - (w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 +
      (w.1 * y.2.1 + y.1 * w.2.1) / M.Z - 2 * (w.1 / y.1) / M.Z)| ≤
      5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ := by
  have hyb : y ∈ M.box := interior_subset hy
  have e0 : y + (0 : ℝ) • w = y := by simp
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lead_derivs (w := w) hyb hΛ
  have hL0 : HasFDerivAt M.Gt L (y + (0 : ℝ) • w) := by rw [e0]; exact hL
  obtain ⟨p1, p2, p3, p4, p5⟩ := hasDerivAt_comp5 (hL0.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line y w))
  have hc : Continuous (fun t : ℝ => y + t • w) := by fun_prop
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • w ∈ M.box := by
    have hmem : M.box ∈ 𝓝 (y + (0 : ℝ) • w) := by
      rw [e0]; exact mem_interior_iff_mem_nhds.mp hy
    exact hc.continuousAt.preimage_mem_nhds hmem
  have hK : 0 ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ := by
    have := H.κ_nonneg; have := H.Z_pos; positivity
  have hdist : ∀ t : ℝ, dist (y + t • w) y = |t| * ‖w‖ := by
    intro t; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  obtain ⟨q1, q2, q3, q4, q5⟩ := H.Gt_eq hyb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine abs_deriv_sub_le p1 l1 hK ?_
    filter_upwards [hev] with t ht
    obtain ⟨r1, -, -, -, -⟩ := H.Gt_eq ht
    have hE := (H.E_lip ht hyb).1
    show |((M.Gt (y + t • w)).1 - MatchInputs.lead1 (y + t • w)) -
      ((M.Gt (y + (0 : ℝ) • w)).1 - MatchInputs.lead1 (y + (0 : ℝ) • w))| ≤ _
    rw [e0, r1, q1]
    simp only [MatchInputs.lead1]
    rw [show (y + t • w).1 - 1 + M.E1 (y + t • w) - ((y + t • w).1 - 1) - (y.1 - 1 + M.E1 y - (y.1 - 1))
      = M.E1 (y + t • w) - M.E1 y by ring]
    calc _ ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist (y + t • w) y := hE
      _ = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ * |t| := by rw [hdist]; ring
  · refine abs_deriv_sub_le p2 l2 hK ?_
    filter_upwards [hev] with t ht
    obtain ⟨-, r2, -, -, -⟩ := H.Gt_eq ht
    have hE := (H.E_lip ht hyb).2.1
    show |((M.Gt (y + t • w)).2.1 - M.lead2 (y + t • w)) -
      ((M.Gt (y + (0 : ℝ) • w)).2.1 - M.lead2 (y + (0 : ℝ) • w))| ≤ _
    rw [e0, r2, q2]
    simp only [MatchInputs.lead2]
    rw [show (y + t • w).1 * ((y + t • w).2.1 - M.c₀) + M.c₀ + M.E2 (y + t • w) -
      ((y + t • w).1 * ((y + t • w).2.1 - M.c₀) + M.c₀) -
      (y.1 * (y.2.1 - M.c₀) + M.c₀ + M.E2 y - (y.1 * (y.2.1 - M.c₀) + M.c₀))
      = M.E2 (y + t • w) - M.E2 y by ring]
    calc _ ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist (y + t • w) y := hE
      _ = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ * |t| := by rw [hdist]; ring
  · refine abs_deriv_sub_le p3 l3 hK ?_
    filter_upwards [hev] with t ht
    obtain ⟨-, -, r3, -, -⟩ := H.Gt_eq ht
    have hE := (H.E_lip ht hyb).2.2.1
    show |((M.Gt (y + t • w)).2.2.1 - M.lead3 (y + t • w)) -
      ((M.Gt (y + (0 : ℝ) • w)).2.2.1 - M.lead3 (y + (0 : ℝ) • w))| ≤ _
    rw [e0, r3, q3]
    simp only [MatchInputs.lead3]
    rw [show M.Z * (log (M.hh (y + t • w)) - log (M.mm (y + t • w))) + M.E3 (y + t • w) -
      M.Z * (log (M.hh (y + t • w)) - log (M.mm (y + t • w))) -
      (M.Z * (log (M.hh y) - log (M.mm y)) + M.E3 y - M.Z * (log (M.hh y) - log (M.mm y)))
      = M.E3 (y + t • w) - M.E3 y by ring]
    calc _ ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist (y + t • w) y := hE
      _ = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ * |t| := by rw [hdist]; ring
  · refine abs_deriv_sub_le p4 l4 hK ?_
    filter_upwards [hev] with t ht
    obtain ⟨-, -, -, r4, -⟩ := H.Gt_eq ht
    have hE := (H.E_lip ht hyb).2.2.2.1
    show |((M.Gt (y + t • w)).2.2.2.1 - M.lead4 (y + t • w)) -
      ((M.Gt (y + (0 : ℝ) • w)).2.2.2.1 - M.lead4 (y + (0 : ℝ) • w))| ≤ _
    rw [e0, r4, q4]
    simp only [MatchInputs.lead4]
    rw [show log (y + t • w).1 - M.Λ (y + t • w).2.2.2.1 (y + t • w).2.2.1 + M.E4 (y + t • w) -
      (log (y + t • w).1 - M.Λ (y + t • w).2.2.2.1 (y + t • w).2.2.1) -
      (log y.1 - M.Λ y.2.2.2.1 y.2.2.1 + M.E4 y - (log y.1 - M.Λ y.2.2.2.1 y.2.2.1))
      = M.E4 (y + t • w) - M.E4 y by ring]
    calc _ ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist (y + t • w) y := hE
      _ = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ * |t| := by rw [hdist]; ring
  · refine abs_deriv_sub_le p5 l5 hK ?_
    filter_upwards [hev] with t ht
    obtain ⟨-, -, -, -, r5⟩ := H.Gt_eq ht
    have hE := (H.E_lip ht hyb).2.2.2.2
    show |((M.Gt (y + t • w)).2.2.2.2 - M.lead5 (y + t • w)) -
      ((M.Gt (y + (0 : ℝ) • w)).2.2.2.2 - M.lead5 (y + (0 : ℝ) • w))| ≤ _
    rw [e0, r5, q5]
    simp only [MatchInputs.lead5]
    have e : ∀ A B : ℝ, A + M.E5 (y + t • w) - A - (B + M.E5 y - B) =
        M.E5 (y + t • w) - M.E5 y := fun A B => by ring
    rw [e]
    calc _ ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * dist (y + t • w) y := hE
      _ = 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ * |t| := by rw [hdist]; ring

/-- The partial derivatives of `Λ` are the components of its derivative. -/
lemma Λ'_apply (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) {Λ' : ℝ × ℝ →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y.2.2.2.1, y.2.2.1)) (u v : ℝ) :
    Λ' (u, v) = M.Λa y.2.2.2.1 y.2.2.1 * u + M.Λη y.2.2.2.1 y.2.2.1 * v := by
  have ha := H.a_mem hy
  have hη := H.eta_mem hy
  have h1 : HasDerivAt (fun a => M.Λ a y.2.2.1) (Λ' ((1 : ℝ), (0 : ℝ))) y.2.2.2.1 := by
    have hline : HasDerivAt (fun a : ℝ => (a, y.2.2.1)) ((1 : ℝ), (0 : ℝ)) y.2.2.2.1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have := hΛ.comp_hasDerivAt y.2.2.2.1 hline
    exact this
  have h2 : HasDerivAt (fun η => M.Λ y.2.2.2.1 η) (Λ' ((0 : ℝ), (1 : ℝ))) y.2.2.1 := by
    have hline : HasDerivAt (fun η : ℝ => (y.2.2.2.1, η)) ((0 : ℝ), (1 : ℝ)) y.2.2.1 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have := hΛ.comp_hasDerivAt y.2.2.1 hline
    exact this
  have e1 : Λ' ((1 : ℝ), (0 : ℝ)) = M.Λa y.2.2.2.1 y.2.2.1 := h1.unique (H.hΛa _ ha _ hη)
  have e2 : Λ' ((0 : ℝ), (1 : ℝ)) = M.Λη y.2.2.2.1 y.2.2.1 := h2.unique (H.hΛη _ ha _ hη)
  have e : ((u, v) : ℝ × ℝ) = u • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [e, map_add, map_smul, map_smul, e1, e2, smul_eq_mul, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
/-- **Forward substitution in the differentiated matching equations.** If `L = D_y G̃` at an
interior point and `Lw = e₄ - R` with `‖R‖ ≤ ρ ≤ 1`, then, with `err = ρ + 100CεZ⁵`,
`|w₁| + |w₂| + |w₃| ≤ 13 err`, `|w₄ + 1/Λ_a| ≤ 5 err`, `|Zw₅ - w_*'(a) w₄| ≤ 3Z err`. -/
theorem velocity (H : MatchHyp M) {y : V5} (hy : y ∈ interior M.box) {L : V5 →L[ℝ] V5}
    (hL : HasFDerivAt M.Gt L y) {Λ' : ℝ × ℝ →L[ℝ] ℝ}
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y.2.2.2.1, y.2.2.1))
    {w R : V5} {ρ : ℝ} (hw : L w = ((0, 0, 0, 1, 0) : V5) - R) (hR : ‖R‖ ≤ ρ) (hρ : ρ ≤ 1) :
    |w.1| + |w.2.1| + |w.2.2.1| ≤ 13 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |w.2.2.2.1 + 1 / M.Λa y.2.2.2.1 y.2.2.1| ≤ 5 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |M.Z * w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1| ≤
        3 * M.Z * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) := by
  have hyb : y ∈ M.box := interior_subset hy
  obtain ⟨E1, E2, E3, E4, E5⟩ := H.deriv_errs hy hL hΛ w
  rw [H.Λ'_apply hyb hΛ] at E4
  have hJ := H.jacobian_bound hy hL w
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hR
  have he4 : ‖((0, 0, 0, 1, 0) : V5)‖ = 1 := by simp [Prod.norm_def]
  have hLw : ‖L w‖ ≤ 1 + ρ := by
    rw [hw]
    calc ‖((0, 0, 0, 1, 0) : V5) - R‖ ≤ ‖((0, 0, 0, 1, 0) : V5)‖ + ‖R‖ := norm_sub_le _ _
      _ ≤ 1 + ρ := by rw [he4]; linarith
  have hw20 : ‖w‖ ≤ 20 := by linarith
  have hκ := H.κ_nonneg
  have hZ := H.hZ
  have hZ0 := H.Z_pos
  have hℓ : 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * ‖w‖ ≤ 100 * (M.C * M.ε * M.Z ^ 5) := by
    have : 0 ≤ 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hw20 this
    have h2 : 5 * (M.C * M.ε * M.Z ^ 4 * M.Z) * 20 = 100 * (M.C * M.ε * M.Z ^ 5) := by ring
    linarith
  obtain ⟨err, herr⟩ : ∃ err, err = ρ + 100 * (M.C * M.ε * M.Z ^ 5) := ⟨_, rfl⟩
  rw [← herr]
  have herr0 : 0 ≤ err := by rw [herr]; positivity
  obtain ⟨r1, r2, r3, r4, r5⟩ := le_dist5 R 0
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, dist_zero_right] at r1 r2 r3 r4 r5
  have c1 : (L w).1 = -R.1 := by rw [hw]; simp
  have c2 : (L w).2.1 = -R.2.1 := by rw [hw]; simp
  have c3 : (L w).2.2.1 = -R.2.2.1 := by rw [hw]; simp
  have c4 : (L w).2.2.2.1 = 1 - R.2.2.2.1 := by rw [hw]; simp
  have c5 : (L w).2.2.2.2 = -R.2.2.2.2 := by rw [hw]; simp
  rw [c1] at E1
  rw [c2] at E2
  rw [c3] at E3
  rw [c4] at E4
  rw [c5] at E5
  obtain ⟨hl1, hl2⟩ := H.lam_bounds hyb
  obtain ⟨hs1, hs2⟩ := H.s_bounds hyb
  have hl0 : 0 < y.1 := by linarith
  have hc := H.hc₀
  have hca := abs_le.mp hc
  -- (1)
  have hw1 : |w.1| ≤ err := by
    have := abs_sub_abs_le_abs_sub (w.1) (-R.1)
    rw [abs_neg, abs_sub_comm] at this
    have := abs_sub_comm (-R.1) (w.1)
    linarith
  -- (2)
  have hw2 : |w.2.1| ≤ 37 / 10 * err := by
    have h1 : |w.1 * (y.2.1 - M.c₀) + y.1 * w.2.1| ≤ err := by
      have := abs_sub_abs_le_abs_sub (w.1 * (y.2.1 - M.c₀) + y.1 * w.2.1) (-R.2.1)
      rw [abs_neg] at this
      have := abs_sub_comm (-R.2.1) (w.1 * (y.2.1 - M.c₀) + y.1 * w.2.1)
      linarith
    have h2 : |w.1 * (y.2.1 - M.c₀)| ≤ err * (9 / 4) := by
      rw [abs_mul]
      exact mul_le_mul hw1 (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) herr0
    have h3 : |y.1 * w.2.1| ≤ err + err * (9 / 4) := by
      have := abs_sub_abs_le_abs_sub (y.1 * w.2.1) (-(w.1 * (y.2.1 - M.c₀)))
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      linarith
    rw [abs_mul, abs_of_pos hl0] at h3
    have h4 : 9 / 10 * |w.2.1| ≤ y.1 * |w.2.1| := mul_le_mul_of_nonneg_right hl1 (abs_nonneg _)
    linarith
  -- (3)
  obtain ⟨hh1, hh2⟩ := H.hh_bounds hyb
  obtain ⟨hm1, hm2⟩ := H.mm_bounds hyb
  have hh0 : 0 < M.hh y := by nlinarith
  have hm0 : 0 < M.mm y := by nlinarith
  have hw3 : |w.2.2.1| ≤ 76 / 10 * err := by
    have hq : |-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1| ≤ 31 / 20 * err + 37 / 10 * err := by
      have h1 : |-(M.c₀ * w.1) / y.1 ^ 2| ≤ 31 / 20 * err := by
        rw [abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < y.1 ^ 2),
          div_le_iff₀ (by positivity)]
        have r1 := mul_le_mul hc hw1 (abs_nonneg _) (by norm_num)
        have r2 : 81 / 100 ≤ y.1 ^ 2 := by nlinarith
        have r3 := mul_le_mul_of_nonneg_left r2 (by positivity : 0 ≤ 31 / 20 * err)
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    have h1 : |M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y)| ≤ err := by
      have := abs_sub_abs_le_abs_sub
        (M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y)) (-R.2.2.1)
      rw [abs_neg] at this
      have := abs_sub_comm (-R.2.2.1)
        (M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y))
      linarith
    have e : M.Z * (w.2.2.1 / M.hh y - (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) / M.mm y) =
        M.Z / M.hh y * w.2.2.1 - M.Z / M.mm y * (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1) := by ring
    rw [e] at h1
    have h2 : |M.Z / M.mm y * (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1)| ≤ 10 / 9 * (31 / 20 * err + 37 / 10 * err) := by
      rw [abs_mul, abs_of_pos (div_pos hZ0 hm0)]
      have : M.Z / M.mm y ≤ 10 / 9 := by rw [div_le_iff₀ hm0]; linarith
      exact mul_le_mul this hq (abs_nonneg _) (by norm_num)
    have h3 : |M.Z / M.hh y * w.2.2.1| ≤ err + 10 / 9 * (31 / 20 * err + 37 / 10 * err) := by
      have := abs_sub_abs_le_abs_sub (M.Z / M.hh y * w.2.2.1)
        (M.Z / M.mm y * (-(M.c₀ * w.1) / y.1 ^ 2 + w.2.1))
      linarith
    rw [abs_mul, abs_of_pos (div_pos hZ0 hh0)] at h3
    have h4 : 10 / 11 ≤ M.Z / M.hh y := by rw [le_div_iff₀ hh0]; linarith
    have h5 : 10 / 11 * |w.2.2.1| ≤ M.Z / M.hh y * |w.2.2.1| :=
      mul_le_mul_of_nonneg_right h4 (abs_nonneg _)
    linarith
  refine ⟨by linarith, ?_, ?_⟩
  -- (4)
  · have ha := H.a_mem hyb
    have hη := H.eta_mem hyb
    have hΛa := abs_le.mp (H.hΛa_b _ ha _ hη)
    have hΛη := H.hΛη_b _ ha _ hη
    have hδa := H.hδa
    have hδη := H.hδη
    set A := M.Λa y.2.2.2.1 y.2.2.1 with hA
    have hA1 : A ≤ -(49 / 100) := by linarith
    have hA2 : -(51 / 100) ≤ A := by linarith
    have hA0 : A ≠ 0 := by linarith
    have h1 : |A * w.2.2.2.1 + 1| ≤ err + 10 / 9 * err + 1 / 100 * (76 / 10 * err) := by
      have e : A * w.2.2.2.1 + 1 = R.2.2.2.1 + w.1 / y.1 - M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1 +
          (1 - R.2.2.2.1 - (w.1 / y.1 - (A * w.2.2.2.1 + M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1))) := by
        ring
      rw [e]
      have t1 : |w.1 / y.1| ≤ 10 / 9 * err := by
        rw [abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
        have := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ 10 / 9 * err)
        linarith
      have t2 : |M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1| ≤ 1 / 100 * (76 / 10 * err) := by
        rw [abs_mul]; exact mul_le_mul (hΛη.trans hδη) hw3 (abs_nonneg _) (by norm_num)
      have t3 := abs_add_le (R.2.2.2.1 + w.1 / y.1 - M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1)
        (1 - R.2.2.2.1 - (w.1 / y.1 - (A * w.2.2.2.1 + M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1)))
      have t4 := abs_sub (R.2.2.2.1 + w.1 / y.1) (M.Λη y.2.2.2.1 y.2.2.1 * w.2.2.1)
      have t5 := abs_add_le (R.2.2.2.1) (w.1 / y.1)
      linarith
    have e : w.2.2.2.1 + 1 / A = (A * w.2.2.2.1 + 1) / A := by field_simp
    rw [e, abs_div, div_le_iff₀ (abs_pos.mpr hA0)]
    have : 49 / 100 ≤ |A| := by rw [abs_of_neg (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 5 * err)
    linarith
  -- (5)
  · have h1 : |w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z| ≤ 2 * err + 8 * err / M.Z := by
      have e : w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z =
          (w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 + (w.1 * y.2.1 + y.1 * w.2.1) / M.Z -
            2 * (w.1 / y.1) / M.Z - (-R.2.2.2.2)) - R.2.2.2.2 - w.1 -
          ((w.1 * y.2.1 + y.1 * w.2.1) - 2 * (w.1 / y.1)) / M.Z := by ring
      rw [e]
      have t1 : |(w.1 * y.2.1 + y.1 * w.2.1) - 2 * (w.1 / y.1)| ≤ 8 * err := by
        have u1 : |w.1 * y.2.1| ≤ err := by
          rw [abs_mul]
          calc |w.1| * |y.2.1| ≤ err * 1 :=
                mul_le_mul hw1 (abs_le.mpr ⟨hs1, hs2⟩) (abs_nonneg _) herr0
            _ = err := by ring
        have u2 : |y.1 * w.2.1| ≤ 11 / 10 * (37 / 10 * err) := by
          rw [abs_mul, abs_of_pos hl0]; exact mul_le_mul hl2 hw2 (abs_nonneg _) (by norm_num)
        have u3 : |2 * (w.1 / y.1)| ≤ 2 * (10 / 9 * err) := by
          rw [abs_mul, abs_two, abs_div, abs_of_pos hl0]
          have : |w.1| / y.1 ≤ 10 / 9 * err := by
            rw [div_le_iff₀ hl0]
            have := mul_le_mul_of_nonneg_left hl1 (by positivity : 0 ≤ 10 / 9 * err)
            linarith
          linarith
        have := abs_sub (w.1 * y.2.1 + y.1 * w.2.1) (2 * (w.1 / y.1))
        have := abs_add_le (w.1 * y.2.1) (y.1 * w.2.1)
        linarith
      have t2 : |((w.1 * y.2.1 + y.1 * w.2.1) - 2 * (w.1 / y.1)) / M.Z| ≤ 8 * err / M.Z := by
        rw [abs_div, abs_of_pos hZ0]
        exact div_le_div_of_nonneg_right t1 hZ0.le
      have t3 := abs_sub ((w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 +
          (w.1 * y.2.1 + y.1 * w.2.1) / M.Z - 2 * (w.1 / y.1) / M.Z - (-R.2.2.2.2)) - R.2.2.2.2 - w.1)
        (((w.1 * y.2.1 + y.1 * w.2.1) - 2 * (w.1 / y.1)) / M.Z)
      have t4 := abs_sub ((w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 +
          (w.1 * y.2.1 + y.1 * w.2.1) / M.Z - 2 * (w.1 / y.1) / M.Z - (-R.2.2.2.2)) - R.2.2.2.2) w.1
      have t5 := abs_sub (w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 +
          (w.1 * y.2.1 + y.1 * w.2.1) / M.Z - 2 * (w.1 / y.1) / M.Z - (-R.2.2.2.2)) R.2.2.2.2
      have t6 : |w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z + w.1 +
          (w.1 * y.2.1 + y.1 * w.2.1) / M.Z - 2 * (w.1 / y.1) / M.Z - (-R.2.2.2.2)| ≤
          100 * (M.C * M.ε * M.Z ^ 5) := by
        rw [abs_sub_comm]; linarith
      linarith
    have e : M.Z * w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 =
        M.Z * (w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z) := by field_simp
    rw [e, abs_mul, abs_of_pos hZ0]
    have h2 : 8 * err / M.Z ≤ err := by
      rw [div_le_iff₀ hZ0]; nlinarith
    calc M.Z * |w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1 / M.Z| ≤ M.Z * (3 * err) :=
          mul_le_mul_of_nonneg_left (by linarith) hZ0.le
      _ = 3 * M.Z * err := by ring

/-- A point within `r < 1/Z` of `y_c` is interior to the box. -/
lemma interior_of_near (H : MatchHyp M) {y : V5} {r : ℝ} (hy : y ∈ closedBall M.yc r)
    (hr : r < 1 / M.Z) : y ∈ interior M.box := by
  rw [mem_interior]
  refine ⟨ball y (1 / M.Z - r), fun z hz => ?_, isOpen_ball, mem_ball_self (by linarith)⟩
  have hz' : z ∈ closedBall M.yc (1 / M.Z) := by
    rw [mem_closedBall]
    have h1 := mem_ball.mp hz
    have h2 := mem_closedBall.mp hy
    linarith [dist_triangle z y M.yc]
  exact (H.ball_facts hz').1

/-- The zero of `matching_closure` lies within `20CεZ` of `y_c`, hence in the interior. -/
lemma zero_interior (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) (h0 : M.Gt y = 0) :
    y ∈ interior M.box := by
  obtain ⟨y₁, hy₁, h₁⟩ := H.exists_zero
  have hrZ : 20 * (M.C * M.ε * M.Z) < 1 / M.Z := by
    have := H.κZ2
    have hZ0 := H.Z_pos
    rw [lt_div_iff₀ hZ0]
    nlinarith
  have hyb₁ := (H.ball_facts (closedBall_subset_closedBall hrZ.le hy₁)).1
  have := H.injective_bound hy hyb₁
  rw [h0, h₁, dist_self, mul_zero] at this
  have heq : y = y₁ := dist_le_zero.mp this
  rw [heq]
  exact H.interior_of_near hy₁ hrZ

/-- **Lemma `matchv3:parameter-C1` (parameter differentiation at a fixed cut).** Let
`F : V5 × ℝ → V5` be the regional matching map, with slice `F(·, β₀) = G̃` at the cut `β₀`,
strictly differentiable at the zero `(y₀, β₀)` (jointly `C¹`), with `Λ` differentiable at
`(a, η_z)`, and `β₀ ∂_β F = -e₄ + R_β`, `‖R_β‖ ≤ ρ ≤ 1`. Then the zero lies on a branch
`y(β)` which contains every zero near `(y₀, β₀)` and is differentiable at `β₀`, and with a dot
for `β d/dβ` and `err = ρ + 100CεZ⁵`: `|λ̇| + |ṡ| + |η̇_z| ≤ 13 err`, `|ȧ + 1/Λ_a| ≤ 5 err`,
`|θ̇ - w_*'(a) ȧ| ≤ 3Z err` (`θ = Zϑ`). -/
theorem parameter_C1 (H : MatchHyp M) {F : V5 × ℝ → V5} {F' : V5 × ℝ →L[ℝ] V5} {y₀ Rβ : V5}
    {β₀ ρ : ℝ} {Λ' : ℝ × ℝ →L[ℝ] ℝ} (hy₀ : y₀ ∈ M.box) (hz : M.Gt y₀ = 0)
    (hslice : ∀ y, F (y, β₀) = M.Gt y) (hF : HasStrictFDerivAt F F' (y₀, β₀))
    (hΛ : HasFDerivAt (fun p : ℝ × ℝ => M.Λ p.1 p.2) Λ' (y₀.2.2.2.1, y₀.2.2.1))
    (hβ : β₀ • F' ((0 : V5), (1 : ℝ)) = -((0, 0, 0, 1, 0) : V5) + Rβ) (hR : ‖Rβ‖ ≤ ρ)
    (hρ : ρ ≤ 1) :
    ∃ yb : ℝ → V5, ∃ yd : V5, yb β₀ = y₀ ∧ (∀ᶠ β in 𝓝 β₀, F (yb β, β) = 0) ∧
      (∀ᶠ p in 𝓝 (y₀, β₀), F p = 0 → p.1 = yb p.2) ∧ HasDerivAt yb yd β₀ ∧
      |(β₀ • yd).1| + |(β₀ • yd).2.1| + |(β₀ • yd).2.2.1| ≤
        13 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |(β₀ • yd).2.2.2.1 + 1 / M.Λa y₀.2.2.2.1 y₀.2.2.1| ≤
        5 * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) ∧
      |M.Z * (β₀ • yd).2.2.2.2 - M.ws' y₀.2.2.2.1 * (β₀ • yd).2.2.2.1| ≤
        3 * M.Z * (ρ + 100 * (M.C * M.ε * M.Z ^ 5)) := by
  have hint := H.zero_interior hy₀ hz
  -- the `y`-derivative
  set L : V5 →L[ℝ] V5 := F'.comp (ContinuousLinearMap.inl ℝ V5 ℝ) with hLdef
  have hL : HasFDerivAt M.Gt L y₀ := by
    have h1 := hF.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y₀ β₀)
    have h2 : (F ∘ fun e : V5 => (e, β₀)) = M.Gt := funext fun y => hslice y
    rw [h2] at h1
    exact h1
  have hLv : ∀ v : V5, L v = F' (v, 0) := fun v => rfl
  have hinj : ∀ v : V5, ‖v‖ ≤ 10 * ‖F' (v, 0)‖ := fun v => by
    rw [← hLv]; exact H.jacobian_bound hint hL v
  have h0 : F (y₀, β₀) = 0 := by rw [hslice]; exact hz
  obtain ⟨yb, yd, hyb0, hzero, huniq, hderiv, hF'⟩ := branch_of_strictFDeriv hF h0 hinj
  refine ⟨yb, yd, hyb0, hzero, huniq, hderiv, ?_⟩
  -- `L (β₀ yd) = e₄ - R_β`
  have hsplit : F' (yd, 0) = -F' ((0 : V5), (1 : ℝ)) := by
    have e : (yd, (1 : ℝ)) = (yd, (0 : ℝ)) + ((0 : V5), (1 : ℝ)) := by ext <;> simp
    rw [e, map_add] at hF'
    exact eq_neg_of_add_eq_zero_left hF'
  have hw : L (β₀ • yd) = ((0, 0, 0, 1, 0) : V5) - Rβ := by
    rw [map_smul, hLv, hsplit, smul_neg, hβ]
    abel
  obtain ⟨v1, v2, v3⟩ := H.velocity hint hL hΛ hw hR hρ
  exact ⟨v1, v2, v3⟩

/-- **Consequences**: once `err = ρ + 100CεZ⁵ ≤ 1/100`, `19/10 ≤ ȧ ≤ 21/10` and
`|θ̇| ≤ 21/10 C_w + 3Z err`. -/
lemma a_dot_bounds (H : MatchHyp M) {y : V5} (hy : y ∈ M.box) {w : V5} {err : ℝ}
    (herr : err ≤ 1 / 100) (h4 : |w.2.2.2.1 + 1 / M.Λa y.2.2.2.1 y.2.2.1| ≤ 5 * err)
    (h5 : |M.Z * w.2.2.2.2 - M.ws' y.2.2.2.1 * w.2.2.2.1| ≤ 3 * M.Z * err) :
    19 / 10 ≤ w.2.2.2.1 ∧ w.2.2.2.1 ≤ 21 / 10 ∧ |M.Z * w.2.2.2.2| ≤ 21 / 10 * M.Cw + 3 * M.Z * err := by
  have ha := H.a_mem hy
  have hη := H.eta_mem hy
  have hΛa := abs_le.mp (H.hΛa_b _ ha _ hη)
  have hδa := H.hδa
  set A := M.Λa y.2.2.2.1 y.2.2.1
  have hA1 : A ≤ -(49 / 100) := by linarith
  have hA2 : -(51 / 100) ≤ A := by linarith
  have hinv1 : -(1 / A) ≤ 100 / 49 := by
    rw [neg_le, ← neg_div, le_div_iff_of_neg (by linarith)]; linarith
  have hinv2 : 100 / 51 ≤ -(1 / A) := by
    rw [le_neg, ← neg_div, div_le_iff_of_neg (by linarith)]; linarith
  have h4' := abs_le.mp h4
  have hlo : 19 / 10 ≤ w.2.2.2.1 := by linarith
  have hhi : w.2.2.2.1 ≤ 21 / 10 := by linarith
  refine ⟨hlo, hhi, ?_⟩
  have hw := H.hw_b _ ha
  have hCw0 : 0 ≤ M.Cw := (abs_nonneg _).trans hw
  have h6 : |M.ws' y.2.2.2.1 * w.2.2.2.1| ≤ M.Cw * (21 / 10) := by
    rw [abs_mul]
    exact mul_le_mul hw (abs_le.mpr ⟨by linarith, hhi⟩) (abs_nonneg _) hCw0
  have := abs_sub_abs_le_abs_sub (M.Z * w.2.2.2.2) (M.ws' y.2.2.2.1 * w.2.2.2.1)
  linarith

/-- **The coefficient derivatives**: for `φ(a, η_z)` differentiable at the zero, the branch
derivative of `φ(a(β), η_z(β))` is `φ'(ȧ, η̇_z)`, so `|φ̇| ≤ (|φ_a| + |φ_η|) · max(|ȧ|, |η̇_z|)`;
with `|μ_a| + |μ_η| ≤ Cμ` and `|ȧ|, |η̇_z| ≤ 21/10` this is the paper's `|μ̇| ≤ Cμ`. -/
lemma coefficient_velocity {yb : ℝ → V5} {yd : V5} {β₀ : ℝ} (hyb : HasDerivAt yb yd β₀)
    {φ : ℝ × ℝ → ℝ} {φ' : ℝ × ℝ →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ φ' ((yb β₀).2.2.2.1, (yb β₀).2.2.1)) {K B : ℝ}
    (hK : |φ' ((1 : ℝ), (0 : ℝ))| + |φ' ((0 : ℝ), (1 : ℝ))| ≤ K)
    (hB4 : |β₀ * yd.2.2.2.1| ≤ B) (hB3 : |β₀ * yd.2.2.1| ≤ B) :
    HasDerivAt (fun β => φ ((yb β).2.2.2.1, (yb β).2.2.1)) (φ' (yd.2.2.2.1, yd.2.2.1)) β₀ ∧
      |β₀ * φ' (yd.2.2.2.1, yd.2.2.1)| ≤ K * B := by
  obtain ⟨-, -, d3, d4, -⟩ := hasDerivAt_comp5 hyb
  refine ⟨?_, ?_⟩
  · have := hφ.comp_hasDerivAt β₀ (d4.prodMk d3)
    exact this
  · have e : β₀ * φ' (yd.2.2.2.1, yd.2.2.1) =
        (β₀ * yd.2.2.2.1) * φ' ((1 : ℝ), (0 : ℝ)) + (β₀ * yd.2.2.1) * φ' ((0 : ℝ), (1 : ℝ)) := by
      have : ((yd.2.2.2.1, yd.2.2.1) : ℝ × ℝ) =
          yd.2.2.2.1 • ((1 : ℝ), (0 : ℝ)) + yd.2.2.1 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    have hB0 : 0 ≤ B := (abs_nonneg _).trans hB4
    have t1 : |(β₀ * yd.2.2.2.1) * φ' ((1 : ℝ), (0 : ℝ))| ≤ B * |φ' ((1 : ℝ), (0 : ℝ))| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB4 (abs_nonneg _)
    have t2 : |(β₀ * yd.2.2.1) * φ' ((0 : ℝ), (1 : ℝ))| ≤ B * |φ' ((0 : ℝ), (1 : ℝ))| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB3 (abs_nonneg _)
    have t3 := abs_add_le ((β₀ * yd.2.2.2.1) * φ' ((1 : ℝ), (0 : ℝ)))
      ((β₀ * yd.2.2.1) * φ' ((0 : ℝ), (1 : ℝ)))
    have t4 : B * |φ' ((1 : ℝ), (0 : ℝ))| + B * |φ' ((0 : ℝ), (1 : ℝ))| ≤ K * B := by
      have := mul_le_mul_of_nonneg_left hK hB0
      linarith
    linarith

end MatchHyp

end ThermoBlowup
