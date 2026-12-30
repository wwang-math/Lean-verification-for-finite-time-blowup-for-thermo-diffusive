/-
# Lemma `zonev3:C1`, uniform version: the parameter derivatives are uniform on `[-Z, Z]`

The middle solutions depend differentiably on the zone data along every differentiable curve of
data, uniformly for `η ∈ [-Z, Z]` (`zone_param_uderiv`, from the uniform remainder of the
initial value problem `ode_initial_uniform`). Consequences for the composed middle solutions of
the hot edge data, along general curves of the hot parameters `(a, μ, λ, s)` (all four moving):
the values (`zoneAt_uderiv`) and the middle centroid `zMid` (`zMid_curve`).
-/
import ThermoBlowup.InputZoneLip

open Real Set Filter Topology Metric MeasureTheory intervalIntegral

namespace ThermoBlowup

section ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- `ode_initial_deriv` with the uniform remainder. -/
theorem ode_initial_deriv_unif {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hS : Convex ℝ S) (hSc : IsCompact S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hy : ∀ r ∈ ball r₀ ρ₀, ContinuousOn (fun x => y x r) (Icc a b) ∧
      ∀ x ∈ Ico a b, HasDerivWithinAt (fun x => y x r) (G x (y x r)) (Ici x) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y a r = y0 r) (hy0' : HasDerivAt y0 y0' r₀) :
    ∃ J : ℝ → E, J a = y0' ∧ (∀ x ∈ Icc a b, HasDerivAt J (DG x (y x r₀) (J x)) x) ∧
      ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - (r - r₀) • J x‖ ≤ c * |r - r₀| := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  obtain ⟨L, hL⟩ := (isCompact_Icc.prod hSc).exists_bound_of_continuousOn
    (f := fun p : ℝ × E => DG p.1 p.2) hDGc.continuousOn
  have hL0 : 0 ≤ L := by
    obtain ⟨z, hz⟩ : S.Nonempty := ⟨_, hyS r₀ hr₀ a (left_mem_Icc.mpr hab)⟩
    exact (norm_nonneg _).trans (hL (a, z) ⟨left_mem_Icc.mpr hab, hz⟩)
  have hAc : ContinuousOn (fun x => DG x (y x r₀)) (Icc a b) :=
    hDGc.comp_continuousOn (continuousOn_id.prodMk (hy r₀ hr₀).1)
  obtain ⟨J, hJa, hJ⟩ := exists_linear_sol hab hAc y0'
  exact ⟨J, hJa, hJ, ode_initial_uniform hab hρ₀ hL0 hS hDG hDGc
    (fun x hx z hz => hL (x, z) ⟨hx, hz⟩) hy hyS hy0 hy0'
    (fun x hx => (hJ x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hJ x (Ico_subset_Icc_self hx)).hasDerivWithinAt) hJa⟩

/-- The uniform remainder for an equation integrated backward from `x = b`. -/
theorem ode_initial_uniform_back {G : ℝ → E → E} {DG : ℝ → E → (E →L[ℝ] E)} {S : Set E}
    {a b r₀ ρ₀ : ℝ} {y : ℝ → ℝ → E} {y0 : ℝ → E} {y0' : E}
    (hab : a ≤ b) (hρ₀ : 0 < ρ₀) (hS : Convex ℝ S) (hSc : IsCompact S)
    (hDG : ∀ x z, HasFDerivAt (G x) (DG x z) z)
    (hDGc : Continuous fun p : ℝ × E => DG p.1 p.2)
    (hy : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, HasDerivAt (fun x => y x r) (G x (y x r)) x)
    (hyS : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc a b, y x r ∈ S)
    (hy0 : ∀ r ∈ ball r₀ ρ₀, y b r = y0 r) (hy0' : HasDerivAt y0 y0' r₀) :
    ∃ J : ℝ → E, J b = y0' ∧ (∀ x ∈ Icc a b, HasDerivAt J (DG x (y x r₀) (J x)) x) ∧
      ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ Icc a b, ‖y x r - y x r₀ - (r - r₀) • J x‖ ≤ c * |r - r₀| := by
  have hneg : ∀ x, x ∈ Icc (-b) (-a) → -x ∈ Icc a b := fun x hx =>
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hyr : ∀ r ∈ ball r₀ ρ₀, ∀ x ∈ Icc (-b) (-a),
      HasDerivAt (fun x => y (-x) r) (-G (-x) (y (-x) r)) x := by
    intro r hr x hx
    have h := (hy r hr (-x) (hneg x hx)).scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  obtain ⟨J, hJ0, hJ, hJu⟩ := ode_initial_deriv_unif (G := fun x z => -G (-x) z)
    (DG := fun x z => -DG (-x) z) (y := fun x r => y (-x) r) (y0 := y0) (S := S)
    (by linarith : -b ≤ -a) hρ₀ hS hSc (fun x z => (hDG (-x) z).neg)
    ((hDGc.comp (continuous_fst.neg.prodMk continuous_snd)).neg)
    (fun r hr => ⟨fun x hx => (hyr r hr x hx).continuousAt.continuousWithinAt,
      fun x hx => (hyr r hr x (Ico_subset_Icc_self hx)).hasDerivWithinAt⟩)
    (fun r hr x hx => hyS r hr (-x) (hneg x hx))
    (fun r hr => by simpa using hy0 r hr) hy0'
  refine ⟨fun x => J (-x), by simpa using hJ0, fun x hx => ?_, fun c hc => ?_⟩
  · have hx' : -x ∈ Icc (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h := (hJ (-x) hx').scomp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h
  · filter_upwards [hJu c hc] with r hr x hx
    have hx' : -x ∈ Icc (-b) (-a) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simpa using hr (-x) hx'

end ODE

/-- The four state components are bounded by the norm. -/
lemma zstate_abs_le (v : ZState) :
    |v.1.1| ≤ ‖v‖ ∧ |v.1.2.1| ≤ ‖v‖ ∧ |v.1.2.2.1| ≤ ‖v‖ ∧ |v.1.2.2.2| ≤ ‖v‖ := by
  have h1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have a1 : ‖v.1.1‖ ≤ ‖v.1‖ := norm_fst_le v.1
  have a2 : ‖v.1.2‖ ≤ ‖v.1‖ := norm_snd_le v.1
  have a3 : ‖v.1.2.1‖ ≤ ‖v.1.2‖ := norm_fst_le v.1.2
  have a4 : ‖v.1.2.2‖ ≤ ‖v.1.2‖ := norm_snd_le v.1.2
  have a5 : ‖v.1.2.2.1‖ ≤ ‖v.1.2.2‖ := norm_fst_le v.1.2.2
  have a6 : ‖v.1.2.2.2‖ ≤ ‖v.1.2.2‖ := norm_snd_le v.1.2.2
  simp only [Real.norm_eq_abs] at a1 a3 a5 a6
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The four state components of a uniform remainder in `ZState`. -/
lemma zstate_uderiv {f f₁ d d₁ : ℝ → ℝ → ℝ} {q : ℝ → ℝ → ℝ × ℝ × ℝ} {J : ℝ → ZState}
    {s : Set ℝ} {r₀ : ℝ}
    (h : ∀ c > 0, ∀ᶠ r in 𝓝 r₀, ∀ x ∈ s,
      ‖(((f x r, f₁ x r, d x r, d₁ x r), q x r) : ZState) -
        ((f x r₀, f₁ x r₀, d x r₀, d₁ x r₀), q x r₀) - (r - r₀) • J x‖ ≤ c * |r - r₀|) :
    UDeriv s f (fun x => (J x).1.1) r₀ ∧ UDeriv s f₁ (fun x => (J x).1.2.1) r₀ ∧
      UDeriv s d (fun x => (J x).1.2.2.1) r₀ ∧ UDeriv s d₁ (fun x => (J x).1.2.2.2) r₀ := by
  refine ⟨fun c hc => ?_, fun c hc => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [h c hc] with r hr x hx
    exact (zstate_abs_le ((((f x r, f₁ x r, d x r, d₁ x r), q x r) : ZState) -
        ((f x r₀, f₁ x r₀, d x r₀, d₁ x r₀), q x r₀) - (r - r₀) • J x)).1.trans (hr x hx)
  · filter_upwards [h c hc] with r hr x hx
    exact (zstate_abs_le ((((f x r, f₁ x r, d x r, d₁ x r), q x r) : ZState) -
        ((f x r₀, f₁ x r₀, d x r₀, d₁ x r₀), q x r₀) - (r - r₀) • J x)).2.1.trans (hr x hx)
  · filter_upwards [h c hc] with r hr x hx
    exact (zstate_abs_le ((((f x r, f₁ x r, d x r, d₁ x r), q x r) : ZState) -
        ((f x r₀, f₁ x r₀, d x r₀, d₁ x r₀), q x r₀) - (r - r₀) • J x)).2.2.1.trans (hr x hx)
  · filter_upwards [h c hc] with r hr x hx
    exact (zstate_abs_le ((((f x r, f₁ x r, d x r, d₁ x r), q x r) : ZState) -
        ((f x r₀, f₁ x r₀, d x r₀, d₁ x r₀), q x r₀) - (r - r₀) • J x)).2.2.2.trans (hr x hx)

/-- **Lemma `zonev3:C1`, the parameter derivatives exist uniformly on `[-Z, Z]`.** As
`zone_param_deriv`, with the first-order remainder of the zone solutions uniform in `η`. -/
theorem zone_param_uderiv {ν c Z C₀ r₀ ρ₀ : ℝ} {a P μ lam s u p : ℝ → ℝ}
    {a' P' μ' lam' s' u' p' : ℝ} {f f₁ d d₁ : ℝ → ℝ → ℝ} (hρ₀ : 0 < ρ₀)
    (hH : ∀ r ∈ ball r₀ ρ₀, ZoneHyp ν (a r) (P r) (μ r) c Z (s r) (lam r) C₀ (u r) (p r))
    (hsol : ∀ r ∈ ball r₀ ρ₀, ZoneSol ν (a r) (P r) (μ r) c (Icc (-Z) Z) (fun η => f η r)
      (fun η => f₁ η r) (fun η => d η r) (fun η => d₁ η r))
    (hf0 : ∀ r ∈ ball r₀ ρ₀, f Z r = zA (lam r) Z (s r))
    (hf₁0 : ∀ r ∈ ball r₀ ρ₀, f₁ Z r = -(u r * zA (lam r) Z (s r)))
    (hd0 : ∀ r ∈ ball r₀ ρ₀, d Z r = 2 * log (lam r))
    (hd₁0 : ∀ r ∈ ball r₀ ρ₀, d₁ Z r = p r - u r * zA (lam r) Z (s r))
    (ha : HasDerivAt a a' r₀) (hP : HasDerivAt P P' r₀) (hμ : HasDerivAt μ μ' r₀)
    (hlam : HasDerivAt lam lam' r₀) (hs : HasDerivAt s s' r₀) (hu : HasDerivAt u u' r₀)
    (hp : HasDerivAt p p' r₀) :
    ∃ Φ Φ₁ Θ Θ₁ : ℝ → ℝ,
      (UDeriv (Icc (-Z) Z) f Φ r₀ ∧ UDeriv (Icc (-Z) Z) f₁ Φ₁ r₀ ∧
        UDeriv (Icc (-Z) Z) d Θ r₀ ∧ UDeriv (Icc (-Z) Z) d₁ Θ₁ r₀) ∧
      (∀ η ∈ Icc (-Z) Z, HasDerivAt Φ (Φ₁ η) η ∧
        HasDerivAt Φ₁ (zVarF ν (a r₀) (P r₀) (μ r₀) c η (f η r₀) (f₁ η r₀) (d η r₀)
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1 (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2 (Φ η) (Φ₁ η) (Θ η)) η ∧
        HasDerivAt Θ (Θ₁ η) η ∧
        HasDerivAt Θ₁ (zVarD ν (a r₀) (P r₀) (μ r₀) c η (f η r₀) (f₁ η r₀) (d₁ η r₀)
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1 (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2 (Φ η) (Φ₁ η) (Θ₁ η)) η) ∧
      Φ Z = zAD (lam r₀) Z (s r₀) lam' s' ∧
      Φ₁ Z = -(u' * zA (lam r₀) Z (s r₀) + u r₀ * zAD (lam r₀) Z (s r₀) lam' s') ∧
      Θ Z = 2 * (lam' / lam r₀) ∧
      Θ₁ Z = p' - (u' * zA (lam r₀) Z (s r₀) + u r₀ * zAD (lam r₀) Z (s r₀) lam' s') := by
  have hr₀ : r₀ ∈ ball r₀ ρ₀ := mem_ball_self hρ₀
  have H₀ := hH r₀ hr₀
  have hZ0 : 0 < Z := H₀.Z_pos
  have hP0 : P r₀ ≠ 0 := H₀.P_pos.ne'
  have hlam0 : lam r₀ ≠ 0 := H₀.lam_pos.ne'
  -- the augmented solutions
  set y : ℝ → ℝ → ZState := fun η r =>
    ((f η r, f₁ η r, d η r, d₁ η r), zPar (a r) (P r) (μ r)) with hy
  have hyd : ∀ r ∈ ball r₀ ρ₀, ∀ η ∈ Icc (-Z) Z,
      HasDerivAt (fun η => y η r) (zoneAug ν c η (y η r)) η := by
    intro r hr η hη
    obtain ⟨h1, h2, h3, h4⟩ := hsol r hr η hη
    have hc : HasDerivAt (fun _ : ℝ => zPar (a r) (P r) (μ r)) ((0 : ℝ), (0 : ℝ), (0 : ℝ)) η :=
      hasDerivAt_const _ _
    have := (h1.prodMk (h2.prodMk (h3.prodMk h4))).prodMk hc
    rw [hy]
    simp only
    rw [zoneAug_zPar (hH r hr).P_pos.ne']
    exact this
  -- the edge data
  set A' := zAD (lam r₀) Z (s r₀) lam' s' with hA'
  set A₀ := zA (lam r₀) Z (s r₀) with hA₀
  set y0 : ℝ → ZState := fun r => ((zA (lam r) Z (s r), -(u r * zA (lam r) Z (s r)),
    2 * log (lam r), p r - u r * zA (lam r) Z (s r)), zPar (a r) (P r) (μ r)) with hy0
  have hAd : HasDerivAt (fun r => zA (lam r) Z (s r)) A' r₀ := by
    have h1 : HasDerivAt (fun r => lam r * (Z - s r)) (lam' * (Z - s r₀) - lam r₀ * s') r₀ := by
      have := hlam.mul (hs.const_sub Z)
      convert this using 1; ring
    have h2 := (hasDerivAt_innerTheta (lam r₀ * (Z - s r₀))).comp r₀ h1
    simpa [zA, hA', zAD, Function.comp_def] using h2
  have hlogd : HasDerivAt (fun r => 2 * log (lam r)) (2 * (lam' / lam r₀)) r₀ :=
    (hlam.log hlam0).const_mul 2
  have huA : HasDerivAt (fun r => u r * zA (lam r) Z (s r)) (u' * A₀ + u r₀ * A') r₀ :=
    hu.mul hAd
  have hparD : HasDerivAt (fun r => zPar (a r) (P r) (μ r)) (zParD (a r₀) (P r₀) (μ r₀) a' P' μ')
      r₀ := by
    have k1 : HasDerivAt (fun r => a r / P r) ((a' * P r₀ - a r₀ * P') / P r₀ ^ 2) r₀ :=
      ha.div hP hP0
    have k2 : HasDerivAt (fun r => a r / P r ^ 2) ((a' * P r₀ - 2 * a r₀ * P') / P r₀ ^ 3) r₀ := by
      have := ha.div (hP.pow 2) (pow_ne_zero 2 hP0)
      convert this using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    have k3 : HasDerivAt (fun r => μ r / P r ^ 2) ((μ' * P r₀ - 2 * μ r₀ * P') / P r₀ ^ 3) r₀ := by
      have := hμ.div (hP.pow 2) (pow_ne_zero 2 hP0)
      convert this using 1
      simp only [Pi.pow_apply]
      field_simp
      ring
    exact k1.prodMk (k2.prodMk k3)
  have hy0d : HasDerivAt y0 ((A', -(u' * A₀ + u r₀ * A'), 2 * (lam' / lam r₀),
      p' - (u' * A₀ + u r₀ * A')), zParD (a r₀) (P r₀) (μ r₀) a' P' μ') r₀ :=
    (hAd.prodMk (huA.neg.prodMk (hlogd.prodMk (hp.sub huA)))).prodMk hparD
  obtain ⟨J, hJZ, hJ, hJu⟩ := ode_initial_uniform_back (G := zoneAug ν c) (DG := zoneD ν c)
    (S := zBox Z) (y := y) (y0 := y0) (by linarith : -Z ≤ Z) hρ₀ (convex_zBox Z)
    (isCompact_zBox Z) (hasFDerivAt_zoneAug ν c) (continuous_zoneD ν c) hyd
    (fun r hr η hη => (hH r hr).mem_zBox (hsol r hr) (hf0 r hr) (hf₁0 r hr) (hd0 r hr)
      (hd₁0 r hr) η hη)
    (fun r hr => by
      rw [hy, hy0]
      simp only [hf0 r hr, hf₁0 r hr, hd0 r hr, hd₁0 r hr]) hy0d
  -- the parameter components of `J` are constant
  have hJeq : ∀ η ∈ Icc (-Z) Z, HasDerivAt J (zoneLin ν c η (y η r₀) (J η)) η := by
    intro η hη
    rw [← zoneD_apply]
    exact hJ η hη
  have hconst : ∀ η ∈ Icc (-Z) Z, (J η).2 = zParD (a r₀) (P r₀) (μ r₀) a' P' μ' := by
    intro η hη
    have hsub : ∀ t ∈ Icc η Z, t ∈ Icc (-Z) Z := fun t ht => ⟨hη.1.trans ht.1, ht.2⟩
    have hc : ∀ (pr : ZState → ℝ) (hpr : ∀ w : ZState, ∀ t, ∀ g : ℝ → ZState,
        HasDerivAt g w t → HasDerivAt (fun x => pr (g x)) (pr w) t),
        (∀ t, pr (zoneLin ν c t (y t r₀) (J t)) = 0) → pr (J η) = pr (J Z) := by
      intro pr hpr h0
      have hmv := abs_sub_le_of_hasDerivAt (φ := fun t => pr (J t))
        (φ' := fun t => pr (zoneLin ν c t (y t r₀) (J t))) (M := 0) hη.2
        (fun t ht => hpr _ t J (hJeq t (hsub t ht)))
        (fun t _ => by rw [h0]; simp)
      have h : pr (J Z) - pr (J η) = 0 := by simpa using hmv
      linarith
    have p1 := hc (fun w => w.2.1) (fun w t g hg => hasDerivAt_fst' (hasDerivAt_snd' hg))
      (fun t => by simp [zoneLin])
    have p2 := hc (fun w => w.2.2.1)
      (fun w t g hg => hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' hg)))
      (fun t => by simp [zoneLin])
    have p3 := hc (fun w => w.2.2.2)
      (fun w t g hg => hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' hg)))
      (fun t => by simp [zoneLin])
    rw [hJZ] at p1 p2 p3
    exact Prod.ext p1 (Prod.ext p2 p3)
  refine ⟨fun η => (J η).1.1, fun η => (J η).1.2.1, fun η => (J η).1.2.2.1,
    fun η => (J η).1.2.2.2, zstate_uderiv hJu, fun η hη => ?_, ?_⟩
  · have h := hJeq η hη
    have hJη : J η = (((J η).1.1, (J η).1.2.1, (J η).1.2.2.1, (J η).1.2.2.2),
        ((zParD (a r₀) (P r₀) (μ r₀) a' P' μ').1, (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.1,
          (zParD (a r₀) (P r₀) (μ r₀) a' P' μ').2.2)) := by
      rw [← hconst η hη]
    rw [hJη, hy] at h
    simp only at h
    rw [zoneLin_zPar hP0] at h
    exact ⟨hasDerivAt_fst' (hasDerivAt_fst' h),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_fst' h)),
      hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h))),
      hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_fst' h)))⟩
  · simp only [hJZ, and_self]

/-! ### The composed middle solutions along general curves -/

set_option maxHeartbeats 16000000 in
/-- **The middle solutions of the hot edge data along general curves** `r ↦ (a, μ, λ, s)(r)` (all
four parameters moving): the derivatives exist uniformly on `[-Z, Z]` and solve the variational
system. -/
theorem zoneAt_uderiv {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∃ Φ Φ₁ Θ Θ₁ : ℝ → ℝ,
      UDeriv (Icc (-cutZ β) (cutZ β))
        (fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) Φ r₀ ∧
      UDeriv (Icc (-cutZ β) (cutZ β))
        (fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) Φ₁ r₀ ∧
      UDeriv (Icc (-cutZ β) (cutZ β))
        (fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) Θ r₀ ∧
      UDeriv (Icc (-cutZ β) (cutZ β))
        (fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) Θ₁ r₀ ∧
      ∀ η ∈ Icc (-cutZ β) (cutZ β), HasDerivAt Φ (Φ₁ η) η ∧ HasDerivAt Θ (Θ₁ η) η := by
  have hreg0 := hreg.self_of_nhds
  obtain ⟨hν1, hν2, ha5, hP2, hR1, hR2, hA0, hA1, hμ0, hμa, hμ8, hsm⟩ := hreg0.facts
  have ha0 : 0 < a r₀ := by linarith
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.mp hreg
  have hsolH := hotSol_eventually hreg
  obtain ⟨κD, hκ, -⟩ := hot_kappa_C1 ha hμ hl hs hreg hsolH
  obtain ⟨pD, hp, -⟩ := hot_edge_temperature_C1 ha hμ hl hs hreg hsolH
  have hPd := hasDerivAt_Pstar_curve ha ha0
  -- the derivative of `u = κ + λ√F(A)/A`
  have hAd : HasDerivAt (fun r => zA (lam r) (cutZ β) (s r))
      (zAD (lam r₀) (cutZ β) (s r₀) lam' s') r₀ := hasDerivAt_zPhi0_r hl hs (cutZ β)
  have hApos : ∀ r, 0 < zA (lam r) (cutZ β) (s r) := fun r => innerTheta_pos _
  have hFd := (hasDerivAt_innerF (zA (lam r₀) (cutZ β) (s r₀))).comp r₀ hAd
  have hsqd := hFd.sqrt (innerF_pos (hApos r₀)).ne'
  have hgd := (hl.mul hsqd).div hAd (hApos r₀).ne'
  obtain ⟨g', hg'⟩ : ∃ g', HasDerivAt (fun r => lam r * √(innerF (zA (lam r) (cutZ β) (s r))) /
      zA (lam r) (cutZ β) (s r)) g' r₀ := ⟨_, hgd⟩
  have hu : HasDerivAt (fun r => hotU C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) (κD + g') r₀ := by
    have h := hκ.add hg'
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)
    simp only [hotU, Pi.add_apply]
    ring
  obtain ⟨Φ, Φ₁, Θ, Θ₁, ⟨u1, u2, u3, u4⟩, hvar, -⟩ := zone_param_uderiv (c := c₀) (Z := cutZ β)
    (C₀ := 3 * 10 ^ 9) (P := fun r => Pstar (a r))
    (u := fun r => hotU C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (p := fun r => hotPp C₀ c₀ β ν (a r) (μ r) (lam r) (s r))
    (f := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η)
    (f₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η)
    (d := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η)
    (d₁ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) hρ₀
    (fun r hr => (hball hr).zoneHyp) (fun r hr => (zoneAt_spec (hball hr)).1)
    (fun r hr => (zoneAt_spec (hball hr)).2.1) (fun r hr => (zoneAt_spec (hball hr)).2.2.1)
    (fun r hr => (zoneAt_spec (hball hr)).2.2.2.1)
    (fun r hr => (zoneAt_spec (hball hr)).2.2.2.2.1) ha hPd hμ hl hs hu hp
  exact ⟨Φ, Φ₁, Θ, Θ₁, u1, u2, u3, u4, fun η hη => ⟨(hvar η hη).1, (hvar η hη).2.2.1⟩⟩

/-- A uniformly differentiable family times a bounded function of the index. -/
lemma UDeriv.mul_index_left {ι : Type*} {s : Set ι} {f : ι → ℝ → ℝ} {f' : ι → ℝ} {r₀ : ℝ}
    (hf : UDeriv s f f' r₀) {k : ι → ℝ} {K : ℝ} (hk : ∀ x ∈ s, |k x| ≤ K) :
    UDeriv s (fun x r => k x * f x r) (fun x => k x * f' x) r₀ := by
  intro c hc
  filter_upwards [hf (c / (|K| + 1)) (by positivity)] with r h1 x hx
  have e : k x * f x r - k x * f x r₀ - (r - r₀) * (k x * f' x) =
      k x * (f x r - f x r₀ - (r - r₀) * f' x) := by ring
  rw [e, abs_mul]
  have h2 := h1 x hx
  have hk' : |k x| ≤ |K| + 1 := (hk x hx).trans (by linarith [le_abs_self K])
  calc |k x| * |f x r - f x r₀ - (r - r₀) * f' x| ≤ (|K| + 1) * (c / (|K| + 1) * |r - r₀|) :=
        mul_le_mul hk' h2 (abs_nonneg _) (by positivity)
    _ = c * |r - r₀| := by field_simp

set_option maxHeartbeats 16000000 in
/-- **The middle centroid along general curves of the hot parameters** is differentiable. -/
theorem zMid_curve {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ a' μ' lam' s' : ℝ}
    (ha : HasDerivAt a a' r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam lam' r₀)
    (hs : HasDerivAt s s' r₀)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∃ D, HasDerivAt (fun r => zMid C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) D r₀ := by
  obtain ⟨Φ, Φ₁, Θ, Θ₁, u1, -, u3, -, hvar⟩ := zoneAt_uderiv ha hμ hl hs hreg
  set Z := cutZ β with hZdef
  have hreg0 := hreg.self_of_nhds
  have hZ0 : 0 ≤ Z := by
    obtain ⟨-, -, hZ0, -, -⟩ := hreg0.zone_facts
    linarith
  set I := Icc (-Z) Z with hIdef
  set F : ℝ → ℝ → ℝ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η with hF
  set D : ℝ → ℝ → ℝ := fun η r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η with hD
  -- continuity in `η`
  have hcont : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun η => F η r) I ∧ ContinuousOn (fun η => D η r) I := by
    filter_upwards [hreg] with r hr
    have hs' := (zoneAt_spec hr).1
    exact ⟨fun η hη => (hs' η hη).1.continuousAt.continuousWithinAt,
      fun η hη => (hs' η hη).2.2.1.continuousAt.continuousWithinAt⟩
  have hc0 := hcont.self_of_nhds
  have hΦc : ContinuousOn Φ I := fun η hη => (hvar η hη).1.continuousAt.continuousWithinAt
  have hΘc : ContinuousOn Θ I := fun η hη => (hvar η hη).2.continuousAt.continuousWithinAt
  -- bounds on the compact interval
  have hcpt : IsCompact I := isCompact_Icc
  obtain ⟨B₁, hB₁⟩ := hcpt.exists_bound_of_continuousOn hΦc
  obtain ⟨B₂, hB₂⟩ := hcpt.exists_bound_of_continuousOn hΘc
  obtain ⟨B₃, hB₃⟩ := hcpt.exists_bound_of_continuousOn hc0.1
  obtain ⟨B₄, hB₄⟩ := hcpt.exists_bound_of_continuousOn
    (f := fun η => exp (D η r₀ - F η r₀)) (hc0.2.sub hc0.1).rexp
  set A := |B₁| + |B₂| + |B₃| + |B₄| + exp 1 + (|B₄| * (|B₁| + |B₂|)) with hA
  have hA0 : 0 ≤ A := by positivity
  have hle : ∀ {x : ℝ} {B : ℝ}, ‖x‖ ≤ B → |x| ≤ |B| := fun h => by
    rw [Real.norm_eq_abs] at h; exact h.trans (le_abs_self _)
  -- `d - f ≤ 1`
  have hM : ∀ᶠ r in 𝓝 r₀, ∀ η ∈ I, D η r - F η r ≤ 1 := by
    filter_upwards [hreg] with r hr η hη
    have hX := zoneAt_spec hr
    obtain ⟨-, -, -, -, -, hpt, -⟩ := hX
    obtain ⟨hf0, -, hdl, -⟩ := hpt η hη
    have hZH := hr.zoneHyp
    have hε := hZH.hε
    have hl2 := hZH.hlam2
    have hl1 := hZH.hlam1
    have hlog : log (lam r) ≤ lam r - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have := (abs_le.mp hdl).2
    simp only [hF, hD]
    nlinarith
  -- the integrand
  have hdf := u3.sub u1
  have hE := hdf.expComp (M := 1) hA0 hM
    (fun η hη => by
      have h1 := hle (hB₁ η hη); have h2 := hle (hB₂ η hη)
      have := abs_sub (Θ η) (Φ η)
      have : 0 ≤ |B₃| + |B₄| + exp 1 + |B₄| * (|B₁| + |B₂|) := by positivity
      linarith)
    (by have : 0 ≤ |B₁| + |B₂| + |B₃| + |B₄| + |B₄| * (|B₁| + |B₂|) := by positivity
        linarith)
  have hEF := hE.mul u1 hA0
    (fun η hη => by
      have h1 := hle (hB₄ η hη)
      rw [abs_of_pos (exp_pos _)] at h1 ⊢
      have : 0 ≤ |B₁| + |B₂| + |B₃| + exp 1 + |B₄| * (|B₁| + |B₂|) := by positivity
      linarith)
    (fun η hη => by
      have h1 := hle (hB₄ η hη)
      have h2 := hle (hB₁ η hη); have h3 := hle (hB₂ η hη)
      rw [abs_mul, abs_of_pos (exp_pos _)]
      have h4 : |Θ η - Φ η| ≤ |B₁| + |B₂| := by have := abs_sub (Θ η) (Φ η); linarith
      rw [abs_of_pos (exp_pos _)] at h1
      have h5 : exp (D η r₀ - F η r₀) * |Θ η - Φ η| ≤ |B₄| * (|B₁| + |B₂|) :=
        mul_le_mul h1 h4 (abs_nonneg _) (abs_nonneg _)
      have : 0 ≤ |B₁| + |B₂| + |B₃| + |B₄| + exp 1 := by positivity
      linarith)
    (fun η hη => by
      have h1 := hle (hB₃ η hη)
      have : 0 ≤ |B₁| + |B₂| + |B₄| + exp 1 + |B₄| * (|B₁| + |B₂|) := by positivity
      linarith)
    (fun η hη => by
      have h1 := hle (hB₁ η hη)
      have : 0 ≤ |B₂| + |B₃| + |B₄| + exp 1 + |B₄| * (|B₁| + |B₂|) := by positivity
      linarith)
  have hk : ∀ η ∈ I, |(η - innerC0) / 2| ≤ Z + 2 := by
    intro η hη
    have hc := innerC0_bounds
    rw [abs_le]; constructor <;> linarith [hη.1, hη.2]
  have hG := hEF.mul_index_left hk
  -- the integral
  have hGc : ∀ᶠ r in 𝓝 r₀, ContinuousOn (fun η => (η - innerC0) / 2 *
      (exp (D η r - F η r) * F η r)) I := by
    filter_upwards [hcont] with r hr
    exact (continuousOn_id.sub continuousOn_const).div_const 2 |>.mul
      (((hr.2.sub hr.1).rexp).mul hr.1)
  have hG'c : ContinuousOn (fun η => (η - innerC0) / 2 *
      (exp (D η r₀ - F η r₀) * (Θ η - Φ η) * F η r₀ + exp (D η r₀ - F η r₀) * Φ η)) I :=
    ((continuousOn_id.sub continuousOn_const).div_const 2).mul
      (((((hc0.2.sub hc0.1).rexp).mul (hΘc.sub hΦc)).mul hc0.1).add
        (((hc0.2.sub hc0.1).rexp).mul hΦc))
  have hint := (hG.integral (by linarith : -Z ≤ Z) hGc hG'c).hasDerivAt
    (right_mem_Icc.mpr (by linarith : -Z ≤ Z))
  refine ⟨_, hint.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r => ?_)⟩
  simp only [zMid, hF, hD]
  apply intervalIntegral.integral_congr
  intro η _
  simp only
  ring

end ThermoBlowup
