/-
# The regional premises, VI: the cold solution map

The cold regional solution of Proposition `inputv3:all-premises` as a function of `(a, z, θ)` at
fixed `β` (a choice among the solutions of `ColdFamily.cold_region_edge`; by the uniqueness in the
class the choice does not matter), its edge data

* `ℓ₁ = log(U(ℓ)/(-U_K'(ξ_z)(z + Z)/P))`, `ℓ₂ = (z + Z)(-U'(ℓ)/U(ℓ))/P - 1`, `ℓ₃ = w'(ℓ)/P - 1`,

and its centroid `G_cold = β∫₀^ℓ(ξ - 1)e^wU`. The values are `|ℓ_i| ≤ 100aZ/P`,
`|G_cold| ≤ 200βPq` (`cold_map_values`); along every differentiable curve of `(a, z, θ)` staying
in the regime near the base point, the data are differentiable with
`|∂ℓ_i| ≤ 10⁸((aZ/P)(|a'| + |z'|) + βq|θ'|)` and
`|∂G_cold| ≤ 10⁸(aZ(|a'| + |z'|) + |θ'|)βPq` (`cold_map_curve`, from `ColdFamily.cold_region_C1`
with `β' = 0`); consequently they are Lipschitz along lines of the regime, including at the faces
of the closed windows (`cold_lip_line`).
-/
import ThermoBlowup.InputZoneLip
import ThermoBlowup.ColdRegionC1
import ThermoBlowup.ColdRegionEdge

open Real Set Filter Topology MeasureTheory intervalIntegral

namespace ThermoBlowup

variable {K K' : ℝ → ℝ → ℝ}

/-- `q = e^θ/(νP²)`, `P = P_*(a)`. -/
noncomputable def coldQ (ν a θ : ℝ) : ℝ := exp θ / (ν * Pstar a ^ 2)

/-- The cold solution map: a solution `(U, U', w, w')` of the cold boundary problem with the edge
bounds, when one exists. -/
noncomputable def coldSol (K K' : ℝ → ℝ → ℝ) (ν c₀ β a z θ : ℝ) : Fun4 := by
  classical
  exact if h : ∃ X : Fun4, ColdRegionSol K K' ν c₀ β a z θ X.1 X.2.1 X.2.2.1 X.2.2.2 ∧
      ColdRegionEdge K K' ν c₀ β a z θ X.1 X.2.1 X.2.2.1 X.2.2.2 then Classical.choose h
    else (0, 0, 0, 0)

lemma coldSol_spec {ν c₀ β a z θ : ℝ}
    (h : ∃ U U' w w' : ℝ → ℝ, ColdRegionSol K K' ν c₀ β a z θ U U' w w' ∧
      ColdRegionEdge K K' ν c₀ β a z θ U U' w w') :
    ColdRegionSol K K' ν c₀ β a z θ (coldSol K K' ν c₀ β a z θ).1
        (coldSol K K' ν c₀ β a z θ).2.1 (coldSol K K' ν c₀ β a z θ).2.2.1
        (coldSol K K' ν c₀ β a z θ).2.2.2 ∧
      ColdRegionEdge K K' ν c₀ β a z θ (coldSol K K' ν c₀ β a z θ).1
        (coldSol K K' ν c₀ β a z θ).2.1 (coldSol K K' ν c₀ β a z θ).2.2.1
        (coldSol K K' ν c₀ β a z θ).2.2.2 := by
  obtain ⟨U, U', w, w', hS, hE⟩ := h
  have h' : ∃ X : Fun4, ColdRegionSol K K' ν c₀ β a z θ X.1 X.2.1 X.2.2.1 X.2.2.2 ∧
      ColdRegionEdge K K' ν c₀ β a z θ X.1 X.2.1 X.2.2.1 X.2.2.2 := ⟨(U, U', w, w'), hS, hE⟩
  unfold coldSol
  rw [dif_pos h']
  exact Classical.choose_spec h'

/-- A solution of the cold boundary problem lies in the class `0 ≤ φ ≤ 1` once `800βq ≤ 1`. -/
lemma ColdRegionSol.toClass {ν c₀ β a z θ : ℝ} {U U' w w' : ℝ → ℝ}
    (h : ColdRegionSol K K' ν c₀ β a z θ U U' w w') (hq : 800 * β * coldQ ν a θ ≤ 1) :
    ColdClass ν a (muK K ν c₀ a z) (ellZ c₀ (cutZ β) a) β θ U U' w w' := by
  obtain ⟨hode, hU0, hU'0, hw'0, hwℓ, hcls, -⟩ := h
  exact ⟨hode, hU0, hU'0, hw'0, hwℓ, fun ξ hξ => ⟨(hcls ξ hξ).1, (hcls ξ hξ).2.trans hq⟩⟩

/-! ### The cold data -/

section Data

variable (K K' : ℝ → ℝ → ℝ) (ν c₀ β : ℝ)

/-- `ℓ₁ = log(U(ℓ)/(-U_K'(ξ_z)(z + Z)/P))`. -/
noncomputable def cL1 (a z θ : ℝ) : ℝ :=
  log ((coldSol K K' ν c₀ β a z θ).1 (ellZ c₀ (cutZ β) a) /
    (-UKc' K K' ν c₀ a z (xiM c₀ a z) * (z + cutZ β) / Pstar a))

/-- `ℓ₂ = (z + Z)(-U'(ℓ)/U(ℓ))/P - 1`. -/
noncomputable def cL2 (a z θ : ℝ) : ℝ :=
  (z + cutZ β) * (-(coldSol K K' ν c₀ β a z θ).2.1 (ellZ c₀ (cutZ β) a) /
    (coldSol K K' ν c₀ β a z θ).1 (ellZ c₀ (cutZ β) a)) / Pstar a - 1

/-- `ℓ₃ = w'(ℓ)/P - 1`. -/
noncomputable def cL3 (a z θ : ℝ) : ℝ :=
  (coldSol K K' ν c₀ β a z θ).2.2.2 (ellZ c₀ (cutZ β) a) / Pstar a - 1

/-- `G_cold = β∫₀^ℓ(ξ - 1)e^wU`. -/
noncomputable def cG (a z θ : ℝ) : ℝ :=
  β * ∫ ξ in (0 : ℝ)..ellZ c₀ (cutZ β) a,
    (ξ - 1) * exp ((coldSol K K' ν c₀ β a z θ).2.2.1 ξ) * (coldSol K K' ν c₀ β a z θ).1 ξ

end Data

namespace ColdFamily

/-- **The cold data, zeroth order** (`coldregv3:edge-az`, `coldregv3:centroid`, values):
`|ℓ_i| ≤ 100aZ/P`, `|G_cold| ≤ 200βPq` in the matching regime. -/
theorem cold_map_values_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ c₀ : ℝ, |c₀| ≤ M → ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      coldQ ν a θ ≤ C₀ / β ^ 6 →
      |cL1 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cL2 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cL3 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cG K K' ν c₀ β a z θ| ≤ 200 * β * Pstar a * coldQ ν a θ := by
  obtain ⟨βE, hE⟩ := hF.cold_region_edge_unif M C₀
  refine ⟨βE, fun c₀ hc₀ β hβ ν hν a z θ ha hz hq => ?_⟩
  obtain ⟨-, h1, h2, h3, h4⟩ := coldSol_spec (hE c₀ hc₀ β hβ ν hν a z θ ha hz hq)
  exact ⟨h1, h2, h3, h4⟩

/-- `cold_map_values_unif` at a single `c₀`. -/
theorem cold_map_values (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ a z θ : ℝ,
      |a - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 → |z - c₀| ≤ 1 →
      coldQ ν a θ ≤ C₀ / β ^ 6 →
      |cL1 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cL2 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cL3 K K' ν c₀ β a z θ| ≤ 100 * a * cutZ β / Pstar a ∧
      |cG K K' ν c₀ β a z θ| ≤ 200 * β * Pstar a * coldQ ν a θ := by
  obtain ⟨β₀, h⟩ := cold_map_values_unif hF |c₀| C₀
  exact ⟨β₀, h c₀ le_rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The cold data along curves** (`coldregv3:edge-az`, `coldregv3:edge-other`,
`coldregv3:centroid`, with `β` and the cut fixed): along every differentiable curve of
`(a, z, θ)` staying near `t₀` in the regime `|a - a_c| ≤ 1`, `|z - c₀| ≤ 1`, `q ≤ C₀β⁻⁶`,
`|∂ℓ_i| ≤ 10⁸((aZ/P)(|a'| + |z'|) + βq|θ'|)` and `|∂G_cold| ≤ 10⁸(aZ(|a'| + |z'|) + |θ'|)βPq`. -/
theorem cold_map_curve_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ c₀ : ℝ, |c₀| ≤ M → ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {a z θ : ℝ → ℝ} {t₀ a' z' θ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ →
      (∀ᶠ t in 𝓝 t₀, |a t - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 ∧ |z t - c₀| ≤ 1 ∧
        coldQ ν (a t) (θ t) ≤ C₀ / β ^ 6) →
      (∃ D, HasDerivAt (fun t => cL1 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cL2 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cL3 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cG K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β * (|a'| + |z'|) + |θ'|) *
          (β * Pstar (a t₀) * coldQ ν (a t₀) (θ t₀))) := by
  obtain ⟨βE, hE⟩ := hF.cold_region_edge_unif M C₀
  obtain ⟨βC, hC⟩ := hF.cold_region_C1_unif M C₀
  refine ⟨max (max βE βC) (800 * |C₀| + 1), ?_⟩
  intro c₀ hc₀ β hβ ν hν a z θ t₀ a' z' θ' ha hz hθ hev
  have hβE : βE ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hβ
  have hβC : βC ≤ β := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hβ
  have hβ1 : 800 * |C₀| + 1 ≤ β := le_trans (le_max_right _ _) hβ
  have hq800 : ∀ q : ℝ, q ≤ C₀ / β ^ 6 → 800 * β * q ≤ 1 := by
    intro q hq
    have hb1 : 1 ≤ β := by linarith [abs_nonneg C₀]
    have hb0 : 0 < β := by linarith
    have h5 : β ≤ β ^ 5 := by
      calc β = β ^ 1 := (pow_one β).symm
        _ ≤ β ^ 5 := pow_le_pow_right₀ hb1 (by norm_num)
    have h1 : 800 * β * q ≤ 800 * β * (C₀ / β ^ 6) :=
      mul_le_mul_of_nonneg_left hq (by positivity)
    have h2 : 800 * β * (C₀ / β ^ 6) = 800 * C₀ / β ^ 5 := by field_simp
    have h3 : 800 * C₀ / β ^ 5 ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [le_abs_self C₀]
    linarith
  have hsol : ∀ᶠ t in 𝓝 t₀, ColdRegionSol K K' ν c₀ β (a t) (z t) (θ t)
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).1 (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.1
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.1
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.2 := by
    filter_upwards [hev] with t ht
    exact (coldSol_spec (hE c₀ hc₀ β hβE ν hν (a t) (z t) (θ t) ht.1 ht.2.1 ht.2.2)).1
  have hcls : ∀ᶠ t in 𝓝 t₀, ColdClass ν (a t) (muK K ν c₀ (a t) (z t))
      (ellZ c₀ (cutZ β) (a t)) β (θ t)
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).1 (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.1
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.1
      (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.2 := by
    filter_upwards [hev, hsol] with t ht hS
    exact hS.toClass (hq800 _ ht.2.2)
  obtain ⟨h1, h2, h3⟩ := hev.self_of_nhds
  obtain ⟨-, hfam⟩ := hC c₀ hc₀ ν hν (a := a) (z := z) (θ := θ) (β := fun _ => β) (t₀ := t₀)
    (a' := a') (z' := z') (θ' := θ') (β' := 0) hβC h1 (hev.mono fun t ht => ht.2.1) h3 ha hz hθ
    (hasDerivAt_const _ _)
  obtain ⟨-, -, -, ⟨D₁, hD₁, hb₁⟩, ⟨D₂, hD₂, hb₂⟩, ⟨D₃, hD₃, hb₃⟩, ⟨DG, hDG, hbG⟩, -⟩ :=
    hfam (fun t => (coldSol K K' ν c₀ β (a t) (z t) (θ t)).1)
      (fun t => (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.1)
      (fun t => (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.1)
      (fun t => (coldSol K K' ν c₀ β (a t) (z t) (θ t)).2.2.2) hcls
  simp only [abs_zero, zero_div, add_zero] at hb₁ hb₂ hb₃ hbG
  refine ⟨⟨D₁, hD₁, ?_⟩, ⟨D₂, hD₂, ?_⟩, ⟨D₃, hD₃, ?_⟩, ⟨DG, hDG, ?_⟩⟩
  · simpa only [coldQ] using hb₁
  · simpa only [coldQ] using hb₂
  · simpa only [coldQ] using hb₃
  · simpa only [coldQ] using hbG

/-- `cold_map_curve_unif` at a single `c₀`. -/
theorem cold_map_curve (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ {a z θ : ℝ → ℝ} {t₀ a' z' θ' : ℝ},
      HasDerivAt a a' t₀ → HasDerivAt z z' t₀ → HasDerivAt θ θ' t₀ →
      (∀ᶠ t in 𝓝 t₀, |a t - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 ∧ |z t - c₀| ≤ 1 ∧
        coldQ ν (a t) (θ t) ≤ C₀ / β ^ 6) →
      (∃ D, HasDerivAt (fun t => cL1 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cL2 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cL3 K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β / Pstar (a t₀) * (|a'| + |z'|) +
          β * coldQ ν (a t₀) (θ t₀) * |θ'|)) ∧
      (∃ D, HasDerivAt (fun t => cG K K' ν c₀ β (a t) (z t) (θ t)) D t₀ ∧
        |D| ≤ 10 ^ 8 * (a t₀ * cutZ β * (|a'| + |z'|) + |θ'|) *
          (β * Pstar (a t₀) * coldQ ν (a t₀) (θ t₀))) := by
  obtain ⟨β₀, h⟩ := cold_map_curve_unif hF |c₀| C₀
  exact ⟨β₀, h c₀ le_rfl⟩

set_option maxHeartbeats 4000000 in
/-- **The cold data are Lipschitz along lines of the regime**, including at the faces of the
closed windows: on a line `x ↦ (a₀ + c_ax, z₀ + c_zx, θ₀ + c_θx)`, `x ∈ [lo, hi]`, with
`aZ/P ≤ κ`, `βq ≤ κ_q`, `aZ ≤ κ_a`, `βPq ≤ κ_G` along it, the edge data have the Lipschitz
constant `10⁸(κ(|c_a| + |c_z|) + κ_q|c_θ|)` and the centroid `10⁸(κ_a(|c_a| + |c_z|) + |c_θ|)κ_G`. -/
theorem cold_lip_line_unif (hF : ColdFamily K K') (M C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ c₀ : ℝ, |c₀| ≤ M → ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG : ℝ}, lo < hi → 0 ≤ κ → 0 ≤ κq → 0 ≤ κa →
      0 ≤ κG →
      (∀ x ∈ Icc lo hi, 0 < a₀ + ca * x ∧ |a₀ + ca * x - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 ∧
        |z₀ + cz * x - c₀| ≤ 1 ∧ coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ C₀ / β ^ 6 ∧
        (a₀ + ca * x) * cutZ β / Pstar (a₀ + ca * x) ≤ κ ∧
        β * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κq ∧ (a₀ + ca * x) * cutZ β ≤ κa ∧
        β * Pstar (a₀ + ca * x) * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κG) →
      ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
      |cL1 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL1 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cL2 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL2 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cL3 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL3 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cG K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cG K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG * |x₁ - x₀| := by
  obtain ⟨β₀, hcur⟩ := cold_map_curve_unif hF M C₀
  refine ⟨max β₀ 1, fun c₀ hc₀ β hβ ν hν a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG hlohi hκ hκq hκa hκG hbox
    x₀ x₁ hx₀ hx₁ => ?_⟩
  have hβ' : β₀ ≤ β := le_trans (le_max_left _ _) hβ
  have hβ1 : 1 ≤ β := le_trans (le_max_right _ _) hβ
  have hβ0 : 0 ≤ β := by linarith
  have hν0 : 0 < ν := by linarith [hν.1]
  have hZ0 : 0 ≤ cutZ β := by
    unfold cutZ; have := Real.log_nonneg hβ1; linarith
  -- the curves
  have hcurve : ∀ (x : ℝ → ℝ) (r₀ x' : ℝ), HasDerivAt x x' r₀ → |x'| ≤ 1 →
      (∀ᶠ r in 𝓝 r₀, x r ∈ Icc lo hi) →
      ((∃ D, HasDerivAt (fun r => cL1 K K' ν c₀ β (a₀ + ca * x r) (z₀ + cz * x r)
          (θ₀ + cθ * x r)) D r₀ ∧ |D| ≤ 10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|)) ∧
        (∃ D, HasDerivAt (fun r => cL2 K K' ν c₀ β (a₀ + ca * x r) (z₀ + cz * x r)
          (θ₀ + cθ * x r)) D r₀ ∧ |D| ≤ 10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|)) ∧
        (∃ D, HasDerivAt (fun r => cL3 K K' ν c₀ β (a₀ + ca * x r) (z₀ + cz * x r)
          (θ₀ + cθ * x r)) D r₀ ∧ |D| ≤ 10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|)) ∧
        (∃ D, HasDerivAt (fun r => cG K K' ν c₀ β (a₀ + ca * x r) (z₀ + cz * x r)
          (θ₀ + cθ * x r)) D r₀ ∧ |D| ≤ 10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG)) := by
    intro x r₀ x' hx hx' hxe
    have hb : ∀ c : ℝ, |c * x'| ≤ |c| := fun c => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) hx'
    obtain ⟨hB0, -, -, -, hB4, hB5, hB6, hB7⟩ := hbox (x r₀) hxe.self_of_nhds
    obtain ⟨⟨D₁, hD₁, hb₁⟩, ⟨D₂, hD₂, hb₂⟩, ⟨D₃, hD₃, hb₃⟩, ⟨DG, hDG, hbG⟩⟩ :=
      hcur c₀ hc₀ β hβ' ν hν (a := fun r => a₀ + ca * x r) (z := fun r => z₀ + cz * x r)
        (θ := fun r => θ₀ + cθ * x r) (t₀ := r₀) (a' := ca * x') (z' := cz * x')
        (θ' := cθ * x') ((hx.const_mul ca).const_add a₀) ((hx.const_mul cz).const_add z₀)
        ((hx.const_mul cθ).const_add θ₀)
        (by
          filter_upwards [hxe] with r hr
          exact ⟨(hbox _ hr).2.1, (hbox _ hr).2.2.1, (hbox _ hr).2.2.2.1⟩)
    beta_reduce at hb₁ hb₂ hb₃ hbG
    have hP0 : 0 < Pstar (a₀ + ca * x r₀) := Pstar_pos hB0
    have hq0 : 0 ≤ coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀) := by
      unfold coldQ
      exact div_nonneg (exp_pos _).le (mul_nonneg hν0.le (sq_nonneg _))
    have hT : |ca * x'| + |cz * x'| ≤ |ca| + |cz| := add_le_add (hb ca) (hb cz)
    have hT0 : 0 ≤ |ca * x'| + |cz * x'| := by positivity
    have hE : (a₀ + ca * x r₀) * cutZ β / Pstar (a₀ + ca * x r₀) *
        (|ca * x'| + |cz * x'|) + β * coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀) * |cθ * x'| ≤
        κ * (|ca| + |cz|) + κq * |cθ| :=
      add_le_add (mul_le_mul hB4 hT hT0 hκ) (mul_le_mul hB5 (hb cθ) (abs_nonneg _) hκq)
    have hE' : 10 ^ 8 * ((a₀ + ca * x r₀) * cutZ β / Pstar (a₀ + ca * x r₀) *
        (|ca * x'| + |cz * x'|) + β * coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀) * |cθ * x'|) ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) := by linarith
    have hS : (a₀ + ca * x r₀) * cutZ β * (|ca * x'| + |cz * x'|) + |cθ * x'| ≤
        κa * (|ca| + |cz|) + |cθ| := add_le_add (mul_le_mul hB6 hT hT0 hκa) (hb cθ)
    have hG0 : 0 ≤ β * Pstar (a₀ + ca * x r₀) * coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀) :=
      mul_nonneg (mul_nonneg hβ0 hP0.le) hq0
    have hG1 := mul_le_mul hS hB7 hG0 (by positivity : 0 ≤ κa * (|ca| + |cz|) + |cθ|)
    have hG : 10 ^ 8 * ((a₀ + ca * x r₀) * cutZ β * (|ca * x'| + |cz * x'|) + |cθ * x'|) *
        (β * Pstar (a₀ + ca * x r₀) * coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀)) ≤
        10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG := by
      calc _ = 10 ^ 8 * (((a₀ + ca * x r₀) * cutZ β * (|ca * x'| + |cz * x'|) + |cθ * x'|) *
            (β * Pstar (a₀ + ca * x r₀) * coldQ ν (a₀ + ca * x r₀) (θ₀ + cθ * x r₀))) := by ring
        _ ≤ 10 ^ 8 * ((κa * (|ca| + |cz|) + |cθ|) * κG) :=
            mul_le_mul_of_nonneg_left hG1 (by norm_num)
        _ = _ := by ring
    exact ⟨⟨D₁, hD₁, hb₁.trans hE'⟩, ⟨D₂, hD₂, hb₂.trans hE'⟩, ⟨D₃, hD₃, hb₃.trans hE'⟩,
      ⟨DG, hDG, hbG.trans hG⟩⟩
  have hL0 : 0 ≤ 10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) := by positivity
  have hLG : 0 ≤ 10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lip_of_curves (g := fun x => cL1 K K' ν c₀ β (a₀ + ca * x) (z₀ + cz * x) (θ₀ + cθ * x))
      hlohi hL0 (fun x r₀ x' hx hx' hxe => (hcurve x r₀ x' hx hx' hxe).1) hx₀ hx₁
  · exact lip_of_curves (g := fun x => cL2 K K' ν c₀ β (a₀ + ca * x) (z₀ + cz * x) (θ₀ + cθ * x))
      hlohi hL0 (fun x r₀ x' hx hx' hxe => (hcurve x r₀ x' hx hx' hxe).2.1) hx₀ hx₁
  · exact lip_of_curves (g := fun x => cL3 K K' ν c₀ β (a₀ + ca * x) (z₀ + cz * x) (θ₀ + cθ * x))
      hlohi hL0 (fun x r₀ x' hx hx' hxe => (hcurve x r₀ x' hx hx' hxe).2.2.1) hx₀ hx₁
  · exact lip_of_curves (g := fun x => cG K K' ν c₀ β (a₀ + ca * x) (z₀ + cz * x) (θ₀ + cθ * x))
      hlohi hLG (fun x r₀ x' hx hx' hxe => (hcurve x r₀ x' hx hx' hxe).2.2.2) hx₀ hx₁

/-- `cold_lip_line_unif` at a single `c₀`. -/
theorem cold_lip_line (hF : ColdFamily K K') (c₀ C₀ : ℝ) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      ∀ {a₀ z₀ θ₀ ca cz cθ lo hi κ κq κa κG : ℝ}, lo < hi → 0 ≤ κ → 0 ≤ κq → 0 ≤ κa →
      0 ≤ κG →
      (∀ x ∈ Icc lo hi, 0 < a₀ + ca * x ∧ |a₀ + ca * x - acRoot K K' ν c₀ (coldA K K') β| ≤ 1 ∧
        |z₀ + cz * x - c₀| ≤ 1 ∧ coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ C₀ / β ^ 6 ∧
        (a₀ + ca * x) * cutZ β / Pstar (a₀ + ca * x) ≤ κ ∧
        β * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κq ∧ (a₀ + ca * x) * cutZ β ≤ κa ∧
        β * Pstar (a₀ + ca * x) * coldQ ν (a₀ + ca * x) (θ₀ + cθ * x) ≤ κG) →
      ∀ {x₀ x₁ : ℝ}, x₀ ∈ Icc lo hi → x₁ ∈ Icc lo hi →
      |cL1 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL1 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cL2 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL2 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cL3 K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cL3 K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κ * (|ca| + |cz|) + κq * |cθ|) * |x₁ - x₀| ∧
      |cG K K' ν c₀ β (a₀ + ca * x₁) (z₀ + cz * x₁) (θ₀ + cθ * x₁) -
          cG K K' ν c₀ β (a₀ + ca * x₀) (z₀ + cz * x₀) (θ₀ + cθ * x₀)| ≤
        10 ^ 8 * (κa * (|ca| + |cz|) + |cθ|) * κG * |x₁ - x₀| := by
  obtain ⟨β₀, h⟩ := cold_lip_line_unif hF |c₀| C₀
  exact ⟨β₀, h c₀ le_rfl⟩

end ColdFamily

end ThermoBlowup
