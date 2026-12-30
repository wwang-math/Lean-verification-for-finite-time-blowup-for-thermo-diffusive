import ThermoBlowup.InputFamily
import ThermoBlowup.AmpNormal
import ThermoBlowup.AmpFamilyStated
import ThermoBlowup.FuelDotX
import ThermoBlowup.ThermalValueDeriv
import ThermoBlowup.DynV1
import ThermoBlowup.DynStmt2
import ThermoBlowup.TermStatic
import ThermoBlowup.HotFuelFamily

/-!
# Further facts stated in the remarks of the paper

* `kummer_rate_contribution` (remark after Lemma `zonev3:C1`, paper line 1947): the contribution `CZ⁴|∂_rμ|/P` of the
  composition with the Kummer parameter;
* `tail_norm_choice` (line 3618): the choice `N > 2B + 6` turns `CP³(P^{−N})^{1/2}` into `O(P^{−B})`;
* `hot_slope_in_inner_variable` (line 3631): the hot temperature slope is of order `−1/P` in inner variables;
* `reaction_size_hot_interval` (line 9951): `E ≍ P²` on `[1, 2]`;
* `pairing_normalization_identity`, `column_derivative_identity` (lines 15244, 16198): the derivative of `ψ(φ) = 1` and of the
  column `ℓφ`;
* `geometric_forcing_identity`, `frozen_geometric_output` (line 17327): `bβ_t∂_βF_a = εbP²(DG/P² − (ȧ/2a)DF_a/P²)` for the
  constructed family, and the size `N(a)ε|b|P` of the filtered output; `frozen_response_bound` (line 19482);
* `paired_forcing_bound` (line 19556): a paired forcing that vanishes at the output time loses the atom and gains the elapsed
  time;
* `base_chart_field_zero` (lines 24364, 24861): the raw field of the base datum vanishes where the cutoff is one;
* `family_datum_split` (line 29725): the data `D(α)` are the base datum with phase `h₀(α)` plus the perturbation;
* `amplitude_column_tangent`, `amplitude_relative_change`, `amplitude_relative_constant`, `amplitude_rate` (remark
  `ct23:tangent` (ii), line 29075).

The leading value `λ(s − c₀) + c₀ + O(εZ)` of the localized centroid (line 3122) is `zMid_value` (`InputZoneLip.lean`), the
core asymptotics `G_u = νβ(1 + o(1))` is `ampv4_core_general` (`AmpFamilyStated.lean`), and the time `λ²/2a` that remains
until the blowup (remark `ct23:tangent` (i)) is `Terminal.remaining_time` (`RemainingTime.lean`).
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Remarks

open ThermoBlowup

/-! ### The Kummer parameter in the zone lemma -/

/-- **Remark after Lemma `zonev3:C1`** (paper line 1947). If along a curve only the Kummer parameter `μ` moves, with an
arbitrary derivative `μ'`, then the derivatives of the reaction-interval solution are bounded by `CZ⁴|μ'|/P`. -/
theorem kummer_rate_contribution {C₀ c₀ β ν : ℝ} {a μ lam s : ℝ → ℝ} {r₀ μ' : ℝ}
    (ha : HasDerivAt a 0 r₀) (hμ : HasDerivAt μ μ' r₀) (hl : HasDerivAt lam 0 r₀) (hs : HasDerivAt s 0 r₀)
    (hreg : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a r) (μ r) (lam r) (s r)) :
    ∀ η ∈ Icc (-cutZ β) (cutZ β), ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) Φ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) Φ₁ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) Θ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) Θ₁ r₀ ∧
      |Φ| + |Φ₁| ≤ 1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * thw (lam r₀ * (η - s r₀)) * |μ'| ∧
      |Θ| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * |μ'| ∧
      |Θ₁| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * |μ'| := by
  intro η hη
  -- the statement for one rescaling factor `k > |μ'|`
  have key : ∀ k : ℝ, |μ'| < k → ∃ Φ Φ₁ Θ Θ₁ : ℝ,
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) Φ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) Φ₁ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) Θ r₀ ∧
      HasDerivAt (fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) Θ₁ r₀ ∧
      |Φ| + |Φ₁| ≤ 1000 * (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * thw (lam r₀ * (η - s r₀)) * k ∧
      |Θ| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * k ∧
      |Θ₁| ≤ (3 * 10 ^ 9 + 13) * cutZ β ^ 4 / Pstar (a r₀) * k := by
    intro k hk
    have hk0 : 0 < k := lt_of_le_of_lt (abs_nonneg _) hk
    let ρ : ℝ → ℝ := fun r => r₀ + (r - r₀) / k
    let σ : ℝ → ℝ := fun r => r₀ + k * (r - r₀)
    have hρ0 : ρ r₀ = r₀ := by simp [ρ]
    have hσ0 : σ r₀ = r₀ := by simp [σ]
    have hρ : HasDerivAt ρ k⁻¹ r₀ := by
      have := (((hasDerivAt_id r₀).sub_const r₀).div_const k).const_add r₀
      simpa [ρ] using this
    have hσ : HasDerivAt σ k r₀ := by
      have := (((hasDerivAt_id r₀).sub_const r₀).const_mul k).const_add r₀
      simpa [σ] using this
    have hρσ : ∀ r, ρ (σ r) = r := fun r => by simp only [ρ, σ]; field_simp; ring
    have cmp : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' r₀ → HasDerivAt (fun r => g (ρ r)) (g' * k⁻¹) r₀ := by
      intro g g' hg
      have hg' : HasDerivAt g g' (ρ r₀) := by rw [hρ0]; exact hg
      exact hg'.comp r₀ hρ
    have back : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt (fun r => g (ρ r)) g' r₀ → HasDerivAt g (g' * k) r₀ := by
      intro g g' hg
      have hg' : HasDerivAt (fun r => g (ρ r)) g' (σ r₀) := by rw [hσ0]; exact hg
      have h1 := hg'.comp r₀ hσ
      have e : (fun r => g (ρ r)) ∘ σ = g := funext fun r => by simp only [Function.comp, hρσ]
      rwa [e] at h1
    have hreg' : ∀ᶠ r in 𝓝 r₀, HotReg C₀ c₀ β ν (a (ρ r)) (μ (ρ r)) (lam (ρ r)) (s (ρ r)) := by
      have : Tendsto ρ (𝓝 r₀) (𝓝 r₀) := by
        have := hρ.continuousAt.tendsto; rwa [hρ0] at this
      exact this.eventually hreg
    have hμk : |μ' * k⁻¹| ≤ 1 := by
      rw [abs_mul, abs_inv, abs_of_pos hk0, ← div_eq_mul_inv, div_le_one hk0]; exact hk.le
    obtain ⟨Φ, Φ₁, Θ, Θ₁, d1, d2, d3, d4, b1, b2, b3⟩ := zoneAt_C1_mu (C₀ := C₀) (c₀ := c₀) (β := β) (ν := ν)
      (a := fun r => a (ρ r)) (μ := fun r => μ (ρ r)) (lam := fun r => lam (ρ r)) (s := fun r => s (ρ r))
      (by have := cmp ha; rwa [zero_mul] at this) (cmp hμ) (by have := cmp hl; rwa [zero_mul] at this)
      (by have := cmp hs; rwa [zero_mul] at this) hμk hreg' η hη
    simp only [hρ0] at b1 b2 b3
    refine ⟨Φ * k, Φ₁ * k, Θ * k, Θ₁ * k,
      back (g := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).1 η) d1,
      back (g := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.1 η) d2,
      back (g := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.1 η) d3,
      back (g := fun r => (zoneAt C₀ c₀ β ν (a r) (μ r) (lam r) (s r)).2.2.2 η) d4, ?_, ?_, ?_⟩
    · rw [abs_mul, abs_mul, abs_of_pos hk0, ← add_mul]; exact mul_le_mul_of_nonneg_right b1 hk0.le
    · rw [abs_mul, abs_of_pos hk0]; exact mul_le_mul_of_nonneg_right b2 hk0.le
    · rw [abs_mul, abs_of_pos hk0]; exact mul_le_mul_of_nonneg_right b3 hk0.le
  obtain ⟨Φ, Φ₁, Θ, Θ₁, d1, d2, d3, d4, -, -, -⟩ := key (|μ'| + 1) (by linarith)
  have lim : ∀ (B : ℝ) {t : ℝ}, (∀ k, |μ'| < k → t ≤ B * k) → t ≤ B * |μ'| := by
    intro B t h
    have h1 : Tendsto (fun k => B * k) (𝓝[>] |μ'|) (𝓝 (B * |μ'|)) :=
      ((continuous_const.mul continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto h1 (by filter_upwards [self_mem_nhdsWithin] with k hk using h k hk)
  refine ⟨Φ, Φ₁, Θ, Θ₁, d1, d2, d3, d4, lim _ fun k hk => ?_, lim _ fun k hk => ?_, lim _ fun k hk => ?_⟩
  all_goals obtain ⟨Φ', Φ₁', Θ', Θ₁', e1, e2, e3, e4, b1, b2, b3⟩ := key k hk
  · rw [d1.unique e1, d2.unique e2]; exact b1
  · rw [d3.unique e3]; exact b2
  · rw [d4.unique e4]; exact b3

/-! ### Elementary choices -/

/-- **Remark on the tail estimate** (paper line 3618): if the squared tail norm is at most `C₁P^{−N}` with `N > 2B + 6`, then a
kernel norm of size `CP³(tail)^{1/2}` is `O(P^{−B})`. -/
theorem tail_norm_choice {C C₁ P N B t : ℝ} (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hP : 1 ≤ P) (hN : 2 * B + 6 < N)
    (ht : t ≤ C₁ * P ^ (-N)) : C * P ^ 3 * √t ≤ C * √C₁ * P ^ (-B) := by
  have hP0 : 0 < P := by linarith
  have h1 : √t ≤ √C₁ * P ^ (-(N / 2)) := by
    refine (Real.sqrt_le_sqrt ht).trans (le_of_eq ?_)
    rw [Real.sqrt_mul hC₁, Real.sqrt_eq_rpow (P ^ (-N)), ← Real.rpow_mul hP0.le]
    congr 2; ring
  have h2 : P ^ 3 * P ^ (-(N / 2)) ≤ P ^ (-B) := by
    rw [← Real.rpow_natCast P 3, ← Real.rpow_add hP0]
    exact Real.rpow_le_rpow_of_exponent_le hP (by push_cast; linarith)
  calc C * P ^ 3 * √t ≤ C * P ^ 3 * (√C₁ * P ^ (-(N / 2))) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * √C₁ * (P ^ 3 * P ^ (-(N / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Remark `directv4:rem:G1`** (paper line 9951): the reaction factor has size `P²` throughout `[1, 2]`. -/
theorem reaction_size_hot_interval : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁, ∀ x ∈ Icc (1 : ℝ) 2,
    Real.exp (-10) / 9 * Dyn.refP ν β ^ 2 ≤ Dyn.profEvalE ν β x ∧
      Dyn.profEvalE ν β x ≤ Real.exp 10 * Dyn.refP ν β ^ 2 := by
  obtain ⟨βg, hg4, hg⟩ := Dyn.V.refDepth_bounds
  obtain ⟨βC, hC⟩ := cold_facts Dyn.canonColdFamily (Kc := 7) le_rfl
  refine ⟨max βg βC, fun ν hν β hβ x hx => ?_⟩
  have h6 := abs_le.mp ((hg ν hν β ((le_max_left _ _).trans hβ)).2.2.2.2.2 x hx.1)
  have hP0 : 0 < Dyn.refP ν β := by
    have h1 := (hC β ((le_max_right _ _).trans hβ) ν hν).hPb
    show 0 < Pstar (famA Dyn.canonK Dyn.canonK' ν β)
    linarith
  have hx0 : 0 < 1 + x := by linarith [hx.1]
  have e1 : Real.exp (2 * Real.log (Dyn.refP ν β) - 2 * Real.log (1 + x)) = Dyn.refP ν β ^ 2 / (1 + x) ^ 2 := by
    rw [Real.exp_sub]
    congr 1
    · rw [mul_comm, Real.exp_mul, Real.exp_log hP0, Real.rpow_two]
    · rw [mul_comm, Real.exp_mul, Real.exp_log hx0, Real.rpow_two]
  have h9 : (1 + x) ^ 2 ≤ 9 := by nlinarith [hx.1, hx.2]
  have h1 : 1 ≤ (1 + x) ^ 2 := by nlinarith [hx.1]
  unfold Dyn.profEvalE
  constructor
  · calc Real.exp (-10) / 9 * Dyn.refP ν β ^ 2 = Real.exp (-10) * (Dyn.refP ν β ^ 2 / 9) := by ring
      _ ≤ Real.exp (-10) * (Dyn.refP ν β ^ 2 / (1 + x) ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) h9) (Real.exp_pos _).le
      _ = Real.exp (-10 + (2 * Real.log (Dyn.refP ν β) - 2 * Real.log (1 + x))) := by rw [Real.exp_add, e1]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [h6.1])
  · calc Real.exp (Dyn.profW ν β x) ≤ Real.exp (10 + (2 * Real.log (Dyn.refP ν β) - 2 * Real.log (1 + x))) :=
          Real.exp_le_exp.mpr (by linarith [h6.2])
      _ = Real.exp 10 * (Dyn.refP ν β ^ 2 / (1 + x) ^ 2) := by rw [Real.exp_add, e1]
      _ ≤ Real.exp 10 * Dyn.refP ν β ^ 2 :=
          mul_le_mul_of_nonneg_left (div_le_self (by positivity) h1) (Real.exp_pos _).le

/-- **The hot temperature slope in inner variables** (remark at paper line 3631): on the logarithmic hot strip, that is for
`η = c₀ + P(x − 1)` with `x` between the hot cut and `2`, the derivative `d/dη w₀ = w₀'(x)/P` lies between `−4/P` and
`−1/(2P)`, while the derivative of `q = e^{−ϑ}/2` is positive and at most `½C₊e^{−η/√2}`. -/
theorem hot_slope_in_inner_variable :
    (∃ β₁ : ℝ, ∀ β ≥ β₁, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ η : ℝ,
      aR β (mZero Dyn.canonK Dyn.canonK' β ν) +
          20 * (1 + 3) * Real.log (Pstar (famA Dyn.canonK Dyn.canonK' ν β)) / Pstar (famA Dyn.canonK Dyn.canonK' ν β) ≤
        1 + (η - innerC0) / Dyn.refP ν β → 1 + (η - innerC0) / Dyn.refP ν β ≤ 2 →
      ∃ d : ℝ, HasDerivAt (fun η => Dyn.profW ν β (1 + (η - innerC0) / Dyn.refP ν β)) d η ∧
        -(4 / Dyn.refP ν β) ≤ d ∧ d ≤ -(1 / (2 * Dyn.refP ν β))) ∧
    ∀ η : ℝ, 0 ≤ η → ∃ d : ℝ, HasDerivAt (fun η => Real.exp (-innerTheta η) / 2) d η ∧ 0 < d ∧
      d ≤ Cplus * Real.exp (-(η / √2)) / 2 := by
  constructor
  · obtain ⟨βH, hH⟩ := hot_fuel_profile_family Dyn.canonColdFamily (Astar := 1) le_rfl
    obtain ⟨βA, hA⟩ := asm_facts Dyn.canonColdFamily
    obtain ⟨βZ, hZ⟩ := mZero_spec Dyn.canonColdFamily
    obtain ⟨βO, -, hO⟩ := Dyn.V.prof_physODE_and_smooth
    refine ⟨max (max βH βA) (max βZ βO), fun β hβ ν hν η h1 h2 => ?_⟩
    have b1 : βH ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
    have b2 : βA ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
    have b3 : βZ ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
    have b4 : βO ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
    obtain ⟨hy, hy0⟩ := hZ β b3 ν hν
    have Fa := hA β b2 ν hν _ hy hy0
    obtain ⟨m1, m2, hpt⟩ := hH β b1 ν hν
    have hw := (hpt _ h1).2.2.2.2.2.2.2.1
    have hode := ((hO ν hν β b4).1 (1 + (η - innerC0) / Dyn.refP ν β)).2.2.1
    have hP8 : 10 ^ 8 ≤ Pstar (famA Dyn.canonK Dyn.canonK' ν β) := Fa.hPb
    have ha5 : 50000 ≤ famA Dyn.canonK Dyn.canonK' ν β := Fa.ha
    have eP : Dyn.refP ν β = Pstar (famA Dyn.canonK Dyn.canonK' ν β) := rfl
    rw [← eP] at hw h1 hP8
    set P := Dyn.refP ν β with hPd
    set a := famA Dyn.canonK Dyn.canonK' ν β with had
    set x := 1 + (η - innerC0) / P with hx
    have hP0 : 0 < P := by linarith
    have hx1 : 1 ≤ x := by
      have h3 : 0 ≤ 20 * (1 + 3) * Real.log P / P :=
        div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))) hP0.le
      linarith [Fa.hR1]
    have hx0 : 0 < x := by linarith
    -- the slope in `x`
    have e' : Dyn.profW' ν β x = asmW' Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) x := by
      unfold Dyn.profW'; rw [ite_eq_left hx0.le]
    rw [← e'] at hw
    have hs1 : 2 / (a * x ^ 3) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ x ^ 3 := one_le_pow₀ hx1
      nlinarith
    have hs2 : P ^ (-(1 : ℝ)) * x ^ (-3 + famMu Dyn.canonK Dyn.canonK' ν β / a) / a ≤ 1 / 4 := by
      have k1 : P ^ (-(1 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      have k2 : x ^ (-3 + famMu Dyn.canonK Dyn.canonK' ν β / a) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
      rw [div_le_iff₀ (by linarith)]
      have k3 := mul_le_mul k1 k2 (Real.rpow_nonneg hx0.le _) zero_le_one
      linarith
    have hw2 := abs_le.mp (hw.trans (add_le_add hs1 hs2))
    have hx3 : 1 ≤ 2 / x := by rw [le_div_iff₀ hx0]; linarith
    have hx4 : 2 / x ≤ 2 := by rw [div_le_iff₀ hx0]; linarith
    have hin : HasDerivAt (fun η : ℝ => 1 + (η - innerC0) / P) (1 / P) η := by
      have := (((hasDerivAt_id η).sub_const innerC0).div_const P).const_add 1
      simpa using this
    have hcomp : HasDerivAt (Dyn.profW ν β ∘ fun η : ℝ => 1 + (η - innerC0) / P) (Dyn.profW' ν β x * (1 / P)) η :=
      HasDerivAt.comp (h₂ := Dyn.profW ν β) (h := fun η : ℝ => 1 + (η - innerC0) / P) η hode hin
    refine ⟨Dyn.profW' ν β x * (1 / P), hcomp, ?_, ?_⟩
    · rw [mul_one_div, ← neg_div]
      exact div_le_div_of_nonneg_right (by linarith [hw2.1]) hP0.le
    · have : -(1 / (2 * P)) = -(1 / 2) / P := by field_simp
      rw [mul_one_div, this]
      exact div_le_div_of_nonneg_right (by linarith [hw2.2]) hP0.le
  · intro η hη
    have hpos := innerTheta_pos η
    have hF := innerF_pos hpos
    have h1 : HasDerivAt (fun η => Real.exp (-innerTheta η) / 2)
        (Real.exp (-innerTheta η) * √(innerF (innerTheta η)) / 2) η := by
      have := ((hasDerivAt_innerTheta η).neg.exp).div_const 2
      simpa using this
    refine ⟨_, h1, by have := Real.sqrt_pos.mpr hF; positivity, ?_⟩
    have h2 : √(innerF (innerTheta η)) ≤ innerTheta η := by
      refine (sqrt_innerF_le hpos.le).trans (div_le_self hpos.le ?_)
      obtain ⟨h, -⟩ := sqrt_two_bounds; linarith
    have h3 := (innerTheta_bounds_pos hη).2
    have h4 : Real.exp (-innerTheta η) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    calc Real.exp (-innerTheta η) * √(innerF (innerTheta η)) ≤ 1 * innerTheta η :=
          mul_le_mul h4 h2 (Real.sqrt_nonneg _) zero_le_one
      _ ≤ _ := by rw [one_mul]; exact h3

/-! ### Pairings and columns -/

/-- **Remark on the normalization** (paper line 15244): if `ψ_t(φ_t) = 1` for all `t`, then `ψ̇(φ) + ψ(φ̇) = 0`. -/
theorem pairing_normalization_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : ℝ → E →L[ℝ] ℂ} {φ : ℝ → E} {ψ' : E →L[ℝ] ℂ} {φ' : E} {t₀ : ℝ} (hψ : HasDerivAt ψ ψ' t₀)
    (hφ : HasDerivAt φ φ' t₀) (h : ∀ᶠ t in 𝓝 t₀, ψ t (φ t) = 1) : ψ' (φ t₀) + ψ t₀ φ' = 0 := by
  have h1 := hψ.clm_apply hφ
  have h2 : HasDerivAt (fun t => ψ t (φ t)) 0 t₀ := (hasDerivAt_const t₀ (1 : ℂ)).congr_of_eventuallyEq h
  exact h1.unique h2

/-- **Remark on the column derivative** (paper line 16198): `(ℓφ)˙ = ℓ̇φ + ℓφ̇`. -/
theorem column_derivative_identity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : ℝ → E →L[ℝ] ℂ} {φ : ℝ → E} {ℓ' : E →L[ℝ] ℂ} {φ' : E} {t₀ : ℝ} (hℓ : HasDerivAt ℓ ℓ' t₀)
    (hφ : HasDerivAt φ φ' t₀) : HasDerivAt (fun t => ℓ t (φ t)) (ℓ' (φ t₀) + ℓ t₀ φ') t₀ :=
  hℓ.clm_apply hφ

/-! ### The geometric forcing -/

/-- **The moving geometric forcing** (paper line 17327) for the constructed family: with `ȧ = β∂_βa`,
`G = Ṡ + (ȧ/2a)F_a` and `D = −x∂_x`, at every `x > 0` and for all factors `ε = β_t/β`, `b`,
`b ε Ḟ_a = ε b P²(DG/P² − (ȧ/2a) DF_a/P²)`, `Ḟ_a = β∂_βF_a`. -/
theorem geometric_forcing_identity : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁, ∀ x > 0, ∀ ε b : ℝ,
    b * ε * Dyn.refFaDotU ν β x = ε * b * Dyn.refP ν β ^ 2 *
      (Dyn.dilOp (fun t => Dyn.refSdotU ν β t + Dyn.refDot (Dyn.refA ν) β / (2 * Dyn.refA ν β) * Dyn.refFaU ν β t) x /
          Dyn.refP ν β ^ 2 -
        Dyn.refDot (Dyn.refA ν) β / (2 * Dyn.refA ν β) * (Dyn.dilOp (Dyn.refFaU ν β) x / Dyn.refP ν β ^ 2)) ∧
    b * ε * Dyn.refFaDotV ν β x = ε * b * Dyn.refP ν β ^ 2 *
      (Dyn.dilOp (fun t => Dyn.refSdotV ν β t + Dyn.refDot (Dyn.refA ν) β / (2 * Dyn.refA ν β) * Dyn.refFaV ν β t) x /
          Dyn.refP ν β ^ 2 -
        Dyn.refDot (Dyn.refA ν) β / (2 * Dyn.refA ν β) * (Dyn.dilOp (Dyn.refFaV ν β) x / Dyn.refP ν β ^ 2)) := by
  obtain ⟨β₁, -, h1⟩ := fuel_dot_xderiv Dyn.canonColdFamily
  obtain ⟨β₂, -, h2⟩ := thermal_dot_xderiv Dyn.canonColdFamily
  obtain ⟨βO, -, hO⟩ := Dyn.V.prof_physODE_and_smooth
  obtain ⟨βC, hC⟩ := cold_facts Dyn.canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max βO βC), fun ν hν β hβ x hx ε b => ?_⟩
  have b1 : β₁ ≤ β := ((le_max_left _ _).trans (le_max_left _ _)).trans hβ
  have b2 : β₂ ≤ β := ((le_max_right _ _).trans (le_max_left _ _)).trans hβ
  have b3 : βO ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have b4 : βC ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hP0 : 0 < Dyn.refP ν β := by
    have h1 := (hC β b4 ν hν).hPb
    show 0 < Pstar (famA Dyn.canonK Dyn.canonK' ν β)
    linarith
  obtain ⟨-, o2, -, o4⟩ := (hO ν hν β b3).1 x
  obtain ⟨c, hc⟩ : ∃ c, c = Dyn.refDot (Dyn.refA ν) β / (2 * Dyn.refA ν β) := ⟨_, rfl⟩
  rw [← hc]
  -- the algebra
  have alg : ∀ {A F : ℝ → ℝ} {A' F' t : ℝ}, HasDerivAt A A' x → HasDerivAt F F' x → t = -(x * A') →
      b * ε * t = ε * b * Dyn.refP ν β ^ 2 *
        (Dyn.dilOp (fun t => A t + c * F t) x / Dyn.refP ν β ^ 2 - c * (Dyn.dilOp F x / Dyn.refP ν β ^ 2)) := by
    intro A F A' F' t hA hF ht
    have e1 : Dyn.dilOp (fun t => A t + c * F t) x = -(x * (A' + c * F')) := by
      have h3 : HasDerivAt (fun t => A t + c * F t) (A' + c * F') x := hA.add (hF.const_mul c)
      unfold Dyn.dilOp; rw [h3.deriv]
    have e2 : Dyn.dilOp F x = -(x * F') := by unfold Dyn.dilOp; rw [hF.deriv]
    rw [e1, e2, ht]
    field_simp
    ring
  constructor
  · -- fuel
    have hA : HasDerivAt (Dyn.refSdotU ν β)
        (β * deriv (fun β' => asmF' Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) x) β) x := by
      refine ((h1 β b1 ν hν x hx).const_mul β).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold Dyn.refSdotU Dyn.refDot
      have hfun : (fun β' => Dyn.profF ν β' t) =
          fun β' => asmF Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) t := by
        funext β'; unfold Dyn.profF; rw [abs_of_nonneg (le_of_lt ht)]
      rw [hfun]
    have hF : ∃ F', HasDerivAt (Dyn.refFaU ν β) F' x := by
      refine ⟨_, HasDerivAt.congr_of_eventuallyEq (((hasDerivAt_id x).mul o2).neg) (Eventually.of_forall fun t => ?_)⟩
      show Dyn.refFaU ν β t = -(t * Dyn.profF' ν β t)
      unfold Dyn.refFaU; ring
    obtain ⟨F', hF'⟩ := hF
    refine alg hA hF' ?_
    unfold Dyn.refFaDotU Dyn.refDot
    have hfun : (fun β' => Dyn.refFaU ν β' x) =
        fun β' => (-x) * asmF' Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) x := by
      funext β'; unfold Dyn.refFaU Dyn.profF'; simp only [hx.le, ↓reduceIte]; ring
    rw [hfun, deriv_const_mul_field]; ring
  · -- temperature
    have hA : HasDerivAt (Dyn.refSdotV ν β)
        (β * deriv (fun β' => asmW' Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) x) β) x := by
      refine ((h2 β b2 ν hν x hx).const_mul β).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hx] with t ht
      unfold Dyn.refSdotV Dyn.refDot
      have hfun : (fun β' => Dyn.profW ν β' t) =
          fun β' => asmW Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) t := by
        funext β'; unfold Dyn.profW; rw [abs_of_nonneg (le_of_lt ht)]
      rw [hfun]
    have hF : ∃ F', HasDerivAt (Dyn.refFaV ν β) F' x := by
      refine ⟨_, HasDerivAt.congr_of_eventuallyEq ((((hasDerivAt_id x).mul o4).neg).sub_const 2)
        (Eventually.of_forall fun t => ?_)⟩
      show Dyn.refFaV ν β t = -(t * Dyn.profW' ν β t) - 2
      unfold Dyn.refFaV; ring
    obtain ⟨F', hF'⟩ := hF
    refine alg hA hF' ?_
    unfold Dyn.refFaDotV Dyn.refDot
    have hfun : (fun β' => Dyn.refFaV ν β' x) =
        fun β' => (-x) * asmW' Dyn.canonK Dyn.canonK' β' ν (mZero Dyn.canonK Dyn.canonK' β' ν) x - 2 := by
      funext β'; unfold Dyn.refFaV Dyn.profW'; simp only [hx.le, ↓reduceIte]; ring
    rw [hfun, deriv_sub_const, deriv_const_mul_field]; ring

/-- **The frozen estimate for the geometric forcing** (paper line 17327): if a kernel `K_prep` on the prepared class has the
gain `∫‖K_prep‖ ≤ N₁/P` (Theorem `filteredkernelv4:theorem`) and `‖Ḟ_a/P²‖ ≤ N₂` in this class (Theorem
`geomprepv4:theorem`), then the output for the forcing `εbP²(Ḟ_a/P²)` is at most `N₁N₂|ε||b|P`. -/
theorem frozen_geometric_output {𝒢 Y : Type*} [NormedAddCommGroup 𝒢] [NormedSpace ℝ 𝒢] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Kp : ℝ → 𝒢 →L[ℝ] Y} {g : 𝒢} {P N₁ N₂ ε b : ℝ} (hP : 0 < P) (hK : Integrable Kp)
    (hN : ∫ t, ‖Kp t‖ ≤ N₁ / P) (hg : ‖g‖ ≤ N₂) :
    ∫ t, ‖Kp t ((ε * b * P ^ 2) • g)‖ ≤ N₁ * N₂ * |ε| * |b| * P := by
  have h1 : ∀ t, ‖Kp t ((ε * b * P ^ 2) • g)‖ ≤ ‖Kp t‖ * (|ε| * |b| * P ^ 2 * ‖g‖) := fun t => by
    refine ((Kp t).le_opNorm _).trans (le_of_eq ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ P ^ 2)]
  have h0 : 0 ≤ N₁ / P := (integral_nonneg fun t => norm_nonneg _).trans hN
  have hc : 0 ≤ |ε| * |b| * P ^ 2 * ‖g‖ := by positivity
  calc ∫ t, ‖Kp t ((ε * b * P ^ 2) • g)‖ ≤ ∫ t, ‖Kp t‖ * (|ε| * |b| * P ^ 2 * ‖g‖) :=
        integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _) (hK.norm.mul_const _) (ae_of_all _ h1)
    _ = (∫ t, ‖Kp t‖) * (|ε| * |b| * P ^ 2 * ‖g‖) := integral_mul_const _ _
    _ ≤ N₁ / P * (|ε| * |b| * P ^ 2 * N₂) := by
        refine mul_le_mul hN (mul_le_mul_of_nonneg_left hg (by positivity)) hc h0
    _ = N₁ * N₂ * |ε| * |b| * P := by field_simp

/-- **Prepared and burning source bounds** (paper line 19482): a frozen kernel with `∫‖K‖ ≤ N` applied to a source of amplitude
at most `M` gives a response of size at most `NM`; with `M = N(a)PΔ²` for a prepared and `M = N(a)Δ²` for a burning source. -/
theorem frozen_response_bound {S Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K : ℝ → S →L[ℝ] Y} {g : S} {N M : ℝ} (hK : Integrable K) (hN : ∫ t, ‖K t‖ ≤ N) (hg : ‖g‖ ≤ M) :
    ‖∫ t, K t g‖ ≤ N * M := by
  have h0 : 0 ≤ N := (integral_nonneg fun t => norm_nonneg _).trans hN
  calc ‖∫ t, K t g‖ ≤ ∫ t, ‖K t‖ * ‖g‖ :=
        norm_integral_le_of_norm_le (hK.norm.mul_const _) (ae_of_all _ fun t => (K t).le_opNorm g)
    _ = (∫ t, ‖K t‖) * ‖g‖ := integral_mul_const _ _
    _ ≤ N * M := mul_le_mul hN hg (norm_nonneg _) h0

/-! ### Paired forcings -/

/-- **Remark on the instantaneous velocity** (paper line 19556). The response to a paired forcing `j` at the output time `s` is
`j(s)A + ∫₀^T j(s − u)K(u)du` with an atom `A`. If `j(s) = 0`, the atom contributes zero, and `|j(t)| ≤ C|t − s|` gives the
bound `C∫₀^T u‖K(u)‖du`. -/
theorem paired_forcing_bound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : Y} {K : ℝ → Y} {j : ℝ → ℝ}
    {s T C : ℝ} (hT : 0 ≤ T) (hj0 : j s = 0) (hj : ∀ u ∈ Icc 0 T, |j (s - u)| ≤ C * u)
    (hK : IntervalIntegrable (fun u => u * ‖K u‖) volume 0 T) :
    ‖j s • A + ∫ u in (0 : ℝ)..T, j (s - u) • K u‖ ≤ C * ∫ u in (0 : ℝ)..T, u * ‖K u‖ := by
  rw [hj0, zero_smul, zero_add, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hT (ae_of_all _ fun u hu => ?_) (hK.const_mul C)
  rw [norm_smul, Real.norm_eq_abs]
  calc |j (s - u)| * ‖K u‖ ≤ C * u * ‖K u‖ := mul_le_mul_of_nonneg_right (hj u ⟨hu.1.le, hu.2⟩) (norm_nonneg _)
    _ = C * (u * ‖K u‖) := by ring

/-! ### The base datum -/

/-- **The raw field of the base datum** (paper lines 24364, 24861): where the cutoff is one, the raw field of the reference
datum `(hottempv5:basedata)` in the chart of its own parameters vanishes together with its derivative. -/
theorem base_chart_field_zero {ν : ℝ} (hν : 0 < ν) (ρ : ℕ) {χ : ℝ → ℝ} {R : ℝ} (hχ : ∀ X, |X| ≤ R → χ X = 1)
    {β₀ K₀ : ℝ} (h₀ : ℝ) (hβ : 0 < β₀) (hK : 0 < K₀) {x : ℝ}
    (hx : (Dyn.ChartState.mk β₀ K₀ h₀ 0 0).lam ρ * |x| < R) :
    (Dyn.ChartState.mk β₀ K₀ h₀ 0 0).rawZu ν ρ (fun _ X => Dyn.baseF0 ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
    (Dyn.ChartState.mk β₀ K₀ h₀ 0 0).rawZv ν ρ (fun _ X => Dyn.baseT0Fn ν ρ χ β₀ K₀ h₀ X) x = 0 ∧
    deriv ((Dyn.ChartState.mk β₀ K₀ h₀ 0 0).rawZu ν ρ (fun _ X => Dyn.baseF0 ν ρ χ β₀ K₀ h₀ X)) x = 0 ∧
    deriv ((Dyn.ChartState.mk β₀ K₀ h₀ 0 0).rawZv ν ρ (fun _ X => Dyn.baseT0Fn ν ρ χ β₀ K₀ h₀ X)) x = 0 := by
  set y : Dyn.ChartState := Dyn.ChartState.mk β₀ K₀ h₀ 0 0 with hy
  have hlam : 0 < y.lam ρ := Real.exp_pos _
  have hq : 0 < y.q := div_pos hβ hK
  have evF : ∀ t, Dyn.profF ν β₀ |t| = Dyn.profF ν β₀ t := fun t => by unfold Dyn.profF; rw [abs_abs]
  have evW : ∀ t, Dyn.profW ν β₀ |t| = Dyn.profW ν β₀ t := fun t => by unfold Dyn.profW; rw [abs_abs]
  have hz : ∀ t, y.lam ρ * |t| < R →
      y.rawZu ν ρ (fun _ X => Dyn.baseF0 ν ρ χ β₀ K₀ h₀ X) t = 0 ∧
      y.rawZv ν ρ (fun _ X => Dyn.baseT0Fn ν ρ χ β₀ K₀ h₀ X) t = 0 := by
    intro t ht
    have e1 : χ (y.lam ρ * t) = 1 := hχ _ (by rw [abs_mul, abs_of_pos hlam]; exact ht.le)
    have e2 : |y.lam ρ * t| / y.lam ρ = |t| := by rw [abs_mul, abs_of_pos hlam, mul_div_cancel_left₀ _ hlam.ne']
    constructor
    · show y.q * ν * ((ν⁻¹ / y.q) * χ (y.lam ρ * t) * Dyn.profF ν β₀ (|y.lam ρ * t| / y.lam ρ)) - Dyn.profF ν β₀ t = 0
      rw [e1, e2, evF]; field_simp; ring
    · show y.q * (χ (y.lam ρ * t) * (y.Theta ρ + (Dyn.profW ν β₀ (|y.lam ρ * t| / y.lam ρ) - y.Wh) / y.q) - y.Theta ρ) -
        Dyn.profW ν β₀ t + y.Wh = 0
      rw [e1, e2, evW]; field_simp; ring
  have hev : ∀ᶠ t in 𝓝 x, y.lam ρ * |t| < R :=
    (continuous_const.mul continuous_abs).continuousAt.eventually_lt continuousAt_const hx
  refine ⟨(hz x hx).1, (hz x hx).2, ?_, ?_⟩
  · have : y.rawZu ν ρ (fun _ X => Dyn.baseF0 ν ρ χ β₀ K₀ h₀ X) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev] with t ht using (hz t ht).1
    rw [this.deriv_eq, deriv_const]
  · have : y.rawZv ν ρ (fun _ X => Dyn.baseT0Fn ν ρ χ β₀ K₀ h₀ X) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hev] with t ht using (hz t ht).2
    rw [this.deriv_eq, deriv_const]

/-- **Remark `rc9:phase`** (paper line 29725): the datum `D(α)` is the base datum `(hottempv5:basedata)` in the chart with the
initial phase `h₀(α)`, plus the contribution of the perturbation `z(α)`; so for `z = 0` it is the base datum. -/
theorem family_datum_split {ν : ℝ} {wPin : ℝ → ℝ} {βmin : ℝ} (PF : Dyn.ProfileFamily ν wPin βmin) (ρ : ℕ)
    (C : Dyn.CutsData) (χ : ℝ → ℝ) {β₀ K₀ : ℝ} (hβ₀ : βmin ≤ β₀) (α : Fin 4 → ℝ) (X : ℝ) :
    Dyn.familyF0 PF ρ C χ β₀ K₀ hβ₀ α X = Dyn.baseF0 ν ρ χ β₀ K₀ (Dyn.familyH0 PF β₀ hβ₀ α) X +
      ν⁻¹ / (β₀ / K₀) * χ X *
        (Dyn.familyZ PF C β₀ hβ₀ α).1 (|X| / (Dyn.initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ) ∧
    Dyn.familyT0 PF ρ C χ β₀ K₀ hβ₀ α X = Dyn.baseT0Fn ν ρ χ β₀ K₀ (Dyn.familyH0 PF β₀ hβ₀ α) X +
      χ X * ((Dyn.familyZ PF C β₀ hβ₀ α).2 (|X| / (Dyn.initStateOfAlpha PF β₀ K₀ hβ₀ α).lam ρ) / (β₀ / K₀)) := by
  set y := Dyn.initStateOfAlpha PF β₀ K₀ hβ₀ α with hy
  constructor
  · show (ν⁻¹ / y.q) * χ X * (Dyn.profF ν β₀ (|X| / y.lam ρ) + (Dyn.familyZ PF C β₀ hβ₀ α).1 (|X| / y.lam ρ)) =
      (ν⁻¹ / y.q) * χ X * Dyn.profF ν β₀ (|X| / y.lam ρ) + ν⁻¹ / y.q * χ X * _
    ring
  · show χ X * (y.Theta ρ + (y.yh ν (|X| / y.lam ρ) + (Dyn.familyZ PF C β₀ hβ₀ α).2 (|X| / y.lam ρ)) / y.q) =
      χ X * (y.Theta ρ + y.yh ν (|X| / y.lam ρ) / y.q) + χ X * (_ / y.q)
    ring

/-! ### The amplitude column (remark `ct23:tangent` (ii)) -/

set_option maxHeartbeats 4000000 in
/-- **Remark `ct23:tangent` (ii)** (paper line 29075) for the constructed family: the vector `G = Ṡ + (ȧ/2a)F_a`, a combination
of the derivatives of the reference state with respect to `β` and to the phase, satisfies `𝓛G = γF₀`, and the amplitude column,
normalized by `φ_amp,u(0) = 1`, is `G/(νβ)` up to an error of size `N(a)μP` in `X²`. The bound `|γ| ≤ 6μ` and `G_u(0) = νβ` are
in `ampv4_family_stated`, the core asymptotics `G_u = νβ(1 + o(1))` in `ampv4_core_general`. -/
theorem amplitude_column_tangent {K K' : ℝ → ℝ → ℝ} (hF : ColdFamily K K') {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) :
    ∃ N : ℝ, 0 ≤ N ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (lamA : ℝ)
        (φ : (ouDomain ha).prod (ouDomain ha))
        (hS : SteadyProfile (famA K K' ν β) (famMu K K' ν β) ν
          (asmF K K' β ν (mZero K K' β ν)) (asmF' K K' β ν (mZero K K' β ν))
          (asmW K K' β ν (mZero K K' β ν)) (asmW' K K' β ν (mZero K K' β ν)))
        (hfd : MemLp (fun x => ((deriv (fun β => asmF K K' β ν (mZero K K' β ν) x) β : ℝ) : ℂ)) 2
          (ouMeasure (mZero K K' β ν).2.2.2.1))
        (hwd : MemLp (fun x => ((deriv (fun β => asmW K K' β ν (mZero K K' β ν) x) β : ℝ) : ℂ)) 2
          (ouMeasure (mZero K K' β ν).2.2.2.1))
        (G : (ouDomain ha).prod (ouDomain ha)),
        -- the coupled operator of the constructed profile
        P.E = profE K K' β ν (mZero K K' β ν) ∧
        P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
        (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
        -- the amplitude column
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)) φ =
          (lamA : ℂ) • (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) ∧
        ouRep ha (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
          Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)).1 0 = 1 ∧
        -- the tangent vector `G`
        (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) =
          (β : ℂ) • (hfd.toLp _, hwd.toLp _) +
            ((β * deriv (famA K K' ν) β / (2 * famA K K' ν β) : ℝ) : ℂ) • (hS.cnFaU.toH ha, hS.cnFaV.toH ha) ∧
        coupledOp ha hν1 hν2.le P.Vm P.Bm (P.Cm (ν := ν) (by linarith)) (P.Rm (ν := ν) (by linarith)) G =
          ((β * (famMu K K' ν β * deriv (famA K K' ν) β / famA K K' ν β - deriv (famMu K K' ν) β) : ℝ) : ℂ) •
            (hS.cnF.toH ha, 0) ∧
        ‖((β * ν : ℝ) : ℂ)⁻¹ • (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
            Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) -
          (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) × Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1))‖ ≤
          N * ((mZero K K' β ν).2.2.2.1 + 1) ^ 23 *
            (famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1) := by
  obtain ⟨KA, KN, K₁, K₂, KG, -, hKN, hK₁, hK₂, -, β₀, H⟩ := ampv4_normal_family_ext hF hν1 hν2 (le_refl pocketN0)
  obtain ⟨βC, hC⟩ := cold_facts hF (Kc := 7) le_rfl
  refine ⟨2 * (K₂ + K₁ * KN), by positivity, max β₀ (max βC 1), fun β hβ => ?_⟩
  have b1 : β₀ ≤ β := (le_max_left _ _).trans hβ
  have b2 : βC ≤ β := ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have b3 : 1 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  obtain ⟨ha, P, R, lamA, φ, ψ, h1, h2, h3, -, -, h6, h7, -, h9, -, -, -, -, -, -, -, -, h18, -, -, hS, hfd, hwd, G,
    g1, g2, g3, g4, -⟩ := H β b1
  refine ⟨ha, P, lamA, φ, hS, hfd, hwd, G, h1, h2, h3, h6, h7, g1, g2, ?_⟩
  have hβ0 : 0 < β := by linarith
  have hν0 : 0 < ν := by linarith
  have hμ : 0 < famMu K K' ν β := (hC β b2 ν ⟨hν1, hν2.le⟩).hmu
  have hP0 : 0 < Pstar (mZero K K' β ν).2.2.2.1 := Pstar_pos ha
  obtain ⟨a1, ha1⟩ : ∃ a1 : ℝ, a1 = (mZero K K' β ν).2.2.2.1 + 1 := ⟨_, rfl⟩
  have ha11 : 1 ≤ a1 := by rw [ha1]; linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = famMu K K' ν β * Pstar (mZero K K' β ν).2.2.2.1 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; positivity
  rw [← ha1] at h9 g3 g4 ⊢
  rw [← hm] at g3 g4 ⊢
  obtain ⟨g, hg⟩ : ∃ g, g = (G : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (φ : Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1) ×
    Lp ℂ 2 (ouMeasure (mZero K K' β ν).2.2.2.1)) := ⟨_, rfl⟩
  rw [← hf] at h9 g4 ⊢
  rw [← hg] at g3 g4 ⊢
  have hc : ((β * ν : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (β * ν : ℝ) ≠ 0)
  have e : ((β * ν : ℝ) : ℂ)⁻¹ • g - f = ((β * ν : ℝ) : ℂ)⁻¹ • ((g - ψ g • f) + (ψ g - ((β * ν : ℝ) : ℂ)) • f) := by
    rw [sub_smul, smul_add, smul_sub, smul_sub, smul_smul _ ((β * ν : ℝ) : ℂ), inv_mul_cancel₀ hc, one_smul]
    abel
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < β * ν)]
  have h10 : ‖(g - ψ g • f) + (ψ g - ((β * ν : ℝ) : ℂ)) • f‖ ≤ K₂ * β * (m * a1 ^ 20) + β * (K₁ * (m * a1 ^ 21)) * (KN * a1 ^ 2) := by
    refine (norm_add_le _ _).trans (add_le_add g4 ?_)
    rw [norm_smul]
    exact mul_le_mul g3 h9 (norm_nonneg _) (by positivity)
  have h11 : (β * ν)⁻¹ ≤ 2 * β⁻¹ := by
    rw [mul_inv]
    have : ν⁻¹ ≤ 2 := by rw [inv_le_comm₀ hν0 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left this (inv_pos.mpr hβ0).le
    linarith
  calc (β * ν)⁻¹ * ‖(g - ψ g • f) + (ψ g - ((β * ν : ℝ) : ℂ)) • f‖
      ≤ 2 * β⁻¹ * (K₂ * β * (m * a1 ^ 20) + β * (K₁ * (m * a1 ^ 21)) * (KN * a1 ^ 2)) :=
        mul_le_mul h11 h10 (norm_nonneg _) (by positivity)
    _ = 2 * (K₂ * a1 ^ 20 + K₁ * KN * a1 ^ 23) * m := by field_simp
    _ ≤ 2 * (K₂ * a1 ^ 23 + K₁ * KN * a1 ^ 23) * m := by
        have : a1 ^ 20 ≤ a1 ^ 23 := pow_le_pow_right₀ ha11 (by norm_num)
        have := mul_le_mul_of_nonneg_left this hK₂
        exact mul_le_mul_of_nonneg_right (by linarith) hm0.le
    _ = _ := by ring

/-- **The relative change of the fuel level** (remark `ct23:tangent` (ii)): the reference fuel has `f(0) = νβ`, so a component
`q φ_amp` of the perturbation, `φ_amp,u(0) = 1`, changes the fuel at the centre by the relative amount `q/(νβ)`. -/
theorem amplitude_relative_change : ∃ β₁ : ℝ, ∀ ν ∈ Icc (1 / 2 : ℝ) 1, ∀ β ≥ β₁, ∀ (φu : ℝ → ℝ) (q : ℝ), φu 0 = 1 →
    (Dyn.profF ν β 0 + q * φu 0) / Dyn.profF ν β 0 = 1 + q / (ν * β) := by
  obtain ⟨β₁, h⟩ := core_facts Dyn.canonColdFamily
  refine ⟨max β₁ 1, fun ν hν β hβ φu q hφ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, k1, -⟩ := h β ((le_max_left _ _).trans hβ) ν hν
  have hβ0 : 0 < β := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hβ)
  have hν0 : 0 < ν := by linarith [hν.1]
  have e1 : Dyn.profF ν β 0 = ν * β := by
    have : Dyn.profF ν β 0 = asmF Dyn.canonK Dyn.canonK' β ν (mZero Dyn.canonK Dyn.canonK' β ν) 0 := by
      unfold Dyn.profF; rw [abs_zero]
    rw [this, k1, mul_comm]
  rw [hφ, e1, mul_one, add_div, div_self (by positivity)]

/-- **The relative change of the fuel level is constant in time** (remark `ct23:tangent` (ii)): the unforced amplitude
coefficient `q' = (λ_amp + ε)q`, `ε = e + Aμ`, grows like `β`, `β' = eβ`: if `κ = λ_amp + Aμ` is continuous with
`∫₀ˢ|κ| ≤ I`, then `|q(s)/β(s) − q(0)/β(0)| ≤ (e^I − 1)|q(0)/β(0)|`. Here `|κ| ≤ N(a)μ`, whose integral is small for large `β`
because `p < L`. -/
theorem amplitude_relative_constant {q β e κ : ℝ → ℝ} {I s : ℝ} (hs : 0 ≤ s) (hκ : Continuous κ)
    (hβ0 : ∀ t ∈ Icc 0 s, 0 < β t) (hβ : ∀ t ∈ Icc 0 s, HasDerivWithinAt β (e t * β t) (Icc 0 s) t)
    (hq : ∀ t ∈ Icc 0 s, HasDerivWithinAt q ((e t + κ t) * q t) (Icc 0 s) t)
    (hI : ∫ t in (0 : ℝ)..s, |κ t| ≤ I) :
    |q s / β s - q 0 / β 0| ≤ (Real.exp I - 1) * |q 0 / β 0| := by
  -- `r e^{−∫κ}` is constant, `r = q/β`
  let k : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, κ u
  have hk : ∀ t, HasDerivAt k (κ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hκ.intervalIntegrable _ _) (hκ.stronglyMeasurableAtFilter _ _)
      hκ.continuousAt
  have hd : ∀ t ∈ Icc 0 s, HasDerivWithinAt (fun t => q t / β t * Real.exp (-k t)) 0 (Icc 0 s) t := by
    intro t ht
    have h1 := (hq t ht).div (hβ t ht) (hβ0 t ht).ne'
    have h2 : HasDerivWithinAt (fun t => Real.exp (-k t)) (Real.exp (-k t) * -κ t) (Icc 0 s) t :=
      ((hk t).neg.exp).hasDerivWithinAt
    refine (h1.mul h2).congr_deriv ?_
    have := (hβ0 t ht).ne'
    simp only [Pi.div_apply]
    field_simp
    ring
  have hconst := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun t _ => by rw [norm_zero]) (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
  have k0 : k 0 = 0 := intervalIntegral.integral_same
  rw [k0, neg_zero, Real.exp_zero, mul_one] at hconst
  have h3 : q s / β s = q 0 / β 0 * Real.exp (k s) := by
    rw [← hconst, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 : |k s| ≤ I := (intervalIntegral.abs_integral_le_integral_abs hs).trans hI
  have h5 : |Real.exp (k s) - 1| ≤ Real.exp I - 1 := by
    have h6 := abs_le.mp h4
    rw [abs_le]
    constructor
    · have h7 := Real.add_one_le_exp (k s)
      have h8 := Real.add_one_le_exp I
      linarith [h6.1]
    · linarith [Real.exp_le_exp.mpr h6.2]
  rw [h3]
  have e1 : q 0 / β 0 * Real.exp (k s) - q 0 / β 0 = (Real.exp (k s) - 1) * (q 0 / β 0) := by ring
  rw [e1, abs_mul]
  exact mul_le_mul_of_nonneg_right h5 (abs_nonneg _)

/-- **The rate of the amplitude coefficient** (remark `ct23:tangent` (ii)): `λ_amp + ε = e(1 + o(1))`, `ε = e + Aμ`: the
relative error is at most `(N + A)μ/e` when `|λ_amp| ≤ Nμ`. -/
theorem amplitude_rate {lam e A μ N : ℝ} (he : 0 < e) (hA : 0 ≤ A) (hμ : 0 ≤ μ) (hl : |lam| ≤ N * μ) :
    |(lam + (e + A * μ)) / e - 1| ≤ (N + A) * μ / e := by
  have e1 : (lam + (e + A * μ)) / e - 1 = (lam + A * μ) / e := by field_simp; ring
  rw [e1, abs_div, abs_of_pos he]
  refine div_le_div_of_nonneg_right ?_ he.le
  have h1 := abs_add_le lam (A * μ)
  rw [abs_of_nonneg (mul_nonneg hA hμ)] at h1
  linarith

end ThermoBlowup.Remarks
