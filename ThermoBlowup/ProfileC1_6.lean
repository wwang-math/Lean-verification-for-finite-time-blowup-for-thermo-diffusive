/-
# Complete Lemma `hotv3:construction` (Hot half-line and its first parameter derivatives)

Assembles the complete Lemma `hotv3:construction` (`paper.txt` lines 1109–1181) by combining:
1. The local Fréchet `C^{1,1}` fixed-point maps `ψ_fix : HotParam → HotW` and
   `σ_fix : HotParam × HotW → HotS` from `ProfileC1_5.lean` (`hotregv4:Frechet`).
2. Reconstructing the full hot BVP solution `(f, f', w, w')` from `(ψ_fix q, σ_fix (q, ψ_fix q))`
   inside the uniqueness class on a neighborhood of every point of `HotRegSet C₀ c₀ β ν`, showing
   canonical agreement with every `HotRegionSol`.
3. Joint `ContDiffOn ℝ 1` regularity of the canonical global hot solution maps
   (`hotCanPsi`, `hotCanSigma`, `hotCanRho`, `hotCanPPlus`, `hotCanUPlusErr`, `hotCanHPlus`,
   and pointwise `y ↦ f(R + y), w(R + y)`) on `HotRegSet C₀ c₀ β ν` and on its open interior
   `HotRegInt C₀ c₀ β ν`, together with local `ContDiffOn ℝ 1` extensions to open balls around
   every point (including boundary points of the closed parameter box, matching the opening remark
   of the proof of Lemma `hotv3:construction`, `paper.txt` lines 1184–1187).
4. Matching the directional derivatives of the Fréchet derivative with `hot_region_C1_sharp`,
   `hot_region_sigma`, `hot_edge_temperature_C1`, `hot_edge_fuel_C1`, and `hot_centroid_C1` on
   `HotRegInt` and extending by density + continuity of the Fréchet derivative to all of
   `HotRegSet`.
-/
import ThermoBlowup.ProfileC1_5
import ThermoBlowup.HotC1Sharp

open Real Set Filter Topology MeasureTheory Metric

namespace ThermoBlowup.ProfileC1

/-! ### Section 1: Parameter box `HotRegSet`, open interior `HotRegInt`, and density -/

/-- Closed parameter box of Lemma `hotv3:construction` in `HotParam = ℝ × ℝ × ℝ × ℝ`. -/
def HotRegSet (C₀ c₀ β ν : ℝ) : Set HotParam :=
  { q | HotReg C₀ c₀ β ν q.1 q.2.1 q.2.2.1 q.2.2.2 }

/-- Open interior of `HotRegSet C₀ c₀ β ν` (strict inequalities in `(a, μ, λ, s)`). -/
def HotRegInt (C₀ c₀ β ν : ℝ) : Set HotParam :=
  { q | 4 * |C₀| + |c₀| + 60000 ≤ log β ∧ ν ∈ Icc (1 / 2 : ℝ) 1 ∧
        log β < q.1 ∧ q.1 < 3 * log β ∧ Pstar q.1 < 32 * β * q.1 ∧
        0 < q.2.1 ∧ q.2.1 < C₀ * q.1 / β ∧ |q.2.2.1 - 1| < 1 / 10 ∧ |q.2.2.2| < 1 }

lemma hotRegInt_subset_hotRegSet (C₀ c₀ β ν : ℝ) :
    HotRegInt C₀ c₀ β ν ⊆ HotRegSet C₀ c₀ β ν := by
  intro q hq
  obtain ⟨hβ, hν, ha1, ha3, hP, hμ0, hμC, hlam, hs⟩ := hq
  exact ⟨hβ, hν, ha1.le, ha3.le, hP.le, hμ0, hμC.le, hlam.le, hs.le⟩

lemma isOpen_hotRegInt (C₀ c₀ β ν : ℝ) : IsOpen (HotRegInt C₀ c₀ β ν) := by
  rw [isOpen_iff_mem_nhds]
  intro q₀ hq₀
  obtain ⟨hβ, hν, ha1, ha3, hP, hμ0, hμC, hlam, hs⟩ := hq₀
  have ha0 : 0 < q₀.1 := by linarith [abs_nonneg C₀, abs_nonneg c₀]
  have hc_a : ContinuousAt (fun q : HotParam => q.1) q₀ := continuousAt_fst
  have hc_μ : ContinuousAt (fun q : HotParam => q.2.1) q₀ :=
    continuousAt_fst.comp continuousAt_snd
  have hc_lam : ContinuousAt (fun q : HotParam => q.2.2.1) q₀ :=
    continuousAt_fst.comp (continuousAt_snd.comp continuousAt_snd)
  have hc_s : ContinuousAt (fun q : HotParam => q.2.2.2) q₀ :=
    continuousAt_snd.comp (continuousAt_snd.comp continuousAt_snd)
  have hc_P : ContinuousAt (fun q : HotParam => Pstar q.1) q₀ :=
    (contDiffAt_Pstar ha0).continuousAt.comp hc_a
  have h1 : ∀ᶠ q in 𝓝 q₀, log β < q.1 := hc_a.eventually (Ioi_mem_nhds ha1)
  have h2 : ∀ᶠ q in 𝓝 q₀, q.1 < 3 * log β := hc_a.eventually (Iio_mem_nhds ha3)
  have h3 : ∀ᶠ q in 𝓝 q₀, Pstar q.1 < 32 * β * q.1 :=
    (hc_P.sub (continuousAt_const.mul hc_a)).eventually (Iio_mem_nhds (sub_neg.mpr hP)) |>.mono
      fun _ h => sub_neg.mp h
  have h4 : ∀ᶠ q in 𝓝 q₀, 0 < q.2.1 := hc_μ.eventually (Ioi_mem_nhds hμ0)
  have h5 : ∀ᶠ q in 𝓝 q₀, q.2.1 < C₀ * q.1 / β :=
    (hc_μ.sub ((continuousAt_const.mul hc_a).div_const β)).eventually
      (Iio_mem_nhds (sub_neg.mpr hμC)) |>.mono fun _ h => sub_neg.mp h
  have h6 : ∀ᶠ q in 𝓝 q₀, |q.2.2.1 - 1| < 1 / 10 :=
    ((hc_lam.sub continuousAt_const).abs).eventually (Iio_mem_nhds hlam)
  have h7 : ∀ᶠ q in 𝓝 q₀, |q.2.2.2| < 1 := hc_s.abs.eventually (Iio_mem_nhds hs)
  filter_upwards [h1, h2, h3, h4, h5, h6, h7] with q hq1 hq2 hq3 hq4 hq5 hq6 hq7
  exact ⟨hβ, hν, hq1, hq2, hq3, hq4, hq5, hq6, hq7⟩

/-- `a ↦ Pstar a / a` is strictly increasing on `[1, ∞)`. -/
lemma Pstar_div_strictMono : StrictMonoOn (fun a : ℝ => Pstar a / a) (Ici 1) := by
  have hd : ∀ a ∈ Ici (1 : ℝ),
      HasDerivAt (fun x => Pstar x / x) ((Pstar a * (a - 1) / 2 + a) / a ^ 2) a := by
    intro a ha
    have ha0 : 0 < a := lt_of_lt_of_le one_pos ha
    refine ((hasDerivAt_Pstar ha0).fun_div (hasDerivAt_id' a) ha0.ne').congr_deriv ?_
    field_simp [ha0.ne']
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun a ha => (hd a ha).continuousAt.continuousWithinAt) fun a ha => ?_
  have ha1 : 1 ≤ a := (interior_subset ha : a ∈ Ici (1 : ℝ))
  have ha0 : 0 < a := lt_of_lt_of_le one_pos ha1
  rw [(hd a ha1).deriv]
  have hP0 : 0 < Pstar a := Pstar_pos ha0
  have hnum : 0 < Pstar a * (a - 1) / 2 + a := by nlinarith
  exact div_pos hnum (sq_pos_of_pos ha0)

/-- Elementary upper bound `Pstar a ≤ 2 * a * exp (a / 2)` for `a > 0`. -/
lemma Pstar_le_two_mul_exp_half {a : ℝ} (ha : 0 < a) : Pstar a ≤ 2 * a * exp (a / 2) := by
  unfold Pstar
  have hint : ∫ t in (0 : ℝ)..1, exp (-(a * t ^ 2) / 2) ≤ 1 := by
    have h1 : ∫ t in (0 : ℝ)..1, exp (-(a * t ^ 2) / 2) ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun t : ℝ => exp (-(a * t ^ 2) / 2)).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t _ => ?_
      exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
    simpa using h1
  calc 2 * a * exp (a / 2) * ∫ t in (0 : ℝ)..1, exp (-(a * t ^ 2) / 2)
      ≤ 2 * a * exp (a / 2) * 1 := mul_le_mul_of_nonneg_left hint (by positivity)
    _ = 2 * a * exp (a / 2) := mul_one _

/-- Density of `HotRegInt` inside `HotRegSet`: every point of `HotRegSet` (including boundary
points) is a limit of points in the open interior `HotRegInt`. -/
lemma hotRegSet_subset_closure_hotRegInt (C₀ c₀ β ν : ℝ) :
    HotRegSet C₀ c₀ β ν ⊆ closure (HotRegInt C₀ c₀ β ν) := by
  intro q₀ hq₀
  obtain ⟨hβ, hν, ha1, ha3, hP, hμ0, hμC, hlam, hs⟩ := hq₀
  have hlogβ : 60000 ≤ log β := by linarith [abs_nonneg C₀, abs_nonneg c₀]
  have ha0 : 0 < q₀.1 := by linarith
  have hP0 : 0 < Pstar q₀.1 := Pstar_pos ha0
  have hβ0 : 0 < β := by
    by_contra h
    push Not at h
    have : 32 * β * q₀.1 ≤ 0 := by nlinarith
    linarith
  have hC₀pos : 0 < C₀ := by
    by_contra h
    push Not at h
    have : C₀ * q₀.1 / β ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h ha0.le) hβ0.le
    linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Choose `a₁` close to `q₀.1` so `μ₁` can be placed strictly below `C₀ * a₁ / β` and within `ε` of `q₀.2.1`.
  set t : ℝ := min (1 / 2) (min (ε / (4 * (q₀.2.1 + 1))) (ε / 8))
  have ht0 : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by linarith))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set ε' := min ε (t * q₀.1)
  have hε' : 0 < ε' := lt_min hε (mul_pos ht0 ha0)
  have ha_ex' : ∃ a₁ : ℝ, log β < a₁ ∧ a₁ < 3 * log β ∧ Pstar a₁ < 32 * β * a₁ ∧
      |a₁ - q₀.1| < ε' / 2 := by
    by_cases hgt : log β < q₀.1
    · set δa := min ((q₀.1 - log β) / 2) (ε' / 4)
      have hδa : 0 < δa := lt_min (by linarith) (by linarith)
      refine ⟨q₀.1 - δa, ?_, by linarith, ?_, ?_⟩
      · have : δa ≤ (q₀.1 - log β) / 2 := min_le_left _ _
        linarith
      · have ha₁_ge1 : (1 : ℝ) ≤ q₀.1 - δa := by
          have : δa ≤ (q₀.1 - log β) / 2 := min_le_left _ _
          linarith
        have hq₀_ge1 : (1 : ℝ) ≤ q₀.1 := by linarith
        have hlt := Pstar_div_strictMono ha₁_ge1 hq₀_ge1 (by linarith : q₀.1 - δa < q₀.1)
        have hle : Pstar q₀.1 / q₀.1 ≤ 32 * β := (div_le_iff₀ ha0).mpr hP
        exact (div_lt_iff₀ (by linarith)).mp (hlt.trans_le hle)
      · rw [show q₀.1 - δa - q₀.1 = -δa by ring, abs_neg, abs_of_pos hδa]
        have : δa ≤ ε' / 4 := min_le_right _ _
        linarith
    · have heq : q₀.1 = log β := le_antisymm (not_lt.mp hgt) ha1
      have hP_strict : Pstar (log β) < 32 * β * log β := by
        have h1 := Pstar_le_two_mul_exp_half (by linarith : 0 < log β)
        have h2 : exp (log β / 2) < β :=
          calc exp (log β / 2) < exp (log β) := exp_lt_exp.mpr (by linarith)
            _ = β := exp_log hβ0
        nlinarith [exp_pos (log β / 2)]
      have hcont : ContinuousAt (fun a => Pstar a - 32 * β * a) (log β) :=
        (contDiffAt_Pstar (by linarith : 0 < log β)).continuousAt.sub
          (continuousAt_const.mul continuousAt_id)
      obtain ⟨rP, hrP, hPb⟩ := Metric.eventually_nhds_iff.mp
        (hcont.eventually (Iio_mem_nhds (sub_neg.mpr hP_strict)))
      set δa := min (min (rP / 2) (ε' / 4)) (log β / 2)
      have hδa : 0 < δa := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
      refine ⟨log β + δa, by linarith, ?_, ?_, ?_⟩
      · have : δa ≤ log β / 2 := min_le_right _ _
        linarith
      · have hdist : dist (log β + δa) (log β) < rP := by
          rw [Real.dist_eq, show log β + δa - log β = δa by ring, abs_of_pos hδa]
          have : δa ≤ rP / 2 := (min_le_left _ _).trans (min_le_left _ _)
          linarith
        exact sub_neg.mp (hPb hdist)
      · rw [heq, show log β + δa - log β = δa by ring, abs_of_pos hδa]
        have : δa ≤ ε' / 4 := (min_le_left _ _).trans (min_le_right _ _)
        linarith
  obtain ⟨a₁, ha₁1, ha₁3, ha₁P, ha₁d⟩ := ha_ex'
  let μ₁ := (1 - t) * q₀.2.1
  let lam₁ := 1 + (1 - t) * (q₀.2.2.1 - 1)
  let s₁ := (1 - t) * q₀.2.2.2
  refine ⟨(a₁, μ₁, lam₁, s₁), ?_, ?_⟩
  · refine ⟨hβ, hν, ha₁1, ha₁3, ha₁P, mul_pos (by linarith) hμ0, ?_, ?_, ?_⟩
    · have ha₁_low : (1 - t) * q₀.1 < a₁ := by
        have h1 : ε' ≤ t * q₀.1 := min_le_right _ _
        have h2 := (abs_lt.mp ha₁d).1
        linarith
      calc μ₁ = (1 - t) * q₀.2.1 := rfl
        _ ≤ (1 - t) * (C₀ * q₀.1 / β) := mul_le_mul_of_nonneg_left hμC (by linarith)
        _ = C₀ * ((1 - t) * q₀.1) / β := by ring
        _ < C₀ * a₁ / β := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ha₁_low hC₀pos) hβ0
    · change |1 + (1 - t) * (q₀.2.2.1 - 1) - 1| < 1 / 10
      rw [show 1 + (1 - t) * (q₀.2.2.1 - 1) - 1 = (1 - t) * (q₀.2.2.1 - 1) by ring,
        abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      nlinarith [abs_nonneg (q₀.2.2.1 - 1)]
    · change |(1 - t) * q₀.2.2.2| < 1
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - t)]
      nlinarith [abs_nonneg q₀.2.2.2]
  · rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ?_ (max_lt ?_ (max_lt ?_ ?_))
    · rw [Real.dist_eq, abs_sub_comm]
      have h1 : ε' ≤ ε := min_le_left _ _
      change |a₁ - q₀.1| < ε
      linarith
    · rw [Real.dist_eq, abs_sub_comm]
      change |(1 - t) * q₀.2.1 - q₀.2.1| < ε
      rw [show (1 - t) * q₀.2.1 - q₀.2.1 = -(t * q₀.2.1) by ring, abs_neg,
        abs_mul, abs_of_pos ht0, abs_of_pos hμ0]
      have ht_le : t ≤ ε / (4 * (q₀.2.1 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : t * q₀.2.1 ≤ ε / (4 * (q₀.2.1 + 1)) * (q₀.2.1 + 1) :=
        mul_le_mul ht_le (by linarith) hμ0.le (by positivity)
      have h2 : ε / (4 * (q₀.2.1 + 1)) * (q₀.2.1 + 1) = ε / 4 := by
        field_simp [(by linarith : (0 : ℝ) < q₀.2.1 + 1).ne']
      linarith
    · rw [Real.dist_eq, abs_sub_comm]
      change |1 + (1 - t) * (q₀.2.2.1 - 1) - q₀.2.2.1| < ε
      rw [show 1 + (1 - t) * (q₀.2.2.1 - 1) - q₀.2.2.1 = -(t * (q₀.2.2.1 - 1)) by ring,
        abs_neg, abs_mul, abs_of_pos ht0]
      have ht_le : t ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [abs_nonneg (q₀.2.2.1 - 1)]
    · rw [Real.dist_eq, abs_sub_comm]
      change |(1 - t) * q₀.2.2.2 - q₀.2.2.2| < ε
      rw [show (1 - t) * q₀.2.2.2 - q₀.2.2.2 = -(t * q₀.2.2.2) by ring,
        abs_neg, abs_mul, abs_of_pos ht0]
      have ht_le : t ≤ ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
      nlinarith [abs_nonneg q₀.2.2.2]

/-! ### Section 2: Reconstructing the BVP solution from `(ψ_fix, σ_fix)` & uniqueness agreement -/

/-- Pure scalar inequality underlying `hotWEquiv_norm_le_of_near`. -/
private lemma scalar_wEquiv_bound {R₀ R y a a₀ B₀ D M : ℝ}
    (hR₀ : 1 ≤ R₀) (hR : 1 ≤ R) (hy : 0 ≤ y)
    (h1 : |((R₀ + y) / (1 + y)) ^ 2 * a₀| ≤ B₀)
    (h2 : |a - a₀| ≤ D) (h3 : |a| ≤ M) :
    |((R + y) / (1 + y)) ^ 2 * a| ≤ B₀ + R₀ ^ 2 * D + (R + R₀) * |R - R₀| * M := by
  have h1y : 0 < 1 + y := by linarith
  have h1y1 : 1 ≤ 1 + y := by linarith
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hR0 : 0 ≤ R := by linarith
  set cR : ℝ := (R + y) / (1 + y)
  set cR₀ : ℝ := (R₀ + y) / (1 + y)
  have hcR0 : 0 ≤ cR := div_nonneg (by linarith) h1y.le
  have hcR₀0 : 0 ≤ cR₀ := div_nonneg (by linarith) h1y.le
  have hcR_le : cR ≤ R := (div_le_iff₀ h1y).mpr (by nlinarith)
  have hcR₀_le : cR₀ ≤ R₀ := (div_le_iff₀ h1y).mpr (by nlinarith)
  have hsub : cR - cR₀ = (R - R₀) / (1 + y) := by
    dsimp only [cR, cR₀]
    rw [← sub_div, add_sub_add_right_eq_sub]
  have hdiff : |cR ^ 2 - cR₀ ^ 2| ≤ (R + R₀) * |R - R₀| := by
    rw [sq_sub_sq, hsub, abs_mul, abs_of_nonneg (add_nonneg hcR0 hcR₀0), abs_div, abs_of_pos h1y]
    exact mul_le_mul (add_le_add hcR_le hcR₀_le) (div_le_self (abs_nonneg _) h1y1)
      (div_nonneg (abs_nonneg _) h1y.le) (add_nonneg hR0 hR₀0)
  have hsplit : cR ^ 2 * a = cR₀ ^ 2 * a₀ + cR₀ ^ 2 * (a - a₀) + (cR ^ 2 - cR₀ ^ 2) * a := by
    rw [mul_sub, sub_mul]; abel
  have ht2 : |cR₀ ^ 2 * (a - a₀)| ≤ R₀ ^ 2 * D := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul (pow_le_pow_left₀ hcR₀0 hcR₀_le 2) h2 (abs_nonneg _) (sq_nonneg R₀)
  have ht3 : |(cR ^ 2 - cR₀ ^ 2) * a| ≤ (R + R₀) * |R - R₀| * M := by
    rw [abs_mul]
    exact mul_le_mul hdiff h3 (abs_nonneg _) (mul_nonneg (add_nonneg hR0 hR₀0) (abs_nonneg _))
  calc |cR ^ 2 * a|
      = |cR₀ ^ 2 * a₀ + cR₀ ^ 2 * (a - a₀) + (cR ^ 2 - cR₀ ^ 2) * a| := by rw [hsplit]
    _ ≤ |cR₀ ^ 2 * a₀ + cR₀ ^ 2 * (a - a₀)| + |(cR ^ 2 - cR₀ ^ 2) * a| := abs_add_le _ _
    _ ≤ |cR₀ ^ 2 * a₀| + |cR₀ ^ 2 * (a - a₀)| + |(cR ^ 2 - cR₀ ^ 2) * a| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ B₀ + R₀ ^ 2 * D + (R + R₀) * |R - R₀| * M := add_le_add (add_le_add h1 ht2) ht3

/-- Pure scalar inequality underlying `hotSEquiv_norm_le_of_near`. -/
private lemma scalar_sEquiv_bound {R₀ R y a a₀ B₀ D M : ℝ}
    (hR₀ : 1 ≤ R₀) (hy : 0 ≤ y)
    (h1 : |((R₀ + y) / (1 + y)) * a₀| ≤ B₀)
    (h2 : |a - a₀| ≤ D) (h3 : |a| ≤ M) :
    |((R + y) / (1 + y)) * a| ≤ B₀ + R₀ * D + |R - R₀| * M := by
  have h1y : 0 < 1 + y := by linarith
  have h1y1 : 1 ≤ 1 + y := by linarith
  have hR₀0 : 0 ≤ R₀ := by linarith
  set cR : ℝ := (R + y) / (1 + y)
  set cR₀ : ℝ := (R₀ + y) / (1 + y)
  have hcR₀0 : 0 ≤ cR₀ := div_nonneg (by linarith) h1y.le
  have hcR₀_le : cR₀ ≤ R₀ := (div_le_iff₀ h1y).mpr (by nlinarith)
  have hsub : cR - cR₀ = (R - R₀) / (1 + y) := by
    dsimp only [cR, cR₀]
    rw [← sub_div, add_sub_add_right_eq_sub]
  have hdiff : |cR - cR₀| ≤ |R - R₀| := by
    rw [hsub, abs_div, abs_of_pos h1y]
    exact div_le_self (abs_nonneg _) h1y1
  have hsplit : cR * a = cR₀ * a₀ + cR₀ * (a - a₀) + (cR - cR₀) * a := by
    rw [mul_sub, sub_mul]; abel
  have ht2 : |cR₀ * (a - a₀)| ≤ R₀ * D := by
    rw [abs_mul, abs_of_nonneg hcR₀0]
    exact mul_le_mul hcR₀_le h2 (abs_nonneg _) hR₀0
  have ht3 : |(cR - cR₀) * a| ≤ |R - R₀| * M := by
    rw [abs_mul]
    exact mul_le_mul hdiff h3 (abs_nonneg _) (abs_nonneg _)
  calc |cR * a|
      = |cR₀ * a₀ + cR₀ * (a - a₀) + (cR - cR₀) * a| := by rw [hsplit]
    _ ≤ |cR₀ * a₀ + cR₀ * (a - a₀)| + |(cR - cR₀) * a| := abs_add_le _ _
    _ ≤ |cR₀ * a₀| + |cR₀ * (a - a₀)| + |(cR - cR₀) * a| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ B₀ + R₀ * D + |R - R₀| * M := add_le_add (add_le_add h1 ht2) ht3

lemma hotWEquiv_norm_le_of_near {R₀ R : ℝ} (hR₀ : 1 ≤ R₀) (hR : 1 ≤ R)
    (ψ₀ ψ : HotW) :
    ‖hotWEquiv R hR ψ‖ ≤
      ‖hotWEquiv R₀ hR₀ ψ₀‖ + R₀ ^ 2 * ‖ψ - ψ₀‖ + (R + R₀) * |R - R₀| * ‖ψ‖ := by
  have hR₀0 : 0 ≤ R₀ := by linarith
  have hR0 : 0 ≤ R := by linarith
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
  let y : Ici (0 : ℝ) := ⟨(x : ℝ) - R, sub_nonneg.mpr hx⟩
  have hy0 : 0 ≤ (y : ℝ) := y.2
  have hRy : (x : ℝ) / (1 + ((x : ℝ) - R)) = (R + (y : ℝ)) / (1 + (y : ℝ)) := by
    change (x : ℝ) / (1 + ((x : ℝ) - R)) = (R + ((x : ℝ) - R)) / (1 + ((x : ℝ) - R))
    rw [add_sub_cancel]
  rw [hotWEquiv_apply, Real.norm_eq_abs, hRy]
  refine scalar_wEquiv_bound (a₀ := ψ₀ y) hR₀ hR hy0 ?_ ?_ ?_
  · have h1 : hotWEquiv R₀ hR₀ ψ₀ ⟨R₀ + (y : ℝ), Set.mem_Ici.mpr (by linarith)⟩ =
        ((R₀ + (y : ℝ)) / (1 + (y : ℝ))) ^ 2 * ψ₀ y := by
      rw [hotWEquiv_apply]
      have hsub : (⟨R₀ + (y : ℝ) - R₀, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = y :=
        Subtype.ext (add_sub_cancel_left R₀ (y : ℝ))
      rw [hsub]
      simp only [add_sub_cancel_left]
    rw [← h1, ← Real.norm_eq_abs]
    exact (hotWEquiv R₀ hR₀ ψ₀).norm_coe_le_norm _
  · have h1 : ψ y - ψ₀ y = (ψ - ψ₀) y := rfl
    rw [h1, ← Real.norm_eq_abs]
    exact (ψ - ψ₀).norm_coe_le_norm y
  · rw [← Real.norm_eq_abs]
    exact ψ.norm_coe_le_norm y

/-- Continuity of the weighted `Ici R` norm `‖hotSEquiv R hR η‖` under perturbation of `(R, η)`. -/
lemma hotSEquiv_norm_le_of_near {R₀ R : ℝ} (hR₀ : 1 ≤ R₀) (hR : 1 ≤ R)
    (η₀ η : HotS) :
    ‖hotSEquiv R hR η‖ ≤
      ‖hotSEquiv R₀ hR₀ η₀‖ + R₀ * ‖η - η₀‖ + |R - R₀| * ‖η‖ := by
  have hR₀0 : 0 ≤ R₀ := by linarith
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x => ?_
  have hx : R ≤ (x : ℝ) := mem_Ici.mp x.2
  let y : Ici (0 : ℝ) := ⟨(x : ℝ) - R, sub_nonneg.mpr hx⟩
  have hy0 : 0 ≤ (y : ℝ) := y.2
  have hRy : (x : ℝ) / (1 + ((x : ℝ) - R)) = (R + (y : ℝ)) / (1 + (y : ℝ)) := by
    change (x : ℝ) / (1 + ((x : ℝ) - R)) = (R + ((x : ℝ) - R)) / (1 + ((x : ℝ) - R))
    rw [add_sub_cancel]
  rw [hotSEquiv_apply, Real.norm_eq_abs, hRy]
  refine scalar_sEquiv_bound (a₀ := η₀ y) hR₀ hy0 ?_ ?_ ?_
  · have h1 : hotSEquiv R₀ hR₀ η₀ ⟨R₀ + (y : ℝ), Set.mem_Ici.mpr (by linarith)⟩ =
        ((R₀ + (y : ℝ)) / (1 + (y : ℝ))) * η₀ y := by
      rw [hotSEquiv_apply]
      have hsub : (⟨R₀ + (y : ℝ) - R₀, Set.mem_Ici.mpr (by linarith)⟩ : Ici (0 : ℝ)) = y :=
        Subtype.ext (add_sub_cancel_left R₀ (y : ℝ))
      rw [hsub]
      simp only [add_sub_cancel_left]
    rw [← h1, ← Real.norm_eq_abs]
    exact (hotSEquiv R₀ hR₀ η₀).norm_coe_le_norm _
  · have h1 : η y - η₀ y = (η - η₀) y := rfl
    rw [h1, ← Real.norm_eq_abs]
    exact (η - η₀).norm_coe_le_norm y
  · rw [← Real.norm_eq_abs]
    exact η.norm_coe_le_norm y

set_option maxHeartbeats 800000 in
/-- **Reconstructing a hot BVP solution from a coupled `(ψ, η)` fixed point** of
`hotSMap` and `hotTMap` at any `q ∈ HotAdmParam ν c₀ β`. -/
lemma hotFix_solves_bvp {ν c₀ β : ℝ} (hν : 0 < ν) {σ_fix : HotParam × HotW → HotS}
    {q : HotParam} (hq : q ∈ HotAdmParam ν c₀ β) {ψ : HotW}
    (hfixS : hotSMap ν c₀ β ((q, ψ), σ_fix (q, ψ)) = σ_fix (q, ψ))
    (hfixT : hotTMap ν c₀ β σ_fix (q, ψ) = ψ) :
    ∃ f f' w w' : ℝ → ℝ,
      (∀ x ≥ hotR c₀ β q.1, HasDerivAt f (f' x) x ∧
        HasDerivAt f' ((q.1 * x * f' x - (q.2.1 - exp (w x)) * f x) / ν) x ∧
        HasDerivAt w (w' x) x ∧
        HasDerivAt w' (q.1 * x * w' x - 1 / ν * exp (w x) * f x + 2 * q.1) x) ∧
      f (hotR c₀ β q.1) = hotA β q.2.2.1 q.2.2.2 ∧
      w (hotR c₀ β q.1) = hotwp ν q.1 β q.2.2.1 q.2.2.2 ∧
      (∀ x ≥ hotR c₀ β q.1, 0 < f x) ∧
      (∀ x ≥ hotR c₀ β q.1, w x = Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2) x +
        omOf (hotWEquiv (hotR c₀ β q.1) hq.2.2.1.le ψ) x) ∧
      (∀ x ≥ hotR c₀ β q.1, w' x = vA q.1 x + sig2 (hotWEquiv (hotR c₀ β q.1) hq.2.2.1.le ψ) x) ∧
      (∀ x ≥ hotR c₀ β q.1, -f' x / f x =
        rhoR ν q.1 q.2.1 (fun t => exp (w t)) x + hotSig (σ_fix (q, ψ)) (x - hotR c₀ β q.1)) ∧
      (∀ x ≥ hotR c₀ β q.1, |w' x - vA q.1 x| ≤ ‖hotWEquiv (hotR c₀ β q.1) hq.2.2.1.le ψ‖ / x ^ 2) ∧
      (∀ x ≥ hotR c₀ β q.1, |-f' x / f x - rhoR ν q.1 q.2.1 (fun t => exp (w t)) x| ≤
        ‖hotSEquiv (hotR c₀ β q.1) hq.2.2.1.le (σ_fix (q, ψ))‖ / x) := by
  set R := hotR c₀ β q.1
  have ha : 0 < q.1 := hq.1
  have hR1 : 1 ≤ R := hq.2.2.1.le
  have hR0 : 0 < R := by linarith
  set W := Wfree q.1 R (hotwp ν q.1 β q.2.2.1 q.2.2.2)
  set τw := hotWEquiv R hR1 ψ
  set A := hotA β q.2.2.1 q.2.2.2
  have hA0 : 0 < A := innerTheta_pos _
  set η := σ_fix (q, ψ)
  -- Fuel ODE & envelope from `hotFuel_ode_and_envelope`
  obtain ⟨σ_ext, hσc, hσeq, hσd, hfuel_ode, henv⟩ := hotFuel_ode_and_envelope hν hq ψ η hfixS
  set ρ_ext : ℝ → ℝ := fun x => rhoR ν q.1 q.2.1 (Etr W τw) x + σ_ext x
  have hEc : Continuous (Etr W τw) :=
    ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Wfree ha x).continuousAt).add
      (continuous_omOf hR0 τw)).rexp
  have hQc : Continuous (Qf ν q.1 q.2.1 (Etr W τw)) := by
    unfold Qf
    exact (((continuous_const.mul (continuous_pow 2)).div_const (4 * ν ^ 2)).add
      ((hEc.sub continuous_const).div_const ν))
  have hrhoRc : Continuous (rhoR ν q.1 q.2.1 (Etr W τw)) := by
    unfold rhoR
    exact (((continuous_const.mul continuous_id).neg).div_const (2 * ν)).add
      (continuous_sqrt.comp hQc)
  have hρc : Continuous ρ_ext := hrhoRc.add hσc
  set f : ℝ → ℝ := fuelOf A R ρ_ext
  set f' : ℝ → ℝ := fun x => -ρ_ext x * f x
  -- Gaussian backward integral for `w'` (smooth through `x = R`!)
  set K₀ : ℝ → ℝ := fun x => q.1 * x ^ 2 / 2
  have hG : BackKernel R K₀ (fun x => q.1 * x) := backKernel_gauss ha hR0.le
  set rf : ℝ → ℝ := fun x => (1 / ν) * Etr W τw x * f x
  have hFc : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_fuelOf (A := A) (R := R) hρc x).continuousAt
  have hrfc : Continuous rf := (continuous_const.mul hEc).mul hFc
  -- Match `f` with `A * hotFuelExp` on `[R, ∞)` and prove integrability of `exp(-K₀) * rf`
  have hf_eq_exp : ∀ x ≥ R, f x =
      fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig η (s - R)) x := by
    intro x hx
    unfold f fuelOf
    refine congrArg (fun z => A * exp (-z)) ?_
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hx] at hs
    dsimp only [ρ_ext]
    rw [hσeq s hs.1]
  have hint_rf : IntegrableOn (fun t => exp (-K₀ t) * rf t) (Ioi R) := by
    obtain ⟨r_c, _, _, _, _, _, _, _, hC⟩ := hotCoeffWDeriv_of_adm hν (p₀ := (q, ψ)) hq
    obtain ⟨ME, -, -, hME, -, -, bE, -, -⟩ := hC.hE.hbd
    set Cr : ℝ := (1 / ν) * ME * A * R ^ 2
    have hCr : 0 ≤ Cr := by positivity
    refine hG.integrableOn_back hrfc.continuousOn (G := Cr / (q.1 * R ^ 2)) (fun t ht => ?_) le_rfl
    have ht0 : 0 < t := hR0.trans_le ht
    have ht1 : 1 ≤ t := hR1.trans ht
    have hy : 0 ≤ t - R := sub_nonneg.mpr ht
    have hrf_nn : 0 ≤ rf t :=
      mul_nonneg (mul_nonneg (by positivity) (show 0 ≤ Etr W τw t from (exp_pos _).le))
        (fuelOf_pos hA0 _ _).le
    rw [abs_of_nonneg hrf_nn]
    have hEx : Etr W τw t ≤ ME / (1 + (t - R)) ^ 2 := by
      have h1 := bE (q, ψ) (mem_ball_self hC.hr) (t - R) hy
      rw [hotE_y_eq_Etr hR1 ψ hy, show R + (t - R) = t by ring,
        abs_of_pos (show 0 < Etr W τw t from exp_pos _)] at h1
      linarith [show ME * (1 / (1 + (t - R)) ^ 2) = ME / (1 + (t - R)) ^ 2 by ring]
    have hFx : f t ≤ A * (1 + (t - R)) ^ (1 / 4 : ℝ) := by
      rw [hf_eq_exp t ht]
      have h1 := henv (t - R) hy
      have heq : fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig η (s - R)) t =
          A * exp (-∫ u in (0 : ℝ)..(t - R), (hotrhoR_y ν c₀ β q ψ u + hotSig η u)) := by
        unfold fuelOf
        refine congrArg (fun z => A * exp (-z)) ?_
        have hsh := intervalIntegral.integral_comp_add_left
          (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig η (s - R)) R (a := 0) (b := t - R)
        simp only [add_zero, add_sub_cancel] at hsh
        rw [← hsh]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hy] at hu
        rw [hotrhoR_y_eq_rhoR hR1 ψ hu.1, add_sub_cancel_left]
      rw [heq]; exact mul_le_mul_of_nonneg_left h1 hA0.le
    have h1y_pos : 0 < 1 + (t - R) := by linarith
    have ht_le : t ≤ R * (1 + (t - R)) := by nlinarith
    have hpow_le : t ^ (7 / 4 : ℝ) ≤ R ^ 2 * (1 + (t - R)) ^ (7 / 4 : ℝ) := by
      have h1 := Real.rpow_le_rpow ht0.le ht_le (by norm_num : (0 : ℝ) ≤ 7 / 4)
      rw [Real.mul_rpow hR0.le h1y_pos.le] at h1
      have hR74 : R ^ (7 / 4 : ℝ) ≤ R ^ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (7 / 4 : ℝ) ≤ 2)
        rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
      exact h1.trans (mul_le_mul_of_nonneg_right hR74 (Real.rpow_nonneg h1y_pos.le _))
    have hcomb : (1 + (t - R)) ^ (1 / 4 : ℝ) / (1 + (t - R)) ^ 2 = 1 / (1 + (t - R)) ^ (7 / 4 : ℝ) := by
      have h2 : (1 + (t - R)) ^ 2 = (1 + (t - R)) ^ (1 / 4 : ℝ) * (1 + (t - R)) ^ (7 / 4 : ℝ) := by
        rw [← Real.rpow_add h1y_pos, show (1 / 4 : ℝ) + 7 / 4 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2]; field_simp [(Real.rpow_pos_of_pos h1y_pos _).ne']
    have hbd : rf t ≤ Cr / t ^ (7 / 4 : ℝ) := by
      calc rf t ≤ (1 / ν) * (ME / (1 + (t - R)) ^ 2) * (A * (1 + (t - R)) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hEx (by positivity)) hFx
              (fuelOf_pos hA0 _ _).le (by positivity)
        _ = (1 / ν) * ME * A * ((1 + (t - R)) ^ (1 / 4 : ℝ) / (1 + (t - R)) ^ 2) := by ring
        _ = (1 / ν) * ME * A / (1 + (t - R)) ^ (7 / 4 : ℝ) := by rw [hcomb]; ring
        _ = Cr / (R ^ 2 * (1 + (t - R)) ^ (7 / 4 : ℝ)) := by
            dsimp only [Cr]; field_simp [hR0.ne', (Real.rpow_pos_of_pos h1y_pos _).ne']
        _ ≤ Cr / t ^ (7 / 4 : ℝ) := div_le_div_of_nonneg_left hCr (Real.rpow_pos_of_pos ht0 _) hpow_le
    have hpow : R ^ 2 ≤ t ^ (7 / 4 : ℝ) * t := by
      have h2 : t ^ (7 / 4 : ℝ) * t = t ^ (11 / 4 : ℝ) := by
        calc t ^ (7 / 4 : ℝ) * t = t ^ (7 / 4 : ℝ) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ (11 / 4 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
      have h3 : R ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hR0.le ht 2
      have h4 : t ^ 2 ≤ t ^ (11 / 4 : ℝ) := by
        rw [← Real.rpow_natCast t 2]
        exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
      linarith
    calc rf t ≤ Cr / t ^ (7 / 4 : ℝ) := hbd
      _ = (Cr / (t ^ (7 / 4 : ℝ) * t)) * t := by field_simp [(Real.rpow_pos_of_pos ht0 _).ne', ht0.ne']
      _ ≤ (Cr / R ^ 2) * t :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hCr (by positivity) hpow) ht0.le
      _ = (Cr / (q.1 * R ^ 2)) * (q.1 * t) := by field_simp [ha.ne']
  have hbc : Continuous (back K₀ rf) := hG.continuous_back hrfc hint_rf
  -- Show `back K₀ rf x = sig2 τw x` for all `x ≥ R` using `hfixT`!
  have hback_eq_sig2 : ∀ x ≥ R, back K₀ rf x = sig2 τw x := by
    intro x hx
    set y := x - R
    have hy : 0 ≤ y := sub_nonneg.mpr hx
    have hRy : R + y = x := by dsimp only [y]; ring
    have h1 := congrArg (fun g : HotW => g ⟨y, hy⟩) hfixT
    rw [hotTMap_apply hν hq ψ hfixS ⟨y, hy⟩, hotTVal_eq_back hR1 ψ hy] at h1
    have hbe : back K₀ (fun t => (1 / ν) * Etr W τw t *
          fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig η (s - R)) t) (R + y) =
        back K₀ rf (R + y) := by
      unfold back
      refine congrArg (fun z => exp (K₀ (R + y)) * z) ?_
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have htR : R ≤ t := by have : R + y < t := ht; linarith
      dsimp only [rf]
      rw [hf_eq_exp t htR]
    change (1 + y) ^ 2 * back K₀ (fun t => (1 / ν) * Etr W τw t *
      fuelOf A R (fun s => rhoR ν q.1 q.2.1 (Etr W τw) s + hotSig η (s - R)) t) (R + y) =
      ψ ⟨y, hy⟩ at h1
    rw [hbe, hRy] at h1
    have hsig : sig2 τw x = hotOmegaD ψ y := by
      rw [← hRy]; exact sig2_hotWEquiv R hR1 ψ hy
    rw [hsig, hotOmegaD_of_nonneg ψ hy, ← h1]
    have h1y : (0 : ℝ) < 1 + y := by linarith
    field_simp [h1y.ne']
  -- Define `w'` and `w` using `back K₀ rf` so both are differentiable at `x = R` too!
  set w' : ℝ → ℝ := fun x => vA q.1 x + back K₀ rf x
  set w : ℝ → ℝ := fun x => W x + ∫ t in R..x, back K₀ rf t
  have hw_eq : ∀ x ≥ R, w x = W x + omOf τw x := by
    intro x hx
    dsimp only [w]; unfold omOf
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hx] at ht
    exact hback_eq_sig2 t ht.1
  have hE_eq : ∀ x ≥ R, exp (w x) = Etr W τw x := fun x hx => by
    rw [hw_eq x hx]; rfl
  -- Verify all assertions!
  refine ⟨f, f', w, w', ?_, ?_, ?_, ?_, hw_eq, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hfd, hf'd_raw⟩ := hfuel_ode A x hx
    have hf'd : HasDerivAt f' ((q.1 * x * f' x - (q.2.1 - exp (w x)) * f x) / ν) x := by
      rw [hE_eq x hx]; exact hf'd_raw
    have hwd : HasDerivAt w (w' x) x := by
      dsimp only [w, w']
      exact (hasDerivAt_Wfree ha x).add (hbc.integral_hasStrictDerivAt R x).hasDerivAt
    have hw'd : HasDerivAt w' (q.1 * x * w' x - 1 / ν * exp (w x) * f x + 2 * q.1) x := by
      dsimp only [w']
      have h1 := (hasDerivAt_vA ha x).add (hG.hasDerivAt_back hrfc hint_rf x)
      refine h1.congr_deriv ?_
      dsimp only [rf]
      rw [hE_eq x hx]; ring
    exact ⟨hfd, hf'd, hwd, hw'd⟩
  · dsimp only [f, A]; unfold fuelOf
    rw [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one]
  · dsimp only [w, W]; rw [intervalIntegral.integral_same, add_zero, Wfree_self]
  · intro x _; exact fuelOf_pos hA0 _ _
  · intro x hx; dsimp only [w']; rw [hback_eq_sig2 x hx]
  · intro x hx
    have hf0 : 0 < f x := fuelOf_pos hA0 _ _
    dsimp only [f']
    rw [show -(-ρ_ext x * f x) / f x = ρ_ext x by field_simp [hf0.ne']]
    dsimp only [ρ_ext]
    rw [hσeq x hx, rhoR_congr (E₂ := fun t => exp (w t)) (hE_eq x hx).symm]
  · intro x hx
    dsimp only [w']
    rw [add_sub_cancel_left, hback_eq_sig2 x hx]
    exact abs_sig2_le_of_le hR0 τw hx
  · intro x hx
    have hf0 : 0 < f x := fuelOf_pos hA0 _ _
    dsimp only [f']
    rw [show -(-ρ_ext x * f x) / f x = ρ_ext x by field_simp [hf0.ne']]
    dsimp only [ρ_ext]
    rw [rhoR_congr (E₂ := fun t => exp (w t)) (hE_eq x hx).symm, add_sub_cancel_left, hσeq x hx]
    have hy : 0 ≤ x - R := sub_nonneg.mpr hx
    rw [← sigOf_hotSEquiv R hR1 η hy, show R + (x - R) = x by ring]
    exact abs_sigOf_le hR0 (hotSEquiv R hR1 η) hx

/-- **Local uniqueness agreement**: around any `q₀ ∈ HotRegSet C₀ c₀ β ν`, on a smaller open ball
`ball q₀ r_u`, the `C^{1,1}` fixed-point maps `(ψ_fix, σ_fix)` from `exists_hotOmegaFix_isC1LipAt`
reconstruct a solution inside the uniqueness class, so they agree with EVERY `HotRegionSol`! -/
lemma hotFix_agrees_with_hotRegionSol {C₀ c₀ β ν : ℝ} {q₀ : HotParam}
    (hreg : HotReg C₀ c₀ β ν q₀.1 q₀.2.1 q₀.2.2.1 q₀.2.2.2) :
    ∃ (σ_fix : HotParam × HotW → HotS) (ψ_fix : HotParam → HotW) (δ_S r_u : ℝ),
      0 < δ_S ∧ 0 < r_u ∧
      (∀ q ∈ ball q₀ r_u, q ∈ HotAdmParam ν c₀ β) ∧
      (∀ p ∈ ball (q₀, ψ_fix q₀) δ_S, hotSMap ν c₀ β (p, σ_fix p) = σ_fix p) ∧
      (∀ q ∈ ball q₀ r_u, (q, ψ_fix q) ∈ ball (q₀, ψ_fix q₀) δ_S) ∧
      (∀ q ∈ ball q₀ r_u, hotTMap ν c₀ β σ_fix (q, ψ_fix q) = ψ_fix q) ∧
      IsC1LipAt σ_fix (q₀, ψ_fix q₀) ∧
      IsC1LipAt ψ_fix q₀ ∧
      IsC1LipAt (fun q => σ_fix (q, ψ_fix q)) q₀ ∧
      IsC1LipAt (fun q => hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)) q₀ ∧
      ∀ q ∈ ball q₀ r_u, ∀ f f' w w' : ℝ → ℝ,
        HotRegionSol ν q.1 q.2.1 c₀ β q.2.2.1 q.2.2.2 f f' w w' →
        (∀ y ≥ (0 : ℝ), hotTauY q.1 w' (hotR c₀ β q.1) y = hotOmegaD (ψ_fix q) y) ∧
        (∀ y ≥ (0 : ℝ), hotRhoY f f' (hotR c₀ β q.1) y -
            rhoR ν q.1 q.2.1 (fun t => exp (w t)) (hotR c₀ β q.1 + y) =
            hotSig (σ_fix (q, ψ_fix q)) y) ∧
        (∀ y ≥ (0 : ℝ), hotRhoY f f' (hotR c₀ β q.1) y =
            hotSig (hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)) y) ∧
        (∀ y ≥ (0 : ℝ), w (hotR c₀ β q.1 + y) = log (hotE_y ν c₀ β q (ψ_fix q) y)) ∧
        (∀ y ≥ (0 : ℝ), f (hotR c₀ β q.1 + y) =
            hotA β q.2.2.1 q.2.2.2 * hotFuelExp ν c₀ β σ_fix (q, ψ_fix q) y) := by
  have hν : 0 < ν := by linarith [hreg.2.1.1]
  have hq₀ : q₀ ∈ HotAdmParam ν c₀ β := hotReg_mem_hotAdmParam hreg
  have hδ : 0 < hotδ β := exp_pos _
  set R₀ := hotR c₀ β q₀.1
  have hR₀1 : 1 ≤ R₀ := hq₀.2.2.1.le
  obtain ⟨σ_fix, ψ_fix, δ_S, -, δ_q, -, hδ_S, -, hδ_q, -, hadm_q, hfpS, -, hσ_c1, -,
    -, hq_inS, hfpT, -, hψ₀_half, hσ₀_92, hψ_c1, hσq_c1, hρq_c1⟩ :=
    exists_hotOmegaFix_isC1LipAt hreg
  -- Continuity of `R(q)`, `ψ_fix q`, and `σ_fix (q, ψ_fix q)` at `q₀` keeps `‖hotWEquiv‖ ≤ δ` and `‖hotSEquiv‖ ≤ 6`
  have hRc : ContinuousAt (fun q : HotParam => hotR c₀ β q.1) q₀ :=
    (contDiffAt_hotR_param c₀ β hq₀.1).continuousAt
  have hψc := hψ_c1.continuousAt
  have hσc := hσq_c1.continuousAt
  set Mψ := ‖ψ_fix q₀‖ + 1
  set Mσ := ‖σ_fix (q₀, ψ_fix q₀)‖ + 1
  have hMψ : 0 < Mψ := by positivity
  have hMσ : 0 < Mσ := by positivity
  have hev_R : ∀ᶠ q in 𝓝 q₀, |hotR c₀ β q.1 - R₀| <
      min (min 1 (hotδ β / (4 * (2 * R₀ + 1) * Mψ))) (1 / (2 * Mσ)) :=
    (Metric.tendsto_nhds.mp hRc.tendsto
      (min (min 1 (hotδ β / (4 * (2 * R₀ + 1) * Mψ))) (1 / (2 * Mσ)))
      (lt_min (lt_min one_pos (by positivity)) (by positivity))).mono
      fun q hq => by rwa [Real.dist_eq] at hq
  have hev_ψ : ∀ᶠ q in 𝓝 q₀, ‖ψ_fix q - ψ_fix q₀‖ < min 1 (hotδ β / (4 * R₀ ^ 2)) :=
    (Metric.tendsto_nhds.mp hψc.tendsto (min 1 (hotδ β / (4 * R₀ ^ 2)))
      (lt_min one_pos (by positivity))).mono
      fun q hq => by rwa [dist_eq_norm] at hq
  have hev_σ : ∀ᶠ q in 𝓝 q₀, ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ < min 1 (1 / R₀) :=
    (Metric.tendsto_nhds.mp hσc.tendsto (min 1 (1 / R₀))
      (lt_min one_pos (by positivity))).mono
      fun q hq => by rwa [dist_eq_norm] at hq
  obtain ⟨r_b, hr_b, hball_ev⟩ := Metric.eventually_nhds_iff.mp (hev_R.and (hev_ψ.and hev_σ))
  set r_u := min δ_q r_b
  have hr_u : 0 < r_u := lt_min hδ_q hr_b
  refine ⟨σ_fix, ψ_fix, δ_S, r_u, hδ_S, hr_u,
    fun q hq => hadm_q q (ball_subset_ball (min_le_left _ _) hq),
    hfpS,
    fun q hq => hq_inS q (ball_subset_ball (min_le_left _ _) hq),
    fun q hq => hfpT q (ball_subset_ball (min_le_left _ _) hq),
    hσ_c1, hψ_c1, hσq_c1, hρq_c1, ?_⟩
  intro q hq f f' w w' hS
  have hq_δ : q ∈ ball q₀ δ_q := ball_subset_ball (min_le_left _ _) hq
  have hq_adm : q ∈ HotAdmParam ν c₀ β := hadm_q q hq_δ
  have hR1 : 1 ≤ hotR c₀ β q.1 := hq_adm.2.2.1.le
  obtain ⟨hRdiff, hψdiff, hσdiff⟩ := hball_ev (ball_subset_ball (min_le_right _ _) hq)
  -- Norm bounds `‖hotWEquiv‖ ≤ hotδ β` and `‖hotSEquiv‖ ≤ 6`
  have hψ_norm_le : ‖ψ_fix q‖ ≤ Mψ := by
    have h1 : ‖ψ_fix q‖ ≤ ‖ψ_fix q - ψ_fix q₀‖ + ‖ψ_fix q₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (ψ_fix q - ψ_fix q₀) (ψ_fix q₀)
    have h2 : ‖ψ_fix q - ψ_fix q₀‖ < 1 := lt_of_lt_of_le hψdiff (min_le_left _ _)
    dsimp only [Mψ]; linarith
  have hσ_norm_le : ‖σ_fix (q, ψ_fix q)‖ ≤ Mσ := by
    have h1 : ‖σ_fix (q, ψ_fix q)‖ ≤
        ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ + ‖σ_fix (q₀, ψ_fix q₀)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)) (σ_fix (q₀, ψ_fix q₀))
    have h2 : ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ < 1 := lt_of_lt_of_le hσdiff (min_le_left _ _)
    dsimp only [Mσ]; linarith
  have hR_sum : hotR c₀ β q.1 + R₀ ≤ 2 * R₀ + 1 := by
    have h1 : |hotR c₀ β q.1 - R₀| < 1 := lt_of_lt_of_le hRdiff ((min_le_left _ _).trans (min_le_left _ _))
    linarith [(abs_lt.mp h1).2]
  have hW_δ : ‖hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q)‖ ≤ hotδ β := by
    have h1 := hotWEquiv_norm_le_of_near hR₀1 hR1 (ψ_fix q₀) (ψ_fix q)
    have ht1 : R₀ ^ 2 * ‖ψ_fix q - ψ_fix q₀‖ ≤ hotδ β / 4 := by
      have h2 : ‖ψ_fix q - ψ_fix q₀‖ ≤ hotδ β / (4 * R₀ ^ 2) :=
        le_of_lt (lt_of_lt_of_le hψdiff (min_le_right _ _))
      calc R₀ ^ 2 * ‖ψ_fix q - ψ_fix q₀‖ ≤ R₀ ^ 2 * (hotδ β / (4 * R₀ ^ 2)) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
        _ = hotδ β / 4 := by field_simp [(by linarith : (0 : ℝ) < R₀).ne']
    have ht2 : (hotR c₀ β q.1 + R₀) * |hotR c₀ β q.1 - R₀| * ‖ψ_fix q‖ ≤ hotδ β / 4 := by
      have h2 : |hotR c₀ β q.1 - R₀| ≤ hotδ β / (4 * (2 * R₀ + 1) * Mψ) :=
        le_of_lt (lt_of_lt_of_le hRdiff ((min_le_left _ _).trans (min_le_right _ _)))
      calc (hotR c₀ β q.1 + R₀) * |hotR c₀ β q.1 - R₀| * ‖ψ_fix q‖
          ≤ (2 * R₀ + 1) * (hotδ β / (4 * (2 * R₀ + 1) * Mψ)) * Mψ :=
            mul_le_mul (mul_le_mul hR_sum h2 (abs_nonneg _) (by linarith)) hψ_norm_le
              (norm_nonneg _) (by positivity)
        _ = hotδ β / 4 := by field_simp [(by linarith : (0 : ℝ) < 2 * R₀ + 1).ne', hMψ.ne']
    linarith
  have hS_6 : ‖hotSEquiv (hotR c₀ β q.1) hR1 (σ_fix (q, ψ_fix q))‖ ≤ 6 := by
    have h1 := hotSEquiv_norm_le_of_near hR₀1 hR1 (σ_fix (q₀, ψ_fix q₀)) (σ_fix (q, ψ_fix q))
    have ht1 : R₀ * ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ ≤ 1 := by
      have h2 : ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ ≤ 1 / R₀ :=
        le_of_lt (lt_of_lt_of_le hσdiff (min_le_right _ _))
      calc R₀ * ‖σ_fix (q, ψ_fix q) - σ_fix (q₀, ψ_fix q₀)‖ ≤ R₀ * (1 / R₀) :=
            mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = 1 := by field_simp [(by linarith : (0 : ℝ) < R₀).ne']
    have ht2 : |hotR c₀ β q.1 - R₀| * ‖σ_fix (q, ψ_fix q)‖ ≤ 1 / 2 := by
      have h2 : |hotR c₀ β q.1 - R₀| ≤ 1 / (2 * Mσ) :=
        le_of_lt (lt_of_lt_of_le hRdiff (min_le_right _ _))
      calc |hotR c₀ β q.1 - R₀| * ‖σ_fix (q, ψ_fix q)‖ ≤ 1 / (2 * Mσ) * Mσ :=
            mul_le_mul h2 hσ_norm_le (norm_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hMσ.ne']
    linarith
  -- Reconstruct the BVP solution from `(ψ_fix q, σ_fix (q, ψ_fix q))` and apply uniqueness in `hS`!
  obtain ⟨g, g', v, v', hg_sys, hgR, hvR, hgpos, hv_eq, hv'_eq, hg'_eq, hv'_bd, hg'_bd⟩ :=
    hotFix_solves_bvp hν hq_adm (hfpS _ (hq_inS q hq_δ)) (hfpT q hq_δ)
  have huniq := hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2 g g' v v' hg_sys hgR hvR hgpos
    (fun x hx => (hv'_bd x hx).trans (div_le_div_of_nonneg_right hW_δ (sq_nonneg x)))
    (fun x hx => (hg'_bd x hx).trans (div_le_div_of_nonneg_right hS_6 (by linarith)))
  -- Deduce `g' = f'` and `v' = w'` on `[R, ∞)` from `g = f` and `v = w` on `Ici R`
  have hf_eq : ∀ x ≥ hotR c₀ β q.1, f x = g x := fun x hx => (huniq x hx).1.symm
  have hw_eq : ∀ x ≥ hotR c₀ β q.1, w x = v x := fun x hx => (huniq x hx).2.symm
  have hf'_eq : ∀ x ≥ hotR c₀ β q.1, f' x = g' x := by
    intro x hx
    have h1 : HasDerivWithinAt f (f' x) (Ici (hotR c₀ β q.1)) x := (hS.1 x hx).1.hasDerivWithinAt
    have h2 : HasDerivWithinAt f (g' x) (Ici (hotR c₀ β q.1)) x :=
      (hg_sys x hx).1.hasDerivWithinAt.congr (fun t ht => hf_eq t (mem_Ici.mp ht)) (hf_eq x hx)
    rw [← h1.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx)),
      h2.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx))]
  have hw'_eq : ∀ x ≥ hotR c₀ β q.1, w' x = v' x := by
    intro x hx
    have h1 : HasDerivWithinAt w (w' x) (Ici (hotR c₀ β q.1)) x := (hS.1 x hx).2.2.1.hasDerivWithinAt
    have h2 : HasDerivWithinAt w (v' x) (Ici (hotR c₀ β q.1)) x :=
      (hg_sys x hx).2.2.1.hasDerivWithinAt.congr (fun t ht => hw_eq t (mem_Ici.mp ht)) (hw_eq x hx)
    rw [← h1.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx)),
      h2.derivWithin (uniqueDiffOn_Ici _ x (mem_Ici.mpr hx))]
  -- Translate into the 5 identities in the fixed coordinate `y = x - R ≥ 0`!
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    unfold hotTauY
    rw [hw'_eq _ (by linarith), hv'_eq _ (by linarith), add_sub_cancel_left]
    exact sig2_hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q) hy
  · intro y hy
    unfold hotRhoY
    rw [hf'_eq _ (by linarith), hf_eq _ (by linarith),
      rhoR_congr (E₂ := fun t => exp (v t)) (by rw [hw_eq _ (by linarith)]),
      hg'_eq _ (by linarith), add_sub_cancel_left, add_sub_cancel_left]
  · intro y hy
    unfold hotRhoY
    rw [hf'_eq _ (by linarith), hf_eq _ (by linarith),
      hg'_eq _ (by linarith), add_sub_cancel_left,
      (hotSig_isLinear y).map_add, hotSig_of_nonneg (hotRhoRMap ν c₀ β (q, ψ_fix q)) hy,
      hotRhoRMap_apply hν (p := (q, ψ_fix q)) hq_adm ⟨y, hy⟩]
    have h1y : (0 : ℝ) < 1 + y := by linarith
    have hE : exp (v (hotR c₀ β q.1 + y)) =
        Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q)) (hotR c₀ β q.1 + y) := by
      rw [hv_eq _ (by linarith)]; rfl
    have hrr : rhoR ν q.1 q.2.1 (fun t => exp (v t)) (hotR c₀ β q.1 + y) =
        hotrhoR_y ν c₀ β q (ψ_fix q) y := by
      rw [rhoR_congr (E₁ := fun t => exp (v t))
        (E₂ := Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q))) hE]
      exact (hotrhoR_y_eq_rhoR hR1 (ψ_fix q) hy).symm
    rw [hrr]
    field_simp [h1y.ne']
  · intro y hy
    rw [hw_eq _ (by linarith), hv_eq _ (by linarith),
      omOf_hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q) hy]
    unfold hotE_y
    rw [log_exp]
  · intro y hy
    -- Use `hot_y_system` for `f` on `[R, ∞)`: `f(R + y) = A * exp(-∫_0^y hotRhoY f f' R u du)`
    have hsys_f := (hot_y_system hν hq_adm.1 hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.2.2.2.2.1).2.1 y hy
    rw [hsys_f, sub_eq_add_neg, exp_add, exp_log (show 0 < hotA β q.2.2.1 q.2.2.2 from innerTheta_pos _)]
    unfold hotFuelExp
    refine congrArg (fun z => hotA β q.2.2.1 q.2.2.2 * exp (-z)) ?_
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hy] at hu
    unfold hotRhoY
    rw [hf'_eq _ (by linarith [hu.1]), hf_eq _ (by linarith [hu.1]),
      hg'_eq _ (by linarith [hu.1]), add_sub_cancel_left]
    have hE : exp (v (hotR c₀ β q.1 + u)) =
        Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q)) (hotR c₀ β q.1 + u) := by
      rw [hv_eq _ (by linarith [hu.1])]; rfl
    have hrr : rhoR ν q.1 q.2.1 (fun t => exp (v t)) (hotR c₀ β q.1 + u) =
        hotrhoR_y ν c₀ β q (ψ_fix q) u := by
      rw [rhoR_congr (E₁ := fun t => exp (v t))
        (E₂ := Etr (Wfree q.1 (hotR c₀ β q.1) (hotwp ν q.1 β q.2.2.1 q.2.2.2))
          (hotWEquiv (hotR c₀ β q.1) hR1 (ψ_fix q))) hE]
      exact (hotrhoR_y_eq_rhoR hR1 (ψ_fix q) hu.1).symm
    rw [hrr]

/-! ### Section 3: Parametric-upper-limit `C¹` integral & `ContDiffAt ℝ 1` of `vA` -/

/-- `hotPhi` is `C¹` on `(0, ∞)`. -/
lemma contDiffOn_hotPhi : ContDiffOn ℝ 1 hotPhi (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
    Nat.cast_add, Nat.cast_zero, Nat.cast_one,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun ε hε => (hasDerivAt_hotPhi hε).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr ?_ (fun ε hε => (hasDerivAt_hotPhi hε).deriv)
  exact fun ε hε => (hasDerivAt_hotPhiD hε).continuousAt.continuousWithinAt

/-- `q ↦ vA q.1 (hotR c₀ β q.1)` is `C¹` at any `q₀` with `q₀.1 > 0` and `hotR c₀ β q₀.1 > 0`. -/
lemma contDiffAt_vA_edge (c₀ β : ℝ) {q₀ : HotParam} (ha : 0 < q₀.1) (hR : 0 < hotR c₀ β q₀.1) :
    ContDiffAt ℝ 1 (fun q : HotParam => vA q.1 (hotR c₀ β q.1)) q₀ := by
  have hR_cd : ContDiffAt ℝ 1 (fun q : HotParam => hotR c₀ β q.1) q₀ :=
    (contDiffAt_hotR_param c₀ β ha).of_le (by simp)
  have ha_cd : ContDiffAt ℝ 1 (fun q : HotParam => q.1) q₀ := contDiffAt_fst
  have hev : (fun q : HotParam => -(2 / hotR c₀ β q.1) * hotPhi (1 / (q.1 * hotR c₀ β q.1 ^ 2))) =ᶠ[𝓝 q₀]
      fun q => vA q.1 (hotR c₀ β q.1) := by
    have h1 := ha_cd.continuousAt.eventually (Ioi_mem_nhds ha)
    have h2 := hR_cd.continuousAt.eventually (Ioi_mem_nhds hR)
    filter_upwards [h1, h2] with q hqa hqR using (vA_eq_phi hqa hqR).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
  have harg : ContDiffAt ℝ 1 (fun q : HotParam => 1 / (q.1 * hotR c₀ β q.1 ^ 2)) q₀ :=
    contDiffAt_const.div (ha_cd.mul (hR_cd.pow 2)) (by positivity)
  have hphi : ContDiffAt ℝ 1 (fun q : HotParam => hotPhi (1 / (q.1 * hotR c₀ β q.1 ^ 2))) q₀ :=
    (contDiffOn_hotPhi.contDiffAt (Ioi_mem_nhds (by positivity))).comp q₀ harg
  exact ((contDiffAt_const.div hR_cd hR.ne').neg).mul hphi

/-- **Parametric-upper-limit `C¹` integral**: if `g` has `WDeriv p₀ r g Dg (fun _ => 1)` with
continuous `g p` and `Dg p v` on `[0, B]`, and `b : X → ℝ` is `ContDiffAt ℝ 1` at `p₀` with
`b p₀ ∈ Ioo 0 B`, then `p ↦ ∫ y in (0 : ℝ)..(b p), g p y` is `ContDiffAt ℝ 1` at `p₀`. -/
lemma contDiffAt_intervalIntegral_varUpper {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p₀ : X} {r B : ℝ} {g : X → ℝ → ℝ} {Dg : X → X → ℝ → ℝ} {b : X → ℝ}
    (hW : WDeriv p₀ r g Dg (fun _ => 1))
    (hgc : ∀ p ∈ ball p₀ r, ContinuousOn (g p) (Ici 0))
    (hDgc : ∀ p ∈ ball p₀ r, ∀ v : X, ContinuousOn (Dg p v) (Ici 0))
    (hb : ContDiffAt ℝ 1 b p₀) (hb0 : b p₀ ∈ Ioo 0 B) :
    ContDiffAt ℝ 1 (fun p => ∫ y in (0 : ℝ)..(b p), g p y) p₀ := by
  classical
  have hB : 0 < B := hb0.1.trans hb0.2
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, b0, b1, b2⟩ := hW.hbd
  -- Define `F (p, u) := ∫ y in (0 : ℝ)..u, g p y` on the open set `U = ball p₀ r ×ˢ Ioo 0 B`
  let U : Set (X × ℝ) := ball p₀ r ×ˢ Ioo 0 B
  have hUopen : IsOpen U := isOpen_ball.prod isOpen_Ioo
  let F : X × ℝ → ℝ := fun z => ∫ y in (0 : ℝ)..z.2, g z.1 y
  -- Linear map `L p u : X × ℝ →L[ℝ] ℝ` given by `(hp, hu) ↦ (∫ y in 0..u, Dg p hp y) + hu * g p u`
  let L_int : ∀ p ∈ ball p₀ r, ∀ u ∈ Ioo 0 B, X →L[ℝ] ℝ := fun p hp u hu =>
    LinearMap.mkContinuous
      { toFun := fun v => ∫ y in (0 : ℝ)..u, Dg p v y
        map_add' := fun v₁ v₂ => by
          rw [← intervalIntegral.integral_add
            (((hDgc p hp v₁).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu.1.le)
            (((hDgc p hp v₂).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu.1.le)]
          exact intervalIntegral.integral_congr fun y hy => by
            rw [uIcc_of_le hu.1.le] at hy
            exact (hW.hlin p hp y hy.1).map_add v₁ v₂
        map_smul' := fun c v => by
          simp only [RingHom.id_apply, smul_eq_mul]
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y hy => by
            rw [uIcc_of_le hu.1.le] at hy
            simpa [smul_eq_mul] using (hW.hlin p hp y hy.1).map_smul c v }
      (B * M₁)
      (fun v => by
        change |∫ y in (0 : ℝ)..u, Dg p v y| ≤ B * M₁ * ‖v‖
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := Dg p v) hu.1.le
        have h2 : ∫ y in (0 : ℝ)..u, |Dg p v y| ≤ ∫ _ in (0 : ℝ)..u, (M₁ * ‖v‖) := by
          refine intervalIntegral.integral_mono_on hu.1.le
            (((hDgc p hp v).mono Icc_subset_Ici_self).abs.intervalIntegrable_of_Icc hu.1.le)
            (continuous_const.intervalIntegrable _ _) fun y hy => ?_
          simpa [mul_one] using b1 p hp v y hy.1
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
        have h3 : u * (M₁ * ‖v‖) ≤ B * (M₁ * ‖v‖) :=
          mul_le_mul_of_nonneg_right hu.2.le (mul_nonneg hM₁ (norm_nonneg v))
        linarith)
  let L : X × ℝ → (X × ℝ →L[ℝ] ℝ) := fun z =>
    if hz : z ∈ U then
      (L_int z.1 hz.1 z.2 hz.2).comp (ContinuousLinearMap.fst ℝ X ℝ) +
        (g z.1 z.2) • (ContinuousLinearMap.snd ℝ X ℝ)
    else 0
  -- Increment bound `|g p₂ y - g p₁ y| ≤ M₁ * ‖p₂ - p₁‖` and Taylor remainder `≤ M₂ * ‖p₂ - p₁‖²`
  have hg_lip : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ y ≥ (0 : ℝ),
      |g p₂ y - g p₁ y| ≤ M₁ * ‖p₂ - p₁‖ := by
    intro p₁ hp₁ p₂ hp₂ y hy
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p₁ + s • (p₂ - p₁) ∈ ball p₀ r := fun s hs => by
      have hconv := (convex_ball p₀ r) hp₁ hp₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      rwa [show (1 - s) • p₁ + s • p₂ = p₁ + s • (p₂ - p₁) by module] at hconv
    have hdg : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ => g (p₁ + τ • (p₂ - p₁)) y)
          (Dg (p₁ + s • (p₂ - p₁)) (p₂ - p₁) y) s := fun s hs => by
      rw [uIcc_of_le zero_le_one] at hs
      exact hW.hseg p₁ hp₁ (p₂ - p₁) hseg y hy s hs
    have hbd : ∀ s ∈ Ico (0 : ℝ) 1, ‖Dg (p₁ + s • (p₂ - p₁)) (p₂ - p₁) y‖ ≤ M₁ * ‖p₂ - p₁‖ :=
      fun s hs => by
        rw [Real.norm_eq_abs]
        simpa [mul_one] using b1 _ (hseg s ⟨hs.1, hs.2.le⟩) (p₂ - p₁) y hy
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun τ => g (p₁ + τ • (p₂ - p₁)) y)
      (f' := fun s => Dg (p₁ + s • (p₂ - p₁)) (p₂ - p₁) y)
      (s := Icc 0 1)
      (fun s hs => (hdg s (by rwa [uIcc_of_le zero_le_one])).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        simpa [mul_one] using b1 _ (hseg s hs) (p₂ - p₁) y hy)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [Real.norm_eq_abs, one_smul, zero_smul, add_sub_cancel] using hmvt
  have hg_rem : ∀ p₁ ∈ ball p₀ r, ∀ p₂ ∈ ball p₀ r, ∀ y ≥ (0 : ℝ),
      |g p₂ y - g p₁ y - Dg p₁ (p₂ - p₁) y| ≤ M₂ * ‖p₂ - p₁‖ ^ 2 := by
    intro p₁ hp₁ p₂ hp₂ y hy
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p₁ + s • (p₂ - p₁) ∈ ball p₀ r := fun s hs => by
      have hconv := (convex_ball p₀ r) hp₁ hp₂ (sub_nonneg.mpr hs.2) hs.1 (by ring)
      rwa [show (1 - s) • p₁ + s • p₂ = p₁ + s • (p₂ - p₁) by module] at hconv
    let ψ : ℝ → ℝ := fun τ => g (p₁ + τ • (p₂ - p₁)) y - τ * Dg p₁ (p₂ - p₁) y
    have hψd : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (Dg (p₁ + s • (p₂ - p₁)) (p₂ - p₁) y - Dg p₁ (p₂ - p₁) y) s := fun s hs => by
      have h1 := hW.hseg p₁ hp₁ (p₂ - p₁) hseg y hy s hs
      have h2 := (hasDerivAt_id s).mul_const (Dg p₁ (p₂ - p₁) y)
      refine (h1.sub h2).congr_deriv ?_; ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun s => Dg (p₁ + s • (p₂ - p₁)) (p₂ - p₁) y - Dg p₁ (p₂ - p₁) y)
      (s := Icc 0 1)
      (fun s hs => (hψd s hs).hasDerivWithinAt)
      (fun s hs => by
        rw [Real.norm_eq_abs]
        have h1 := b2 _ (hseg s hs) p₁ hp₁ (p₂ - p₁) y hy
        have h2 : ‖p₁ + s • (p₂ - p₁) - p₁‖ = s * ‖p₂ - p₁‖ := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
        rw [h2] at h1
        have h3 : M₂ * 1 * (s * ‖p₂ - p₁‖) * ‖p₂ - p₁‖ ≤ M₂ * ‖p₂ - p₁‖ ^ 2 := by
          rw [mul_one, show M₂ * (s * ‖p₂ - p₁‖) * ‖p₂ - p₁‖ = s * (M₂ * ‖p₂ - p₁‖ ^ 2) by ring]
          exact mul_le_of_le_one_left (by positivity) hs.2
        exact h1.trans h3)
      (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hψ1 : ψ 1 - ψ 0 = g p₂ y - g p₁ y - Dg p₁ (p₂ - p₁) y := by
      dsimp only [ψ]; simp [one_smul, zero_smul]; ring
    simpa [Real.norm_eq_abs, hψ1] using hmvt
  -- Step 1: `HasFDerivAt F (L z) z` for every `z ∈ U`
  have hF_deriv : ∀ z ∈ U, HasFDerivAt F (L z) z := by
    intro z hz
    obtain ⟨zp, zu⟩ := z
    obtain ⟨hzp, hzu⟩ := hz
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    -- Continuity of `y ↦ g zp y` at `zu` gives `δ_g > 0`
    have hgc_zu : ContinuousAt (g zp) zu :=
      (hgc zp hzp).continuousAt (Ici_mem_nhds hzu.1)
    obtain ⟨δ_g, hδ_g, hg_close⟩ := Metric.continuousAt_iff.mp hgc_zu (ε / 4) (by positivity)
    -- Ball radius around `(zp, zu)` inside `U`
    obtain ⟨r₁, hr₁, hUball⟩ := Metric.isOpen_iff.mp hUopen (zp, zu) ⟨hzp, hzu⟩
    set δ := min (min r₁ δ_g) (min (ε / (4 * (B * M₂ + 1))) (ε / (4 * (M₁ + 1))))
    have hδ : 0 < δ := lt_min (lt_min hr₁ hδ_g) (lt_min (by positivity) (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : X × ℝ) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    have hz' : (zp + h.1, zu + h.2) ∈ U := by
      apply hUball
      rw [mem_ball, dist_eq_norm]
      change ‖(zp + h.1, zu + h.2) - (zp, zu)‖ < r₁
      have heq : (zp + h.1, zu + h.2) - (zp, zu) = h := by ext <;> simp
      rw [heq]
      exact lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_left _ _))
    have hh1_le : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
    have hh2_le : |h.2| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_snd_le h
    have hL_val : L (zp, zu) h = (∫ y in (0 : ℝ)..zu, Dg zp h.1 y) + h.2 * g zp zu := by
      dsimp only [L]
      have hmem : (zp, zu) ∈ U := ⟨hzp, hzu⟩
      simp only [hmem, ↓reduceDIte]
      simp [L_int, mul_comm]
    -- Split `F(zp + h.1, zu + h.2) - F(zp, zu) - L(zp, zu) h` into 3 terms
    have hint_g1 : IntervalIntegrable (g (zp + h.1)) volume 0 zu :=
      ((hgc _ hz'.1).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hzu.1.le
    have hint_g2 : IntervalIntegrable (g (zp + h.1)) volume zu (zu + h.2) :=
      ((hgc _ hz'.1).mono (fun y hy => by
        rcases le_total zu (zu + h.2) with hle | hle
        · rw [uIcc_of_le hle] at hy; exact le_trans hzu.1.le hy.1
        · rw [uIcc_of_ge hle] at hy; exact le_trans hz'.2.1.le hy.1)).intervalIntegrable
    have hint_g0 : IntervalIntegrable (g zp) volume 0 zu :=
      ((hgc zp hzp).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hzu.1.le
    have hint_Dg : IntervalIntegrable (Dg zp h.1) volume 0 zu :=
      ((hDgc zp hzp h.1).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hzu.1.le
    have hsplit : F (zp + h.1, zu + h.2) - F (zp, zu) - L (zp, zu) h =
        (∫ y in (0 : ℝ)..zu, (g (zp + h.1) y - g zp y - Dg zp h.1 y)) +
        (∫ y in zu..(zu + h.2), (g (zp + h.1) y - g zp zu)) := by
      dsimp only [F]
      rw [hL_val, ← intervalIntegral.integral_add_adjacent_intervals hint_g1 hint_g2,
        intervalIntegral.integral_sub (hint_g1.sub hint_g0) hint_Dg,
        intervalIntegral.integral_sub hint_g1 hint_g0,
        intervalIntegral.integral_sub hint_g2 (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, show zu + h.2 - zu = h.2 by ring, smul_eq_mul]
      ring
    -- Term 1: `≤ B * M₂ * ‖h‖² ≤ (ε / 4) * ‖h‖`
    have ht1 : |∫ y in (0 : ℝ)..zu, (g (zp + h.1) y - g zp y - Dg zp h.1 y)| ≤
        B * M₂ * ‖h‖ ^ 2 := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun y => g (zp + h.1) y - g zp y - Dg zp h.1 y) hzu.1.le
      have hc_rem : ContinuousOn (fun y => g (zp + h.1) y - g zp y - Dg zp h.1 y) (Icc 0 zu) :=
        (((hgc _ hz'.1).mono Icc_subset_Ici_self).sub ((hgc zp hzp).mono Icc_subset_Ici_self)).sub
          ((hDgc zp hzp h.1).mono Icc_subset_Ici_self)
      have h2 : ∫ y in (0 : ℝ)..zu, |g (zp + h.1) y - g zp y - Dg zp h.1 y| ≤
          ∫ _ in (0 : ℝ)..zu, (M₂ * ‖h‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on hzu.1.le (hc_rem.abs.intervalIntegrable_of_Icc hzu.1.le)
          (continuous_const.intervalIntegrable _ _) fun y hy => ?_
        have h3 := hg_rem zp hzp (zp + h.1) hz'.1 y hy.1
        rw [add_sub_cancel_left] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh1_le 2) hM₂)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
      have h3 : zu * (M₂ * ‖h‖ ^ 2) ≤ B * (M₂ * ‖h‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hzu.2.le (by positivity)
      linarith
    -- Term 2: `≤ |h.2| * (M₁ * ‖h.1‖ + ε / 4) ≤ (M₁ * ‖h‖ + ε / 4) * ‖h‖`
    have ht2 : |∫ y in zu..(zu + h.2), (g (zp + h.1) y - g zp zu)| ≤
        (M₁ * ‖h‖ + ε / 4) * ‖h‖ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := zu) (b := zu + h.2) (f := fun y => g (zp + h.1) y - g zp zu) (C := M₁ * ‖h‖ + ε / 4)
        fun y hy => by
          rw [Real.norm_eq_abs]
          have hy_nn : 0 ≤ y := by
            rcases le_total zu (zu + h.2) with hle | hle
            · rw [uIoc_of_le hle] at hy; linarith [hy.1, hzu.1]
            · rw [uIoc_of_ge hle] at hy; linarith [hy.1, hz'.2.1]
          have hy_dist : dist y zu < δ_g := by
            rw [Real.dist_eq]
            have hy_le : |y - zu| ≤ |h.2| := by
              rcases le_total zu (zu + h.2) with hle | hle
              · rw [uIoc_of_le hle] at hy
                rw [abs_of_nonneg (by linarith [hy.1]), abs_of_nonneg (by linarith)]
                linarith [hy.2]
              · rw [uIoc_of_ge hle] at hy
                rw [abs_of_nonpos (by linarith [hy.2]), abs_of_nonpos (by linarith)]
                linarith [hy.1]
            exact lt_of_le_of_lt (hy_le.trans hh2_le)
              (lt_of_lt_of_le hh ((min_le_left _ _).trans (min_le_right _ _)))
          have hb1 : |g (zp + h.1) y - g zp y| ≤ M₁ * ‖h‖ := by
            have := hg_lip zp hzp (zp + h.1) hz'.1 y hy_nn
            rw [add_sub_cancel_left] at this
            exact this.trans (mul_le_mul_of_nonneg_left hh1_le hM₁)
          have hb2 : |g zp y - g zp zu| < ε / 4 := by
            simpa [Real.dist_eq] using hg_close hy_dist
          have htri := abs_add_le (g (zp + h.1) y - g zp y) (g zp y - g zp zu)
          rw [sub_add_sub_cancel] at htri
          linarith
      rw [Real.norm_eq_abs, show zu + h.2 - zu = h.2 by ring] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hh2_le (by positivity))
    -- Combine Term 1 + Term 2 ≤ ε * ‖h‖
    rw [Real.norm_eq_abs]
    change |F (zp + h.1, zu + h.2) - F (zp, zu) - L (zp, zu) h| ≤ ε * ‖h‖
    rw [hsplit]
    have hB1 : B * M₂ * ‖h‖ ≤ ε / 4 := by
      have h1 : ‖h‖ ≤ ε / (4 * (B * M₂ + 1)) :=
        le_of_lt (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : B * M₂ * ‖h‖ ≤ (B * M₂ + 1) * (ε / (4 * (B * M₂ + 1))) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      have h3 : (B * M₂ + 1) * (ε / (4 * (B * M₂ + 1))) = ε / 4 := by
        field_simp [(by positivity : (0 : ℝ) < B * M₂ + 1).ne']
      linarith
    have hM1 : M₁ * ‖h‖ ≤ ε / 4 := by
      have h1 : ‖h‖ ≤ ε / (4 * (M₁ + 1)) :=
        le_of_lt (lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : M₁ * ‖h‖ ≤ (M₁ + 1) * (ε / (4 * (M₁ + 1))) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      have h3 : (M₁ + 1) * (ε / (4 * (M₁ + 1))) = ε / 4 := by
        field_simp [(by positivity : (0 : ℝ) < M₁ + 1).ne']
      linarith
    have htri := abs_add_le
      (∫ y in (0 : ℝ)..zu, (g (zp + h.1) y - g zp y - Dg zp h.1 y))
      (∫ y in zu..(zu + h.2), (g (zp + h.1) y - g zp zu))
    have hq1 : B * M₂ * ‖h‖ ^ 2 ≤ (ε / 4) * ‖h‖ := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hB1 (norm_nonneg _)
    have hq2 : (M₁ * ‖h‖ + ε / 4) * ‖h‖ ≤ (ε / 2) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith [norm_nonneg h]
  -- Step 2: Continuity of `L` on `U`
  have hL_cont : ContinuousOn L U := by
    intro z₀ hz₀
    refine ContinuousAt.continuousWithinAt ?_
    obtain ⟨p₁, u₁⟩ := z₀
    obtain ⟨hp₁, hu₁⟩ := hz₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hgc_u₁ : ContinuousAt (g p₁) u₁ := (hgc p₁ hp₁).continuousAt (Ici_mem_nhds hu₁.1)
    obtain ⟨δ_g, hδ_g, hg_close⟩ := Metric.continuousAt_iff.mp hgc_u₁ (ε / 4) (by positivity)
    obtain ⟨r₁, hr₁, hUball⟩ := Metric.isOpen_iff.mp hUopen (p₁, u₁) ⟨hp₁, hu₁⟩
    set δ := min (min r₁ δ_g) (min (ε / (4 * (B * M₂ + 1))) (ε / (4 * (2 * M₁ + 1))))
    have hδ : 0 < δ := lt_min (lt_min hr₁ hδ_g) (lt_min (by positivity) (by positivity))
    refine ⟨δ, hδ, fun z hz => ?_⟩
    obtain ⟨zp, zu⟩ := z
    have hzm : (zp, zu) ∈ U := hUball (lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_left _ _)))
    have hdp : ‖zp - p₁‖ < δ := by
      rw [← dist_eq_norm]; exact lt_of_le_of_lt (le_max_left _ _) hz
    have hdu : |zu - u₁| < δ := by
      rw [← Real.dist_eq]; exact lt_of_le_of_lt (le_max_right _ _) hz
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_)
      (show 3 * ε / 4 < ε by linarith)
    rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
    have hLz : L (zp, zu) v = (∫ y in (0 : ℝ)..zu, Dg zp v.1 y) + v.2 * g zp zu := by
      dsimp only [L]
      simp only [hzm, ↓reduceDIte]
      simp [L_int, mul_comm]
    have hLz0 : L (p₁, u₁) v = (∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y) + v.2 * g p₁ u₁ := by
      dsimp only [L]
      have hmem : (p₁, u₁) ∈ U := ⟨hp₁, hu₁⟩
      simp only [hmem, ↓reduceDIte]
      simp [L_int, mul_comm]
    rw [hLz, hLz0]
    have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
    have hv2 : |v.2| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le v
    -- Difference of integral parts `≤ (B * M₂ * ‖zp - p₁‖ + M₁ * |zu - u₁|) * ‖v‖`
    have hint1 : IntervalIntegrable (Dg zp v.1) volume 0 u₁ :=
      ((hDgc zp hzm.1 v.1).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu₁.1.le
    have hint2 : IntervalIntegrable (Dg zp v.1) volume u₁ zu :=
      ((hDgc zp hzm.1 v.1).mono (fun y hy => by
        rcases le_total u₁ zu with hle | hle
        · rw [uIcc_of_le hle] at hy; exact le_trans hu₁.1.le hy.1
        · rw [uIcc_of_ge hle] at hy; exact le_trans hzm.2.1.le hy.1)).intervalIntegrable
    have hint0 : IntervalIntegrable (Dg p₁ v.1) volume 0 u₁ :=
      ((hDgc p₁ hp₁ v.1).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hu₁.1.le
    have hdiff_int : (∫ y in (0 : ℝ)..zu, Dg zp v.1 y) - (∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y) =
        (∫ y in (0 : ℝ)..u₁, (Dg zp v.1 y - Dg p₁ v.1 y)) + (∫ y in u₁..zu, Dg zp v.1 y) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        intervalIntegral.integral_sub hint1 hint0]; ring
    have hI1 : |∫ y in (0 : ℝ)..u₁, (Dg zp v.1 y - Dg p₁ v.1 y)| ≤
        B * M₂ * ‖zp - p₁‖ * ‖v‖ := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun y => Dg zp v.1 y - Dg p₁ v.1 y) hu₁.1.le
      have hc : ContinuousOn (fun y => Dg zp v.1 y - Dg p₁ v.1 y) (Icc 0 u₁) :=
        ((hDgc zp hzm.1 v.1).mono Icc_subset_Ici_self).sub
          ((hDgc p₁ hp₁ v.1).mono Icc_subset_Ici_self)
      have h2 : ∫ y in (0 : ℝ)..u₁, |Dg zp v.1 y - Dg p₁ v.1 y| ≤
          ∫ _ in (0 : ℝ)..u₁, (M₂ * ‖zp - p₁‖ * ‖v‖) := by
        refine intervalIntegral.integral_mono_on hu₁.1.le (hc.abs.intervalIntegrable_of_Icc hu₁.1.le)
          (continuous_const.intervalIntegrable _ _) fun y hy => ?_
        have h3 := b2 zp hzm.1 p₁ hp₁ v.1 y hy.1
        rw [mul_one] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left hv1 (by positivity))
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h2
      have h3 : u₁ * (M₂ * ‖zp - p₁‖ * ‖v‖) ≤ B * (M₂ * ‖zp - p₁‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right hu₁.2.le (by positivity)
      linarith
    have hI2 : |∫ y in u₁..zu, Dg zp v.1 y| ≤ M₁ * |zu - u₁| * ‖v‖ := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u₁) (b := zu)
        (f := Dg zp v.1) (C := M₁ * ‖v‖) fun y hy => by
          rw [Real.norm_eq_abs]
          have hy0 : 0 ≤ y := by
            rcases le_total u₁ zu with hle | hle
            · rw [uIoc_of_le hle] at hy; linarith [hy.1, hu₁.1]
            · rw [uIoc_of_ge hle] at hy; linarith [hy.1, hzm.2.1]
          have h2 := b1 zp hzm.1 v.1 y hy0
          rw [mul_one] at h2
          exact h2.trans (mul_le_mul_of_nonneg_left hv1 hM₁)
      rw [Real.norm_eq_abs] at h1
      linarith [show M₁ * ‖v‖ * |zu - u₁| = M₁ * |zu - u₁| * ‖v‖ by ring]
    have hG_diff : |g zp zu - g p₁ u₁| ≤ M₁ * ‖zp - p₁‖ + ε / 4 := by
      have h1 := hg_lip p₁ hp₁ zp hzm.1 zu hzm.2.1.le
      have h2 : |g p₁ zu - g p₁ u₁| < ε / 4 := by
        have hdu_g : dist zu u₁ < δ_g := by
          rw [Real.dist_eq]; exact lt_of_lt_of_le hdu ((min_le_left _ _).trans (min_le_right _ _))
        simpa [Real.dist_eq] using hg_close hdu_g
      have htri := abs_add_le (g zp zu - g p₁ zu) (g p₁ zu - g p₁ u₁)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hI3 : |v.2 * g zp zu - v.2 * g p₁ u₁| ≤ (M₁ * ‖zp - p₁‖ + ε / 4) * ‖v‖ := by
      rw [← mul_sub, abs_mul]
      exact mul_le_mul hv2 hG_diff (abs_nonneg _) (norm_nonneg v) |>.trans_eq (mul_comm _ _)
    have hsplit_v : (∫ y in (0 : ℝ)..zu, Dg zp v.1 y) + v.2 * g zp zu -
        ((∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y) + v.2 * g p₁ u₁) =
        ((∫ y in (0 : ℝ)..zu, Dg zp v.1 y) - (∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y)) +
        (v.2 * g zp zu - v.2 * g p₁ u₁) := by ring
    have hI12 : |(∫ y in (0 : ℝ)..zu, Dg zp v.1 y) - (∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y)| ≤
        B * M₂ * ‖zp - p₁‖ * ‖v‖ + M₁ * |zu - u₁| * ‖v‖ := by
      rw [hdiff_int]
      exact (abs_add_le _ _).trans (add_le_add hI1 hI2)
    have htri : |((∫ y in (0 : ℝ)..zu, Dg zp v.1 y) - (∫ y in (0 : ℝ)..u₁, Dg p₁ v.1 y)) +
        (v.2 * g zp zu - v.2 * g p₁ u₁)| ≤
        B * M₂ * ‖zp - p₁‖ * ‖v‖ + M₁ * |zu - u₁| * ‖v‖ + (M₁ * ‖zp - p₁‖ + ε / 4) * ‖v‖ :=
      (abs_add_le _ _).trans (add_le_add hI12 hI3)
    rw [hsplit_v]
    have hB2 : B * M₂ * ‖zp - p₁‖ ≤ ε / 4 := by
      have h1 : ‖zp - p₁‖ ≤ ε / (4 * (B * M₂ + 1)) :=
        le_of_lt (lt_of_lt_of_le hdp ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : B * M₂ * ‖zp - p₁‖ ≤ (B * M₂ + 1) * (ε / (4 * (B * M₂ + 1))) :=
        mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      have h3 : (B * M₂ + 1) * (ε / (4 * (B * M₂ + 1))) = ε / 4 := by
        field_simp [(by positivity : (0 : ℝ) < B * M₂ + 1).ne']
      linarith
    have hM2 : M₁ * |zu - u₁| + M₁ * ‖zp - p₁‖ ≤ ε / 4 := by
      have h1 : |zu - u₁| ≤ ε / (4 * (2 * M₁ + 1)) :=
        le_of_lt (lt_of_lt_of_le hdu ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 : ‖zp - p₁‖ ≤ ε / (4 * (2 * M₁ + 1)) :=
        le_of_lt (lt_of_lt_of_le hdp ((min_le_right _ _).trans (min_le_right _ _)))
      have h3 : M₁ * (|zu - u₁| + ‖zp - p₁‖) ≤ (2 * M₁ + 1) * (ε / (4 * (2 * M₁ + 1))) := by
        nlinarith [abs_nonneg (zu - u₁), norm_nonneg (zp - p₁), hM₁,
          show (2 * M₁ + 1) * (ε / (4 * (2 * M₁ + 1))) = ε / 4 by
            field_simp [(by positivity : (0 : ℝ) < 2 * M₁ + 1).ne']]
      have h4 : (2 * M₁ + 1) * (ε / (4 * (2 * M₁ + 1))) = ε / 4 := by
        field_simp [(by positivity : (0 : ℝ) < 2 * M₁ + 1).ne']
      linarith
    have hcomb : B * M₂ * ‖zp - p₁‖ * ‖v‖ + M₁ * |zu - u₁| * ‖v‖ +
        (M₁ * ‖zp - p₁‖ + ε / 4) * ‖v‖ =
        (B * M₂ * ‖zp - p₁‖ + (M₁ * |zu - u₁| + M₁ * ‖zp - p₁‖) + ε / 4) * ‖v‖ := by ring
    have hfin : (B * M₂ * ‖zp - p₁‖ + (M₁ * |zu - u₁| + M₁ * ‖zp - p₁‖) + ε / 4) * ‖v‖ ≤
        (3 * ε / 4) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    linarith
  -- Step 3: `F` is `ContDiffOn ℝ 1` on `U`, hence `ContDiffAt ℝ 1` at `(p₀, b p₀)`, compose with `p ↦ (p, b p)`
  have hF_cd : ContDiffOn ℝ 1 F U := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      contDiffOn_succ_iff_fderivWithin hUopen.uniqueDiffOn]
    refine ⟨fun z hz => (hF_deriv z hz).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    refine hL_cont.congr fun z hz => ?_
    rw [fderivWithin_of_isOpen hUopen hz, (hF_deriv z hz).fderiv]
  have hF_at : ContDiffAt ℝ 1 F (p₀, b p₀) :=
    hF_cd.contDiffAt (hUopen.mem_nhds ⟨mem_ball_self hW.hr, hb0⟩)
  exact ContDiffAt.comp (g := F) (f := fun p => (p, b p)) p₀ hF_at (contDiffAt_id.prodMk hb)

/-! ### Section 4: Canonical global hot solution maps & local `C¹` extensions -/

/-- Canonical hot BVP solution quadruple `(f, f', w, w')` on `HotRegSet C₀ c₀ β ν`
(chosen via `Classical.choose` from `hot_region_bvp_log`; uniquely determined on `[R, ∞)`). -/
noncomputable def hotCanQuad (C₀ c₀ β ν : ℝ) (q : HotParam) :
    (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  letI := Classical.dec (q ∈ HotRegSet C₀ c₀ β ν)
  if h : q ∈ HotRegSet C₀ c₀ β ν then
    let hex := hot_region_bvp_log h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2
    let f := hex.choose
    let f' := hex.choose_spec.choose
    let w := hex.choose_spec.choose_spec.choose
    let w' := hex.choose_spec.choose_spec.choose_spec.choose
    (f, f', w, w')
  else (0, 0, 0, 0)

noncomputable def hotCanF (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ → ℝ := (hotCanQuad C₀ c₀ β ν q).1
noncomputable def hotCanF' (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ → ℝ := (hotCanQuad C₀ c₀ β ν q).2.1
noncomputable def hotCanW (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ → ℝ := (hotCanQuad C₀ c₀ β ν q).2.2.1
noncomputable def hotCanW' (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ → ℝ := (hotCanQuad C₀ c₀ β ν q).2.2.2

lemma hotCanSol_spec {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ β ν) :
    HotRegionSol ν q.1 q.2.1 c₀ β q.2.2.1 q.2.2.2
      (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q)
      (hotCanW C₀ c₀ β ν q) (hotCanW' C₀ c₀ β ν q) := by
  unfold hotCanF hotCanF' hotCanW hotCanW' hotCanQuad
  simp only [hq, ↓reduceDIte]
  exact (hot_region_bvp_log hq.1 hq.2.1 hq.2.2.1 hq.2.2.2.1 hq.2.2.2.2.1
    hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2.2).choose_spec.choose_spec.choose_spec.choose_spec

/-- Canonical temperature correction `ψ(q) ∈ HotW`, `ψ(q)(y) = (1 + y)² (w'(R + y) - v_a(R + y))`. -/
noncomputable def hotCanPsi (C₀ c₀ β ν : ℝ) (q : HotParam) : HotW :=
  letI := Classical.dec (q ∈ HotRegSet C₀ c₀ β ν)
  if h : q ∈ HotRegSet C₀ c₀ β ν then
    let hS := hotCanSol_spec h
    let hf := h.facts
    have hR1 : 1 ≤ hotR c₀ β q.1 := hf.2.2.2.2.1
    have ha0 : 0 < q.1 := by linarith [hf.2.2.1]
    have hc : ContinuousOn (fun y => (1 + y) ^ 2 * hotTauY q.1 (hotCanW' C₀ c₀ β ν q) (hotR c₀ β q.1) y) (Ici 0) := by
      have hτc : ContinuousOn (hotTauY q.1 (hotCanW' C₀ c₀ β ν q) (hotR c₀ β q.1)) (Ici 0) :=
        continuousOn_of_hasDerivAt_Ici
          (hot_y_system (by linarith [hf.1]) ha0 hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.2.2.2.2.1).2.2.2
      exact ((continuousOn_const.add continuousOn_id).pow 2).mul hτc
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => (1 + (y : ℝ)) ^ 2 * hotTauY q.1 (hotCanW' C₀ c₀ β ν q) (hotR c₀ β q.1) y)
      (continuousOn_iff_continuous_domRestrict.mp hc)
      (hotδ β)
      (fun y => by
        have hy : 0 ≤ (y : ℝ) := y.2
        have h1 := hS.2.2.2.1 (hotR c₀ β q.1 + y) (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hle : (1 + (y : ℝ)) ^ 2 ≤ (hotR c₀ β q.1 + y) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        calc (1 + (y : ℝ)) ^ 2 * |hotTauY q.1 (hotCanW' C₀ c₀ β ν q) (hotR c₀ β q.1) y|
            ≤ (hotR c₀ β q.1 + y) ^ 2 * (hotδ β / (hotR c₀ β q.1 + y) ^ 2) :=
              mul_le_mul hle h1 (abs_nonneg _) (sq_nonneg _)
          _ = hotδ β := by field_simp [(by linarith : (0 : ℝ) < hotR c₀ β q.1 + y).ne'])
  else 0

/-- Canonical Riccati correction `σ(q) ∈ HotS`, `σ(q)(y) = (1 + y) (ρ(y) - ρ_r(R + y))`. -/
noncomputable def hotCanSigma (C₀ c₀ β ν : ℝ) (q : HotParam) : HotS :=
  letI := Classical.dec (q ∈ HotRegSet C₀ c₀ β ν)
  if h : q ∈ HotRegSet C₀ c₀ β ν then
    let hS := hotCanSol_spec h
    let hf := h.facts
    have hν0 : 0 < ν := by linarith [hf.1]
    have ha0 : 0 < q.1 := by linarith [hf.2.2.1]
    have hR1 : 1 ≤ hotR c₀ β q.1 := hf.2.2.2.2.1
    have hc : ContinuousOn (fun y => (1 + y) * (hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q)
        (hotR c₀ β q.1) y - rhoR ν q.1 q.2.1 (fun t => exp (hotCanW C₀ c₀ β ν q t)) (hotR c₀ β q.1 + y))) (Ici 0) := by
      have hρc : ContinuousOn (hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1)) (Ici 0) :=
        continuousOn_of_hasDerivAt_Ici
          (hot_y_system hν0 ha0 hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.2.2.2.2.1).2.2.1
      have hwc : ContinuousOn (fun y => hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y)) (Ici 0) := by
        intro y hy
        exact ((hS.1 (hotR c₀ β q.1 + y) (by linarith [mem_Ici.mp hy])).2.2.1.continuousAt.comp
          (continuous_const.add continuous_id).continuousAt).continuousWithinAt
      have hrc : ContinuousOn (fun y => rhoR ν q.1 q.2.1 (fun t => exp (hotCanW C₀ c₀ β ν q t)) (hotR c₀ β q.1 + y)) (Ici 0) := by
        unfold rhoR Qf
        have hx : ContinuousOn (fun y : ℝ => hotR c₀ β q.1 + y) (Ici 0) :=
          continuousOn_const.add continuousOn_id
        exact (((continuousOn_const.mul hx).neg).div_const (2 * ν)).add
          (continuous_sqrt.comp_continuousOn
            (((continuousOn_const.mul (hx.pow 2)).div_const (4 * ν ^ 2)).add
              (((continuous_exp.comp_continuousOn hwc).sub continuousOn_const).div_const ν)))
      exact (continuousOn_const.add continuousOn_id).mul (hρc.sub hrc)
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => (1 + (y : ℝ)) * (hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q)
        (hotR c₀ β q.1) y - rhoR ν q.1 q.2.1 (fun t => exp (hotCanW C₀ c₀ β ν q t)) (hotR c₀ β q.1 + y)))
      (continuousOn_iff_continuous_domRestrict.mp hc)
      6
      (fun y => by
        have hy : 0 ≤ (y : ℝ) := y.2
        have h1 := hS.2.2.2.2.1 (hotR c₀ β q.1 + y) (by linarith)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + y)]
        calc (1 + (y : ℝ)) * |hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1) y -
              rhoR ν q.1 q.2.1 (fun t => exp (hotCanW C₀ c₀ β ν q t)) (hotR c₀ β q.1 + y)|
            ≤ (hotR c₀ β q.1 + y) * (6 / (hotR c₀ β q.1 + y)) :=
              mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
          _ = 6 := by field_simp [(by linarith : (0 : ℝ) < hotR c₀ β q.1 + y).ne'])
  else 0

/-- Canonical fuel log-slope `ρ(q) ∈ HotS`, `ρ(q)(y) = (1 + y) (-f'(R + y) / f(R + y))`. -/
noncomputable def hotCanRho (C₀ c₀ β ν : ℝ) (q : HotParam) : HotS :=
  letI := Classical.dec (q ∈ HotRegSet C₀ c₀ β ν)
  if h : q ∈ HotRegSet C₀ c₀ β ν then
    let hS := hotCanSol_spec h
    let hf := h.facts
    have hν0 : 0 < ν := by linarith [hf.1]
    have ha0 : 0 < q.1 := by linarith [hf.2.2.1]
    have hR1 : 1 ≤ hotR c₀ β q.1 := hf.2.2.2.2.1
    have hP0 : 0 < Pstar q.1 := Pstar_pos ha0
    have hρc : ContinuousOn (hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1)) (Ici 0) :=
      continuousOn_of_hasDerivAt_Ici
        (hot_y_system hν0 ha0 hS.1 hS.2.1 hS.2.2.1 hS.2.2.2.2.2.2.2.1).2.2.1
    have hρb := (hot_y_bounds h hS).1
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y : Ici (0 : ℝ) => (1 + (y : ℝ)) * hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q)
        (hotR c₀ β q.1) y)
      (continuousOn_iff_continuous_domRestrict.mp ((continuousOn_const.add continuousOn_id).mul hρc))
      (5 * Pstar q.1)
      (fun y => by
        have hy : 0 ≤ (y : ℝ) := y.2
        have h1 := hρb y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 + y)]
        calc (1 + (y : ℝ)) * |hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1) y|
            ≤ (hotR c₀ β q.1 + y) * (5 * Pstar q.1 / (hotR c₀ β q.1 + y)) :=
              mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
          _ = 5 * Pstar q.1 := by field_simp [(by linarith : (0 : ℝ) < hotR c₀ β q.1 + y).ne'])
  else 0

/-- Canonical edge temperature slope `p_+ = w'(R) / P`. -/
noncomputable def hotCanPPlus (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ :=
  hotCanW' C₀ c₀ β ν q (hotR c₀ β q.1) / Pstar q.1

/-- Canonical edge fuel slope `u_+ = -f'(R) / (P f(R))`. -/
noncomputable def hotCanUPlus (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ :=
  -hotCanF' C₀ c₀ β ν q (hotR c₀ β q.1) / (Pstar q.1 * hotCanF C₀ c₀ β ν q (hotR c₀ β q.1))

/-- Canonical edge fuel defect `u_+ - √q_+ + ε_+`. -/
noncomputable def hotCanUPlusErr (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ :=
  hotCanUPlus C₀ c₀ β ν q - √(hotq β q.2.2.1 q.2.2.2) +
    q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)

/-- Canonical hot centroid contribution `H_+ = (1/ν) ∫_R^2 (x - 1) e^w f dx`. -/
noncomputable def hotCanHPlus (C₀ c₀ β ν : ℝ) (q : HotParam) : ℝ :=
  1 / ν * ∫ x in hotR c₀ β q.1..2, (x - 1) * exp (hotCanW C₀ c₀ β ν q x) * hotCanF C₀ c₀ β ν q x

lemma hotCanPsi_apply {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ β ν) (y : Ici (0 : ℝ)) :
    hotCanPsi C₀ c₀ β ν q y =
      (1 + (y : ℝ)) ^ 2 * hotTauY q.1 (hotCanW' C₀ c₀ β ν q) (hotR c₀ β q.1) y := by
  unfold hotCanPsi; simp only [hq, ↓reduceDIte]; rfl

lemma hotCanSigma_apply {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ β ν) (y : Ici (0 : ℝ)) :
    hotCanSigma C₀ c₀ β ν q y =
      (1 + (y : ℝ)) * (hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1) y -
        rhoR ν q.1 q.2.1 (fun t => exp (hotCanW C₀ c₀ β ν q t)) (hotR c₀ β q.1 + y)) := by
  unfold hotCanSigma; simp only [hq, ↓reduceDIte]; rfl

lemma hotCanRho_apply {C₀ c₀ β ν : ℝ} {q : HotParam} (hq : q ∈ HotRegSet C₀ c₀ β ν) (y : Ici (0 : ℝ)) :
    hotCanRho C₀ c₀ β ν q y =
      (1 + (y : ℝ)) * hotRhoY (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q) (hotR c₀ β q.1) y := by
  unfold hotCanRho; simp only [hq, ↓reduceDIte]; rfl

set_option maxHeartbeats 800000 in
/-- **Local `ContDiffOn ℝ 1` extensions of ALL canonical hot outputs around every point of
`HotRegSet`** (including boundary points). -/
theorem hotCan_local_C1 {C₀ c₀ β ν : ℝ} {q₀ : HotParam} (hq₀ : q₀ ∈ HotRegSet C₀ c₀ β ν) :
    ∃ (r : ℝ)
      (ψ_loc : HotParam → HotW) (σ_loc ρ_loc : HotParam → HotS)
      (p_loc u_loc H_loc : HotParam → ℝ)
      (f_loc w_loc : HotParam → ℝ → ℝ),
      0 < r ∧
      ContDiffOn ℝ 1 ψ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 σ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 ρ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 p_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 u_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 H_loc (ball q₀ r) ∧
      (∀ y ≥ (0 : ℝ), ContDiffOn ℝ 1 (fun q => f_loc q y) (ball q₀ r) ∧
        ContDiffOn ℝ 1 (fun q => w_loc q y) (ball q₀ r)) ∧
      (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
        ψ_loc q = hotCanPsi C₀ c₀ β ν q ∧
        σ_loc q = hotCanSigma C₀ c₀ β ν q ∧
        ρ_loc q = hotCanRho C₀ c₀ β ν q ∧
        p_loc q = hotCanPPlus C₀ c₀ β ν q ∧
        u_loc q = hotCanUPlusErr C₀ c₀ β ν q ∧
        H_loc q = hotCanHPlus C₀ c₀ β ν q ∧
        (∀ y ≥ (0 : ℝ), f_loc q y = hotCanF C₀ c₀ β ν q (hotR c₀ β q.1 + y) ∧
          w_loc q y = hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y))) := by
  have hν : 0 < ν := by linarith [hq₀.2.1.1]
  have hq₀_adm : q₀ ∈ HotAdmParam ν c₀ β := hotReg_mem_hotAdmParam hq₀
  have ha₀ : 0 < q₀.1 := hq₀_adm.1
  have hR₀ : 0 < hotR c₀ β q₀.1 := by linarith [hq₀_adm.2.2.1]
  have hP₀ : 0 < Pstar q₀.1 := Pstar_pos ha₀
  obtain ⟨σ_fix, ψ_fix, δ_S, r_u, hδ_S, hr_u, hadm_u, hfpS, hq_inS, hfpT, hσ_c1, hψ_c1,
    hσq_c1, hρq_c1, hagree⟩ := hotFix_agrees_with_hotRegionSol hq₀
  -- Define the six local extensions explicitly on `HotParam`
  let σ_loc : HotParam → HotS := fun q => σ_fix (q, ψ_fix q)
  let ρ_loc : HotParam → HotS := fun q => hotRhoRMap ν c₀ β (q, ψ_fix q) + σ_fix (q, ψ_fix q)
  let p_loc : HotParam → ℝ := fun q =>
    (vA q.1 (hotR c₀ β q.1) + ψ_fix q ⟨0, mem_Ici.mpr le_rfl⟩) / Pstar q.1
  let u_loc : HotParam → ℝ := fun q =>
    √((q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)) ^ 2 +
        hotq β q.2.2.1 q.2.2.2 - q.2.1 / (ν * Pstar q.1 ^ 2)) -
      √(hotq β q.2.2.1 q.2.2.2) + σ_loc q ⟨0, mem_Ici.mpr le_rfl⟩ / Pstar q.1
  let g_cent : HotParam → ℝ → ℝ := fun q y =>
    (hotR c₀ β q.1 + y - 1) * hotReac_y ν c₀ β σ_fix (q, ψ_fix q) y
  let H_loc : HotParam → ℝ := fun q => ∫ y in (0 : ℝ)..(2 - hotR c₀ β q.1), g_cent q y
  let f_loc : HotParam → ℝ → ℝ := fun q y =>
    hotA β q.2.2.1 q.2.2.2 * hotFuelExp ν c₀ β σ_fix (q, ψ_fix q) y
  let w_loc : HotParam → ℝ → ℝ := fun q y => log (hotE_y ν c₀ β q (ψ_fix q) y)
  -- 1. `ContDiffAt ℝ 1` of `ψ_fix, σ_loc, ρ_loc, p_loc, u_loc` at `q₀`
  have hcd_ψ : ContDiffAt ℝ 1 ψ_fix q₀ := hψ_c1.contDiffAt_one
  have hcd_σ : ContDiffAt ℝ 1 σ_loc q₀ := hσq_c1.contDiffAt_one
  have hcd_ρ : ContDiffAt ℝ 1 ρ_loc q₀ := hρq_c1.contDiffAt_one
  have hcd_a : ContDiffAt ℝ 1 (fun q : HotParam => q.1) q₀ := contDiffAt_fst
  have hcd_μ : ContDiffAt ℝ 1 (fun q : HotParam => q.2.1) q₀ :=
    contDiffAt_fst.comp q₀ contDiffAt_snd
  have hcd_P : ContDiffAt ℝ 1 (fun q : HotParam => Pstar q.1) q₀ :=
    ((contDiffAt_Pstar ha₀).of_le (by simp)).comp q₀ contDiffAt_fst
  have hcd_R : ContDiffAt ℝ 1 (fun q : HotParam => hotR c₀ β q.1) q₀ :=
    (contDiffAt_hotR_param c₀ β ha₀).of_le (by simp)
  have hcd_q : ContDiffAt ℝ 1 (fun q : HotParam => hotq β q.2.2.1 q.2.2.2) q₀ :=
    (contDiffAt_hotq_param β q₀).of_le (by simp)
  let hev0_W : HotW →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨(0 : ℝ), mem_Ici.mpr le_rfl⟩ : Ici (0 : ℝ))
  let hev0_S : HotS →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨(0 : ℝ), mem_Ici.mpr le_rfl⟩ : Ici (0 : ℝ))
  have hcd_p : ContDiffAt ℝ 1 p_loc q₀ := by
    have h1 := contDiffAt_vA_edge c₀ β ha₀ hR₀
    have h2 : ContDiffAt ℝ 1 (fun q => ψ_fix q ⟨0, mem_Ici.mpr le_rfl⟩) q₀ :=
      (hev0_W.contDiff.contDiffAt).comp q₀ hcd_ψ
    exact (h1.add h2).div hcd_P hP₀.ne'
  have hcd_u : ContDiffAt ℝ 1 u_loc q₀ := by
    have hq_pos : 0 < hotq β q₀.2.2.1 q₀.2.2.2 := hotq_pos_of_ne hq₀_adm.2.1
    have hX_pos : 0 < (q₀.1 * hotR c₀ β q₀.1 / (2 * ν * Pstar q₀.1)) ^ 2 +
        hotq β q₀.2.2.1 q₀.2.2.2 - q₀.2.1 / (ν * Pstar q₀.1 ^ 2) := by
      have hf := hq₀.facts
      have h1 : q₀.2.1 / (ν * Pstar q₀.1 ^ 2) ≤ 1 / 1000 := by
        rw [div_le_iff₀ (by positivity)]
        have hP1 : 1000 * q₀.1 ^ 2 ≤ Pstar q₀.1 := hf.2.2.2.1
        have ha5 : 50000 ≤ q₀.1 := hf.2.2.1
        have hμa : 4 * q₀.2.1 ≤ q₀.1 := hf.2.2.2.2.2.2.2.2.2.1
        have hP_ge_1000a : 1000 * q₀.1 ≤ Pstar q₀.1 := by nlinarith
        have hP_le_sq : Pstar q₀.1 ≤ Pstar q₀.1 ^ 2 := by nlinarith
        have hν1 : 1 / 2 ≤ ν := hf.1
        have hνP : 1 / 2 * Pstar q₀.1 ^ 2 ≤ ν * Pstar q₀.1 ^ 2 :=
          mul_le_mul_of_nonneg_right hν1 (sq_nonneg _)
        linarith
      have hq1 := (hotq_bounds (by linarith [hq₀.1, abs_nonneg C₀, abs_nonneg c₀])
        hq₀.2.2.2.2.2.2.2.1 hq₀.2.2.2.2.2.2.2.2).1
      have he : (27 / 10 : ℝ) < exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith [sq_nonneg (q₀.1 * hotR c₀ β q₀.1 / (2 * ν * Pstar q₀.1))]
    have hε_cd : ContDiffAt ℝ 1 (fun q : HotParam => q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)) q₀ :=
      (hcd_a.mul hcd_R).div (contDiffAt_const.mul hcd_P) (by positivity)
    have hδ_cd : ContDiffAt ℝ 1 (fun q : HotParam => q.2.1 / (ν * Pstar q.1 ^ 2)) q₀ :=
      hcd_μ.div (contDiffAt_const.mul (hcd_P.pow 2)) (by positivity)
    have hX_cd : ContDiffAt ℝ 1 (fun q : HotParam =>
        (q.1 * hotR c₀ β q.1 / (2 * ν * Pstar q.1)) ^ 2 +
          hotq β q.2.2.1 q.2.2.2 - q.2.1 / (ν * Pstar q.1 ^ 2)) q₀ :=
      ((hε_cd.pow 2).add hcd_q).sub hδ_cd
    have hσ0_cd : ContDiffAt ℝ 1 (fun q => σ_loc q ⟨0, mem_Ici.mpr le_rfl⟩) q₀ :=
      (hev0_S.contDiff.contDiffAt).comp q₀ hcd_σ
    exact ((hX_cd.sqrt hX_pos.ne').sub (hcd_q.sqrt hq_pos.ne')).add (hσ0_cd.div hcd_P hP₀.ne')
  -- 2. `CWDeriv` for `g_cent`, `f_loc`, `w_loc` on a small ball
  obtain ⟨r_c, _, _, _, _, _, _, _, hC⟩ := hotCoeffWDeriv_of_adm hν (p₀ := (q₀, ψ_fix q₀)) hq₀_adm
  obtain ⟨r_σw, hr_σw, hWσ_raw⟩ := CWDeriv.of_hotS_isC1LipAt hσ_c1
  obtain ⟨r_A, hr_A, hWA_raw⟩ := CWDeriv.of_isC1LipAt
    (IsC1LipAt.comp (IsC1LipAt.of_contDiffAt_two ((contDiffAt_hotA_param β q₀).of_le (by simp)))
      (IsC1LipAt.fst (q₀, ψ_fix q₀)))
  -- Shrink `r_p` so `ball q₀ r_p` maps into `ball (q₀, ψ_fix q₀) r_small` under `q ↦ (q, ψ_fix q)`
  set r_small := min (min r_c δ_S) r_σw
  have hr_small : 0 < r_small := lt_min (lt_min hC.hr hδ_S) hr_σw
  have hpair_cont : ContinuousAt (fun q : HotParam => (q, ψ_fix q)) q₀ :=
    continuousAt_id.prodMk hψ_c1.continuousAt
  obtain ⟨r_map, hr_map, hmap_small⟩ := Metric.continuousAt_iff.mp hpair_cont r_small hr_small
  -- Build `CWDeriv` on `HotParam × HotW` for `hotReac_y`, `hotFuelExp`, `hotW_y`
  have hW_E_pair : CWDeriv (q₀, ψ_fix q₀) r_small (fun p t => hotE_y ν c₀ β p.1 p.2 t)
      (fun t => 1 / (1 + t) ^ 2) :=
    ⟨_, hC.hE.shrink hr_small ((min_le_left _ _).trans (min_le_left _ _)),
      fun p hp => hC.hEc p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp),
      fun p hp v => hC.hDEc p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp) v⟩
  have hW_rhoR_pair : CWDeriv (q₀, ψ_fix q₀) r_small (fun p t => hotrhoR_y ν c₀ β p.1 p.2 t)
      (fun t => 1 / (1 + t)) :=
    ⟨_, hC.hrhoR.shrink hr_small ((min_le_left _ _).trans (min_le_left _ _)),
      fun p hp => hC.hrhoRc p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp),
      fun p hp v => hC.hDrhoRc p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp) v⟩
  have hW_σ_pair : CWDeriv (q₀, ψ_fix q₀) r_small (fun p t => hotSig (σ_fix p) t)
      (fun t => 1 / (1 + t)) :=
    hWσ_raw.shrink hr_small (min_le_right _ _)
  have hF_env_pair : ∀ p ∈ ball (q₀, ψ_fix q₀) r_small, ∀ y ≥ (0 : ℝ),
      exp (-∫ t in (0 : ℝ)..y, (hotrhoR_y ν c₀ β p.1 p.2 t + hotSig (σ_fix p) t)) ≤
        1 * (1 + y) ^ (1 / 4 : ℝ) := by
    intro p hp y hy
    rw [one_mul]
    have hadm := hC.hadm p (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hp)
    have hfix := hfpS p (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hp)
    obtain ⟨-, -, -, -, -, henv⟩ := hotFuel_ode_and_envelope hν hadm p.2 (σ_fix p) hfix
    exact henv y hy
  have hWF_pair : CWDeriv (q₀, ψ_fix q₀) r_small (hotFuelExp ν c₀ β σ_fix)
      (fun y => (1 + y) ^ (3 / 4 : ℝ)) :=
    (hW_rhoR_pair.add hW_σ_pair).exp_neg_integral zero_le_one hF_env_pair
  -- `CWDeriv` of `(R(p.1) + y - 1) * hotReac_y p y` on `ball (q₀, ψ_fix q₀) r_g` with weight `1`!
  obtain ⟨r_R2, hr_R2, hWR_pair⟩ := CWDeriv.of_isC1LipAt
    (IsC1LipAt.comp (IsC1LipAt.of_contDiffAt_two ((contDiffAt_hotR_param c₀ β ha₀).of_le (by simp)))
      (IsC1LipAt.fst (q₀, ψ_fix q₀)))
  set r_g := min (min r_small r_A) r_R2
  have hr_g : 0 < r_g := lt_min (lt_min hr_small hr_A) hr_R2
  have hW_y_const : CWDeriv (q₀, ψ_fix q₀) r_g (fun _ y => y - 1) (fun y => 1 + y) :=
    CWDeriv.const_t _ hr_g (fun y => y - 1) (fun y => 1 + y) (fun y hy => by linarith) zero_le_one
      (fun y hy => by rw [one_mul, abs_le]; constructor <;> linarith)
      (continuousOn_id.sub continuousOn_const)
  have hW_R_sub : CWDeriv (q₀, ψ_fix q₀) r_g (fun p y => hotR c₀ β p.1.1 + y - 1) (fun y => 1 + y) :=
    (((hWR_pair.shrink hr_g (min_le_right _ _)).mono_weight (W' := fun y => 1 + y)
      (fun y hy => by linarith) zero_le_one (fun y hy => by linarith)).add hW_y_const).congr
      (fun _ _ _ _ => by ring)
  have hW_reac_pair : CWDeriv (q₀, ψ_fix q₀) r_g (hotReac_y ν c₀ β σ_fix)
      (fun y => (1 + y) ^ (-(5 / 4 : ℝ))) :=
    (((((hW_E_pair.shrink hr_g ((min_le_left _ _).trans (min_le_left _ _))).const_mul (1 / ν)).mul
      (hWA_raw.shrink hr_g ((min_le_left _ _).trans (min_le_right _ _)))).mul
      (hWF_pair.shrink hr_g ((min_le_left _ _).trans (min_le_left _ _)))).mono_weight
      (W' := fun y => (1 + y) ^ (-(5 / 4 : ℝ))) (fun y hy => Real.rpow_nonneg (by linarith) _)
      (C := 1) zero_le_one (fun y hy => by
        have h1y : 0 < 1 + y := by linarith
        rw [mul_one, one_mul, show (1 + y) ^ (-(5 / 4 : ℝ)) = 1 / (1 + y) ^ 2 * (1 + y) ^ (3 / 4 : ℝ) by
          rw [one_div, ← Real.rpow_natCast (1 + y) 2, ← Real.rpow_neg h1y.le,
            ← Real.rpow_add h1y]; norm_num])).congr (fun _ _ _ _ => by unfold hotReac_y; ring)
  have hW_cent_pair : CWDeriv (q₀, ψ_fix q₀) r_g
      (fun p y => (hotR c₀ β p.1.1 + y - 1) * hotReac_y ν c₀ β σ_fix p y) (fun _ => 1) :=
    (hW_R_sub.mul hW_reac_pair).mono_weight (W' := fun _ => 1) (fun _ _ => zero_le_one)
      (C := 1) zero_le_one (fun y hy => by
        have h1y : 1 ≤ 1 + y := by linarith
        have h1y0 : 0 < 1 + y := by linarith
        rw [mul_one, show (1 + y) * (1 + y) ^ (-(5 / 4 : ℝ)) = (1 + y) ^ (-(1 / 4 : ℝ)) by
          calc (1 + y) * (1 + y) ^ (-(5 / 4 : ℝ))
              = (1 + y) ^ (1 : ℝ) * (1 + y) ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
            _ = (1 + y) ^ (-(1 / 4 : ℝ)) := by rw [← Real.rpow_add h1y0]; norm_num]
        exact Real.rpow_le_one_of_one_le_of_nonpos h1y (by norm_num))
  -- Apply `contDiffAt_intervalIntegral_varUpper` on `HotParam × HotW` and compose with `q ↦ (q, ψ_fix q)`!
  obtain ⟨Dcent, hWcent, hcentc, hDcentc⟩ := hW_cent_pair
  have hH_pair_cd : ContDiffAt ℝ 1 (fun p : HotParam × HotW =>
      ∫ y in (0 : ℝ)..(2 - hotR c₀ β p.1.1), (hotR c₀ β p.1.1 + y - 1) * hotReac_y ν c₀ β σ_fix p y)
      (q₀, ψ_fix q₀) := by
    refine contDiffAt_intervalIntegral_varUpper (B := 2) hWcent hcentc hDcentc
      (contDiffAt_const.sub (ContDiffAt.comp (g := fun q : HotParam => hotR c₀ β q.1)
        (f := Prod.fst) (q₀, ψ_fix q₀) hcd_R contDiffAt_fst)) ?_
    exact ⟨by linarith [hq₀_adm.2.2.2.1], by linarith [hq₀_adm.2.2.1]⟩
  have hcd_H : ContDiffAt ℝ 1 H_loc q₀ :=
    ContDiffAt.comp
      (g := fun p : HotParam × HotW =>
        ∫ y in (0 : ℝ)..(2 - hotR c₀ β p.1.1), (hotR c₀ β p.1.1 + y - 1) * hotReac_y ν c₀ β σ_fix p y)
      (f := fun q => (q, ψ_fix q)) q₀ hH_pair_cd (contDiffAt_id.prodMk hcd_ψ)
  -- 3. Pointwise `ContDiffOn ℝ 1` of `f_loc · y` and `w_loc · y` on a uniform ball `ball q₀ r`!
  have wderiv_contDiffOn_fixed_y : ∀ {p₁ : HotParam × HotW} {r₁ : ℝ}
      {φ : (HotParam × HotW) → ℝ → ℝ} {Dφ : (HotParam × HotW) → (HotParam × HotW) → ℝ → ℝ}
      {W : ℝ → ℝ}, WDeriv p₁ r₁ φ Dφ W → ∀ y ≥ (0 : ℝ),
        ContDiffOn ℝ 1 (fun p => φ p y) (ball p₁ r₁) := by
    classical
    intro p₁ r₁ φ Dφ W hW y hy
    obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, -, b1, b2⟩ := hW.hbd
    have hWy : 0 ≤ W y := hW.hW y hy
    let L : (HotParam × HotW) → ((HotParam × HotW) →L[ℝ] ℝ) := fun p =>
      if hp : p ∈ ball p₁ r₁ then
        LinearMap.mkContinuous
          { toFun := fun v => Dφ p v y
            map_add' := (hW.hlin p hp y hy).map_add
            map_smul' := (hW.hlin p hp y hy).map_smul }
          (M₁ * W y)
          (fun v => by rw [Real.norm_eq_abs]; exact b1 p hp v y hy)
      else 0
    have hd : ∀ p ∈ ball p₁ r₁, HasFDerivAt (fun q => φ q y) (L p) p := by
      intro p hp
      rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨r₂, hr₂, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball p hp
      set δ := min r₂ (ε / (M₂ * W y + 1))
      have hδ : 0 < δ := lt_min hr₂ (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : HotParam × HotW) hδ] with h hh
      rw [mem_ball_zero_iff] at hh
      have hph : p + h ∈ ball p₁ r₁ := by
        apply hsub; rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_lt_of_le hh (min_le_left _ _)
      have hseg : ∀ s ∈ Icc (0 : ℝ) 1, p + s • h ∈ ball p₁ r₁ := fun s hs => by
        have hconv := (convex_ball p₁ r₁) hp hph (sub_nonneg.mpr hs.2) hs.1 (by ring)
        rwa [show (1 - s) • p + s • (p + h) = p + s • h by module] at hconv
      let ψ : ℝ → ℝ := fun τ => φ (p + τ • h) y - τ * Dφ p h y
      have hψd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (Dφ (p + s • h) h y - Dφ p h y) s := fun s hs => by
        have h1 := hW.hseg p hp h hseg y hy s hs
        have h2 := (hasDerivAt_id s).mul_const (Dφ p h y)
        refine (h1.sub h2).congr_deriv ?_; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := fun s => Dφ (p + s • h) h y - Dφ p h y) (s := Icc 0 1)
        (fun s hs => (hψd s hs).hasDerivWithinAt)
        (fun s hs => by
          rw [Real.norm_eq_abs]
          have h1 := b2 _ (hseg s hs) p hp h y hy
          have h2 : ‖p + s • h - p‖ = s * ‖h‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
          rw [h2] at h1
          have h3 : M₂ * W y * (s * ‖h‖) * ‖h‖ ≤ M₂ * W y * ‖h‖ ^ 2 := by
            rw [show M₂ * W y * (s * ‖h‖) * ‖h‖ = s * (M₂ * W y * ‖h‖ ^ 2) by ring]
            exact mul_le_of_le_one_left (by positivity) hs.2
          exact h1.trans h3)
        (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      have hψ1 : ψ 1 - ψ 0 = φ (p + h) y - φ p y - L p h := by
        dsimp only [ψ, L]
        simp only [hp, ↓reduceDIte, one_smul, zero_smul, one_mul, zero_mul, add_zero, sub_zero]
        change φ (p + h) y - Dφ p h y - φ p y = φ (p + h) y - φ p y - Dφ p h y
        ring
      rw [hψ1, sub_zero, norm_one, mul_one] at hmvt
      have hle : M₂ * W y * ‖h‖ ≤ ε := by
        have h1 : ‖h‖ ≤ ε / (M₂ * W y + 1) := le_of_lt (lt_of_lt_of_le hh (min_le_right _ _))
        have h2 : M₂ * W y * ‖h‖ ≤ (M₂ * W y + 1) * (ε / (M₂ * W y + 1)) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
        have h3 : (M₂ * W y + 1) * (ε / (M₂ * W y + 1)) = ε := by
          field_simp [(by positivity : (0 : ℝ) < M₂ * W y + 1).ne']
        linarith
      calc ‖φ (p + h) y - φ p y - L p h‖ ≤ M₂ * W y * ‖h‖ ^ 2 := hmvt
        _ = (M₂ * W y * ‖h‖) * ‖h‖ := by ring
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg h)
    have hL_lip : LipschitzOnWith ⟨M₂ * W y, by positivity⟩ L (ball p₁ r₁) := by
      refine LipschitzOnWith.of_dist_le_mul fun p hp q hq => ?_
      rw [dist_eq_norm, dist_eq_norm]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hM₂ hWy) (norm_nonneg _)) fun v => ?_
      rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      dsimp only [L]; simp only [hp, hq, ↓reduceDIte]
      exact b2 p hp q hq v y hy
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) + 1 : ℕ) by norm_num,
      Nat.cast_add, Nat.cast_zero, Nat.cast_one,
      contDiffOn_succ_iff_fderivWithin isOpen_ball.uniqueDiffOn]
    refine ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt,
      fun h => absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact hL_lip.continuousOn.congr fun p hp => by
      rw [fderivWithin_of_isOpen isOpen_ball hp, (hd p hp).fderiv]
  -- Extract uniform open ball `ball q₀ r` where ALL 6 + pointwise `(f_loc, w_loc)` are `ContDiffOn ℝ 1`!
  obtain ⟨r1, hr1, h1⟩ := Metric.mem_nhds_iff.mp ((hcd_ψ.eventually (by norm_num)).mono fun _ h => h)
  obtain ⟨r2, hr2, h2⟩ := Metric.mem_nhds_iff.mp ((hcd_σ.eventually (by norm_num)).mono fun _ h => h)
  obtain ⟨r3, hr3, h3⟩ := Metric.mem_nhds_iff.mp ((hcd_ρ.eventually (by norm_num)).mono fun _ h => h)
  obtain ⟨r4, hr4, h4⟩ := Metric.mem_nhds_iff.mp ((hcd_p.eventually (by norm_num)).mono fun _ h => h)
  obtain ⟨r5, hr5, h5⟩ := Metric.mem_nhds_iff.mp ((hcd_u.eventually (by norm_num)).mono fun _ h => h)
  obtain ⟨r6, hr6, h6⟩ := Metric.mem_nhds_iff.mp ((hcd_H.eventually (by norm_num)).mono fun _ h => h)
  have hcd_A1 : ContDiffAt ℝ 1 (fun q : HotParam => hotA β q.2.2.1 q.2.2.2) q₀ :=
    (contDiffAt_hotA_param β q₀).of_le (by simp)
  obtain ⟨r7, hr7, h7⟩ := Metric.mem_nhds_iff.mp ((hcd_A1.eventually (by norm_num)).mono fun _ h => h)
  set r := min (min (min r_u r_map) (min r1 r2)) (min (min r3 r4) (min (min r5 r6) r7))
  have hr : 0 < r := lt_min (lt_min (lt_min hr_u hr_map) (lt_min hr1 hr2))
    (lt_min (lt_min hr3 hr4) (lt_min (lt_min hr5 hr6) hr7))
  have hr_u_le : r ≤ r_u := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr_map_le : r ≤ r_map := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr1_le : r ≤ r1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr2_le : r ≤ r2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr3_le : r ≤ r3 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr4_le : r ≤ r4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr5_le : r ≤ r5 := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hr6_le : r ≤ r6 := ((min_le_right _ _).trans (min_le_right _ _)).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hr7_le : r ≤ r7 := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hψ_on : ContDiffOn ℝ 1 ψ_fix (ball q₀ r) :=
    fun q hq => (h1 (ball_subset_ball hr1_le hq)).contDiffWithinAt
  have hpair_on : ContDiffOn ℝ 1 (fun q : HotParam => (q, ψ_fix q)) (ball q₀ r) :=
    contDiffOn_id.prodMk hψ_on
  have hpair_maps : MapsTo (fun q : HotParam => (q, ψ_fix q)) (ball q₀ r) (ball (q₀, ψ_fix q₀) r_small) :=
    fun q hq => hmap_small (ball_subset_ball hr_map_le hq)
  obtain ⟨DF, hWF_raw, -, -⟩ := hWF_pair
  refine ⟨r, ψ_fix, σ_loc, ρ_loc, p_loc, u_loc, H_loc, f_loc, w_loc, hr,
    hψ_on,
    fun q hq => (h2 (ball_subset_ball hr2_le hq)).contDiffWithinAt,
    fun q hq => (h3 (ball_subset_ball hr3_le hq)).contDiffWithinAt,
    fun q hq => (h4 (ball_subset_ball hr4_le hq)).contDiffWithinAt,
    fun q hq => (h5 (ball_subset_ball hr5_le hq)).contDiffWithinAt,
    fun q hq => (h6 (ball_subset_ball hr6_le hq)).contDiffWithinAt,
    ?_, ?_⟩
  · intro y hy
    constructor
    · have hA_on : ContDiffOn ℝ 1 (fun q : HotParam => hotA β q.2.2.1 q.2.2.2) (ball q₀ r) :=
        fun q hq => (h7 (ball_subset_ball hr7_le hq)).contDiffWithinAt
      have hF_on : ContDiffOn ℝ 1 (fun q : HotParam => hotFuelExp ν c₀ β σ_fix (q, ψ_fix q) y) (ball q₀ r) :=
        ContDiffOn.comp (g := fun p : HotParam × HotW => hotFuelExp ν c₀ β σ_fix p y)
          (f := fun q => (q, ψ_fix q)) (wderiv_contDiffOn_fixed_y hWF_raw y hy) hpair_on hpair_maps
      exact hA_on.mul hF_on
    · have hE_on : ContDiffOn ℝ 1 (fun q : HotParam => hotE_y ν c₀ β q (ψ_fix q) y) (ball q₀ r) :=
        ContDiffOn.comp (g := fun p : HotParam × HotW => hotE_y ν c₀ β p.1 p.2 y)
          (f := fun q => (q, ψ_fix q))
          (wderiv_contDiffOn_fixed_y (hC.hE.shrink hr_small ((min_le_left _ _).trans (min_le_left _ _))) y hy)
          hpair_on hpair_maps
      exact hE_on.log fun q _ => (exp_pos _).ne'
  · intro q ⟨hq_ball, hq_reg⟩
    have hS := hotCanSol_spec hq_reg
    obtain ⟨hτ_eq, hσ_eq, hρ_eq, hw_eq, hf_eq⟩ :=
      hagree q (ball_subset_ball hr_u_le hq_ball) _ _ _ _ hS
    have hψ_eq : ψ_fix q = hotCanPsi C₀ c₀ β ν q := by
      ext y
      rw [hotCanPsi_apply hq_reg y, hτ_eq y y.2, hotOmegaD_of_nonneg (ψ_fix q) y.2]
      have h1y : (0 : ℝ) < 1 + (y : ℝ) := by linarith [mem_Ici.mp y.2]
      field_simp [h1y.ne']
    have hσ_eq' : σ_loc q = hotCanSigma C₀ c₀ β ν q := by
      ext y
      rw [hotCanSigma_apply hq_reg y, hσ_eq y y.2, hotSig_of_nonneg (σ_loc q) y.2]
      have h1y : (0 : ℝ) < 1 + (y : ℝ) := by linarith [mem_Ici.mp y.2]
      field_simp [h1y.ne']
    have hρ_eq' : ρ_loc q = hotCanRho C₀ c₀ β ν q := by
      ext y
      rw [hotCanRho_apply hq_reg y, hρ_eq y y.2, hotSig_of_nonneg (ρ_loc q) y.2]
      have h1y : (0 : ℝ) < 1 + (y : ℝ) := by linarith [mem_Ici.mp y.2]
      field_simp [h1y.ne']
    have hp_eq : p_loc q = hotCanPPlus C₀ c₀ β ν q := by
      dsimp only [p_loc]; unfold hotCanPPlus
      have h1 := hτ_eq 0 le_rfl
      unfold hotTauY at h1
      rw [add_zero, hotOmegaD_of_nonneg _ le_rfl] at h1
      simp only [add_zero, one_pow, div_one] at h1
      congr 1; linarith
    have hu_eq : u_loc q = hotCanUPlusErr C₀ c₀ β ν q := by
      dsimp only [u_loc, σ_loc]; unfold hotCanUPlusErr hotCanUPlus
      have hex := hS.2.2.2.2.2.2.2.2.2.2.1
      have hσ0 := hσ_eq 0 le_rfl
      unfold hotRhoY at hσ0
      rw [add_zero, hotSig_of_nonneg _ le_rfl] at hσ0
      simp only [add_zero, div_one] at hσ0
      rw [hσ0] at hex
      linarith
    have hH_eq : H_loc q = hotCanHPlus C₀ c₀ β ν q := by
      dsimp only [H_loc, g_cent]; unfold hotCanHPlus
      have hR2 : hotR c₀ β q.1 ≤ 2 := by linarith [hq_reg.facts.2.2.2.2.2.1]
      have hsh := intervalIntegral.integral_comp_add_left
        (fun x => (x - 1) * exp (hotCanW C₀ c₀ β ν q x) * hotCanF C₀ c₀ β ν q x)
        (hotR c₀ β q.1) (a := 0) (b := 2 - hotR c₀ β q.1)
      rw [add_zero, show hotR c₀ β q.1 + (2 - hotR c₀ β q.1) = 2 by ring] at hsh
      rw [← hsh, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 2 - hotR c₀ β q.1)] at hy
      rw [hw_eq y hy.1, hf_eq y hy.1, exp_log (show 0 < hotE_y ν c₀ β q (ψ_fix q) y from exp_pos _)]
      unfold hotReac_y
      ring
    exact ⟨hψ_eq, hσ_eq', hρ_eq', hp_eq, hu_eq, hH_eq,
      fun y hy => ⟨(hf_eq y hy).symm, (hw_eq y hy).symm⟩⟩

/-! ### Section 5: Global `ContDiffOn ℝ 1` & sharp derivative bounds everywhere on `HotRegSet` -/

/-- Global `ContDiffOn ℝ 1` of all canonical hot solution maps on `HotRegSet` (and `HotRegInt`). -/
theorem hotCan_contDiffOn (C₀ c₀ β ν : ℝ) :
    ContDiffOn ℝ 1 (hotCanPsi C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    ContDiffOn ℝ 1 (hotCanSigma C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    ContDiffOn ℝ 1 (hotCanRho C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    ContDiffOn ℝ 1 (hotCanPPlus C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    ContDiffOn ℝ 1 (hotCanUPlusErr C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    ContDiffOn ℝ 1 (hotCanHPlus C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
    (∀ y ≥ (0 : ℝ),
      ContDiffOn ℝ 1 (fun q => hotCanF C₀ c₀ β ν q (hotR c₀ β q.1 + y)) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (fun q => hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y)) (HotRegSet C₀ c₀ β ν)) := by
  have hwithin : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : HotParam → E),
      (∀ q₀ ∈ HotRegSet C₀ c₀ β ν, ∃ r > 0, ∃ G : HotParam → E,
        ContDiffOn ℝ 1 G (ball q₀ r) ∧ ∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν, G q = F q) →
      ContDiffOn ℝ 1 F (HotRegSet C₀ c₀ β ν) := by
    intro E _ _ F hloc q₀ hq₀
    obtain ⟨r, hr, G, hG, hEq⟩ := hloc q₀ hq₀
    have hcd : ContDiffWithinAt ℝ 1 G (HotRegSet C₀ c₀ β ν) q₀ :=
      (hG.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).contDiffWithinAt
    refine hcd.congr_of_eventuallyEq ?_ (hEq q₀ ⟨mem_ball_self hr, hq₀⟩).symm
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr)), self_mem_nhdsWithin]
      with q hqb hqr
    exact (hEq q ⟨hqb, hqr⟩).symm
  refine ⟨hwithin _ fun q₀ hq₀ => ?_, hwithin _ fun q₀ hq₀ => ?_, hwithin _ fun q₀ hq₀ => ?_,
    hwithin _ fun q₀ hq₀ => ?_, hwithin _ fun q₀ hq₀ => ?_, hwithin _ fun q₀ hq₀ => ?_,
    fun y hy => ⟨hwithin _ fun q₀ hq₀ => ?_, hwithin _ fun q₀ hq₀ => ?_⟩⟩
  · obtain ⟨r, ψ, _, _, _, _, _, _, _, hr, hcd, -, -, -, -, -, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, ψ, hcd, fun q hq => (heq q hq).1⟩
  · obtain ⟨r, _, σ, _, _, _, _, _, _, hr, -, hcd, -, -, -, -, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, σ, hcd, fun q hq => (heq q hq).2.1⟩
  · obtain ⟨r, _, _, ρ, _, _, _, _, _, hr, -, -, hcd, -, -, -, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, ρ, hcd, fun q hq => (heq q hq).2.2.1⟩
  · obtain ⟨r, _, _, _, p, _, _, _, _, hr, -, -, -, hcd, -, -, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, p, hcd, fun q hq => (heq q hq).2.2.2.1⟩
  · obtain ⟨r, _, _, _, _, u, _, _, _, hr, -, -, -, -, hcd, -, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, u, hcd, fun q hq => (heq q hq).2.2.2.2.1⟩
  · obtain ⟨r, _, _, _, _, _, H, _, _, hr, -, -, -, -, -, hcd, -, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, H, hcd, fun q hq => (heq q hq).2.2.2.2.2.1⟩
  · obtain ⟨r, _, _, _, _, _, _, f, _, hr, -, -, -, -, -, -, hcd, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, fun q => f q y, (hcd y hy).1, fun q hq => ((heq q hq).2.2.2.2.2.2 y hy).1⟩
  · obtain ⟨r, _, _, _, _, _, _, _, w, hr, -, -, -, -, -, -, hcd, heq⟩ := hotCan_local_C1 hq₀
    exact ⟨r, hr, fun q => w q y, (hcd y hy).2, fun q hq => ((heq q hq).2.2.2.2.2.2 y hy).2⟩

/-- Helper: directional derivative of a `ContDiffAt ℝ 1` map along `t ↦ q + t • v` at `t = 0`. -/
lemma hasDerivAt_comp_line_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : HotParam → E} {q v : HotParam} (hd : DifferentiableAt ℝ F q) :
    HasDerivAt (fun t : ℝ => F (q + t • v)) (fderiv ℝ F q v) (0 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ => q + t • v) v (0 : ℝ) := by
    have h1 := ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q
    simpa only [one_smul] using h1
  have h0 : q + (0 : ℝ) • v = q := by simp
  have hd' : HasFDerivAt F (fderiv ℝ F q) (q + (0 : ℝ) • v) := by
    rw [h0]; exact hd.hasFDerivAt
  exact hd'.comp_hasDerivAt (0 : ℝ) hline

set_option maxHeartbeats 1200000 in
/-- **Sharp derivative bounds on the open interior `HotRegInt`**: at every `q ∈ HotRegInt` and
every direction `v : HotParam`, the genuine Fréchet derivatives `fderiv ℝ` of all six canonical
hot maps satisfy EVERY sharp bound of Lemma `hotv3:construction`. -/
theorem hotCan_fderiv_bounds_int {C₀ c₀ β ν : ℝ} {q : HotParam}
    (hq : q ∈ HotRegInt C₀ c₀ β ν) (v : HotParam) :
    let H := |v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|
    (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) ^ 2 *
        |hotOmegaD (fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v) y| ≤
        10 ^ 10 * cutZ β * (Pstar q.1 ^ 2 * hotA β q.2.2.1 q.2.2.2 / q.1) * H) ∧
    (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) *
        |hotSig (fderiv ℝ (hotCanRho C₀ c₀ β ν) q v) y| ≤
        1000 * Pstar q.1 * H) ∧
    (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) *
        |hotSig (fderiv ℝ (hotCanSigma C₀ c₀ β ν) q v) y| ≤
        10 ^ 9 * H) ∧
    |fderiv ℝ (hotCanPPlus C₀ c₀ β ν) q v| ≤ 11 * H / Pstar q.1 ∧
    |fderiv ℝ (hotCanUPlusErr C₀ c₀ β ν) q v| ≤ 2 * 10 ^ 9 * H / Pstar q.1 ∧
    |fderiv ℝ (hotCanHPlus C₀ c₀ β ν) q v| ≤
        10 ^ 7 * cutZ β * Pstar q.1 * hotA β q.2.2.1 q.2.2.2 * H := by
  have hopen := isOpen_hotRegInt C₀ c₀ β ν
  have hsub := hotRegInt_subset_hotRegSet C₀ c₀ β ν
  have hnhds : HotRegInt C₀ c₀ β ν ∈ 𝓝 q := hopen.mem_nhds hq
  obtain ⟨hcd_ψ, hcd_σ, hcd_ρ, hcd_p, hcd_u, hcd_H, -⟩ := hotCan_contDiffOn C₀ c₀ β ν
  have hd_ψ : DifferentiableAt ℝ (hotCanPsi C₀ c₀ β ν) q :=
    ((hcd_ψ.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  have hd_σ : DifferentiableAt ℝ (hotCanSigma C₀ c₀ β ν) q :=
    ((hcd_σ.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  have hd_ρ : DifferentiableAt ℝ (hotCanRho C₀ c₀ β ν) q :=
    ((hcd_ρ.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  have hd_p : DifferentiableAt ℝ (hotCanPPlus C₀ c₀ β ν) q :=
    ((hcd_p.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  have hd_u : DifferentiableAt ℝ (hotCanUPlusErr C₀ c₀ β ν) q :=
    ((hcd_u.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  have hd_H : DifferentiableAt ℝ (hotCanHPlus C₀ c₀ β ν) q :=
    ((hcd_H.mono hsub).contDiffAt hnhds).differentiableAt one_ne_zero
  -- Line `γ(t) = q + t • v` stays in `HotRegInt ⊆ HotRegSet` near `t = 0`
  let γ : ℝ → HotParam := fun t => q + t • v
  have hγc : ContinuousAt γ 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hγ_int : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ HotRegInt C₀ c₀ β ν := by
    have h0 : γ 0 = q := by simp [γ]
    rw [← h0] at hnhds
    exact hγc.eventually hnhds
  have hγ_reg : ∀ᶠ t in 𝓝 (0 : ℝ), HotReg C₀ c₀ β ν (γ t).1 (γ t).2.1 (γ t).2.2.1 (γ t).2.2.2 :=
    hγ_int.mono fun t ht => hsub ht
  have hγ_sol : ∀ᶠ t in 𝓝 (0 : ℝ),
      HotRegionSol ν (γ t).1 (γ t).2.1 c₀ β (γ t).2.2.1 (γ t).2.2.2
        (hotCanF C₀ c₀ β ν (γ t)) (hotCanF' C₀ c₀ β ν (γ t))
        (hotCanW C₀ c₀ β ν (γ t)) (hotCanW' C₀ c₀ β ν (γ t)) :=
    hγ_reg.mono fun t ht => hotCanSol_spec ht
  have ha_d : HasDerivAt (fun t => (γ t).1) v.1 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1
  have hμ_d : HasDerivAt (fun t => (γ t).2.1) v.2.1 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add q.2.1
  have hl_d : HasDerivAt (fun t => (γ t).2.2.1) v.2.2.1 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.1).const_add q.2.2.1
  have hs_d : HasDerivAt (fun t => (γ t).2.2.2) v.2.2.2 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2.2).const_add q.2.2.2
  -- Call the 5 sharp curve-derivative theorems from `HotC1Sharp`, `HotC1Sigma`, `HotC1Edge`!
  obtain ⟨ρD, τD, hUτ, hUρ, hτDb, hρDb, -, -⟩ :=
    hot_region_C1_sharp ha_d hμ_d hl_d hs_d hγ_reg hγ_sol
  have hσ_all := hot_region_sigma ha_d hμ_d hl_d hs_d hγ_reg hγ_sol
  obtain ⟨pD, hpD, hpDb⟩ := hot_edge_temperature_C1 ha_d hμ_d hl_d hs_d hγ_reg hγ_sol
  obtain ⟨uD, huD, huDb⟩ := hot_edge_fuel_C1 ha_d hμ_d hl_d hs_d hγ_reg hγ_sol
  obtain ⟨HD, hHD, hHDb⟩ := hot_centroid_C1 ha_d hμ_d hl_d hs_d hγ_reg hγ_sol
  have hγ0 : γ 0 = q := by simp [γ]
  simp only [hγ0] at hUτ hUρ hτDb hρDb hσ_all hpDb huDb hHDb
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    let hev_y : HotW →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hd1 : HasDerivAt (fun t => (hotR c₀ β q.1 + y) ^ 2 / (1 + y) ^ 2 *
        hotCanPsi C₀ c₀ β ν (γ t) ⟨y, hy⟩)
        ((hotR c₀ β q.1 + y) ^ 2 / (1 + y) ^ 2 *
          fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v ⟨y, hy⟩) 0 := by
      have h1 := hev_y.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_comp_line_of_hasFDerivAt (v := v) hd_ψ)
      exact h1.const_mul ((hotR c₀ β q.1 + y) ^ 2 / (1 + y) ^ 2)
    have hd2 := hUτ.hasDerivAt (x := y) (mem_Ici.mpr hy)
    have heq : (fun t => (hotR c₀ β q.1 + y) ^ 2 / (1 + y) ^ 2 *
        hotCanPsi C₀ c₀ β ν (γ t) ⟨y, hy⟩) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => (hotR c₀ β q.1 + y) ^ 2 *
          hotTauY (γ t).1 (hotCanW' C₀ c₀ β ν (γ t)) (hotR c₀ β (γ t).1) y) := by
      filter_upwards [hγ_reg] with t ht
      rw [hotCanPsi_apply ht ⟨y, hy⟩]
      have h1y : (0 : ℝ) < 1 + y := by linarith
      field_simp [h1y.ne']
    have huniq := (hd1.congr_of_eventuallyEq heq.symm).unique hd2
    have hR0 : 0 < hotR c₀ β q.1 + y := by linarith [(hsub hq).facts.2.2.2.2.1]
    have hτ_eq : hotOmegaD (fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v) y = τD y := by
      rw [hotOmegaD_of_nonneg _ hy]
      have : (hotR c₀ β q.1 + y) ^ 2 * (fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v ⟨y, hy⟩ / (1 + y) ^ 2) =
          (hotR c₀ β q.1 + y) ^ 2 * τD y := by linarith [show
            (hotR c₀ β q.1 + y) ^ 2 / (1 + y) ^ 2 * fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v ⟨y, hy⟩ =
            (hotR c₀ β q.1 + y) ^ 2 * (fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v ⟨y, hy⟩ / (1 + y) ^ 2) by ring]
      exact mul_left_cancel₀ (pow_ne_zero 2 hR0.ne') this
    rw [hτ_eq]; exact hτDb y hy
  · intro y hy
    let hev_y : HotS →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hd1 : HasDerivAt (fun t => (hotR c₀ β q.1 + y) / (1 + y) *
        hotCanRho C₀ c₀ β ν (γ t) ⟨y, hy⟩)
        ((hotR c₀ β q.1 + y) / (1 + y) *
          fderiv ℝ (hotCanRho C₀ c₀ β ν) q v ⟨y, hy⟩) 0 :=
      (hev_y.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_comp_line_of_hasFDerivAt (v := v) hd_ρ)).const_mul _
    have hd2 := hUρ.hasDerivAt (x := y) (mem_Ici.mpr hy)
    have heq : (fun t => (hotR c₀ β q.1 + y) / (1 + y) * hotCanRho C₀ c₀ β ν (γ t) ⟨y, hy⟩) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => (hotR c₀ β q.1 + y) *
          hotRhoY (hotCanF C₀ c₀ β ν (γ t)) (hotCanF' C₀ c₀ β ν (γ t)) (hotR c₀ β (γ t).1) y) := by
      filter_upwards [hγ_reg] with t ht
      rw [hotCanRho_apply ht ⟨y, hy⟩]
      have h1y : (0 : ℝ) < 1 + y := by linarith
      field_simp [h1y.ne']
    have huniq := (hd1.congr_of_eventuallyEq heq.symm).unique hd2
    have hR0 : 0 < hotR c₀ β q.1 + y := by linarith [(hsub hq).facts.2.2.2.2.1]
    have hρ_eq : hotSig (fderiv ℝ (hotCanRho C₀ c₀ β ν) q v) y = ρD y := by
      rw [hotSig_of_nonneg _ hy]
      have : (hotR c₀ β q.1 + y) * (fderiv ℝ (hotCanRho C₀ c₀ β ν) q v ⟨y, hy⟩ / (1 + y)) =
          (hotR c₀ β q.1 + y) * ρD y := by linarith [show
            (hotR c₀ β q.1 + y) / (1 + y) * fderiv ℝ (hotCanRho C₀ c₀ β ν) q v ⟨y, hy⟩ =
            (hotR c₀ β q.1 + y) * (fderiv ℝ (hotCanRho C₀ c₀ β ν) q v ⟨y, hy⟩ / (1 + y)) by ring]
      exact mul_left_cancel₀ hR0.ne' this
    rw [hρ_eq]; exact hρDb y hy
  · intro y hy
    obtain ⟨σD, hσD, hσDb⟩ := hσ_all y hy
    let hev_y : HotS →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hd1 : HasDerivAt (fun t => hotCanSigma C₀ c₀ β ν (γ t) ⟨y, hy⟩ / (1 + y))
        (fderiv ℝ (hotCanSigma C₀ c₀ β ν) q v ⟨y, hy⟩ / (1 + y)) 0 :=
      (hev_y.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_comp_line_of_hasFDerivAt (v := v) hd_σ)).div_const (1 + y)
    have heq : (fun t => hotCanSigma C₀ c₀ β ν (γ t) ⟨y, hy⟩ / (1 + y)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t => hotRhoY (hotCanF C₀ c₀ β ν (γ t)) (hotCanF' C₀ c₀ β ν (γ t)) (hotR c₀ β (γ t).1) y -
          rhoR ν (γ t).1 (γ t).2.1 (fun x => exp (hotCanW C₀ c₀ β ν (γ t) x))
            (hotR c₀ β (γ t).1 + y)) := by
      filter_upwards [hγ_reg] with t ht
      rw [hotCanSigma_apply ht ⟨y, hy⟩]
      have h1y : (0 : ℝ) < 1 + y := by linarith
      field_simp [h1y.ne']
    have huniq := (hd1.congr_of_eventuallyEq heq.symm).unique hσD
    rw [hotSig_of_nonneg _ hy, huniq]
    have hR0 : 0 < hotR c₀ β q.1 + y := by linarith [(hsub hq).facts.2.2.2.2.1]
    exact (mul_le_mul_of_nonneg_left hσDb hR0.le).trans_eq (mul_div_cancel₀ _ hR0.ne')
  · have huniq := (hasDerivAt_comp_line_of_hasFDerivAt hd_p).unique hpD
    rw [huniq]; exact hpDb
  · have huniq := (hasDerivAt_comp_line_of_hasFDerivAt hd_u).unique huD
    rw [huniq]; exact huDb
  · have huniq := (hasDerivAt_comp_line_of_hasFDerivAt hd_H).unique hHD
    rw [huniq]; exact hHDb

/-- **Boundary-inclusive sharp derivative bounds**: at EVERY point `q₀ ∈ HotRegSet C₀ c₀ β ν`
(including all boundary points!), the local `ContDiffOn ℝ 1` extensions `(ψ_loc, σ_loc, ρ_loc,
p_loc, u_loc, H_loc)` on `ball q₀ r` satisfy ALL six sharp derivative bounds at `q₀` by density
of `HotRegInt` and continuity of the Fréchet derivatives. -/
theorem hotCan_local_C1_with_bounds {C₀ c₀ β ν : ℝ} {q₀ : HotParam}
    (hq₀ : q₀ ∈ HotRegSet C₀ c₀ β ν) :
    ∃ (r : ℝ)
      (ψ_loc : HotParam → HotW) (σ_loc ρ_loc : HotParam → HotS)
      (p_loc u_loc H_loc : HotParam → ℝ)
      (f_loc w_loc : HotParam → ℝ → ℝ),
      0 < r ∧
      ContDiffOn ℝ 1 ψ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 σ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 ρ_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 p_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 u_loc (ball q₀ r) ∧
      ContDiffOn ℝ 1 H_loc (ball q₀ r) ∧
      (∀ y ≥ (0 : ℝ), ContDiffOn ℝ 1 (fun q => f_loc q y) (ball q₀ r) ∧
        ContDiffOn ℝ 1 (fun q => w_loc q y) (ball q₀ r)) ∧
      (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
        ψ_loc q = hotCanPsi C₀ c₀ β ν q ∧
        σ_loc q = hotCanSigma C₀ c₀ β ν q ∧
        ρ_loc q = hotCanRho C₀ c₀ β ν q ∧
        p_loc q = hotCanPPlus C₀ c₀ β ν q ∧
        u_loc q = hotCanUPlusErr C₀ c₀ β ν q ∧
        H_loc q = hotCanHPlus C₀ c₀ β ν q ∧
        (∀ y ≥ (0 : ℝ), f_loc q y = hotCanF C₀ c₀ β ν q (hotR c₀ β q.1 + y) ∧
          w_loc q y = hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y))) ∧
      (∀ v : HotParam,
        let H := |v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) ^ 2 * |hotOmegaD (fderiv ℝ ψ_loc q₀ v) y| ≤
            10 ^ 10 * cutZ β * (Pstar q₀.1 ^ 2 * hotA β q₀.2.2.1 q₀.2.2.2 / q₀.1) * H) ∧
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ ρ_loc q₀ v) y| ≤
            1000 * Pstar q₀.1 * H) ∧
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ σ_loc q₀ v) y| ≤
            10 ^ 9 * H) ∧
        |fderiv ℝ p_loc q₀ v| ≤ 11 * H / Pstar q₀.1 ∧
        |fderiv ℝ u_loc q₀ v| ≤ 2 * 10 ^ 9 * H / Pstar q₀.1 ∧
        |fderiv ℝ H_loc q₀ v| ≤ 10 ^ 7 * cutZ β * Pstar q₀.1 * hotA β q₀.2.2.1 q₀.2.2.2 * H) := by
  obtain ⟨r, ψ_loc, σ_loc, ρ_loc, p_loc, u_loc, H_loc, f_loc, w_loc, hr,
    hcd_ψ, hcd_σ, hcd_ρ, hcd_p, hcd_u, hcd_H, hcd_fw, hagree⟩ := hotCan_local_C1 hq₀
  refine ⟨r, ψ_loc, σ_loc, ρ_loc, p_loc, u_loc, H_loc, f_loc, w_loc, hr,
    hcd_ψ, hcd_σ, hcd_ρ, hcd_p, hcd_u, hcd_H, hcd_fw, hagree, ?_⟩
  -- Pick a sequence `u : ℕ → HotParam` in `HotRegInt` converging to `q₀`
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp
    (hotRegSet_subset_closure_hotRegInt C₀ c₀ β ν hq₀)
  have hu_ball : ∀ᶠ n in atTop, u n ∈ ball q₀ r :=
    hu_tend.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  -- Continuity of `fderiv ℝ` at `q₀` for all six `ContDiffOn ℝ 1` maps on open `ball q₀ r`
  have hfd_cont : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : HotParam → E),
      ContDiffOn ℝ 1 G (ball q₀ r) → ContinuousAt (fderiv ℝ G) q₀ := fun G hG =>
    (hG.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).continuousAt_fderiv one_ne_zero
  have hsub := hotRegInt_subset_hotRegSet C₀ c₀ β ν
  have hopen := isOpen_hotRegInt C₀ c₀ β ν
  -- On `ball q₀ r ∩ HotRegInt`, `fderiv ℝ G (u n) = fderiv ℝ hotCanG (u n)`
  have hfd_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (G F : HotParam → E), (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν, G q = F q) →
      ∀ n, u n ∈ ball q₀ r → fderiv ℝ G (u n) = fderiv ℝ F (u n) := by
    intro E _ _ G F hGF n hnb
    have hnh : ball q₀ r ∩ HotRegInt C₀ c₀ β ν ∈ 𝓝 (u n) :=
      (isOpen_ball.inter hopen).mem_nhds ⟨hnb, hu_mem n⟩
    have hev : G =ᶠ[𝓝 (u n)] F := Filter.mem_of_superset hnh fun q hq => hGF q ⟨hq.1, hsub hq.2⟩
    exact hev.fderiv_eq
  have ha₀ : 0 < q₀.1 := by linarith [hq₀.facts.2.2.1]
  have hP₀ : 0 < Pstar q₀.1 := Pstar_pos ha₀
  have hc_a : ContinuousAt (fun q : HotParam => q.1) q₀ := continuousAt_fst
  have hc_P : ContinuousAt (fun q : HotParam => Pstar q.1) q₀ :=
    (contDiffAt_Pstar ha₀).continuousAt.comp hc_a
  have hc_R : ContinuousAt (fun q : HotParam => hotR c₀ β q.1) q₀ :=
    (contDiffAt_hotR_param c₀ β ha₀).continuousAt
  have hc_A : ContinuousAt (fun q : HotParam => hotA β q.2.2.1 q.2.2.2) q₀ :=
    (contDiffAt_hotA_param β q₀).continuousAt
  intro v
  set H := |v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|
  have hev_v : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (G : HotParam → E),
      ContDiffOn ℝ 1 G (ball q₀ r) →
      Tendsto (fun n => fderiv ℝ G (u n) v) atTop (𝓝 (fderiv ℝ G q₀ v)) := fun G hG =>
    ((ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp (hfd_cont G hG)).tendsto.comp hu_tend
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    let hev_y : HotW →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hLHS : Tendsto (fun n => (hotR c₀ β (u n).1 + y) ^ 2 *
        |hotOmegaD (fderiv ℝ ψ_loc (u n) v) y|) atTop
        (𝓝 ((hotR c₀ β q₀.1 + y) ^ 2 * |hotOmegaD (fderiv ℝ ψ_loc q₀ v) y|)) := by
      have h1 : Tendsto (fun n => (hotR c₀ β (u n).1 + y) ^ 2) atTop (𝓝 ((hotR c₀ β q₀.1 + y) ^ 2)) :=
        ((hc_R.add continuousAt_const).pow 2).tendsto.comp hu_tend
      have h2 : Tendsto (fun n => |fderiv ℝ ψ_loc (u n) v ⟨y, hy⟩ / (1 + y) ^ 2|) atTop
          (𝓝 |fderiv ℝ ψ_loc q₀ v ⟨y, hy⟩ / (1 + y) ^ 2|) :=
        (((hev_y.continuous.tendsto _).comp (hev_v ψ_loc hcd_ψ)).div_const _).abs
      simpa only [hotOmegaD_of_nonneg _ hy] using h1.mul h2
    have hRHS : Tendsto (fun n => 10 ^ 10 * cutZ β *
        (Pstar (u n).1 ^ 2 * hotA β (u n).2.2.1 (u n).2.2.2 / (u n).1) * H) atTop
        (𝓝 (10 ^ 10 * cutZ β * (Pstar q₀.1 ^ 2 * hotA β q₀.2.2.1 q₀.2.2.2 / q₀.1) * H)) :=
      (((continuousAt_const.mul (((hc_P.pow 2).mul hc_A).div hc_a ha₀.ne')).mul continuousAt_const)).tendsto.comp hu_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq ψ_loc _ (fun q hq => (hagree q hq).1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).1 y hy
  · intro y hy
    let hev_y : HotS →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hLHS : Tendsto (fun n => (hotR c₀ β (u n).1 + y) *
        |hotSig (fderiv ℝ ρ_loc (u n) v) y|) atTop
        (𝓝 ((hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ ρ_loc q₀ v) y|)) := by
      have h1 : Tendsto (fun n => hotR c₀ β (u n).1 + y) atTop (𝓝 (hotR c₀ β q₀.1 + y)) :=
        (hc_R.add continuousAt_const).tendsto.comp hu_tend
      have h2 : Tendsto (fun n => |fderiv ℝ ρ_loc (u n) v ⟨y, hy⟩ / (1 + y)|) atTop
          (𝓝 |fderiv ℝ ρ_loc q₀ v ⟨y, hy⟩ / (1 + y)|) :=
        (((hev_y.continuous.tendsto _).comp (hev_v ρ_loc hcd_ρ)).div_const _).abs
      simpa only [hotSig_of_nonneg _ hy] using h1.mul h2
    have hRHS : Tendsto (fun n => 1000 * Pstar (u n).1 * H) atTop (𝓝 (1000 * Pstar q₀.1 * H)) :=
      ((continuousAt_const.mul hc_P).mul continuousAt_const).tendsto.comp hu_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq ρ_loc _ (fun q hq => (hagree q hq).2.2.1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).2.1 y hy
  · intro y hy
    let hev_y : HotS →L[ℝ] ℝ := BoundedContinuousFunction.evalCLM ℝ (⟨y, mem_Ici.mpr hy⟩ : Ici (0 : ℝ))
    have hLHS : Tendsto (fun n => (hotR c₀ β (u n).1 + y) *
        |hotSig (fderiv ℝ σ_loc (u n) v) y|) atTop
        (𝓝 ((hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ σ_loc q₀ v) y|)) := by
      have h1 : Tendsto (fun n => hotR c₀ β (u n).1 + y) atTop (𝓝 (hotR c₀ β q₀.1 + y)) :=
        (hc_R.add continuousAt_const).tendsto.comp hu_tend
      have h2 : Tendsto (fun n => |fderiv ℝ σ_loc (u n) v ⟨y, hy⟩ / (1 + y)|) atTop
          (𝓝 |fderiv ℝ σ_loc q₀ v ⟨y, hy⟩ / (1 + y)|) :=
        (((hev_y.continuous.tendsto _).comp (hev_v σ_loc hcd_σ)).div_const _).abs
      simpa only [hotSig_of_nonneg _ hy] using h1.mul h2
    refine le_of_tendsto hLHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq σ_loc _ (fun q hq => (hagree q hq).2.1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).2.2.1 y hy
  · have hLHS := (hev_v p_loc hcd_p).abs
    have hRHS : Tendsto (fun n => 11 * H / Pstar (u n).1) atTop (𝓝 (11 * H / Pstar q₀.1)) :=
      (continuousAt_const.div hc_P hP₀.ne').tendsto.comp hu_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq p_loc _ (fun q hq => (hagree q hq).2.2.2.1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).2.2.2.1
  · have hLHS := (hev_v u_loc hcd_u).abs
    have hRHS : Tendsto (fun n => 2 * 10 ^ 9 * H / Pstar (u n).1) atTop
        (𝓝 (2 * 10 ^ 9 * H / Pstar q₀.1)) :=
      (continuousAt_const.div hc_P hP₀.ne').tendsto.comp hu_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq u_loc _ (fun q hq => (hagree q hq).2.2.2.2.1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).2.2.2.2.1
  · have hLHS := (hev_v H_loc hcd_H).abs
    have hRHS : Tendsto (fun n => 10 ^ 7 * cutZ β * Pstar (u n).1 *
        hotA β (u n).2.2.1 (u n).2.2.2 * H) atTop
        (𝓝 (10 ^ 7 * cutZ β * Pstar q₀.1 * hotA β q₀.2.2.1 q₀.2.2.2 * H)) :=
      (((continuousAt_const.mul hc_P).mul hc_A).mul continuousAt_const).tendsto.comp hu_tend
    refine le_of_tendsto_of_tendsto hLHS hRHS ?_
    filter_upwards [hu_ball] with n hnb
    rw [hfd_eq H_loc _ (fun q hq => (hagree q hq).2.2.2.2.2.1) n hnb]
    exact (hotCan_fderiv_bounds_int (hu_mem n) v).2.2.2.2.2

/-! ### Section 6: Polynomial growth & Headline Theorem `hotv3:construction` -/

/-- **Polynomial growth of the hot solution** (`paper.txt` lines 1141–1142):
for any `HotRegionSol` in `HotReg`, both `|f(x)|` and `|w(x)|` grow at most linearly/logarithmically
in `x` on `[R, ∞)` (in particular satisfying the no-Gaussian-growth conditions). -/
lemma hotRegionSol_poly_growth {C₀ c₀ β ν a μ lam s : ℝ} {f f' w w' : ℝ → ℝ}
    (hreg : HotReg C₀ c₀ β ν a μ lam s)
    (hS : HotRegionSol ν a μ c₀ β lam s f f' w w') :
    (∀ x ≥ hotR c₀ β a, |f x| ≤ hotA β lam s * x) ∧
    (∀ x ≥ hotR c₀ β a, |w x| ≤ |hotwp ν a β lam s| + 3 * x) := by
  obtain ⟨-, -, ha5, -, hR1, hR2, hA0, -, hμ0, hμa, -, -⟩ := hreg.facts
  have ha0 : 0 < a := by linarith
  have hR0 : 0 < hotR c₀ β a := by linarith
  have hδ1 : hotδ β ≤ 1 := by
    have := hotδ_le (by linarith [hreg.1, abs_nonneg C₀, abs_nonneg c₀])
    linarith
  constructor
  · intro x hx
    have hx0 : 0 < x := hR0.trans_le hx
    have hx1 : 1 ≤ x := hR1.trans hx
    rw [abs_of_pos (hS.2.2.2.2.2.2.2.1 x hx)]
    by_cases hx2 : x ≤ 2
    · have h1 := hS.2.2.2.2.2.2.2.2.1 x ⟨hx, hx2⟩
      have h2 : exp (-(Pstar a * (x - hotR c₀ β a) / 20)) ≤ 1 :=
        exp_le_one_iff.mpr (by have := Pstar_pos ha0; nlinarith)
      have h3 : hotA β lam s * exp (-(Pstar a * (x - hotR c₀ β a) / 20)) ≤ hotA β lam s * 1 :=
        mul_le_mul_of_nonneg_left h2 hA0.le
      have h4 : hotA β lam s * 1 ≤ hotA β lam s * x := mul_le_mul_of_nonneg_left hx1 hA0.le
      linarith
    · push Not at hx2
      have h1 := hS.2.2.2.2.2.2.2.2.2.1 x hx2.le
      have h2 : exp (-(Pstar a / 25)) ≤ 1 :=
        exp_le_one_iff.mpr (by have := Pstar_pos ha0; linarith)
      have h3 : (x / 2) ^ (μ / a) ≤ x := by
        have h4 : (x / 2) ^ (μ / a) ≤ (x / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by rw [div_le_one ha0]; linarith)
        rw [Real.rpow_one] at h4
        linarith
      calc f x ≤ hotA β lam s * exp (-(Pstar a / 25)) * (x / 2) ^ (μ / a) := h1
        _ ≤ hotA β lam s * 1 * x :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 hA0.le) h3 (Real.rpow_nonneg (by linarith) _) (by positivity)
        _ = hotA β lam s * x := by ring
  · intro x hx
    have hdw : ∀ t ∈ Icc (hotR c₀ β a) x, |w' t| ≤ 3 := by
      intro t ht
      have ht1 : 1 ≤ t := hR1.trans ht.1
      have ht0 : 0 < t := by linarith
      have hv1 := vA_ge ha0 ht0
      have hv2 := vA_le ha0 ht0
      have hv_abs : |vA a t| ≤ 2 := by
        rw [abs_le]
        have h1 : 2 / t ≤ 2 := div_le_self (by norm_num) ht1
        have h2 : 2 / (a * t ^ 3) ≤ 2 / t := by
          rw [div_le_div_iff₀ (by positivity) ht0]
          have ht3 : t ≤ t ^ 3 := by nlinarith [sq_nonneg t]
          nlinarith
        constructor <;> linarith
      have hω := hS.2.2.2.1 t ht.1
      have hω1 : hotδ β / t ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos ht0)]
        nlinarith [sq_nonneg t]
      have htri := abs_add_le (vA a t) (w' t - vA a t)
      rw [add_sub_cancel] at htri
      linarith
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := w) (f' := w') (s := Icc (hotR c₀ β a) x)
      (fun t ht => (hS.1 t ht.1).2.2.1.hasDerivWithinAt)
      (fun t ht => by rw [Real.norm_eq_abs]; exact hdw t ht)
      (convex_Icc _ _) (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hS.2.2.1, abs_of_nonneg (sub_nonneg.mpr hx)] at hmvt
    have htri := abs_add_le (w x - hotwp ν a β lam s) (hotwp ν a β lam s)
    rw [sub_add_cancel] at htri
    linarith

/-- **Complete Lemma `hotv3:construction`** (`paper.txt` lines 1109–1181):
For every fixed `C₀, c₀`, there exists `β₀ > 0` such that for all `β ≥ β₀` and all
`ν ∈ [1/2, 1]`, the canonical hot half-line solution `(f, f', w, w')` on `HotRegSet C₀ c₀ β ν`
satisfies:
1. Full `HotRegionSol` at every parameter point `q ∈ HotRegSet`: equations `hotv3:equations`,
   uniqueness class, `hotv3:temperature`, `hotv3:fuel`, `hotv3:edgeexact`, value bounds in
   `hotv3:edgefuel` and `hotv3:edgetemperature`, and uniqueness in the class;
2. Polynomial growth of `f` and `w` on `[R, ∞)` (no-Gaussian-growth conditions);
3. Global joint `ContDiffOn ℝ 1` in `(a, μ, λ, s)` on `HotRegSet` (and on its open interior
   `HotRegInt`) of `ω` (into `HotW`), `σ` and `ρ` (into `HotS`), `p_+`, `u_+ - √q_+ + ε_+`,
   `H_+`, and pointwise `f(R + y), w(R + y)` for every fixed `y ≥ 0`;
4. At every point `q ∈ HotRegSet` (including boundary points), a local `ContDiffOn ℝ 1` extension
   on an open ball `ball q r` agreeing with the canonical solution on `ball q r ∩ HotRegSet` whose
   Fréchet derivatives satisfy ALL sharp derivative bounds (`hotv3:derivativebounds` for `ω` and
   `σ`, sharp `hotv3:rhoparameter` for `ρ`, `hotv3:edgetemperature`, `hotv3:edgefuel`, and
   `hotv3:centroid`) in every direction `v` (in particular for `∂_a, ∂_μ, ∂_λ, ∂_s`); and at every
   interior point `q ∈ HotRegInt`, these bounds hold directly for the canonical `fderiv ℝ`. -/
theorem hotv3_construction (C₀ c₀ : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ≥ β₀, ∀ ν ∈ Icc (1 / 2 : ℝ) 1,
      -- (1) Existence, equations, estimates, edge identities, uniqueness, and polynomial growth
      (∀ q ∈ HotRegSet C₀ c₀ β ν,
        HotRegionSol ν q.1 q.2.1 c₀ β q.2.2.1 q.2.2.2
          (hotCanF C₀ c₀ β ν q) (hotCanF' C₀ c₀ β ν q)
          (hotCanW C₀ c₀ β ν q) (hotCanW' C₀ c₀ β ν q) ∧
        (∀ x ≥ hotR c₀ β q.1, |hotCanF C₀ c₀ β ν q x| ≤ hotA β q.2.2.1 q.2.2.2 * x) ∧
        (∀ x ≥ hotR c₀ β q.1, |hotCanW C₀ c₀ β ν q x| ≤ |hotwp ν q.1 β q.2.2.1 q.2.2.2| + 3 * x)) ∧
      -- (2) Global joint `ContDiffOn ℝ 1` on `HotRegSet` (fixed `y = x - R` coordinate)
      ContDiffOn ℝ 1 (hotCanPsi C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (hotCanSigma C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (hotCanRho C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (hotCanPPlus C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (hotCanUPlusErr C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      ContDiffOn ℝ 1 (hotCanHPlus C₀ c₀ β ν) (HotRegSet C₀ c₀ β ν) ∧
      (∀ y ≥ (0 : ℝ),
        ContDiffOn ℝ 1 (fun q => hotCanF C₀ c₀ β ν q (hotR c₀ β q.1 + y)) (HotRegSet C₀ c₀ β ν) ∧
        ContDiffOn ℝ 1 (fun q => hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y)) (HotRegSet C₀ c₀ β ν)) ∧
      -- (3) Sharp Fréchet derivative bounds on the open interior `HotRegInt`
      (∀ q ∈ HotRegInt C₀ c₀ β ν, ∀ v : HotParam,
        let H := |v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) ^ 2 *
            |hotOmegaD (fderiv ℝ (hotCanPsi C₀ c₀ β ν) q v) y| ≤
            10 ^ 10 * cutZ β * (Pstar q.1 ^ 2 * hotA β q.2.2.1 q.2.2.2 / q.1) * H) ∧
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) *
            |hotSig (fderiv ℝ (hotCanRho C₀ c₀ β ν) q v) y| ≤
            1000 * Pstar q.1 * H) ∧
        (∀ y ≥ (0 : ℝ), (hotR c₀ β q.1 + y) *
            |hotSig (fderiv ℝ (hotCanSigma C₀ c₀ β ν) q v) y| ≤
            10 ^ 9 * H) ∧
        |fderiv ℝ (hotCanPPlus C₀ c₀ β ν) q v| ≤ 11 * H / Pstar q.1 ∧
        |fderiv ℝ (hotCanUPlusErr C₀ c₀ β ν) q v| ≤ 2 * 10 ^ 9 * H / Pstar q.1 ∧
        |fderiv ℝ (hotCanHPlus C₀ c₀ β ν) q v| ≤
            10 ^ 7 * cutZ β * Pstar q.1 * hotA β q.2.2.1 q.2.2.2 * H) ∧
      -- (4) Boundary-inclusive local `ContDiffOn ℝ 1` extension & sharp derivative bounds at every `q ∈ HotRegSet`
      (∀ q₀ ∈ HotRegSet C₀ c₀ β ν,
        ∃ (r : ℝ)
          (ψ_loc : HotParam → HotW) (σ_loc ρ_loc : HotParam → HotS)
          (p_loc u_loc H_loc : HotParam → ℝ)
          (f_loc w_loc : HotParam → ℝ → ℝ),
          0 < r ∧
          ContDiffOn ℝ 1 ψ_loc (ball q₀ r) ∧
          ContDiffOn ℝ 1 σ_loc (ball q₀ r) ∧
          ContDiffOn ℝ 1 ρ_loc (ball q₀ r) ∧
          ContDiffOn ℝ 1 p_loc (ball q₀ r) ∧
          ContDiffOn ℝ 1 u_loc (ball q₀ r) ∧
          ContDiffOn ℝ 1 H_loc (ball q₀ r) ∧
          (∀ y ≥ (0 : ℝ), ContDiffOn ℝ 1 (fun q => f_loc q y) (ball q₀ r) ∧
            ContDiffOn ℝ 1 (fun q => w_loc q y) (ball q₀ r)) ∧
          (∀ q ∈ ball q₀ r ∩ HotRegSet C₀ c₀ β ν,
            ψ_loc q = hotCanPsi C₀ c₀ β ν q ∧
            σ_loc q = hotCanSigma C₀ c₀ β ν q ∧
            ρ_loc q = hotCanRho C₀ c₀ β ν q ∧
            p_loc q = hotCanPPlus C₀ c₀ β ν q ∧
            u_loc q = hotCanUPlusErr C₀ c₀ β ν q ∧
            H_loc q = hotCanHPlus C₀ c₀ β ν q ∧
            (∀ y ≥ (0 : ℝ), f_loc q y = hotCanF C₀ c₀ β ν q (hotR c₀ β q.1 + y) ∧
              w_loc q y = hotCanW C₀ c₀ β ν q (hotR c₀ β q.1 + y))) ∧
          (∀ v : HotParam,
            let H := |v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|
            (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) ^ 2 * |hotOmegaD (fderiv ℝ ψ_loc q₀ v) y| ≤
                10 ^ 10 * cutZ β * (Pstar q₀.1 ^ 2 * hotA β q₀.2.2.1 q₀.2.2.2 / q₀.1) * H) ∧
            (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ ρ_loc q₀ v) y| ≤
                1000 * Pstar q₀.1 * H) ∧
            (∀ y ≥ (0 : ℝ), (hotR c₀ β q₀.1 + y) * |hotSig (fderiv ℝ σ_loc q₀ v) y| ≤
                10 ^ 9 * H) ∧
            |fderiv ℝ p_loc q₀ v| ≤ 11 * H / Pstar q₀.1 ∧
            |fderiv ℝ u_loc q₀ v| ≤ 2 * 10 ^ 9 * H / Pstar q₀.1 ∧
            |fderiv ℝ H_loc q₀ v| ≤ 10 ^ 7 * cutZ β * Pstar q₀.1 * hotA β q₀.2.2.1 q₀.2.2.2 * H)) := by
  refine ⟨exp (4 * |C₀| + |c₀| + 60000), exp_pos _, fun β _ ν _ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hotCan_contDiffOn C₀ c₀ β ν
  refine ⟨fun q hq => ?_, h1, h2, h3, h4, h5, h6, h7,
    fun q hq v => hotCan_fderiv_bounds_int hq v,
    fun q₀ hq₀ => hotCan_local_C1_with_bounds hq₀⟩
  have hS := hotCanSol_spec hq
  obtain ⟨hpf, hpw⟩ := hotRegionSol_poly_growth hq hS
  exact ⟨hS, hpf, hpw⟩

end ThermoBlowup.ProfileC1
