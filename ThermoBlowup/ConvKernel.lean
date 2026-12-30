import ThermoBlowup.Wave2_K6

/-!
# Convolutions of frozen kernels with sources along a slow path

An abstract form of the argument of Theorem `allpairv4:theorem`: a frozen kernel `K_s(s − t)` is applied to a source
`g(t)` along a path `a(t)` with the speed bound `(allpairv4:speed)`.

* `conv_piece`: a pointwise bound of the integrand by a translate of an integrable kernel;
* **`conv_main`**: a bound of `K_s(s − t)g(t)` for nearby parameters `|a(t) − a(s)| ≤ 1`, which may grow like
  `e^{(c/2)a(s)|s−t|}` and contain a power of `|s − t|`, and an arbitrary bound `B(1 + A)^d e^{DA}`,
  `A = max(a(s), a(t))`, for separated parameters give the convolution estimates with all time weights.
-/

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup.Conv

/-- A pointwise bound of the integrand by a translate of an integrable kernel. -/
lemma conv_piece {S : Set ℝ} (hS : MeasurableSet S) {F κ : ℝ → ℝ} {B c σ a s : ℝ} {q i : ℕ}
    (hFm : AEStronglyMeasurable F (volume.restrict S)) (hF0 : ∀ t ∈ S, 0 ≤ F t) (hB : 0 ≤ B) (hκ0 : ∀ τ, 0 ≤ κ τ)
    (hκi : Integrable (fun τ => |τ| ^ (q + i) * Real.exp (c * a * |τ|) * κ τ))
    (hpt : ∀ t ∈ S, F t ≤ B * (|s - t| ^ i * Real.exp ((c - σ) * a * |s - t|) * κ (s - t))) :
    IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a * |s - t|) * F t) S ∧
      ∫ t in S, |s - t| ^ q * Real.exp (σ * a * |s - t|) * F t ≤
        B * ∫ τ, |τ| ^ (q + i) * Real.exp (c * a * |τ|) * κ τ := by
  have hG : Integrable (fun t => B * (|s - t| ^ (q + i) * Real.exp (c * a * |s - t|) * κ (s - t))) :=
    (hκi.comp_sub_left s).const_mul B
  have hw : AEStronglyMeasurable (fun t : ℝ => |s - t| ^ q * Real.exp (σ * a * |s - t|)) (volume.restrict S) :=
    (by fun_prop : Continuous fun t : ℝ => |s - t| ^ q * Real.exp (σ * a * |s - t|)).aestronglyMeasurable
  have hle : ∀ t ∈ S, |s - t| ^ q * Real.exp (σ * a * |s - t|) * F t ≤
      B * (|s - t| ^ (q + i) * Real.exp (c * a * |s - t|) * κ (s - t)) := fun t ht => by
    have h1 := mul_le_mul_of_nonneg_left (hpt t ht)
      (by positivity : 0 ≤ |s - t| ^ q * Real.exp (σ * a * |s - t|))
    refine h1.trans (le_of_eq ?_)
    have h2 : Real.exp (c * a * |s - t|) = Real.exp (σ * a * |s - t|) * Real.exp ((c - σ) * a * |s - t|) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2, pow_add]; ring
  have hint : IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a * |s - t|) * F t) S := by
    refine Integrable.mono' hG.integrableOn (hw.mul hFm) ((ae_restrict_iff' hS).mpr (ae_of_all _ fun t ht => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hF0 t ht))]
    exact hle t ht
  refine ⟨hint, (setIntegral_mono_on hint hG.integrableOn hS hle).trans ?_⟩
  refine (setIntegral_le_integral hG (ae_of_all _ fun t =>
    mul_nonneg hB (mul_nonneg (by positivity) (hκ0 _)))).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_sub_left_eq_self (fun τ : ℝ => |τ| ^ (q + i) * Real.exp (c * a * |τ|) * κ τ) volume s]

/-- **The convolution estimate along a slow path.** The threshold `a₁` depends on the constants of the path, on the
rate `c`, on the exponents `d, D` of the separated bound and on the power `J` only. -/
theorem conv_main {p k Cv c d D J : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hc : 0 < c) (hd : 0 ≤ d) (hD : 0 < D)
    (hJ : 0 < J) :
    ∃ a₁ : ℝ, 1 ≤ a₁ ∧ ∀ a₀ : ℝ, a₁ ≤ a₀ → ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
      ∀ a : ℝ → ℝ, (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) → (∀ t ∈ I, a₀ ≤ a t) →
      (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) → ∀ s ∈ I,
      ∀ {𝒳 𝒴 : Type*} [NormedAddCommGroup 𝒳] [NormedSpace ℂ 𝒳] [NormedAddCommGroup 𝒴] [NormedSpace ℂ 𝒴]
        (Ks : ℝ → 𝒳 →L[ℂ] 𝒴) (g : ℝ → 𝒳) (κ : ℝ → ℝ) (i : ℕ) (Bn Bf : ℝ), 0 ≤ Bn → 0 ≤ Bf →
        AEStronglyMeasurable Ks volume → AEStronglyMeasurable g (volume.restrict E) → (∀ τ, 0 ≤ κ τ) →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * a s * |τ|) * κ τ)) →
        (∀ q : ℕ, Integrable (fun τ => |τ| ^ q * Real.exp (c * a s * |τ|) * ‖Ks τ‖)) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          ‖Ks (s - t) (g t)‖ ≤ Bn * (|s - t| ^ i * Real.exp (c / 2 * a s * |s - t|) * κ (s - t))) →
        (∀ t ∈ E, 1 < |a t - a s| →
          ‖g t‖ ≤ Bf * (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))) →
        IntegrableOn (fun t => Ks (s - t) (g t)) E ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ c / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) E ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) ≤
            Bf * Pstar (a s) ^ (-J) * ∫ τ, |τ| ^ q * Real.exp (c * a s * |τ|) * ‖Ks τ‖ ∧
          (∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) ≤
            Bn * (∫ τ, |τ| ^ (q + i) * Real.exp (c * a s * |τ|) * κ τ) +
              Bf * Pstar (a s) ^ (-J) * ∫ τ, |τ| ^ q * Real.exp (c * a s * |τ|) * ‖Ks τ‖ := by
  obtain ⟨a₁, ha₁, habs⟩ := Wave2.allpairv4_absorption (CP := 1) hp hk hCv (half_pos hc) hJ hD hd one_pos
  refine ⟨a₁, ha₁, fun a₀ ha₀ I E hI hE hEI a hac hlow hspeed s hs 𝒳 𝒴 _ _ _ _ Ks g κ i Bn Bf hBn hBf hKm hgm hκ0 hκi hKi
    hnear hfar => ?_⟩
  have hab := habs a₀ ha₀ Pstar (fun x hx => ⟨Pstar_pos (by linarith), by rw [one_mul]⟩) I a hI hac hlow hspeed s hs
  have has : 0 < a s := by linarith [hlow s hs]
  have hP0 : 0 < Pstar (a s) := Pstar_pos has
  have hcont := Wave2.continuousOn_of_ac_ordConnected hac
  have hFar : MeasurableSet (E ∩ {t : ℝ | 1 < |a t - a s|}) := Wave2.measurableSet_separated_subset hE hEI hcont s
  have hNear : MeasurableSet (E ∩ {t : ℝ | |a t - a s| ≤ 1}) := by
    have h1 : E ∩ {t : ℝ | |a t - a s| ≤ 1} = E \ (E ∩ {t : ℝ | 1 < |a t - a s|}) := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun h3 => not_lt.mpr (show |a t - a s| ≤ 1 from h2) h3.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, show |a t - a s| ≤ 1 from not_lt.mp fun h3 => h2 ⟨h1, h3⟩⟩
    rw [h1]; exact hE.diff hFar
  have hunion : E = (E ∩ {t : ℝ | |a t - a s| ≤ 1}) ∪ (E ∩ {t : ℝ | 1 < |a t - a s|}) := by
    ext t; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => (le_or_gt _ _).elim (fun h1 => Or.inl ⟨h, h1⟩) fun h1 => Or.inr ⟨h, h1⟩, fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint (E ∩ {t : ℝ | |a t - a s| ≤ 1}) (E ∩ {t : ℝ | 1 < |a t - a s|}) :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt.mpr (show |a t - a s| ≤ 1 from h1.2) h2.2
  have hKs' : AEStronglyMeasurable (fun t => Ks (s - t)) (volume.restrict E) :=
    (hKm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume s)).restrict
  have hvm : AEStronglyMeasurable (fun t => Ks (s - t) (g t)) (volume.restrict E) :=
    (ContinuousLinearMap.id ℂ (𝒳 →L[ℂ] 𝒴)).aestronglyMeasurable_comp₂ hKs' hgm
  have hmain : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ c / 2 →
      (IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖)
          (E ∩ {t : ℝ | |a t - a s| ≤ 1}) ∧
        ∫ t in E ∩ {t : ℝ | |a t - a s| ≤ 1},
          |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ ≤
            Bn * ∫ τ, |τ| ^ (q + i) * Real.exp (c * a s * |τ|) * κ τ) ∧
      (IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖)
          (E ∩ {t : ℝ | 1 < |a t - a s|}) ∧
        ∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
          |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ ≤
            Bf * Pstar (a s) ^ (-J) * ∫ τ, |τ| ^ q * Real.exp (c * a s * |τ|) * ‖Ks τ‖) := by
    intro q σ _ hσ
    have hexp : ∀ t : ℝ, Real.exp (c / 2 * a s * |s - t|) ≤ Real.exp ((c - σ) * a s * |s - t|) := fun t =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) has.le) (abs_nonneg _))
    constructor
    · refine conv_piece hNear (hvm.norm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        (fun t _ => norm_nonneg _) hBn hκ0 (hκi (q + i)) fun t ht => (hnear t ht.1 ht.2).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hexp t) (by positivity)) (hκ0 _)) hBn
    · refine conv_piece (i := 0) hFar (hvm.norm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        (fun t _ => norm_nonneg _) (by positivity) (fun τ => norm_nonneg _) (hKi (q + 0)) fun t ht => ?_
      have h1 := hab t (hEI ht.1) (by rw [abs_sub_comm]; exact ht.2)
      have h2 : (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t)) ≤
          Pstar (a s) ^ (-J) * Real.exp (c / 2 * a s * |s - t|) := by
        have h3 : Real.exp (-(c / 2) * a s * |s - t|) * Real.exp (c / 2 * a s * |s - t|) = 1 := by
          rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
        calc (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))
            = (Real.exp (-(c / 2) * a s * |s - t|) * (1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))) *
                Real.exp (c / 2 * a s * |s - t|) := by
              linear_combination (-(1 + max (a s) (a t)) ^ d * Real.exp (D * max (a s) (a t))) * h3
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      have h4 : ‖g t‖ ≤ Bf * (Pstar (a s) ^ (-J) * Real.exp ((c - σ) * a s * |s - t|)) := by
        refine (hfar t ht.1 ht.2).trans ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (hexp t) (Real.rpow_nonneg hP0.le _))) hBf
      calc ‖Ks (s - t) (g t)‖ ≤ ‖Ks (s - t)‖ * ‖g t‖ := (Ks (s - t)).le_opNorm _
        _ ≤ ‖Ks (s - t)‖ * (Bf * (Pstar (a s) ^ (-J) * Real.exp ((c - σ) * a s * |s - t|))) :=
            mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
        _ = Bf * Pstar (a s) ^ (-J) * (|s - t| ^ 0 * Real.exp ((c - σ) * a s * |s - t|) * ‖Ks (s - t)‖) := by
            rw [pow_zero]; ring
  have hsplit : ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ ≤ c / 2 →
      IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) E := fun q σ h0 h1 => by
    rw [hunion]; exact (hmain q σ h0 h1).1.1.union (hmain q σ h0 h1).2.1
  constructor
  · have h0 := hsplit 0 0 le_rfl (by linarith)
    refine Integrable.mono' h0 hvm (ae_of_all _ fun t => ?_)
    simp
  · intro q σ h0 h1
    refine ⟨hsplit q σ h0 h1, (hmain q σ h0 h1).2.2, ?_⟩
    have h2 : ∫ t in E, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ =
        (∫ t in E ∩ {t : ℝ | |a t - a s| ≤ 1}, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖) +
        ∫ t in E ∩ {t : ℝ | 1 < |a t - a s|}, |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖Ks (s - t) (g t)‖ := by
      conv_lhs => rw [hunion]
      exact setIntegral_union hdisj hFar (hmain q σ h0 h1).1.1 (hmain q σ h0 h1).2.1
    rw [h2]
    exact add_le_add (hmain q σ h0 h1).1.2 (hmain q σ h0 h1).2.2

end ThermoBlowup.Conv
