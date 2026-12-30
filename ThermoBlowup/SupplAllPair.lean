import ThermoBlowup.ActualK10
import Batteries.Tactic.OpenPrivate

/-!
# The all-pair theorems with the amplitude condition for large parameters

`allpairv4_theorem_actual`, `allpairv4_unnormalized_actual`, `modalpairv4_theorem_actual` assume the amplitude `𝒜` to be
positive and `C¹` with bounded logarithmic derivative on the whole line, and fix `J ≥ 1` before the rate `c_*`. In the
paper the condition on `𝒜` is assumed for large `a` only (so that the monomials `P_b^r μ^m a^n` are admissible), the rate
`c_*` does not depend on `J`, and `J > 0` is arbitrary. The proofs give this order: only the threshold depends on `J`.

* `exists_amp_ext`: the extension of an amplitude from `[a₀, ∞)` to the line;
* **`allpairv4_theorem_final`**, **`allpairv4_unnormalized_final`**, **`modalpairv4_theorem_final`**: the three
  theorems with the conditions of the paper.
-/

open Real Complex MeasureTheory Set Filter Topology Metric
open ThermoBlowup.CentralSp ThermoBlowup.Wave2 ThermoBlowup.BurnRows
open scoped ENNReal Classical

namespace ThermoBlowup.Actual

open private allpair_kernels_bundle actual_sources_path_bundle allpairv4_uniform_spaces exists_Pstar_global_ext
  modalpairv4_uniform_spaces from ThermoBlowup.ActualK10

/-- An amplitude on `[a₀, ∞)` with `|𝒜'/𝒜| ≤ C_A` extends to the line with the same bound. -/
lemma exists_amp_ext {𝒜 𝒜' : ℝ → ℝ} {a₀ C_A : ℝ} (h0 : ∀ x, a₀ ≤ x → 0 < 𝒜 x)
    (h1 : ∀ x, a₀ ≤ x → HasDerivWithinAt 𝒜 (𝒜' x) (Ici a₀) x) (h2 : ∀ x, a₀ ≤ x → |𝒜' x / 𝒜 x| ≤ C_A) :
    ∃ B B' : ℝ → ℝ, (∀ x, 0 < B x) ∧ (∀ x, HasDerivAt B (B' x) x) ∧ (∀ x, |B' x / B x| ≤ C_A) ∧
      ∀ x, a₀ ≤ x → B x = 𝒜 x := by
  obtain ⟨c, hc⟩ : ∃ c, c = 𝒜' a₀ / 𝒜 a₀ := ⟨_, rfl⟩
  have hA0 := h0 a₀ le_rfl
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun x => 𝒜 a₀ * Real.exp (c * (x - a₀)) := ⟨_, rfl⟩
  have hEd : ∀ x, HasDerivAt E (E x * c) x := fun x => by
    rw [hE]
    have h3 : HasDerivAt (fun x => c * (x - a₀)) c x := by
      simpa using ((hasDerivAt_id x).sub_const a₀).const_mul c
    exact (h3.exp.const_mul (𝒜 a₀)).congr_deriv (by ring)
  have hE0 : ∀ x, 0 < E x := fun x => by rw [hE]; exact mul_pos hA0 (Real.exp_pos _)
  have hEa : E a₀ = 𝒜 a₀ := by rw [hE]; simp
  classical
  refine ⟨fun x => if a₀ ≤ x then 𝒜 x else E x, fun x => if a₀ ≤ x then 𝒜' x else E x * c, fun x => ?_,
    fun x => ?_, fun x => ?_, fun x hx => ite_eq_left hx⟩
  · by_cases hx : a₀ ≤ x
    · simp only [hx, if_true]; exact h0 x hx
    · simp only [hx, if_false]; exact hE0 x
  · rcases lt_trichotomy x a₀ with hx | hx | hx
    · have h3 : (fun x => if a₀ ≤ x then 𝒜 x else E x) =ᶠ[𝓝 x] E := by
        filter_upwards [gt_mem_nhds hx] with t ht
        exact ite_eq_right (not_le.mpr ht)
      simp only [not_le.mpr hx, if_false]
      exact (hEd x).congr_of_eventuallyEq h3
    · subst hx
      simp only [le_refl, if_true]
      have h3 : HasDerivWithinAt (fun t => if x ≤ t then 𝒜 t else E t) (𝒜' x) (Ici x) x :=
        (h1 x le_rfl).congr (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
      have h4 : HasDerivWithinAt (fun t => if x ≤ t then 𝒜 t else E t) (𝒜' x) (Iic x) x := by
        have h5 : E x * c = 𝒜' x := by rw [hEa, hc]; field_simp
        refine ((hEd x).congr_deriv h5).hasDerivWithinAt.congr (fun t ht => ?_) ?_
        · rcases eq_or_lt_of_le (show t ≤ x from ht) with h6 | h6
          · rw [h6]; simp only [le_refl, if_true]; exact hEa.symm
          · exact ite_eq_right (not_le.mpr h6)
        · simp only [le_refl, if_true]; exact hEa.symm
      have h5 := h3.union h4
      rwa [Ici_union_Iic, hasDerivWithinAt_univ] at h5
    · have h3 : (fun x => if a₀ ≤ x then 𝒜 x else E x) =ᶠ[𝓝 x] 𝒜 := by
        filter_upwards [lt_mem_nhds hx] with t ht
        exact ite_eq_left (le_of_lt ht)
      simp only [hx.le, if_true]
      exact ((h1 x hx.le).hasDerivAt (Ici_mem_nhds hx)).congr_of_eventuallyEq h3
  · by_cases hx : a₀ ≤ x
    · simp only [hx, if_true]; exact h2 x hx
    · simp only [hx, if_false]
      rw [mul_div_cancel_left₀ _ (hE0 x).ne', hc]; exact h2 a₀ le_rfl

/-- Weakening the power of the separated part. -/
lemma far_weaken {X A P J J' b : ℝ} (hP : 1 ≤ P) (hJ : J ≤ J') (hA : 0 ≤ A) (hb : 0 < b) (h : X ≤ A / (P ^ J' * b)) :
    X ≤ A / (P ^ J * b) := by
  have hP0 : 0 < P := by linarith
  refine h.trans (div_le_div_of_nonneg_left hA (by positivity) ?_)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hP hJ) hb.le


section

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 2500000 in
/-- **Theorem `allpairv4:theorem` (paper lines 20632–20763)** in the paper's order of quantifiers: the rate `c_*`, the
constants `N_q` and the power `D_c` are fixed first; for every `J` there is a threshold `a₁` such that for every amplitude
`𝒜` which is positive with `|𝒜'/𝒜| ≤ C_A` on `[a₀, ∞)`, `a₀ ≥ a₁`, the convolution bound and the separated bound hold for
all nine normalized sources, for the reduced and for the full artificial frozen kernel, over every measurable `E ⊆ I`. -/
theorem allpairv4_theorem_final (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ (∀ q, 0 < N_c q) ∧
          -- (A) Unconditional `allpairv4:monomial` admissibility for all `(r, m, n : ℝ)`
          (∀ r m n : ℝ,
            let C_mon : ℝ := (5 / 3) * |r| + (25 / 9) * |m| + (11 / 9) * |n|
            ∃ a_mon : ℝ, 10 ≤ a_mon ∧
              ∀ x ≥ a_mon,
                let A_mon := fun y => Pstar y ^ r * famMu K K' ν (betaOfA K K' ν y) ^ m * y ^ n
                0 < A_mon x ∧ DifferentiableAt ℝ A_mon x ∧ |deriv A_mon x / A_mon x| ≤ C_mon) ∧
          -- (B) All-pair frozen convolution bounds for all 9 actual normalized sources & both kernels
          ∀ J : ℝ, ∃ a₁ : ℝ, 10 ≤ a₁ ∧ ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, a₀ ≤ x → 0 < 𝒜 x) → (∀ x, a₀ ≤ x → HasDerivWithinAt 𝒜 (𝒜' x) (Ici a₀) x) →
            (∀ x, a₀ ≤ x → |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let AllNine (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let OneSrc (g : ℝ → X2Space (famA K K' ν βs)) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • g t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • g t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps * a s ^ q)
              OneSrc (fun t => normVecDFa K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDG K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecFaDot K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDMS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDMA K K' ν N₀ βs (βt t)) ∧
              OneSrc (fun t => normVecDWS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecDWA K K' ν N₀ βs (βt t)) ∧
              OneSrc (fun t => normVecMS K K' ν βs (βt t)) ∧
              OneSrc (fun t => normVecMA K K' ν N₀ βs (βt t))
            2 * a s ≤ Ps ∧
            AllNine (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              AllNine (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, _, _, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let D_c : ℕ := D_k + Nat.ceil d_g
  let N_c : ℕ → ℝ := fun q => (Real.exp C_A + 1) * C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by have := hCk0 q; positivity
  refine ⟨hν1, hν2, c_f / 2, N_c, D_c, by positivity, hNc0, ?_, ?_⟩
  · -- (A) Unconditional `allpairv4:monomial`
    intro r m n
    obtain ⟨a_mon, hamon10, 𝒜_ext, 𝒜_ext', hext_eq, hext_pos, hext_d, hext_bd⟩ :=
      monomial_admissible_actual hF hν1 hν2.le r m n
    refine ⟨a_mon + 1, by linarith, fun x hx => ?_⟩
    have hx_gt : a_mon < x := by linarith
    have hev : (fun y => Pstar y ^ r * famMu K K' ν (betaOfA K K' ν y) ^ m * y ^ n) =ᶠ[𝓝 x] 𝒜_ext := by
      filter_upwards [lt_mem_nhds hx_gt] with y hy; exact (hext_eq y hy.le).symm
    have hd := (hext_d x).congr_of_eventuallyEq hev
    dsimp only
    rw [hd.deriv, ← hext_eq x hx_gt.le]
    exact ⟨hext_pos x, hd.differentiableAt, hext_bd x⟩
  · -- (B) All 9 actual normalized sources & both frozen kernels
    intro J
    obtain ⟨J', hJ'⟩ : ∃ J', J' = max J (1) := ⟨_, rfl⟩
    have hJ1 : 1 ≤ J' := by rw [hJ']; exact le_max_right _ _
    have hJJ : J ≤ J' := by rw [hJ']; exact le_max_left _ _
    obtain ⟨a_ap, haap1, hap_all⟩ :=
      allpairv4_uniform_spaces hp hk hCv hcf0 hCA hdg0 (CP := 1) one_pos hJ1
    let a₁ : ℝ := max (max a_ap a_hi) 10
    refine ⟨a₁, le_max_right _ _, ?_⟩
    intro a₀ ha₀ 𝒜₀ 𝒜₀' h𝒜₀0 h𝒜₀d h𝒜₀b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd₀
    obtain ⟨𝒜, 𝒜', h𝒜0, h𝒜d, h𝒜b, hext⟩ := exists_amp_ext h𝒜₀0 h𝒜₀d h𝒜₀b
    have hh_bd : ∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t) := fun t ht => by
      rw [hext _ (hlow t (hEI ht))]; exact hh_bd₀ t ht
    rw [← hext (a s) (hlow s hs)]
    have ha_ap_le : a_ap ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
    have ha_hi_le : a_hi ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
    have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
    have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
    have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
    set βs := betaOfA K K' ν (a s)
    set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
    set Ps := Pstar (a s)
    obtain ⟨hβs_src, hfas_eq, hfps_eq, _, _⟩ := hbeta_ge (a s) (hlow_src s hs)
    have hβs_k : β_k ≤ βs := by
      have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
      exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
        (ha_hi_le.trans (hlow s hs))))
    obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
    obtain ⟨sDFa, sDG, sFd, sDMS, sDMA, sDWS, sDWA, sMS, sMA, _, _, _, _, _⟩ :=
      hsrc_path hE hEI hcont_a hlow_src s hs
    have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
      rw [one_mul]
      have h1 := (Pstar_bounds hx).1
      have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
      have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
      exact ⟨by nlinarith, le_rfl⟩
    have h1as : 1 ≤ 1 + a s := by linarith [hasrc10.trans (hlow_src s hs)]
    have hpow_le : (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_c := by
      have hd_ceil : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
      rw [Real.rpow_natCast] at hd_ceil
      calc (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_k * (1 + a s) ^ Nat.ceil d_g :=
            mul_le_mul_of_nonneg_left hd_ceil (by positivity)
        _ = (1 + a s) ^ D_c := (pow_add _ _ _).symm
    have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := pow_le_pow_right₀ h1as (Nat.le_add_right _ _)
    have hrun_kernel : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
        AEStronglyMeasurable K_s volume →
        (∀ q : ℕ,
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
        ∀ (g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
          (AEStronglyMeasurable g (volume.restrict E) ∧
           (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) ∧
           (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g)) →
          IntegrableOn (fun t => K_s (s - t) (h t • g t)) E volume ∧
          ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
            IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) E volume ∧
            (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
              N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
            (∫ t in E,
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • g t)‖) ≤
              N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps * a s ^ q) := by
      intro K_s hKs_m hKs_mom g gp ⟨hg_m, hg_n, hg_o⟩
      obtain ⟨hboch, hres⟩ := hap_all a₀ ha_ap_le Pstar hPstar_ok 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI
        a hac hlow hspeed s hs B N_g (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k)
        hB hNg1 (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        h hh_m hh_bd (embG K K' ν βs 6 3 Kout) g gp hg_m hg_n hg_o K_s hKs_m
        (fun q => (hKs_mom q).1) (fun q => (hKs_mom q).2.1) (fun q => (hKs_mom q).2.2.1) (fun q => (hKs_mom q).2.2.2)
      refine ⟨hboch, fun q σ hσ0 hσlt => ?_⟩
      obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
      have hck0 := hCk0 q
      have hAs0 := h𝒜0 (a s)
      have has0' : 0 < a s := by linarith [hasrc10.trans (hlow_src s hs)]
      have hPs0' : 0 < Ps := Pstar_pos has0'
      have hPs1 : 1 ≤ Ps := (hPstar_ok (a s) (by linarith [hasrc10.trans (hlow_src s hs)])).1
      have hden0 : 0 ≤ Ps ^ J * a s ^ q := by positivity
      have hden1 : 0 ≤ Ps * a s ^ q := by positivity
      refine ⟨hi, (far_weaken hPs1 hJJ (by positivity) (by positivity) hfar).trans ?_, hfull.trans ?_⟩
      · refine div_le_div_of_nonneg_right ?_ hden0
        have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
          dsimp only [N_c]
          have he1 : (1 : ℝ) ≤ Real.exp C_A + 1 := by linarith [Real.exp_pos C_A]
          calc C_k q * (1 + a s) ^ D_k * N_g = (1 * C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ ((Real.exp C_A + 1) * C_k q * N_g) * (1 + a s) ^ D_c :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hck0.le) (by linarith))
                  hpow_k (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
      · refine div_le_div_of_nonneg_right ?_ hden1
        have hcoef : Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
            C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
          dsimp only [N_c]
          have h1 : Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g ≤
              Real.exp C_A * C_k q * N_g * (1 + a s) ^ D_c := by
            calc Real.exp C_A * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g
                = (Real.exp C_A * C_k q * N_g) * ((1 + a s) ^ D_k * (1 + a s) ^ d_g) := by ring
              _ ≤ (Real.exp C_A * C_k q * N_g) * (1 + a s) ^ D_c :=
                  mul_le_mul_of_nonneg_left hpow_le (by positivity)
          have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
            calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
              _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
    have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
        a₁ = a₂ → P₁ = P₂ →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
      rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
    have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
        a₁ = a₂ → P₁ = P₂ →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
        (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
         (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
      rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
    rw [hfas_eq, hfps_eq] at h2aP
    refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
    · have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
        let hq := hKord_mom q
        let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
        let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
        ⟨h1.1, h1.2, h2.1, h2.2⟩
      exact ⟨hrun_kernel _ hKord_m hKm _ _ sDFa, hrun_kernel _ hKord_m hKm _ _ sDG,
        hrun_kernel _ hKord_m hKm _ _ sFd, hrun_kernel _ hKord_m hKm _ _ sDMS,
        hrun_kernel _ hKord_m hKm _ _ sDMA, hrun_kernel _ hKord_m hKm _ _ sDWS,
        hrun_kernel _ hKord_m hKm _ _ sDWA, hrun_kernel _ hKord_m hKm _ _ sMS,
        hrun_kernel _ hKord_m hKm _ _ sMA⟩
    · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
      have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
            (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
          Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖KordFull K K' ν βs M ω ϖ τ‖) volume ∧
          (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
            ‖KordFull K K' ν βs M ω ϖ τ‖) ≤
            (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
        let hq := hKF_mom q
        let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
        let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
        ⟨h1.1, h1.2, h2.1, h2.2⟩
      exact ⟨hrun_kernel _ hKF_m hKm _ _ sDFa, hrun_kernel _ hKF_m hKm _ _ sDG,
        hrun_kernel _ hKF_m hKm _ _ sFd, hrun_kernel _ hKF_m hKm _ _ sDMS,
        hrun_kernel _ hKF_m hKm _ _ sDMA, hrun_kernel _ hKF_m hKm _ _ sDWS,
        hrun_kernel _ hKF_m hKm _ _ sDWA, hrun_kernel _ hKF_m hKm _ _ sMS,
        hrun_kernel _ hKF_m hKm _ _ sMA⟩

set_option maxHeartbeats 2500000 in
/-- **Corollary `allpairv4:unnormalized` (paper lines 20765–20794)** in the paper's order of quantifiers. -/
theorem allpairv4_unnormalized_final (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ (∀ q, 0 < N_c q) ∧
          ∀ J : ℝ, ∃ a₁ : ℝ, 10 ≤ a₁ ∧ ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, a₀ ≤ x → 0 < 𝒜 x) → (∀ x, a₀ ≤ x → HasDerivWithinAt 𝒜 (𝒜' x) (Ici a₀) x) →
            (∀ x, a₀ ≤ x → |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let AllRows (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let Row (u : ℝ → X2Space (famA K K' ν βs)) (scale : ℝ) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • u t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q
              -- Row 1: `M_s`, `M_amp` (`1 / √P_s`)
              Row (fun t => srcVecMS K K' ν βs (βt t)) (√Ps)⁻¹ ∧
              Row (fun t => srcVecMA K K' ν N₀ βs (βt t)) (√Ps)⁻¹ ∧
              -- Row 2: `DM_s`, `DM_amp`, `Dφ̇_s`, `Dφ̇_amp` (`1`)
              Row (fun t => srcVecDMS K K' ν βs (βt t)) 1 ∧
              Row (fun t => srcVecDMA K K' ν N₀ βs (βt t)) 1 ∧
              Row (fun t => srcVecDWS K K' ν βs (βt t)) 1 ∧
              Row (fun t => srcVecDWA K K' ν N₀ βs (βt t)) 1 ∧
              -- Row 3: `DF_a`, `DG`, `Ḟ_a` (`P_s`)
              Row (fun t => srcVecDFa K K' ν βs (βt t)) Ps ∧
              Row (fun t => srcVecDG K K' ν βs (βt t)) Ps ∧
              Row (fun t => srcVecFaDot K K' ν βs (βt t)) Ps
            2 * a s ≤ Ps ∧
            AllRows (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              AllRows (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨Pext, Pext', hPext_eq, hPext_pos, hPext_d, hPext_bd⟩ := exists_Pstar_global_ext
  have hPext_cont : Continuous Pext := continuous_iff_continuousAt.mpr fun x => (hPext_d x).continuousAt
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, _, _, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let D_c : ℕ := D_k + Nat.ceil d_g
  let N_c : ℕ → ℝ := fun q => (Real.exp (C_A + 2) + 1) * C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by have := hCk0 q; positivity
  refine ⟨hν1, hν2, c_f / 2, N_c, D_c, by positivity, hNc0, ?_⟩
  intro J
  obtain ⟨J', hJ'⟩ : ∃ J', J' = max J (1) := ⟨_, rfl⟩
  have hJ1 : 1 ≤ J' := by rw [hJ']; exact le_max_right _ _
  have hJJ : J ≤ J' := by rw [hJ']; exact le_max_left _ _
  obtain ⟨a_r1, har1, hr1_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 1 / 2) (by linarith) hdg0 (CP := 1) one_pos (J := J' + 1 / 2) (by linarith)
  obtain ⟨a_r2, har2, hr2_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 1) (by linarith) hdg0 (CP := 1) one_pos (J := J' + 1) (by linarith)
  obtain ⟨a_r3, har3, hr3_all⟩ :=
    allpairv4_uniform_spaces hp hk hCv hcf0 (C_A := C_A + 2) (by linarith) hdg0 (CP := 1) one_pos (J := J' + 2) (by linarith)
  let a₁ : ℝ := max (max (max a_r1 a_r2) (max a_r3 a_hi)) 10
  refine ⟨a₁, le_max_right _ _, ?_⟩
  intro a₀ ha₀ 𝒜₀ 𝒜₀' h𝒜₀0 h𝒜₀d h𝒜₀b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd₀
  obtain ⟨𝒜, 𝒜', h𝒜0, h𝒜d, h𝒜b, hext⟩ := exists_amp_ext h𝒜₀0 h𝒜₀d h𝒜₀b
  have hh_bd : ∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t) := fun t ht => by
    rw [hext _ (hlow t (hEI ht))]; exact hh_bd₀ t ht
  rw [← hext (a s) (hlow s hs)]
  have ha_r1_le : a_r1 ≤ a₀ := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_r2_le : a_r2 ≤ a₀ := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_r3_le : a_r3 ≤ a₀ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha₀
  have ha_hi_le : a_hi ≤ a₀ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ha₀
  have ha10_le : 10 ≤ a₀ := (le_max_right _ _).trans ha₀
  have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
  have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set βs := betaOfA K K' ν (a s)
  set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
  set Ps := Pstar (a s)
  have has10 : 10 ≤ a s := ha10_le.trans (hlow s hs)
  have has0 : 0 < a s := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  obtain ⟨hβs_src, hfas_eq, hfps_eq, _, _⟩ := hbeta_ge (a s) (hlow_src s hs)
  have hβs_k : β_k ≤ βs := by
    have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
    exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
      (ha_hi_le.trans (hlow s hs))))
  obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
  obtain ⟨sDFa, sDG, sFd, sDMS, sDMA, sDWS, sDWA, sMS, sMA, hscale_E, _, _, _, _⟩ :=
    hsrc_path hE hEI hcont_a hlow_src s hs
  have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
    rw [one_mul]
    have h1 := (Pstar_bounds hx).1
    have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
    have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
    exact ⟨by nlinarith, le_rfl⟩
  have h1as : 1 ≤ 1 + a s := by linarith
  have hpow_le : (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_c := by
    have hd_ceil : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
    rw [Real.rpow_natCast] at hd_ceil
    calc (1 + a s) ^ D_k * (1 + a s) ^ d_g ≤ (1 + a s) ^ D_k * (1 + a s) ^ Nat.ceil d_g :=
          mul_le_mul_of_nonneg_left hd_ceil (by positivity)
      _ = (1 + a s) ^ D_c := (pow_add _ _ _).symm
  have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := pow_le_pow_right₀ h1as (Nat.le_add_right _ _)
  -- Generic row runner for `κ ∈ [0, 2]` with `u t = Pstar(a t)^κ • g t`
  have hrun_row : ∀ (κ scale : ℝ) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hscale : Ps ^ κ / Ps = scale)
      (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      (∀ (𝒜κ 𝒜κ' : ℝ → ℝ),
        (∀ x, 0 < 𝒜κ x) → (∀ x, HasDerivAt 𝒜κ (𝒜κ' x) x) → (∀ x, |𝒜κ' x / 𝒜κ x| ≤ C_A + κ) →
        ∀ (hκ : ℝ → ℂ), AEStronglyMeasurable hκ (volume.restrict E) → (∀ t ∈ E, ‖hκ t‖ ≤ B * 𝒜κ (a t)) →
        ∀ (g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
          AEStronglyMeasurable g (volume.restrict E) →
          (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) →
          (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g) →
          IntegrableOn (fun t => K_s (s - t) (hκ t • g t)) E volume ∧
          ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
            IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) E volume ∧
            (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) ≤
              (C_k q * (1 + a s) ^ D_k) * N_g * B * 𝒜κ (a s) / (Ps ^ (J' + κ) * a s ^ q) ∧
            (∫ t in E,
                |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (hκ t • g t)‖) ≤
              (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
                (C_k q * (1 + a s) ^ D_k) * N_g) * B * 𝒜κ (a s) / (Ps * a s ^ q)) →
      ∀ (u g : ℝ → X2Space (famA K K' ν βs)) (gp : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout),
        (∀ t ∈ E, u t = ((Pstar (a t) ^ κ : ℝ) : ℂ) • g t) →
        (AEStronglyMeasurable g (volume.restrict E) ∧
         (∀ t ∈ E, |a t - a s| ≤ 1 → g t = embG K K' ν βs 6 3 Kout (gp t) ∧ ‖gp t‖ ≤ N_g * (1 + a s) ^ d_g) ∧
         (∀ t ∈ E, ‖g t‖ ≤ N_g * (1 + a t) ^ d_g)) →
        IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q := by
    intro κ scale hκ0 hκ2 hscale K_s hKs_m hKs_mom hr_κ u g gp hu_eq ⟨hg_m, hg_n, hg_o⟩
    let 𝒜κ : ℝ → ℝ := fun x => 𝒜 x * Pext x ^ κ
    let 𝒜κ' : ℝ → ℝ := fun x => (𝒜' x / 𝒜 x + κ * (Pext' x / Pext x)) * 𝒜κ x
    have h𝒜κ_pos : ∀ x, 0 < 𝒜κ x := fun x => mul_pos (h𝒜0 x) (Real.rpow_pos_of_pos (hPext_pos x) κ)
    have h𝒜κ_d : ∀ x, HasDerivAt 𝒜κ (𝒜κ' x) x := fun x => by
      have hlog := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).1
      have hexp := hlog.exp
      have heq : (fun y => Real.exp (Real.log (𝒜κ y))) = 𝒜κ := funext fun y => Real.exp_log (h𝒜κ_pos y)
      rw [heq] at hexp
      exact hexp.congr_deriv (by rw [Real.exp_log (h𝒜κ_pos x)]; dsimp only [𝒜κ', 𝒜κ]; ring)
    have h𝒜κ_bd : ∀ x, |𝒜κ' x / 𝒜κ x| ≤ C_A + κ := fun x => by
      dsimp only [𝒜κ']; rw [mul_div_cancel_right₀ _ (h𝒜κ_pos x).ne']
      have h := (log_deriv_rescale (κ := κ) (h𝒜d x) (hPext_d x) (h𝒜0 x) (hPext_pos x) (h𝒜b x) (hPext_bd x)).2
      rwa [mul_one, abs_of_nonneg hκ0] at h
    let hκ_fun : ℝ → ℂ := fun t => ((Pext (a t) ^ κ : ℝ) : ℂ) * h t
    have hκ_meas : AEStronglyMeasurable hκ_fun (volume.restrict E) := by
      have hpc : Continuous (fun x => Pext x ^ κ) := hPext_cont.rpow_const fun x => Or.inl (hPext_pos x).ne'
      exact (((Complex.continuous_ofReal.comp hpc).comp_continuousOn (hcont_a.mono hEI)).aestronglyMeasurable hE).mul hh_m
    have hκ_bd : ∀ t ∈ E, ‖hκ_fun t‖ ≤ B * 𝒜κ (a t) := fun t ht => by
      dsimp only [hκ_fun, 𝒜κ]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hPext_pos (a t)).le κ)]
      linarith [mul_le_mul_of_nonneg_left (hh_bd t ht) (Real.rpow_nonneg (hPext_pos (a t)).le κ)]
    have hvec_eq : ∀ t ∈ E, K_s (s - t) (h t • u t) = K_s (s - t) (hκ_fun t • g t) := fun t ht => by
      rw [hu_eq t ht, smul_smul]; congr 2
      dsimp only [hκ_fun]; rw [hPext_eq (a t) (ha10_le.trans (hlow t (hEI ht))), mul_comm]
    obtain ⟨hboch, hres⟩ := hr_κ 𝒜κ 𝒜κ' h𝒜κ_pos h𝒜κ_d h𝒜κ_bd hκ_fun hκ_meas hκ_bd g gp hg_m hg_n hg_o
    refine ⟨hboch.congr_fun (fun t ht => (hvec_eq t ht).symm) hE, fun q σ hσ0 hσlt => ?_⟩
    obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
    have h𝒜κ_s : 𝒜κ (a s) = 𝒜 (a s) * Ps ^ κ := by dsimp only [𝒜κ, Ps]; rw [hPext_eq (a s) has10]
    have hck0 := hCk0 q
    have hAs0 := h𝒜0 (a s)
    refine ⟨hi.congr_fun (fun t ht => by rw [hvec_eq t ht]) hE, ?_, ?_⟩
    · rw [setIntegral_congr_fun (measurableSet_separated_subset hE hEI hcont_a s) fun t ht => by rw [hvec_eq t ht.1]]
      refine hfar.trans ?_
      rw [h𝒜κ_s]
      have hP_can : Ps ^ κ / Ps ^ (J' + κ) = 1 / Ps ^ J' := by
        rw [Real.rpow_add hPs0]
        field_simp [(Real.rpow_pos_of_pos hPs0 J').ne', (Real.rpow_pos_of_pos hPs0 κ).ne']
      have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have he1 : (1 : ℝ) ≤ Real.exp (C_A + 2) + 1 := by linarith [Real.exp_pos (C_A + 2)]
        calc C_k q * (1 + a s) ^ D_k * N_g = (1 * C_k q * N_g) * (1 + a s) ^ D_k := by ring
          _ ≤ ((Real.exp (C_A + 2) + 1) * C_k q * N_g) * (1 + a s) ^ D_c :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he1 hck0.le) (by linarith))
                hpow_k (by positivity) (by positivity)
      calc (C_k q * (1 + a s) ^ D_k) * N_g * B * (𝒜 (a s) * Ps ^ κ) / (Ps ^ (J' + κ) * a s ^ q)
          = (C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * (Ps ^ κ / Ps ^ (J' + κ)) / a s ^ q := by ring
        _ = (C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) / (Ps ^ J' * a s ^ q) := by rw [hP_can]; ring
        _ ≤ N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J' * a s ^ q) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le) (by positivity)
        _ ≤ N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) :=
            far_weaken (hPstar_ok (a s) (by linarith)).1 hJJ (by have := hNc0 q; positivity) (by positivity) le_rfl
    · rw [setIntegral_congr_fun hE fun t ht => by rw [hvec_eq t ht]]
      refine hfull.trans ?_
      rw [h𝒜κ_s]
      have hscale0 : 0 ≤ scale := by rw [← hscale]; positivity
      have hexp_le : Real.exp (C_A + κ) ≤ Real.exp (C_A + 2) := Real.exp_le_exp.mpr (by linarith)
      have hcoef : Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
          (C_k q * (1 + a s) ^ D_k) * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have h1 : Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g ≤
            Real.exp (C_A + 2) * C_k q * N_g * (1 + a s) ^ D_c := by
          calc Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g
              = (Real.exp (C_A + κ) * C_k q * N_g) * ((1 + a s) ^ D_k * (1 + a s) ^ d_g) := by ring
            _ ≤ (Real.exp (C_A + 2) * C_k q * N_g) * (1 + a s) ^ D_c :=
                mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le hck0.le) (by linarith))
                  hpow_le (by positivity) (by positivity)
        have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
          calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
        linarith
      calc (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * (𝒜 (a s) * Ps ^ κ) / (Ps * a s ^ q)
          = (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * (Ps ^ κ / Ps) / a s ^ q := by ring
        _ = (Real.exp (C_A + κ) * (C_k q * (1 + a s) ^ D_k) * N_g * (1 + a s) ^ d_g +
              C_k q * (1 + a s) ^ D_k * N_g) * B * 𝒜 (a s) * scale / a s ^ q := by rw [hscale]
        _ ≤ N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le) hscale0) (by positivity)
  have hsc1 : Ps ^ ((1 : ℝ) / 2) / Ps = (√Ps)⁻¹ := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : √Ps * √Ps = Ps := Real.mul_self_sqrt hPs0.le
    have hs0 : √Ps ≠ 0 := (Real.sqrt_pos.mpr hPs0).ne'
    calc √Ps / Ps = √Ps / (√Ps * √Ps) := by rw [hsq]
      _ = (√Ps)⁻¹ := by field_simp [hs0]
  have hsc2 : Ps ^ (1 : ℝ) / Ps = 1 := by rw [Real.rpow_one, div_self hPs0.ne']
  have hsc3 : Ps ^ (2 : ℝ) / Ps = Ps := by rw [Real.rpow_two, sq, mul_div_cancel_right₀ _ hPs0.ne']
  have hrun_all9 : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      let Row (u : ℝ → X2Space (famA K K' ν βs)) (scale : ℝ) : Prop :=
        IntegrableOn (fun t => K_s (s - t) (h t • u t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • u t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) * scale / a s ^ q
      Row (fun t => srcVecMS K K' ν βs (βt t)) (√Ps)⁻¹ ∧
      Row (fun t => srcVecMA K K' ν N₀ βs (βt t)) (√Ps)⁻¹ ∧
      Row (fun t => srcVecDMS K K' ν βs (βt t)) 1 ∧
      Row (fun t => srcVecDMA K K' ν N₀ βs (βt t)) 1 ∧
      Row (fun t => srcVecDWS K K' ν βs (βt t)) 1 ∧
      Row (fun t => srcVecDWA K K' ν N₀ βs (βt t)) 1 ∧
      Row (fun t => srcVecDFa K K' ν βs (βt t)) Ps ∧
      Row (fun t => srcVecDG K K' ν βs (βt t)) Ps ∧
      Row (fun t => srcVecFaDot K K' ν βs (βt t)) Ps := by
    intro K_s hKm hKmom
    have hR1 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr1_all a₀ ha_r1_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    have hR2 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr2_all a₀ ha_r2_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    have hR3 := fun 𝒜κ 𝒜κ' h1 h2 h3 hκ h4 h5 g gp h6 h7 h8 =>
      hr3_all a₀ ha_r3_le Pstar hPstar_ok 𝒜κ 𝒜κ' h1 h2 h3 I E hI hE hEI a hac hlow hspeed s hs B N_g
        (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) hB hNg1
        (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
        hκ h4 h5 (embG K K' ν βs 6 3 Kout) g gp h6 h7 h8 K_s hKm
        (fun q => (hKmom q).1) (fun q => (hKmom q).2.1) (fun q => (hKmom q).2.2.1) (fun q => (hKmom q).2.2.2)
    exact ⟨hrun_row (1 / 2) (√Ps)⁻¹ (by norm_num) (by norm_num) hsc1 K_s hKm hKmom hR1 _ _ _
        (fun t ht => by rw [← Real.sqrt_eq_rpow]; exact (hscale_E t ht).1) sMS,
      hrun_row (1 / 2) (√Ps)⁻¹ (by norm_num) (by norm_num) hsc1 K_s hKm hKmom hR1 _ _ _
        (fun t ht => by rw [← Real.sqrt_eq_rpow]; exact (hscale_E t ht).2.1) sMA,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.1) sDMS,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.1) sDMA,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.2.1) sDWS,
      hrun_row 1 1 (by norm_num) (by norm_num) hsc2 K_s hKm hKmom hR2 _ _ _
        (fun t ht => by rw [Real.rpow_one]; exact (hscale_E t ht).2.2.2.2.2.1) sDWA,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.1) sDFa,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.2.1) sDG,
      hrun_row 2 Ps (by norm_num) (by norm_num) hsc3 K_s hKm hKmom hR3 _ _ _
        (fun t ht => by rw [Real.rpow_two]; exact (hscale_E t ht).2.2.2.2.2.2.2.2) sFd⟩
  have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  rw [hfas_eq, hfps_eq] at h2aP
  refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · exact hrun_all9 _ hKord_m fun q =>
      let hq := hKord_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2⟩
  · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
    exact hrun_all9 _ hKF_m fun q =>
      let hq := hKF_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2⟩

set_option maxHeartbeats 2500000 in
/-- **Theorem `modalpairv4:theorem` (paper lines 20810–20900)** in the paper's order of quantifiers. -/
theorem modalpairv4_theorem_final (hF : ColdFamily K K')
    {M c₁ c₂ N₀ p k Cv C_A : ℝ} {ω : ℝ → ℝ}
    (hM0 : 0 < M) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hN₀ : pocketN0 ≤ N₀)
    (hp : 0 < p) (hk : 0 ≤ k) (hCv : 0 < Cv) (hCA : 0 ≤ C_A)
    (hω : Continuous ω) (hωs : ∀ η, 1 ≤ |η| → ω η = 0)
    (hd₀ : ∫ η, ω η * deriv innerTheta η ≠ 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ν : ℝ}, 1 < ν⁻¹ → ν⁻¹ < 1 + ε₀ →
        ∃ (_ : 1 / 2 ≤ ν) (_ : ν < 1),
        ∃ (c_star : ℝ) (N_c : ℕ → ℝ) (D_c : ℕ),
          0 < c_star ∧ (∀ q, 0 < N_c q) ∧
          ∀ J : ℝ, ∃ a₁ : ℝ, 10 ≤ a₁ ∧ ∀ (a₀ : ℝ), a₁ ≤ a₀ →
          ∀ (𝒜 𝒜' : ℝ → ℝ),
            (∀ x, a₀ ≤ x → 0 < 𝒜 x) → (∀ x, a₀ ≤ x → HasDerivWithinAt 𝒜 (𝒜' x) (Ici a₀) x) →
            (∀ x, a₀ ≤ x → |𝒜' x / 𝒜 x| ≤ C_A) →
          ∀ (I E : Set ℝ), I.OrdConnected → MeasurableSet E → E ⊆ I →
          ∀ (a : ℝ → ℝ),
            (∀ u ∈ I, ∀ v ∈ I, AbsolutelyContinuousOnInterval a u v) →
            (∀ t ∈ I, a₀ ≤ a t) →
            (∀ᵐ t, t ∈ I → |deriv a t| ≤ Cv * a t ^ k * Pstar (a t) ^ (-p)) →
          ∀ (s : ℝ), s ∈ I →
          ∀ (B : ℝ), 0 ≤ B →
          ∀ (h : ℝ → ℂ), AEStronglyMeasurable h (volume.restrict E) →
            (∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t)) →
            let βs := betaOfA K K' ν (a s)
            let βt := fun t => betaOfA K K' ν (a t)
            let Ps := Pstar (a s)
            let BothModes (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M) : Prop :=
              let OneMode (diffM : ℝ → X2Space (famA K K' ν βs)) : Prop :=
                IntegrableOn (fun t => K_s (s - t) (h t • diffM t)) E volume ∧
                ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_star →
                  IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) *
                    ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
                  (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
                  (∫ t in E,
                      |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
                    N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ p * a s ^ (q + 1))
              OneMode (fun t => diffMS K K' ν βs (βt t)) ∧
              OneMode (fun t => diffMA K K' ν N₀ βs (βt t))
            2 * a s ≤ Ps ∧
            BothModes (Kord K K' ν βs M ω (famP K K' ν βs)) ∧
            ∀ ϖ : ℝ, 2 * a s ≤ ϖ → c₁ * Ps ≤ ϖ → ϖ ≤ c₂ * Ps →
              BothModes (KordFull K K' ν βs M ω ϖ) := by
  obtain ⟨ε₀, hε₀, hker_all⟩ :=
    allpair_kernels_bundle hF (H := 6) (J_g := 3) hM0 le_rfl (by norm_num) hc₁ hc₁₂ hω hωs hd₀
  refine ⟨ε₀, hε₀, fun {ν} hL1 hL2 => ?_⟩
  obtain ⟨hν1, hν2, hker_Kg⟩ := hker_all hL1 hL2
  obtain ⟨Kout, N_g, d_g, β_src, a_src, hKout0, hNg1, hdg0, hβsrc0, hasrc10, hasrc_eq,
      hmono_a, hleft_inv, hmono_inv, hbeta_ge, hlog_lip, hmu_lip, hsrc_path⟩ :=
    actual_sources_path_bundle hF hν1 hν2 hN₀
  obtain ⟨c_f, C_k, D_k, β_k, hcf0, _, hCk0, hβk0, hker⟩ := hker_Kg hKout0
  let C_b : ℝ := 5 / 9
  let C_μ : ℝ := (25 / 9) * Real.exp (25 / 9)
  have hCb0 : 0 ≤ C_b := by positivity
  have hCμ0 : 0 ≤ C_μ := by positivity
  let β_hi : ℝ := max β_k β_src
  let a_hi : ℝ := famA K K' ν β_hi
  have hasrc_le_ahi : a_src ≤ a_hi := by
    rw [← hasrc_eq]
    exact hmono_a.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr (le_max_right β_k β_src)) (le_max_right β_k β_src)
  let C_vel : ℝ := Cv * (8 * Real.exp (1 / 2)) ^ p * 2 ^ k * (1 : ℝ) ^ p
  have hCvel0 : 0 < C_vel := by positivity
  let D_c : ℕ := D_k + Nat.ceil d_g + Nat.ceil k
  let N_c : ℕ → ℝ := fun q =>
    Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) + C_k q * N_g
  have hNc0 : ∀ q, 0 < N_c q := fun q => by
    have h1 := hCk0 q; have h2 := hCk0 (q + 1); positivity
  refine ⟨hν1, hν2, c_f / 2, N_c, D_c, by positivity, hNc0, ?_⟩
  intro J
  obtain ⟨J', hJ'⟩ : ∃ J', J' = max J (max 1 (p + 1)) := ⟨_, rfl⟩
  have hJ1 : max 1 (p + 1) ≤ J' := by rw [hJ']; exact le_max_right _ _
  have hJJ : J ≤ J' := by rw [hJ']; exact le_max_left _ _
  obtain ⟨a_mp, hamp2, hmp_all⟩ :=
    modalpairv4_uniform_spaces hp hk hCv hcf0 hCA hdg0 (cP := 1) (CP := 1) one_pos one_pos hCb0 hCμ0 hJ1
  let a₁ : ℝ := max (max a_mp a_hi) 10
  refine ⟨a₁, le_max_right _ _, ?_⟩
  intro a₀ ha₀ 𝒜₀ 𝒜₀' h𝒜₀0 h𝒜₀d h𝒜₀b I E hI hE hEI a hac hlow hspeed s hs B hB h hh_m hh_bd₀
  obtain ⟨𝒜, 𝒜', h𝒜0, h𝒜d, h𝒜b, hext⟩ := exists_amp_ext h𝒜₀0 h𝒜₀d h𝒜₀b
  have hh_bd : ∀ t ∈ E, ‖h t‖ ≤ B * 𝒜 (a t) := fun t ht => by
    rw [hext _ (hlow t (hEI ht))]; exact hh_bd₀ t ht
  rw [← hext (a s) (hlow s hs)]
  have ha_mp_le : a_mp ≤ a₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans ha₀
  have ha_hi_le : a_hi ≤ a₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans ha₀
  have ha_src_le : a_src ≤ a₀ := hasrc_le_ahi.trans ha_hi_le
  have hlow_src : ∀ t ∈ I, a_src ≤ a t := fun t ht => ha_src_le.trans (hlow t ht)
  have hcont_a : ContinuousOn a I := continuousOn_of_ac_ordConnected hac
  set βs := betaOfA K K' ν (a s)
  set βt : ℝ → ℝ := fun t => betaOfA K K' ν (a t)
  set Ps := Pstar (a s)
  have has10 : 10 ≤ a s := hasrc10.trans (hlow_src s hs)
  have has0 : 0 < a s := by linarith
  have hPs0 : 0 < Ps := Pstar_pos has0
  obtain ⟨hβs_src, hfas_eq, hfps_eq, hμs0, hμs1⟩ := hbeta_ge (a s) (hlow_src s hs)
  have hβs_k : β_k ≤ βs := by
    have h1 : β_hi = betaOfA K K' ν a_hi := (hleft_inv β_hi (le_max_right _ _)).symm
    exact (le_max_left _ _).trans (h1.trans_le (hmono_inv.monotoneOn hasrc_le_ahi (hlow_src s hs)
      (ha_hi_le.trans (hlow s hs))))
  obtain ⟨_, _, h2aP, hKord_m, hKord_mom, hKordFull_all⟩ := hker βs hβs_k
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hMS_m, hMA_m, hnear_both, hcoarse_both⟩ :=
    hsrc_path hE hEI hcont_a hlow_src s hs
  have hPstar_ok : ∀ x, 1 ≤ x → 1 ≤ Pstar x ∧ 1 * Pstar x ≤ Pstar x ∧ Pstar x ≤ 1 * Pstar x := fun x hx => by
    rw [one_mul]
    have h1 := (Pstar_bounds hx).1
    have h2 : (1 : ℝ) ≤ √x := Real.one_le_sqrt.mpr hx
    have h3 : (1 : ℝ) ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
    exact ⟨by nlinarith, le_rfl, le_rfl⟩
  have h1as : 1 ≤ 1 + a s := by linarith
  have hpow_tot : a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c := by
    have hk_le : a s ^ k ≤ (1 + a s) ^ (Nat.ceil k : ℝ) :=
      (Real.rpow_le_rpow has0.le (by linarith) hk).trans (Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil k))
    have hd_le : (1 + a s) ^ d_g ≤ (1 + a s) ^ (Nat.ceil d_g : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1as (Nat.le_ceil d_g)
    rw [Real.rpow_natCast] at hk_le hd_le
    calc a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k
        ≤ (1 + a s) ^ Nat.ceil k * (1 + a s) ^ Nat.ceil d_g * (1 + a s) ^ D_k :=
          mul_le_mul_of_nonneg_right (mul_le_mul hk_le hd_le (by positivity) (by positivity)) (by positivity)
      _ = (1 + a s) ^ D_c := by dsimp only [D_c]; rw [pow_add, pow_add]; ring
  have hpow_k : (1 + a s) ^ D_k ≤ (1 + a s) ^ D_c :=
    pow_le_pow_right₀ h1as ((Nat.le_add_right D_k _).trans (Nat.le_add_right _ _))
  have hrun_mode : ∀ (K_s : ℝ → X2Space (famA K K' ν βs) →L[ℂ] YSpace (famA K K' ν βs) (famP K K' ν βs) M),
      AEStronglyMeasurable K_s volume →
      (∀ q : ℕ,
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖(K_s τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) * ‖K_s τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q) →
      ∀ (diffM : ℝ → X2Space (famA K K' ν βs)) (dMp Mup : ℝ → GSpace (famA K K' ν βs) (famP K K' ν βs) 6 3 Kout)
        (Hts : ℝ → XSpace (famA K K' ν βs)),
        AEStronglyMeasurable diffM (volume.restrict E) →
        (∀ t ∈ E, |a t - a s| ≤ 1 →
          diffM t =
            ((a t - a s : ℝ) : ℂ) • embG K K' ν βs 6 3 Kout (dMp t) +
            ((famMu K K' ν (βt t) - famMu K K' ν βs : ℝ) : ℂ) • embG K K' ν βs 6 3 Kout (Mup t) +
            burnOp K K' ν βs (Hts t) ∧
          ‖dMp t‖ ≤ N_g * (1 + a s) ^ d_g * Ps ∧
          ‖Mup t‖ ≤ N_g * (1 + a s) ^ d_g * √Ps ∧
          ‖Hts t‖ ≤ N_g * (1 + a s) ^ d_g * |Real.log (βt t) - Real.log βs|) →
        (∀ t ∈ E, ‖diffM t‖ ≤ N_g * (1 + max (a s) (a t)) ^ d_g * Pstar (max (a s) (a t)) ^ 3) →
        IntegrableOn (fun t => K_s (s - t) (h t • diffM t)) E volume ∧
        ∀ (q : ℕ) (σ : ℝ), 0 ≤ σ → σ < c_f / 2 →
          IntegrableOn (fun t => |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) E volume ∧
          (∫ t in E ∩ {t : ℝ | 1 < |a t - a s|},
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ J * a s ^ q) ∧
          (∫ t in E,
              |s - t| ^ q * Real.exp (σ * a s * |s - t|) * ‖K_s (s - t) (h t • diffM t)‖) ≤
            N_c q * (1 + a s) ^ D_c * B * 𝒜 (a s) / (Ps ^ p * a s ^ (q + 1)) := by
    intro K_s hKs_m hKs_mom diffM dMp Mup Hts hdm_m hdm_sp hdm_co
    obtain ⟨hboch, hres⟩ := hmp_all a₀ ha_mp_le Pstar hPstar_ok 𝒜 𝒜' h𝒜0 h𝒜d h𝒜b I E hI hE hEI
      a (fun t => Real.log (βt t)) (fun t => famMu K K' ν (βt t)) hac hlow hspeed s hs
      ⟨hμs0.le, hμs1⟩
      (fun t ht hnear => ⟨hlog_lip (a s) (a t) (hlow_src s hs) (hlow_src t (hEI ht)),
        hmu_lip (a s) (a t) (hlow_src s hs) (hlow_src t (hEI ht)) hnear⟩)
      B N_g (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k) (fun q => C_k q * (1 + a s) ^ D_k)
      hB hNg1 (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity) (fun q => by have := hCk0 q; positivity)
      h hh_m hh_bd (embG K K' ν βs 6 3 Kout) (burnOp K K' ν βs) diffM dMp Mup Hts hdm_m hdm_sp hdm_co
      K_s hKs_m (fun q => (hKs_mom q).1) (fun q => (hKs_mom q).2.1)
      (fun q => (hKs_mom q).2.2.1) (fun q => (hKs_mom q).2.2.2.1)
      (fun q => (hKs_mom q).2.2.2.2.1) (fun q => (hKs_mom q).2.2.2.2.2)
    refine ⟨hboch, fun q σ hσ0 hσlt => ?_⟩
    obtain ⟨hi, hfar, hfull⟩ := hres q σ hσ0 hσlt
    have hck0 := hCk0 q
    have hck1 := hCk0 (q + 1)
    have hAs0 := h𝒜0 (a s)
    refine ⟨hi, (far_weaken (hPstar_ok (a s) (by linarith)).1 hJJ (by positivity) (by positivity) hfar).trans ?_, hfull.trans ?_⟩
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have hterm1 : 0 ≤ Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) := by positivity
        calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
          _ ≤ (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) + C_k q * N_g) * (1 + a s) ^ D_c :=
              mul_le_mul (by linarith) hpow_k (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hcoef : Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
            ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k)) +
          C_k q * (1 + a s) ^ D_k * N_g ≤ N_c q * (1 + a s) ^ D_c := by
        dsimp only [N_c]
        have h1 : Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
              ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k)) ≤
            Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1)) * (1 + a s) ^ D_c := by
          calc Real.exp C_A * C_vel * a s ^ k * N_g * (1 + a s) ^ d_g *
                ((1 + C_μ) * (C_k (q + 1) * (1 + a s) ^ D_k) + C_b * (C_k (q + 1) * (1 + a s) ^ D_k))
              = (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1))) *
                  (a s ^ k * (1 + a s) ^ d_g * (1 + a s) ^ D_k) := by ring
            _ ≤ (Real.exp C_A * C_vel * N_g * ((1 + C_μ + C_b) * C_k (q + 1))) * (1 + a s) ^ D_c :=
                mul_le_mul_of_nonneg_left hpow_tot (by positivity)
        have h2 : C_k q * (1 + a s) ^ D_k * N_g ≤ C_k q * N_g * (1 + a s) ^ D_c := by
          calc C_k q * (1 + a s) ^ D_k * N_g = (C_k q * N_g) * (1 + a s) ^ D_k := by ring
            _ ≤ (C_k q * N_g) * (1 + a s) ^ D_c := mul_le_mul_of_nonneg_left hpow_k (by positivity)
        linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hB) hAs0.le
  have htr_prep : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / (P₁ * a₁ ^ q)) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / (P₂ * a₂ ^ q)) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  have htr_burn : ∀ {a₁ a₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k / a₂ ^ q) := by
    rintro a₁ _ φ q rfl h; exact h
  have htr_ord : ∀ {a₁ a₂ P₁ P₂ : ℝ} {φ : ℝ → ℝ} {q : ℕ},
      a₁ = a₂ → P₁ = P₂ →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₁ * |τ|) * φ τ) ≤ C_k q * (1 + a₁) ^ D_k * P₁ / a₁ ^ q) →
      (Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) volume ∧
       (∫ τ, |τ| ^ q * Real.exp (c_f * a₂ * |τ|) * φ τ) ≤ C_k q * (1 + a₂) ^ D_k * P₂ / a₂ ^ q) := by
    rintro a₁ _ P₁ _ φ q rfl rfl h; exact h
  rw [hfas_eq, hfps_eq] at h2aP
  refine ⟨h2aP, ?_, fun ϖ hϖa hϖ1 hϖ2 => ?_⟩
  · have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(Kord K K' ν βs M ω (famP K K' ν βs) τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖Kord K K' ν βs M ω (famP K K' ν βs) τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
      let hq := hKord_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_burn hfas_eq ⟨hq.2.2.1, hq.2.2.2.1⟩
      let h3 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    exact ⟨hrun_mode _ hKord_m hKm _ _ _ _ hMS_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun t ht => (hcoarse_both t ht).1),
      hrun_mode _ hKord_m hKm _ _ _ _ hMA_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
        (fun t ht => (hcoarse_both t ht).2)⟩
  · obtain ⟨hKF_m, hKF_mom⟩ := hKordFull_all ϖ (by rwa [hfas_eq]) (by rwa [hfps_eq]) (by rwa [hfps_eq])
    have hKm : ∀ q, Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (embG K K' ν βs 6 3 Kout)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / (Ps * a s ^ q) ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (burnOp K K' ν βs)‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖(KordFull K K' ν βs M ω ϖ τ).comp (burnOp K K' ν βs)‖) ≤
          (C_k q * (1 + a s) ^ D_k) / a s ^ q ∧
        Integrable (fun τ => |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖KordFull K K' ν βs M ω ϖ τ‖) volume ∧
        (∫ τ, |τ| ^ q * Real.exp (c_f * a s * |τ|) *
          ‖KordFull K K' ν βs M ω ϖ τ‖) ≤
          (C_k q * (1 + a s) ^ D_k) * Ps / a s ^ q := fun q =>
      let hq := hKF_mom q
      let h1 := htr_prep hfas_eq hfps_eq ⟨hq.1, hq.2.1⟩
      let h2 := htr_burn hfas_eq ⟨hq.2.2.1, hq.2.2.2.1⟩
      let h3 := htr_ord hfas_eq hfps_eq ⟨hq.2.2.2.2.1, hq.2.2.2.2.2⟩
      ⟨h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    exact ⟨hrun_mode _ hKF_m hKm _ _ _ _ hMS_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        (fun t ht => (hcoarse_both t ht).1),
      hrun_mode _ hKF_m hKm _ _ _ _ hMA_m
        (fun t ht hn => let h := hnear_both t ht hn; ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
        (fun t ht => (hcoarse_both t ht).2)⟩

end

end ThermoBlowup.Actual
