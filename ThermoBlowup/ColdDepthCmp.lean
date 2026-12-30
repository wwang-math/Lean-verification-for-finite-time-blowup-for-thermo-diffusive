/-
# The comparison argument of Theorem `coldtrajv5:depth`

* `semilinear_comparison_interval_open`: the semilinear comparison principle on a moving
  interval (`ParabolicComparison.lean`) with the differential hypotheses required only at
  interior times `t₀ < t < t₁` and the endpoints continuous only on `[t₀, t₁]` (the closed
  version is applied on `[t₀, t]`, and the final time is reached by continuity).
* `depth_comparison`: the comparison step of Theorem `coldtrajv5:depth` in abstract form. A
  field `v` on the symmetric moving interval `|x| ≤ ζ(s)` solving
  `v_s = v_xx − a_eff x v_x + εv + Φ(s, x, v)` is bounded by the barrier
  `Z = m(s)(1 + G(ᾱ(s), ζ(s), x))` (`G` the depth barrier), provided `a_eff ≤ ᾱ`, the time
  variation of `Z` and `εZ` are at most `m/2`, the forcing at `±Z` is at most
  `(m/2)(1 + x²/m̄)`, `Φ` is locally Lipschitz in `v`, and `|v| ≤ Z` initially and at the two
  moving endpoints. No trial bound and no continuity argument is needed: the one-sided Lipschitz
  constant of the comparison principle may be arbitrarily large.
-/
import ThermoBlowup.DepthBarrierP
import ThermoBlowup.ParabolicComparison

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-- **Semilinear comparison on a moving interval, interior-time hypotheses.** -/
theorem semilinear_comparison_interval_open {t₀ t₁ L D B : ℝ} {ℓ r : ℝ → ℝ}
    (hℓ : ContinuousOn ℓ (Icc t₀ t₁)) (hr : ContinuousOn r (Icc t₀ t₁))
    {w₁ w₂ d b : ℝ → ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hc₁ : ContinuousOn (Function.uncurry w₁)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1})
    (hc₂ : ContinuousOn (Function.uncurry w₂)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1})
    (h1t : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (fun s => w₁ s x) t)
    (h2t : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (fun s => w₂ s x) t)
    (h1x : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (w₁ t) x)
    (h2x : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (w₂ t) x)
    (h1xx : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (deriv (w₁ t)) x)
    (h2xx : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → DifferentiableAt ℝ (deriv (w₂ t)) x)
    (hdD : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → 0 ≤ d t x ∧ d t x ≤ D)
    (hbB : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → |b t x| ≤ B)
    (hsub : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t →
      deriv (fun s => w₁ s x) t - d t x * deriv (deriv (w₁ t)) x + b t x * deriv (w₁ t) x
        ≤ f t x (w₁ t x))
    (hsup : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t →
      f t x (w₂ t x) ≤
        deriv (fun s => w₂ s x) t - d t x * deriv (deriv (w₂ t)) x + b t x * deriv (w₂ t) x)
    (hlip : ∀ t ∈ Ioo t₀ t₁, ∀ x, ℓ t < x → x < r t → w₂ t x < w₁ t x →
      f t x (w₁ t x) - f t x (w₂ t x) ≤ L * (w₁ t x - w₂ t x))
    (hinit : ∀ x, ℓ t₀ ≤ x → x ≤ r t₀ → w₁ t₀ x ≤ w₂ t₀ x)
    (hleft : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → w₁ t (ℓ t) ≤ w₂ t (ℓ t))
    (hright : ∀ t ∈ Icc t₀ t₁, ℓ t ≤ r t → w₁ t (r t) ≤ w₂ t (r t)) :
    ∀ t ∈ Icc t₀ t₁, ∀ x, ℓ t ≤ x → x ≤ r t → w₁ t x ≤ w₂ t x := by
  -- the times before `t₁`
  have hint : ∀ t ∈ Ico t₀ t₁, ∀ x, ℓ t ≤ x → x ≤ r t → w₁ t x ≤ w₂ t x := by
    intro t ht x hx1 hx2
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h] at hx1 hx2 ⊢
      exact hinit x hx1 hx2
    have h01 : t₀ ≤ t₁ := (h.trans ht.2).le
    -- globally continuous endpoints agreeing with `ℓ`, `r` on `[t₀, t₁]`
    set c : ℝ → ℝ := fun s => max t₀ (min s t₁) with hc
    have hcc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
    have hcm : ∀ s, c s ∈ Icc t₀ t₁ := fun s =>
      ⟨le_max_left _ _, max_le h01 (min_le_right _ _)⟩
    have hce : ∀ s ∈ Icc t₀ t₁, c s = s := fun s hs => by
      simp only [hc]
      rw [min_eq_left hs.2, max_eq_right hs.1]
    have hℓ' : Continuous fun s => ℓ (c s) := hℓ.comp_continuous hcc hcm
    have hr' : Continuous fun s => r (c s) := hr.comp_continuous hcc hcm
    have hsubI : ∀ τ, τ ∈ Icc t₀ t → τ ∈ Icc t₀ t₁ := fun τ hτ => ⟨hτ.1, hτ.2.trans ht.2.le⟩
    have hsubO : ∀ τ, τ ∈ Ioc t₀ t → τ ∈ Ioo t₀ t₁ := fun τ hτ =>
      ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hsubOI : ∀ τ, τ ∈ Ioc t₀ t → τ ∈ Icc t₀ t₁ := fun τ hτ =>
      ⟨hτ.1.le, hτ.2.trans ht.2.le⟩
    have hreg : {p : ℝ × ℝ | p.1 ∈ Icc t₀ t ∧ ℓ (c p.1) ≤ p.2 ∧ p.2 ≤ r (c p.1)} ⊆
        {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} := by
      rintro p ⟨hp1, hp2, hp3⟩
      rw [hce p.1 (hsubI _ hp1)] at hp2 hp3
      exact ⟨hsubI _ hp1, hp2, hp3⟩
    have key := semilinear_comparison_interval (t₀ := t₀) (t₁ := t) (L := L) (D := D) (B := B)
      (ℓ := fun s => ℓ (c s)) (r := fun s => r (c s)) hℓ' hr' (w₁ := w₁) (w₂ := w₂) (d := d)
      (b := b) (f := f) (hc₁.mono hreg) (hc₂.mono hreg)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h1t τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h2t τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h1x τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h2x τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h1xx τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact h2xx τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact hdD τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact hbB τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact hsub τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact hsup τ (hsubO τ hτ) y h1 h2)
      (fun τ hτ y h1 h2 => by
        rw [hce τ (hsubOI τ hτ)] at h1 h2; exact hlip τ (hsubO τ hτ) y h1 h2)
      (fun y h1 h2 => by
        rw [hce t₀ ⟨le_rfl, h01⟩] at h1 h2; exact hinit y h1 h2)
      (fun τ hτ h1 => by
        rw [hce τ (hsubI τ hτ)] at h1 ⊢; exact hleft τ (hsubI τ hτ) h1)
      (fun τ hτ h1 => by
        rw [hce τ (hsubI τ hτ)] at h1 ⊢; exact hright τ (hsubI τ hτ) h1)
    have htc := hce t ⟨ht.1, ht.2.le⟩
    exact key t ⟨ht.1, le_rfl⟩ x (by rw [htc]; exact hx1) (by rw [htc]; exact hx2)
  intro t ht x hx1 hx2
  rcases eq_or_lt_of_le ht.2 with h | h
  swap
  · exact hint t ⟨ht.1, h⟩ x hx1 hx2
  -- the final time
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0] at hx1 hx2 ⊢
    exact hinit x hx1 hx2
  rcases eq_or_lt_of_le hx1 with hl | hl
  · rw [← hl]
    exact hleft t ht (hx1.trans hx2)
  rcases eq_or_lt_of_le hx2 with hrr | hrr
  · rw [hrr]
    exact hright t ht (hx1.trans hx2)
  -- an interior point of the final slice: approach from earlier times
  have hne : (𝓝[Ioo t₀ t] t).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT h0]
    infer_instance
  have hF : 𝓝[Ioo t₀ t] t ≤ 𝓝[Icc t₀ t₁] t :=
    nhdsWithin_mono _ fun s hs => ⟨hs.1.le, hs.2.le.trans ht.2⟩
  have hℓt : Tendsto ℓ (𝓝[Ioo t₀ t] t) (𝓝 (ℓ t)) := (hℓ t ht).mono_left hF
  have hrt : Tendsto r (𝓝[Ioo t₀ t] t) (𝓝 (r t)) := (hr t ht).mono_left hF
  have hev1 : ∀ᶠ s in 𝓝[Ioo t₀ t] t, ℓ s < x := hℓt.eventually (Iio_mem_nhds hl)
  have hev2 : ∀ᶠ s in 𝓝[Ioo t₀ t] t, x < r s := hrt.eventually (Ioi_mem_nhds hrr)
  have hev3 : ∀ᶠ s in 𝓝[Ioo t₀ t] t, s ∈ Ioo t₀ t := self_mem_nhdsWithin
  have hmem : ((t, x) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} :=
    ⟨ht, hx1, hx2⟩
  have hto : Tendsto (fun s : ℝ => ((s, x) : ℝ × ℝ)) (𝓝[Ioo t₀ t] t)
      (𝓝[{p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1}] (t, x)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous fun s : ℝ => ((s, x) : ℝ × ℝ) := by fun_prop
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [hev1, hev2, hev3] with s h1 h2 h3
      exact ⟨⟨h3.1.le, h3.2.le.trans ht.2⟩, h1.le, h2.le⟩
  have hcw : ContinuousWithinAt (fun p : ℝ × ℝ => Function.uncurry w₂ p - Function.uncurry w₁ p)
      {p : ℝ × ℝ | p.1 ∈ Icc t₀ t₁ ∧ ℓ p.1 ≤ p.2 ∧ p.2 ≤ r p.1} (t, x) :=
    (hc₂ (t, x) hmem).sub (hc₁ (t, x) hmem)
  have hlim : Tendsto (fun s : ℝ => w₂ s x - w₁ s x) (𝓝[Ioo t₀ t] t) (𝓝 (w₂ t x - w₁ t x)) :=
    hcw.tendsto.comp hto
  have hge : ∀ᶠ s in 𝓝[Ioo t₀ t] t, 0 ≤ w₂ s x - w₁ s x := by
    filter_upwards [hev1, hev2, hev3] with s h1 h2 h3
    have := hint s ⟨h3.1.le, lt_of_lt_of_le h3.2 ht.2⟩ x h1.le h2.le
    linarith
  have := ge_of_tendsto hlim hge
  linarith

/-! ### The barrier field -/

/-- The barrier field `Z(s, x) = m(s)(1 + G(α(s), ζ(s), x))`. -/
noncomputable def depthZ (m α ζ : ℝ → ℝ) (s x : ℝ) : ℝ :=
  m s * (1 + depthBarrier (α s) (ζ s) x)

lemma depthZ_continuousOn {s₀ s₁ : ℝ} {m α ζ : ℝ → ℝ} (hm : ContinuousOn m (Icc s₀ s₁))
    (hα : ContinuousOn α (Icc s₀ s₁)) (hζ : ContinuousOn ζ (Icc s₀ s₁)) (S : Set (ℝ × ℝ))
    (hS : ∀ p ∈ S, p.1 ∈ Icc s₀ s₁) :
    ContinuousOn (Function.uncurry (depthZ m α ζ)) S := by
  have h1 : ContinuousOn (fun p : ℝ × ℝ => m p.1) S := hm.comp continuousOn_fst hS
  have h2 : ContinuousOn (fun p : ℝ × ℝ => α p.1) S := hα.comp continuousOn_fst hS
  have h3 : ContinuousOn (fun p : ℝ × ℝ => ζ p.1) S := hζ.comp continuousOn_fst hS
  have h4 : ContinuousOn (fun p : ℝ × ℝ => ((α p.1, ζ p.1, p.2) : ℝ × ℝ × ℝ)) S :=
    h2.prodMk (h3.prodMk continuousOn_snd)
  have h5 := continuous_depthBarrier3.comp_continuousOn h4
  simp only [Function.comp_def] at h5
  show ContinuousOn (fun p : ℝ × ℝ => m p.1 * (1 + depthBarrier (α p.1) (ζ p.1) p.2)) S
  exact h1.mul (continuousOn_const.add h5)

lemma depthZ_hasDerivAt_s {m α ζ : ℝ → ℝ} {s m' α' ζ' : ℝ} (hm : HasDerivAt m m' s)
    (hα : HasDerivAt α α' s) (hζ : HasDerivAt ζ ζ' s) (x : ℝ) :
    HasDerivAt (fun σ => depthZ m α ζ σ x)
      (m' * (1 + depthBarrier (α s) (ζ s) x) +
        m s * (α' * (depthPsiA (α s) (ζ s) - depthPsiA (α s) x) + ζ' * depthPhi (α s) (ζ s)))
      s := by
  have h := hm.mul ((depthBarrier_curve_hasDerivAt hα hζ x).const_add 1)
  exact h

lemma depthZ_hasDerivAt_x (m α ζ : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (depthZ m α ζ s) (m s * -(expSq (α s / 2) x * depthInner (α s) x)) x := by
  have h := ((depthBarrier_hasDerivAt (α s) (ζ s) x).const_add 1).const_mul (m s)
  exact h

lemma depthZ_deriv (m α ζ : ℝ → ℝ) (s : ℝ) :
    deriv (depthZ m α ζ s) = fun x => m s * -(expSq (α s / 2) x * depthInner (α s) x) :=
  funext fun x => (depthZ_hasDerivAt_x m α ζ s x).deriv

lemma depthZ_hasDerivAt_xx (m α : ℝ → ℝ) (s x : ℝ) :
    HasDerivAt (fun x => m s * -(expSq (α s / 2) x * depthInner (α s) x))
      (m s * (-(α s * x * expSq (α s / 2) x * depthInner (α s) x) - 1 -
        x ^ 2 * expSq (α s / 2) x)) x :=
  (depthBarrier_deriv2 (α s) x).const_mul (m s)

/-- The supersolution inequality for `Z`, as arithmetic. -/
lemma depth_super_arith {m m' α α' ζ' aeff ε G G0 GA φζ E I x ΦZ : ℝ} (hm : 0 ≤ m)
    (hG : 0 ≤ G) (hG0 : G ≤ G0) (hGA0 : 0 ≤ GA) (hGA : GA ≤ G / 2) (hφζ : 0 ≤ φζ)
    (hxφ : 0 ≤ x * (E * I)) (hα : aeff ≤ α) (hE : 0 ≤ x ^ 2 * E)
    (hsmall : (|m'| + |ε| * m) * (1 + G0) + m * (|α'| / 2 * G0 + |ζ'| * φζ) ≤ m / 2)
    (hΦ : ΦZ ≤ m / 2 * (1 + x ^ 2 * E)) :
    ε * (m * (1 + G)) + ΦZ ≤
      (m' * (1 + G) + m * (α' * GA + ζ' * φζ)) -
          1 * (m * (-(α * x * E * I) - 1 - x ^ 2 * E)) + aeff * x * (m * -(E * I)) := by
  have h1 : -(|m'| * (1 + G0)) ≤ m' * (1 + G) := by
    have a1 : -|m'| ≤ m' := neg_abs_le m'
    have a2 : 0 ≤ |m'| := abs_nonneg m'
    nlinarith
  have h2 : -(m * (|α'| / 2 * G0)) ≤ m * (α' * GA) := by
    have a1 : -|α'| ≤ α' := neg_abs_le α'
    have a2 : 0 ≤ |α'| := abs_nonneg α'
    have a3 : -(|α'| / 2 * G0) ≤ α' * GA := by nlinarith
    nlinarith
  have h3 : -(m * (|ζ'| * φζ)) ≤ m * (ζ' * φζ) := by
    have a1 : -|ζ'| ≤ ζ' := neg_abs_le ζ'
    have a3 : -(|ζ'| * φζ) ≤ ζ' * φζ := by nlinarith
    nlinarith
  have h4 : 0 ≤ m * ((α - aeff) * (x * (E * I))) :=
    mul_nonneg hm (mul_nonneg (by linarith) hxφ)
  have h5 : -(|ε| * m * (1 + G0)) ≤ -(ε * (m * (1 + G))) := by
    have a1 : ε ≤ |ε| := le_abs_self ε
    have a2 : 0 ≤ |ε| := abs_nonneg ε
    have a3 : ε * (m * (1 + G)) ≤ |ε| * (m * (1 + G)) :=
      mul_le_mul_of_nonneg_right a1 (mul_nonneg hm (by linarith))
    have a4 : |ε| * (m * (1 + G)) ≤ |ε| * (m * (1 + G0)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hm) a2
    linarith [mul_assoc |ε| m (1 + G0)]
  have h6 : 0 ≤ m / 2 * (x ^ 2 * E) := mul_nonneg (by linarith) hE
  have key : (m' * (1 + G) + m * (α' * GA + ζ' * φζ)) -
      1 * (m * (-(α * x * E * I) - 1 - x ^ 2 * E)) + aeff * x * (m * -(E * I)) =
      m' * (1 + G) + m * (α' * GA) + m * (ζ' * φζ) + m * (1 + x ^ 2 * E) +
        m * ((α - aeff) * (x * (E * I))) := by ring
  rw [key]
  have e1 : (|m'| + |ε| * m) * (1 + G0) + m * (|α'| / 2 * G0 + |ζ'| * φζ) =
      |m'| * (1 + G0) + |ε| * m * (1 + G0) + m * (|α'| / 2 * G0) + m * (|ζ'| * φζ) := by ring
  have e2 : m / 2 * (1 + x ^ 2 * E) = m / 2 + m / 2 * (x ^ 2 * E) := by ring
  have e3 : m * (1 + x ^ 2 * E) = m + 2 * (m / 2 * (x ^ 2 * E)) := by ring
  linarith

/-- **The comparison step of Theorem `coldtrajv5:depth`.** -/
theorem depth_comparison {s₀ s₁ Ab Eb : ℝ} {α ζ m aeff ε α' ζ' m' : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {Φ : ℝ → ℝ → ℝ → ℝ}
    (hαc : ContinuousOn α (Icc s₀ s₁)) (hζc : ContinuousOn ζ (Icc s₀ s₁))
    (hmc : ContinuousOn m (Icc s₀ s₁))
    (hαd : ∀ s ∈ Ioo s₀ s₁, HasDerivAt α (α' s) s) (hζd : ∀ s ∈ Ioo s₀ s₁, HasDerivAt ζ (ζ' s) s)
    (hmd : ∀ s ∈ Ioo s₀ s₁, HasDerivAt m (m' s) s)
    (hζ0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ ζ s) (hζ1 : ∀ s ∈ Icc s₀ s₁, ζ s ≤ 1)
    (hm0 : ∀ s ∈ Icc s₀ s₁, 0 ≤ m s)
    (haeff : ∀ s ∈ Ioo s₀ s₁, aeff s ≤ α s) (hAb : ∀ s ∈ Ioo s₀ s₁, |aeff s| ≤ Ab)
    (hEb : ∀ s ∈ Ioo s₀ s₁, |ε s| ≤ Eb)
    (hvc : ContinuousOn (Function.uncurry v)
      {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ -ζ p.1 ≤ p.2 ∧ p.2 ≤ ζ p.1})
    (hvt : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → DifferentiableAt ℝ (fun σ => v σ x) s)
    (hvx : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → DifferentiableAt ℝ (v s) x)
    (hvxx : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → DifferentiableAt ℝ (deriv (v s)) x)
    (hpde : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s →
      deriv (fun σ => v σ x) s =
        deriv (deriv (v s)) x - aeff s * x * deriv (v s) x + ε s * v s x + Φ s x (v s x))
    (hsmall : ∀ s ∈ Ioo s₀ s₁,
      (|m' s| + |ε s| * m s) * (1 + depthBarrier (α s) (ζ s) 0) +
        m s * (|α' s| / 2 * depthBarrier (α s) (ζ s) 0 + |ζ' s| * depthPhi (α s) (ζ s)) ≤
        m s / 2)
    (hforce : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s →
      Φ s x (depthZ m α ζ s x) ≤ m s / 2 * (1 + x ^ 2 * expSq (α s / 2) x) ∧
        -Φ s x (-depthZ m α ζ s x) ≤ m s / 2 * (1 + x ^ 2 * expSq (α s / 2) x))
    (hlip : ∀ R : ℝ, ∃ Lip : ℝ, ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → ∀ w₁ w₂ : ℝ,
      |w₁| ≤ R → |w₂| ≤ R → |Φ s x w₁ - Φ s x w₂| ≤ Lip * |w₁ - w₂|)
    (hinit : ∀ x, -ζ s₀ ≤ x → x ≤ ζ s₀ → |v s₀ x| ≤ depthZ m α ζ s₀ x)
    (hbd : ∀ s ∈ Icc s₀ s₁, |v s (ζ s)| ≤ m s ∧ |v s (-ζ s)| ≤ m s) :
    ∀ s ∈ Icc s₀ s₁, ∀ x, -ζ s ≤ x → x ≤ ζ s → |v s x| ≤ depthZ m α ζ s x := by
  set R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁ ∧ -ζ p.1 ≤ p.2 ∧ p.2 ≤ ζ p.1} with hR
  have hZc : ContinuousOn (Function.uncurry (depthZ m α ζ)) R :=
    depthZ_continuousOn hmc hαc hζc R fun p hp => hp.1
  -- the region is compact, so `v` and `Z` are bounded on it
  have hRc : IsCompact R := by
    have hK : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} := isClosed_Icc.preimage continuous_fst
    have hζK : ContinuousOn (fun p : ℝ × ℝ => ζ p.1) {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} :=
      hζc.comp continuousOn_fst fun p hp => hp
    have hc1 : IsClosed {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} ∧ -ζ p.1 ≤ p.2} :=
      hK.isClosed_le hζK.neg continuousOn_snd
    have hc2 : IsClosed {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} ∧ p.2 ≤ ζ p.1} :=
      hK.isClosed_le continuousOn_snd hζK
    have hcl : IsClosed R := by
      have e : R = {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} ∧ -ζ p.1 ≤ p.2} ∩
          {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | p.1 ∈ Icc s₀ s₁} ∧ p.2 ≤ ζ p.1} := by
        ext p
        exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, fun h => ⟨h.1.1, h.1.2, h.2.2⟩⟩
      rw [e]
      exact hc1.inter hc2
    refine IsCompact.of_isClosed_subset ((isCompact_Icc (a := s₀) (b := s₁)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) hcl ?_
    rintro p ⟨hp1, hp2, hp3⟩
    have := hζ1 p.1 hp1
    exact ⟨hp1, by linarith, by linarith⟩
  obtain ⟨Cv, hCv⟩ := hRc.exists_bound_of_continuousOn hvc
  obtain ⟨CZ, hCZ⟩ := hRc.exists_bound_of_continuousOn hZc
  obtain ⟨Lip, hLip⟩ := hlip (max Cv CZ)
  have hmemI : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → ((s, x) : ℝ × ℝ) ∈ R :=
    fun s hs x h1 h2 => ⟨⟨hs.1.le, hs.2.le⟩, h1.le, h2.le⟩
  have hvb : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → |v s x| ≤ max Cv CZ := by
    intro s hs x h1 h2
    have := hCv (s, x) (hmemI s hs x h1 h2)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  have hZb : ∀ s ∈ Ioo s₀ s₁, ∀ x, -ζ s < x → x < ζ s → |depthZ m α ζ s x| ≤ max Cv CZ := by
    intro s hs x h1 h2
    have := hCZ (s, x) (hmemI s hs x h1 h2)
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)
  -- the comparison for `±v`
  have hcmp : ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) → ∀ s ∈ Icc s₀ s₁, ∀ x, -ζ s ≤ x → x ≤ ζ s →
      sgn * v s x ≤ depthZ m α ζ s x := by
    intro sgn hsgn
    have hs2 : sgn * sgn = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
    have hsa : |sgn| = 1 := by rcases hsgn with h | h <;> rw [h] <;> norm_num
    have hsv : ∀ w : ℝ, sgn * w ≤ |w| := fun w => by
      rcases hsgn with h | h <;> rw [h]
      · rw [one_mul]; exact le_abs_self w
      · rw [neg_one_mul]; exact neg_le_abs w
    have hderx : ∀ t, deriv (fun y => sgn * v t y) = fun y => sgn * deriv (v t) y := fun t =>
      funext fun y => deriv_const_mul_field sgn
    refine semilinear_comparison_interval_open (t₀ := s₀) (t₁ := s₁) (L := Eb + Lip) (D := 1)
      (B := Ab) (ℓ := fun s => -ζ s) (r := ζ) hζc.neg hζc (w₁ := fun s x => sgn * v s x)
      (w₂ := depthZ m α ζ) (d := fun _ _ => 1) (b := fun t x => aeff t * x)
      (f := fun t x w => ε t * w + sgn * Φ t x (sgn * w))
      (continuousOn_const.mul hvc) hZc
      (fun t ht x h1 h2 => (hvt t ht x h1 h2).const_mul sgn)
      (fun t ht x _ _ => (depthZ_hasDerivAt_s (hmd t ht) (hαd t ht) (hζd t ht) x).differentiableAt)
      (fun t ht x h1 h2 => (hvx t ht x h1 h2).const_mul sgn)
      (fun t _ x _ _ => (depthZ_hasDerivAt_x m α ζ t x).differentiableAt)
      (fun t ht x h1 h2 => by
        rw [hderx t]; exact (hvxx t ht x h1 h2).const_mul sgn)
      (fun t _ x _ _ => by
        rw [depthZ_deriv]; exact (depthZ_hasDerivAt_xx m α t x).differentiableAt)
      (fun _ _ _ _ _ => ⟨zero_le_one, le_rfl⟩)
      (fun t ht x h1 h2 => by
        have hI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2.le⟩
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hζ1 t hI], by linarith [hζ1 t hI]⟩
        rw [abs_mul]
        calc |aeff t| * |x| ≤ |aeff t| * 1 := mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
          _ ≤ Ab := by rw [mul_one]; exact hAb t ht)
      (fun t ht x h1 h2 => by
        have hp := hpde t ht x h1 h2
        rw [deriv_const_mul_field, hderx t, deriv_const_mul_field]
        beta_reduce
        have e : sgn * (sgn * v t x) = v t x := by rw [← mul_assoc, hs2, one_mul]
        rw [e, hp]
        exact le_of_eq (by ring))
      (fun t ht x h1 h2 => ?_)
      (fun t ht x h1 h2 hlt => ?_)
      (fun x h1 h2 => (hsv _).trans (hinit x h1 h2))
      (fun t ht _ => ?_)
      (fun t ht _ => ?_)
    · -- the supersolution inequality
      have hI : t ∈ Icc s₀ s₁ := ⟨ht.1.le, ht.2.le⟩
      have hζt1 := hζ1 t hI
      have hax : |x| ≤ ζ t := abs_le.mpr ⟨h1.le, h2.le⟩
      have hax0 : 0 ≤ |x| := abs_nonneg x
      rw [(depthZ_hasDerivAt_s (hmd t ht) (hαd t ht) (hζd t ht) x).deriv, depthZ_deriv,
        (depthZ_hasDerivAt_xx m α t x).deriv]
      beta_reduce
      have hG : 0 ≤ depthBarrier (α t) (ζ t) x := by
        rw [← depthBarrier_abs]
        exact (depthBarrier_nonneg hax0 hax).1
      have hG0 : depthBarrier (α t) (ζ t) x ≤ depthBarrier (α t) (ζ t) 0 := by
        rw [← depthBarrier_abs (x := x)]
        exact depthBarrier_le_zero _ hax0
      have hGA0 : 0 ≤ depthPsiA (α t) (ζ t) - depthPsiA (α t) x := by
        rw [← depthPsiA_abs (x := x)]
        exact depthPsiA_sub_nonneg hax0 hax
      have hGA : depthPsiA (α t) (ζ t) - depthPsiA (α t) x ≤ depthBarrier (α t) (ζ t) x / 2 := by
        rw [← depthPsiA_abs (x := x), ← depthBarrier_abs (x := x)]
        exact depthPsiA_sub_le hax0 hax hζt1
      have hφζ : 0 ≤ depthPhi (α t) (ζ t) := depthPhi_nonneg (hζ0 t hI)
      have hxφ : 0 ≤ x * (expSq (α t / 2) x * depthInner (α t) x) := mul_depthPhi_nonneg (α t) x
      have hE : 0 ≤ x ^ 2 * expSq (α t / 2) x := mul_nonneg (sq_nonneg x) (expSq_pos _ _).le
      have hΦ : sgn * Φ t x (sgn * depthZ m α ζ t x) ≤
          m t / 2 * (1 + x ^ 2 * expSq (α t / 2) x) := by
        obtain ⟨f1, f2⟩ := hforce t ht x h1 h2
        rcases hsgn with h | h <;> rw [h]
        · rw [one_mul, one_mul]; exact f1
        · rw [neg_one_mul, neg_one_mul]; exact f2
      exact depth_super_arith (hm0 t hI) hG hG0 hGA0 hGA hφζ hxφ (haeff t ht) hE (hsmall t ht) hΦ
    · -- the one-sided Lipschitz bound
      have hv := hvb t ht x h1 h2
      have hZ := hZb t ht x h1 h2
      have e : sgn * (sgn * v t x) = v t x := by rw [← mul_assoc, hs2, one_mul]
      have hsZ : |sgn * depthZ m α ζ t x| ≤ max Cv CZ := by rw [abs_mul, hsa, one_mul]; exact hZ
      have hL := hLip t ht x h1 h2 (v t x) (sgn * depthZ m α ζ t x) hv hsZ
      have hd : |v t x - sgn * depthZ m α ζ t x| = sgn * v t x - depthZ m α ζ t x := by
        have e2 : v t x - sgn * depthZ m α ζ t x = sgn * (sgn * v t x - depthZ m α ζ t x) := by
          rw [mul_sub, e]
        rw [e2, abs_mul, hsa, one_mul, abs_of_pos (by linarith)]
      rw [hd] at hL
      rw [e]
      have h3 : sgn * (Φ t x (v t x) - Φ t x (sgn * depthZ m α ζ t x)) ≤
          Lip * (sgn * v t x - depthZ m α ζ t x) :=
        (hsv _).trans hL
      have h4 : ε t * (sgn * v t x - depthZ m α ζ t x) ≤
          Eb * (sgn * v t x - depthZ m α ζ t x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hEb t ht)) (by linarith)
      linarith [mul_sub sgn (Φ t x (v t x)) (Φ t x (sgn * depthZ m α ζ t x)),
        mul_sub (ε t) (sgn * v t x) (depthZ m α ζ t x),
        add_mul Eb Lip (sgn * v t x - depthZ m α ζ t x)]
    · -- the left endpoint
      have hz : depthZ m α ζ t (-ζ t) = m t := by
        unfold depthZ
        rw [depthBarrier_neg, (depthBarrier_zero (α t) (ζ t)).1, add_zero, mul_one]
      rw [hz]
      exact (hsv _).trans (hbd t ht).2
    · -- the right endpoint
      have hz : depthZ m α ζ t (ζ t) = m t := by
        unfold depthZ
        rw [(depthBarrier_zero (α t) (ζ t)).1, add_zero, mul_one]
      rw [hz]
      exact (hsv _).trans (hbd t ht).1
  intro s hs x hx1 hx2
  have hp := hcmp 1 (Or.inl rfl) s hs x hx1 hx2
  have hn := hcmp (-1) (Or.inr rfl) s hs x hx1 hx2
  rw [abs_le]
  constructor <;> linarith

end ThermoBlowup
