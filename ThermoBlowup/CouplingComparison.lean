/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# A comparison principle for differences of values (coupling)

For a solution `z` of a scalar parabolic equation `z_s = d z_xx − A(s) x z_x + ε(s) z + G` on a
moving interval `0 ≤ x ≤ ζ(s)`, the two-point function `Z(s, x, y) = z(s, x) − z(s, y)` solves

  `Z_s = d(∂ₓ − ∂_y)²Z − A(x∂ₓ + y∂_y)Z + εZ + G(s, x) − G(s, y)`

on the triangle `0 ≤ y ≤ x ≤ ζ(s)`, because its mixed derivative vanishes. The forcing is a
difference of values of `G`: no derivative of `G` appears. A maximum principle on the moving
triangle (`coupling_comparison`) therefore turns a barrier `Ψ(s, x, y)` that vanishes on the
diagonal into the bound `z(s, x) − z(s, y) ≤ Ψ(s, x, y)`, hence into a bound for `z_x` by
`−Ψ_y` on the diagonal — a gradient estimate from undifferentiated forcing.

The boundary conditions enter through first derivatives only: the Neumann condition at `x = 0`
excludes a touching point on `y = 0` when `Ψ_y < 0` there, and a bound `z_x(s, ζ(s)) ≤ H(s)`
excludes one on `x = ζ(s)` when `Ψₓ > H` there. All derivative hypotheses are at interior times;
the endpoints of the time interval are reached by continuity.
-/
import ThermoBlowup.ParabolicComparison

open Real Set Filter Topology

namespace ThermoBlowup

namespace Coupling

/-! ### One-variable facts -/

/-- If `g` attains at `t₀` its maximum over `[t₀, a)` and `g'(t₀)` exists, then `g'(t₀) ≤ 0`. -/
lemma hasDerivAt_nonpos_of_right_max {g : ℝ → ℝ} {g' a t₀ : ℝ} (hg : HasDerivAt g g' t₀)
    (ha : t₀ < a) (hmax : ∀ t ∈ Ico t₀ a, g t ≤ g t₀) : g' ≤ 0 := by
  have h1 : HasDerivAt (fun t => g (-t)) (-g') (-t₀) := by
    have hneg : HasDerivAt (fun t : ℝ => -t) (-1) (-t₀) := (hasDerivAt_id (-t₀)).neg
    have hg' : HasDerivAt g g' (-(-t₀)) := by rwa [neg_neg]
    have h' := hg'.comp (-t₀) hneg
    rw [mul_neg_one] at h'
    exact h'
  have h2 := hasDerivAt_nonneg_of_left_max (g := fun t => g (-t)) h1 (neg_lt_neg ha)
    (fun t ht => by
      simp only [neg_neg]
      exact hmax (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  linarith

/-- The second derivative test with explicit derivatives. -/
lemma second_deriv_nonpos {χ χ₁ : ℝ → ℝ} {c : ℝ} (hmax : IsLocalMax χ 0)
    (h1 : ∀ᶠ h in 𝓝 (0 : ℝ), HasDerivAt χ (χ₁ h) h) (h2 : HasDerivAt χ₁ c 0) : c ≤ 0 := by
  have hc : ContinuousAt χ 0 := h1.self_of_nhds.continuousAt
  have h := deriv_deriv_nonpos_of_isLocalMax hmax hc
  have e : deriv χ =ᶠ[𝓝 0] χ₁ := h1.mono fun h hh => hh.deriv
  rw [e.deriv_eq, h2.deriv] at h
  exact h

/-! ### The comparison principle for differences of values -/

set_option maxHeartbeats 1600000 in
/-- **Coupling comparison principle on a moving interval.** Let `z` solve
`z_s = d z_xx − A(s) x z_x + ε(s) z + G` on `0 ≤ x ≤ ζ(s)` with `z_x(s, 0) = 0`,
`z_x(s, ζ(s)) ≤ H(s)` and `|G| ≤ G_b`. The difference `Z(s, x, y) = z(s, x) − z(s, y)` solves a
degenerate parabolic equation in the two space variables, whose second-order part is
`d(∂ₓ − ∂_y)²` (the mixed derivative of `Z` vanishes). If a barrier `Ψ(s, x, y)`, nonnegative
on the diagonal, satisfies

  `Ψ_s − d(∂ₓ − ∂_y)²Ψ + A(xΨₓ + yΨ_y) − εΨ ≥ G_b(s, x) + G_b(s, y)`

for `0 < y < x < ζ(s)`, `Ψ_y(s, x, 0) < 0`, `Ψₓ(s, ζ(s), y) > H(s)`, and dominates `Z` at the
initial time, then `z(s, x) − z(s, y) ≤ Ψ(s, x, y)` for `0 ≤ y ≤ x ≤ ζ(s)` at all times. Only
`z_s`, `z_x`, `z_xx` are used, at interior times; no derivative of `G` enters. -/
theorem coupling_comparison {d K s₀ s₁ : ℝ} (hd : 0 ≤ d)
    {ζ A ε H : ℝ → ℝ} {z zs zx zxx Gb : ℝ → ℝ → ℝ} {Ψ Ψs Ψx Ψy Ψhh : ℝ → ℝ → ℝ → ℝ}
    (hζc : ContinuousOn ζ (Icc s₀ s₁)) (hζpos : ∀ s ∈ Icc s₀ s₁, 0 < ζ s)
    (hεK : ∀ s ∈ Ioo s₀ s₁, ε s < K)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2 ∈ Icc 0 (ζ p.1)})
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Icc 0 (ζ s), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s), HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo 0 (ζ s),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x| ≤ Gb s x)
    (hz0 : ∀ s ∈ Ioo s₀ s₁, zx s 0 = 0) (hzζ : ∀ s ∈ Ioo s₀ s₁, zx s (ζ s) ≤ H s)
    (hΨc : ContinuousOn (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2.2 ≤ p.2.1})
    (hΨs : ∀ s ∈ Ioo s₀ s₁, ∀ x y, 0 < y → y < x → x < ζ s →
      HasDerivAt (fun t => Ψ t x y) (Ψs s x y) s)
    (hΨx : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x → HasDerivAt (fun t => Ψ s t y) (Ψx s x y) x)
    (hΨy : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x → HasDerivAt (fun t => Ψ s x t) (Ψy s x y) y)
    (hΨh : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x →
      HasDerivAt (fun h => Ψ s (x + h) (y - h)) (Ψx s x y - Ψy s x y) 0)
    (hΨhh : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x →
      HasDerivAt (fun h => Ψx s (x + h) (y - h) - Ψy s (x + h) (y - h)) (Ψhh s x y) 0)
    (hdiag : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ Ψ s x x)
    (hint : ∀ s ∈ Ioo s₀ s₁, ∀ x y, 0 < y → y < x → x < ζ s →
      Gb s x + Gb s y ≤ Ψs s x y - d * Ψhh s x y + A s * (x * Ψx s x y + y * Ψy s x y)
        - ε s * Ψ s x y)
    (hleft : ∀ s ∈ Ioo s₀ s₁, ∀ x, 0 < x → x ≤ ζ s → Ψy s x 0 < 0)
    (hright : ∀ s ∈ Ioo s₀ s₁, ∀ y, 0 ≤ y → y < ζ s → H s < Ψx s (ζ s) y)
    (hinit : ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ s₀ → z s₀ x - z s₀ y ≤ Ψ s₀ x y) :
    ∀ s ∈ Icc s₀ s₁, ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ s → z s x - z s y ≤ Ψ s x y := by
  intro sF hsF
  have hs₀₁ : s₀ ≤ s₁ := hsF.1.trans hsF.2
  -- the clamped boundary
  set ζc : ℝ → ℝ := fun s => ζ (max s₀ (min s s₁)) with hζc_def
  have hclamp : ∀ s ∈ Icc s₀ s₁, ζc s = ζ s := fun s hs => by
    simp only [hζc_def, min_eq_left hs.2, max_eq_right hs.1]
  have hζcc : Continuous ζc :=
    hζc.comp_continuous (by fun_prop) fun s => ⟨le_max_left _ _, max_le hs₀₁ (min_le_right _ _)⟩
  have hζcpos : ∀ s, 0 < ζc s := fun s =>
    hζpos _ ⟨le_max_left _ _, max_le hs₀₁ (min_le_right _ _)⟩
  -- the core: all times before `s₁`
  have core : ∀ sb ∈ Ico s₀ s₁, ∀ xb yb, 0 ≤ yb → yb ≤ xb → xb ≤ ζ sb →
      z sb xb - z sb yb ≤ Ψ sb xb yb := by
    intro sb hsb xb yb hyb0 hyx hxζ
    by_contra hcon
    push Not at hcon
    obtain ⟨gap, hgap⟩ : ∃ gap, gap = z sb xb - z sb yb - Ψ sb xb yb := ⟨_, rfl⟩
    have hgap0 : 0 < gap := by rw [hgap]; linarith
    obtain ⟨η, hη⟩ : ∃ η, η = gap / (2 * Real.exp (K * (sb - s₀))) := ⟨_, rfl⟩
    have hη0 : 0 < η := by rw [hη]; positivity
    have hηgap : η * Real.exp (K * (sb - s₀)) = gap / 2 := by
      rw [hη]; field_simp
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ, Φ = fun p =>
      z p.1 p.2.1 - z p.1 p.2.2 - Ψ p.1 p.2.1 p.2.2 - η * Real.exp (K * (p.1 - s₀)) := ⟨_, rfl⟩
    have hΦv : ∀ s x y, Φ (s, x, y) = z s x - z s y - Ψ s x y - η * Real.exp (K * (s - s₀)) :=
      fun s x y => by rw [hΦ]
    obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Set (ℝ × ℝ × ℝ), 𝒦 =
      {p | p.1 ∈ Icc s₀ sb ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ ζc p.1} := ⟨_, rfl⟩
    have hKmem : ∀ s x y, ((s, x, y) : ℝ × ℝ × ℝ) ∈ 𝒦 ↔
        s ∈ Icc s₀ sb ∧ 0 ≤ y ∧ y ≤ x ∧ x ≤ ζc s := fun s x y => by rw [h𝒦]; rfl
    have hsbI : ∀ s ∈ Icc s₀ sb, s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1, hs.2.trans hsb.2.le⟩
    -- compactness
    have hKclosed : IsClosed 𝒦 := by
      have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 ∈ Icc s₀ sb} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have h3 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ p.2.1} :=
        isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)
      have h4 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ≤ ζc p.1} :=
        isClosed_le (continuous_fst.comp continuous_snd) (hζcc.comp continuous_fst)
      rw [h𝒦]
      exact h1.inter (h2.inter (h3.inter h4))
    obtain ⟨Zb, hZb⟩ := (isCompact_Icc (a := s₀) (b := sb)).exists_bound_of_continuousOn
      hζcc.continuousOn
    have hKsub : 𝒦 ⊆ Icc s₀ sb ×ˢ (Icc 0 Zb ×ˢ Icc 0 Zb) := by
      rintro ⟨s, x, y⟩ hp
      obtain ⟨hs, hy0, hyx, hxζ⟩ := (hKmem s x y).mp hp
      have hb := hZb s hs
      rw [Real.norm_eq_abs] at hb
      have hxZ : x ≤ Zb := hxζ.trans ((le_abs_self _).trans hb)
      exact ⟨hs, ⟨hy0.trans hyx, hxZ⟩, ⟨hy0, hyx.trans hxZ⟩⟩
    have hKcompact : IsCompact 𝒦 :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hKclosed hKsub
    -- continuity of `Φ`
    have hΦc : ContinuousOn Φ 𝒦 := by
      have hK' : ∀ p ∈ 𝒦, p.1 ∈ Icc s₀ sb ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ ζc p.1 :=
        fun p hp => by rw [h𝒦] at hp; exact hp
      have hz1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => z p.1 p.2.1) 𝒦 :=
        hzc.comp (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ))
          (Continuous.continuousOn (by fun_prop))
          (fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.1.trans (hK' p hp).2.2.1, by
            show p.2.1 ≤ ζ p.1
            rw [← hclamp p.1 (hsbI p.1 (hK' p hp).1)]; exact (hK' p hp).2.2.2⟩)
      have hz2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => z p.1 p.2.2) 𝒦 :=
        hzc.comp (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ))
          (Continuous.continuousOn (by fun_prop))
          (fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.1, by
            show p.2.2 ≤ ζ p.1
            rw [← hclamp p.1 (hsbI p.1 (hK' p hp).1)]
            exact (hK' p hp).2.2.1.trans (hK' p hp).2.2.2⟩)
      have hΨ1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2) 𝒦 :=
        hΨc.mono fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.2.1⟩
      have he : ContinuousOn (fun p : ℝ × ℝ × ℝ => η * Real.exp (K * (p.1 - s₀))) 𝒦 :=
        Continuous.continuousOn (by fun_prop)
      rw [hΦ]
      exact ((hz1.sub hz2).sub hΨ1).sub he
    -- the set where `Φ ≥ 0` and its first time
    have hTclosed : IsClosed (𝒦 ∩ Φ ⁻¹' Ici 0) :=
      hΦc.preimage_isClosed_of_isClosed hKclosed isClosed_Ici
    have hTcompact : IsCompact (𝒦 ∩ Φ ⁻¹' Ici 0) :=
      hKcompact.of_isClosed_subset hTclosed inter_subset_left
    have hsbmem : ((sb, xb, yb) : ℝ × ℝ × ℝ) ∈ 𝒦 ∩ Φ ⁻¹' Ici 0 := by
      refine ⟨(hKmem sb xb yb).mpr ⟨⟨hsb.1, le_rfl⟩, hyb0, hyx, by
        rw [hclamp sb ⟨hsb.1, hsb.2.le⟩]; exact hxζ⟩, ?_⟩
      show 0 ≤ Φ (sb, xb, yb)
      rw [hΦv, hηgap]; linarith
    obtain ⟨p, hpT, hpmin⟩ := hTcompact.exists_isMinOn ⟨_, hsbmem⟩
      (continuous_fst (X := ℝ) (Y := ℝ × ℝ)).continuousOn
    obtain ⟨st, xt, yt⟩ := p
    have hmin : ∀ s x y, ((s, x, y) : ℝ × ℝ × ℝ) ∈ 𝒦 → 0 ≤ Φ (s, x, y) → st ≤ s :=
      fun s x y hK hΦ' => isMinOn_iff.mp hpmin (s, x, y) ⟨hK, hΦ'⟩
    obtain ⟨⟨hst0, hstb⟩, hyt0, hytx, hxtζ⟩ := (hKmem st xt yt).mp hpT.1
    have hΦp : 0 ≤ Φ (st, xt, yt) := hpT.2
    have hstI : st ∈ Icc s₀ s₁ := hsbI st ⟨hst0, hstb⟩
    have hxtζ' : xt ≤ ζ st := by rw [← hclamp st hstI]; exact hxtζ
    have hbefore : ∀ s, s₀ ≤ s → s < st → ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζc s → Φ (s, x, y) < 0 := by
      intro s hs0 hsst x y hy0 hyx hxζ
      by_contra hc
      push Not at hc
      have := hmin s x y ((hKmem s x y).mpr ⟨⟨hs0, hsst.le.trans hstb⟩, hy0, hyx, hxζ⟩) hc
      linarith
    have hst_pos : s₀ < st := by
      rcases hst0.eq_or_lt with h | h
      · exfalso
        have h1 := hinit xt yt hyt0 hytx (by rw [h]; exact hxtζ')
        rw [hΦv, ← h, sub_self, mul_zero, Real.exp_zero, mul_one] at hΦp
        linarith
      · exact h
    have hstoo : st ∈ Ioo s₀ s₁ := ⟨hst_pos, lt_of_le_of_lt hstb hsb.2⟩
    -- the slice at the first time
    have hslice : ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ st → Φ (st, x, y) ≤ 0 := by
      intro x y hy0 hyx hxζ
      by_contra hc
      push Not at hc
      obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ, γ = fun s => (s, min x (ζc s), min y (ζc s)) :=
        ⟨_, rfl⟩
      have hγc : Continuous γ := by
        rw [hγ]
        exact continuous_id.prodMk ((continuous_const.min hζcc).prodMk (continuous_const.min hζcc))
      have hγst : γ st = (st, x, y) := by
        rw [hγ]
        simp only
        rw [min_eq_left (by rw [hclamp st hstI]; exact hxζ),
          min_eq_left (by rw [hclamp st hstI]; exact hyx.trans hxζ)]
      have hγK : ∀ s ∈ Icc s₀ st, γ s ∈ 𝒦 := fun s hs => by
        rw [hγ]
        exact (hKmem _ _ _).mpr ⟨⟨hs.1, hs.2.trans hstb⟩, le_min hy0 (hζcpos s).le,
          min_le_min hyx le_rfl, min_le_right _ _⟩
      have hq : ContinuousWithinAt (fun s => Φ (γ s)) (Icc s₀ st) st :=
        ContinuousWithinAt.comp (hΦc (γ st) (hγK st ⟨hst0, le_rfl⟩)) hγc.continuousWithinAt hγK
      have hpos : 0 < Φ (γ st) := by rw [hγst]; exact hc
      obtain ⟨δ, hδ, hδq⟩ := Metric.continuousWithinAt_iff.mp hq (Φ (γ st)) hpos
      have hs'lt : max ((s₀ + st) / 2) (st - δ / 2) < st := max_lt (by linarith) (by linarith)
      have hs'0 : s₀ ≤ max ((s₀ + st) / 2) (st - δ / 2) :=
        le_trans (by linarith) (le_max_left _ _)
      have hs'd : dist (max ((s₀ + st) / 2) (st - δ / 2)) st < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have := le_max_right ((s₀ + st) / 2) (st - δ / 2)
        linarith
      have h1 := hδq ⟨hs'0, hs'lt.le⟩ hs'd
      rw [Real.dist_eq] at h1
      have h2 : 0 < Φ (γ (max ((s₀ + st) / 2) (st - δ / 2))) := by
        have := (abs_lt.mp h1).1
        linarith
      have h3 := hbefore _ hs'0 hs'lt (min x (ζc (max ((s₀ + st) / 2) (st - δ / 2))))
        (min y (ζc (max ((s₀ + st) / 2) (st - δ / 2)))) (le_min hy0 (hζcpos _).le)
        (min_le_min hyx le_rfl) (min_le_right _ _)
      rw [hγ] at h2
      exact absurd h2 (not_lt.mpr h3.le)
    have hΦval : z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀)) = 0 := by
      rw [← hΦv]; exact le_antisymm (hslice xt yt hyt0 hytx hxtζ') hΦp
    have hsl : ∀ x y, 0 ≤ y → y ≤ x → x ≤ ζ st →
        z st x - z st y - Ψ st x y - η * Real.exp (K * (st - s₀)) ≤ 0 := fun x y h1 h2 h3 => by
      rw [← hΦv]; exact hslice x y h1 h2 h3
    have heκ := Real.exp_pos (K * (st - s₀))
    -- the four positions of the touching point
    rcases hytx.eq_or_lt with hdg | hlt
    · -- on the diagonal
      rw [hdg, sub_self] at hΦval
      have := hdiag st hstI xt
      nlinarith [mul_pos hη0 heκ]
    rcases hxtζ'.eq_or_lt with hrt | hxlt
    · -- on the right boundary
      have hgd : HasDerivAt
          (fun x => z st x - z st yt - Ψ st x yt - η * Real.exp (K * (st - s₀)))
          (zx st xt - Ψx st xt yt) xt :=
        (((hzx st hstoo xt ⟨hyt0.trans hytx, hxtζ'⟩).sub_const _).sub
          (hΨx st hstoo xt yt hlt)).sub_const _
      have h0 := hasDerivAt_nonneg_of_left_max hgd hlt (fun t ht => by
        have := hsl t yt hyt0 ht.1.le (ht.2.trans hxtζ')
        show z st t - z st yt - Ψ st t yt - η * Real.exp (K * (st - s₀))
          ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
        linarith)
      have h1 := hzζ st hstoo
      have h2 := hright st hstoo yt hyt0 (by rw [← hrt]; exact hlt)
      rw [← hrt] at h1 h2
      linarith
    rcases hyt0.eq_or_lt with hy0' | hypos
    · -- on the left boundary
      subst hy0'
      have hgd : HasDerivAt
          (fun y => z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀)))
          (-zx st 0 - Ψy st xt 0) 0 :=
        (((hzx st hstoo 0 ⟨le_rfl, (hζpos st hstI).le⟩).const_sub _).sub
          (hΨy st hstoo xt 0 hlt)).sub_const _
      have h0 := hasDerivAt_nonpos_of_right_max hgd hlt (fun t ht => by
        have := hsl xt t ht.1 ht.2.le hxtζ'
        show z st xt - z st t - Ψ st xt t - η * Real.exp (K * (st - s₀))
          ≤ z st xt - z st 0 - Ψ st xt 0 - η * Real.exp (K * (st - s₀))
        linarith)
      have h1 := hz0 st hstoo
      have h2 := hleft st hstoo xt hlt hxtζ'
      rw [h1] at h0
      linarith
    · -- in the interior
      have hxtpos : 0 < xt := hypos.trans hlt
      -- the time derivative
      have hζlt : ∀ᶠ t in 𝓝 st, xt < ζc t :=
        hζcc.continuousAt.eventually (lt_mem_nhds (by rw [hclamp st hstI]; exact hxlt))
      obtain ⟨δ, hδ, hδζ⟩ := Metric.eventually_nhds_iff.mp hζlt
      have hTd : HasDerivAt
          (fun s => z s xt - z s yt - Ψ s xt yt - η * Real.exp (K * (s - s₀)))
          (zs st xt - zs st yt - Ψs st xt yt - η * (Real.exp (K * (st - s₀)) * K)) st := by
        have he : HasDerivAt (fun s : ℝ => η * Real.exp (K * (s - s₀)))
            (η * (Real.exp (K * (st - s₀)) * K)) st := by
          have h1 : HasDerivAt (fun s : ℝ => K * (s - s₀)) K st := by
            simpa using ((hasDerivAt_id st).sub_const s₀).const_mul K
          exact (h1.exp).const_mul η
        exact (((hzs st hstoo xt ⟨hxtpos.le, hxtζ'⟩).sub
          (hzs st hstoo yt ⟨hypos.le, hlt.le.trans hxtζ'⟩)).sub
          (hΨs st hstoo xt yt hypos hlt hxlt)).sub he
      have hT0 := hasDerivAt_nonneg_of_left_max hTd
        (show max s₀ (st - δ) < st from max_lt hst_pos (by linarith)) (fun t ht => by
          show z t xt - z t yt - Ψ t xt yt - η * Real.exp (K * (t - s₀))
            ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
          rcases ht.2.eq_or_lt with h | h
          · rw [h]
          · have hd' : dist t st < δ := by
              rw [Real.dist_eq, abs_of_neg (by linarith)]
              have := le_max_right s₀ (st - δ)
              linarith [ht.1]
            have := hbefore t ((le_max_left _ _).trans ht.1.le) h xt yt hypos.le hlt.le
              (hδζ hd').le
            rw [hΦv] at this
            linarith)
      -- the space derivatives vanish
      have hfx_d : HasDerivAt
          (fun x => z st x - z st yt - Ψ st x yt - η * Real.exp (K * (st - s₀)))
          (zx st xt - Ψx st xt yt) xt :=
        (((hzx st hstoo xt ⟨hxtpos.le, hxtζ'⟩).sub_const _).sub
          (hΨx st hstoo xt yt hlt)).sub_const _
      have hfx_max : IsLocalMax
          (fun x => z st x - z st yt - Ψ st x yt - η * Real.exp (K * (st - s₀))) xt := by
        filter_upwards [Ioo_mem_nhds hlt hxlt] with x hx
        have := hsl x yt hypos.le hx.1.le hx.2.le
        show z st x - z st yt - Ψ st x yt - η * Real.exp (K * (st - s₀))
          ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
        linarith
      have ex : zx st xt - Ψx st xt yt = 0 := hfx_max.hasDerivAt_eq_zero hfx_d
      have hfy_d : HasDerivAt
          (fun y => z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀)))
          (-zx st yt - Ψy st xt yt) yt :=
        (((hzx st hstoo yt ⟨hypos.le, hlt.le.trans hxtζ'⟩).const_sub _).sub
          (hΨy st hstoo xt yt hlt)).sub_const _
      have hfy_max : IsLocalMax
          (fun y => z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀))) yt := by
        filter_upwards [Ioo_mem_nhds hypos hlt] with y hy
        have := hsl xt y hy.1.le hy.2.le hxtζ'
        show z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀))
          ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
        linarith
      have ey : -zx st yt - Ψy st xt yt = 0 := hfy_max.hasDerivAt_eq_zero hfy_d
      -- the second derivative along `(1, −1)`
      obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ yt ∧ r ≤ ζ st - xt ∧
          r ≤ (xt - yt) / 2 :=
        ⟨min (min yt (ζ st - xt)) ((xt - yt) / 2),
          lt_min (lt_min hypos (by linarith)) (by linarith),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
          min_le_right _ _⟩
      have hball : ∀ h ∈ Ioo (-r) r, 0 < yt - h ∧ yt - h < xt + h ∧ xt + h < ζ st := fun h hh =>
        ⟨by linarith [hh.2], by linarith [hh.1], by linarith [hh.2]⟩
      have hχmax : IsLocalMax (fun h => z st (xt + h) - z st (yt - h) - Ψ st (xt + h) (yt - h)
          - η * Real.exp (K * (st - s₀))) 0 := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with h hh
        obtain ⟨b1, b2, b3⟩ := hball h hh
        have := hsl (xt + h) (yt - h) b1.le b2.le b3.le
        show z st (xt + h) - z st (yt - h) - Ψ st (xt + h) (yt - h)
            - η * Real.exp (K * (st - s₀))
          ≤ z st (xt + 0) - z st (yt - 0) - Ψ st (xt + 0) (yt - 0)
            - η * Real.exp (K * (st - s₀))
        rw [add_zero, sub_zero]
        linarith
      have hχ1 : ∀ᶠ h in 𝓝 (0 : ℝ), HasDerivAt
          (fun h => z st (xt + h) - z st (yt - h) - Ψ st (xt + h) (yt - h)
            - η * Real.exp (K * (st - s₀)))
          (zx st (xt + h) + zx st (yt - h)
            - (Ψx st (xt + h) (yt - h) - Ψy st (xt + h) (yt - h))) h := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hr) hr] with h hh
        obtain ⟨b1, b2, b3⟩ := hball h hh
        have d1 : HasDerivAt (fun h => z st (xt + h)) (zx st (xt + h)) h := by
          have h' := (hzx st hstoo (xt + h) ⟨by linarith, b3.le⟩).comp h
            ((hasDerivAt_id h).const_add xt)
          rw [mul_one] at h'
          exact h'
        have d2 : HasDerivAt (fun h => z st (yt - h)) (-zx st (yt - h)) h := by
          have h' := (hzx st hstoo (yt - h) ⟨b1.le, by linarith⟩).comp h
            ((hasDerivAt_id h).const_sub yt)
          rw [mul_neg_one] at h'
          exact h'
        have d3 : HasDerivAt (fun h' => Ψ st (xt + h') (yt - h'))
            (Ψx st (xt + h) (yt - h) - Ψy st (xt + h) (yt - h)) h := by
          have hF := hΨh st hstoo (xt + h) (yt - h) b2
          have hF' := HasDerivAt.comp_sub_const h h
            (f := fun u => Ψ st (xt + h + u) (yt - h - u))
            (f' := Ψx st (xt + h) (yt - h) - Ψy st (xt + h) (yt - h)) (by simpa using hF)
          have e : (fun h' : ℝ => Ψ st (xt + h + (h' - h)) (yt - h - (h' - h)))
              = fun h' => Ψ st (xt + h') (yt - h') := by
            funext h'
            rw [show xt + h + (h' - h) = xt + h' by ring, show yt - h - (h' - h) = yt - h' by ring]
          rw [e] at hF'
          exact hF'
        have := ((d1.sub d2).sub d3).sub_const (η * Real.exp (K * (st - s₀)))
        convert this using 1
        ring
      have hχ2 : HasDerivAt (fun h => zx st (xt + h) + zx st (yt - h)
          - (Ψx st (xt + h) (yt - h) - Ψy st (xt + h) (yt - h)))
          (zxx st xt - zxx st yt - Ψhh st xt yt) 0 := by
        have d1 : HasDerivAt (fun h => zx st (xt + h)) (zxx st xt) 0 := by
          have h0 : HasDerivAt (zx st) (zxx st xt) (xt + 0) := by
            rw [add_zero]; exact hzxx st hstoo xt ⟨hxtpos, hxlt⟩
          have h' := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_add xt)
          rw [mul_one] at h'
          exact h'
        have d2 : HasDerivAt (fun h => zx st (yt - h)) (-zxx st yt) 0 := by
          have h0 : HasDerivAt (zx st) (zxx st yt) (yt - 0) := by
            rw [sub_zero]; exact hzxx st hstoo yt ⟨hypos, hlt.trans hxlt⟩
          have h' := h0.comp 0 ((hasDerivAt_id (0 : ℝ)).const_sub yt)
          rw [mul_neg_one] at h'
          exact h'
        have := (d1.add d2).sub (hΨhh st hstoo xt yt hlt)
        convert this using 1
      have hc := second_deriv_nonpos hχmax hχ1 hχ2
      -- the contradiction
      have hGx := (abs_le.mp (hG st hstoo xt ⟨hxtpos, hxlt⟩)).2
      have hGy := (abs_le.mp (hG st hstoo yt ⟨hypos, hlt.trans hxlt⟩)).1
      have hI := hint st hstoo xt yt hypos hlt hxlt
      have e1 : zx st xt = Ψx st xt yt := by linarith
      have e2 : zx st yt = -Ψy st xt yt := by linarith
      rw [e1] at hGx
      rw [e2] at hGy
      have hpos : 0 < η * Real.exp (K * (st - s₀)) * (K - ε st) :=
        mul_pos (mul_pos hη0 heκ) (sub_pos.mpr (hεK st hstoo))
      have hd4 := mul_le_mul_of_nonneg_left hc hd
      have e3 : ε st * z st xt - ε st * z st yt
          = ε st * Ψ st xt yt + ε st * (η * Real.exp (K * (st - s₀))) := by
        have : z st xt - z st yt = Ψ st xt yt + η * Real.exp (K * (st - s₀)) := by linarith
        rw [← mul_sub, this, mul_add]
      nlinarith [hGx, hGy, hI, hT0, hd4, e3, hpos]
  -- the final time
  intro x y hy0 hyx hxζ
  rcases hsF.2.eq_or_lt with hlast | hlt
  swap
  · exact core sF ⟨hsF.1, hlt⟩ x y hy0 hyx hxζ
  rcases hs₀₁.eq_or_lt with heq | hlt01
  · have : sF = s₀ := by rw [hlast, heq]
    rw [this] at hxζ ⊢
    exact hinit x y hy0 hyx hxζ
  rw [hlast] at hxζ ⊢
  by_contra hcon
  push Not at hcon
  have hmap1 : ContinuousWithinAt (fun s => z s (min x (ζc s))) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => z p.1 p.2)
      (f := fun s => ((s, min x (ζc s)) : ℝ × ℝ))
      (hzc _ ⟨⟨hs₀₁, le_rfl⟩, le_min (hy0.trans hyx) (hζcpos s₁).le, by
        rw [← hclamp s₁ ⟨hs₀₁, le_rfl⟩]; exact min_le_right _ _⟩)
      (continuous_id.prodMk (continuous_const.min hζcc)).continuousWithinAt
      (fun s hs => ⟨hs, le_min (hy0.trans hyx) (hζcpos s).le, by
        rw [← hclamp s hs]; exact min_le_right _ _⟩)
  have hmap2 : ContinuousWithinAt (fun s => z s (min y (ζc s))) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => z p.1 p.2)
      (f := fun s => ((s, min y (ζc s)) : ℝ × ℝ))
      (hzc _ ⟨⟨hs₀₁, le_rfl⟩, le_min hy0 (hζcpos s₁).le, by
        rw [← hclamp s₁ ⟨hs₀₁, le_rfl⟩]; exact min_le_right _ _⟩)
      (continuous_id.prodMk (continuous_const.min hζcc)).continuousWithinAt
      (fun s hs => ⟨hs, le_min hy0 (hζcpos s).le, by
        rw [← hclamp s hs]; exact min_le_right _ _⟩)
  have hmap3 : ContinuousWithinAt (fun s => Ψ s (min x (ζc s)) (min y (ζc s))) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2)
      (f := fun s => ((s, min x (ζc s), min y (ζc s)) : ℝ × ℝ × ℝ))
      (hΨc _ ⟨⟨hs₀₁, le_rfl⟩, min_le_min hyx le_rfl⟩)
      (continuous_id.prodMk ((continuous_const.min hζcc).prodMk
        (continuous_const.min hζcc))).continuousWithinAt
      (fun s hs => ⟨hs, min_le_min hyx le_rfl⟩)
  have hq := (hmap3.sub (hmap1.sub hmap2))
  have ex1 : min x (ζc s₁) = x := min_eq_left (by rw [hclamp s₁ ⟨hs₀₁, le_rfl⟩]; exact hxζ)
  have ey1 : min y (ζc s₁) = y :=
    min_eq_left (by rw [hclamp s₁ ⟨hs₀₁, le_rfl⟩]; exact hyx.trans hxζ)
  have hneg : Ψ s₁ x y - (z s₁ x - z s₁ y) < 0 := by linarith
  obtain ⟨δ, hδ, hδq⟩ := Metric.continuousWithinAt_iff.mp hq (-(Ψ s₁ x y - (z s₁ x - z s₁ y)))
    (by linarith)
  have hs'lt : max ((s₀ + s₁) / 2) (s₁ - δ / 2) < s₁ := max_lt (by linarith) (by linarith)
  have hs'0 : s₀ ≤ max ((s₀ + s₁) / 2) (s₁ - δ / 2) := le_trans (by linarith) (le_max_left _ _)
  have hs'd : dist (max ((s₀ + s₁) / 2) (s₁ - δ / 2)) s₁ < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have := le_max_right ((s₀ + s₁) / 2) (s₁ - δ / 2)
    linarith
  have h1 := hδq ⟨hs'0, hs'lt.le⟩ hs'd
  simp only [Pi.sub_apply, ex1, ey1] at h1
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.mp h1).2
  have h3 := core (max ((s₀ + s₁) / 2) (s₁ - δ / 2)) ⟨hs'0, hs'lt⟩
    (min x (ζc (max ((s₀ + s₁) / 2) (s₁ - δ / 2))))
    (min y (ζc (max ((s₀ + s₁) / 2) (s₁ - δ / 2))))
    (le_min hy0 (hζcpos _).le) (min_le_min hyx le_rfl)
    (by rw [← hclamp _ ⟨hs'0, hs'lt.le⟩]; exact min_le_right _ _)
  linarith

end Coupling

end ThermoBlowup
