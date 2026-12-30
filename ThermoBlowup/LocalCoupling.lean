/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# Interior gradient estimates from undifferentiated forcing

The localized estimate used in Lemma `coldgradv5:strip` of the paper: for a scalar field with
`|z_s − d z_xx + A(s) x z_x − ε(s) z| ≤ Γ` on a parabolic cylinder of spatial radius `r`,

  `|z_x| ≤ C{r⁻¹ sup|z| + r sup|G|}`

at the top centre, with the initial Lipschitz constant added when the cylinder meets the
initial time (`local_gradient_estimate`).  Only values of the forcing are used.

The proof is again a coupling argument (instead of the localized heat formula of the paper):
the two-point function `Z(s, x, y) = z(s, x) − z(s, y)` is compared on the triangle
`x_c − r ≤ y ≤ x ≤ x_c + r` with the barrier

  `Ψ = L t − (c/2)t² + K₂[(x − x_c)² + (y − x_c)²] + T(s_e − s)`,  `t = x − y`,

where `K₂r² = 2 sup|z|` makes `Ψ ≥ Z` on the lateral sides, `T` (or the Lipschitz constant of the
initial datum) handles the bottom, and the concavity `c = L/(4r)` in `t` produces the term
`4dc = dL/r` which absorbs the drift, the localization and the forcing
(`local_coupling_comparison`, the Dirichlet form of the comparison principle of
`CouplingComparison.lean`).
-/
import ThermoBlowup.CouplingComparison

open Real Set Filter Topology

namespace ThermoBlowup

namespace Coupling

set_option maxHeartbeats 1600000 in
/-- **Local coupling comparison principle** (Dirichlet form).  On a fixed triangle
`x_l ≤ y ≤ x ≤ x_r` and a time interval, let `z` satisfy
`|z_s − d z_xx + A(s) x z_x − ε(s) z| ≤ G_b`.  If a barrier `Ψ(s, x, y)`, nonnegative on the
diagonal, satisfies `Ψ_s − d(∂ₓ − ∂_y)²Ψ + A(xΨₓ + yΨ_y) − εΨ ≥ G_b(s, x) + G_b(s, y)` in the open
triangle and dominates `Z(s, x, y) = z(s, x) − z(s, y)` on the two lateral sides `y = x_l`,
`x = x_r` and at the initial time, then `Z ≤ Ψ` on the whole triangle at all times. -/
theorem local_coupling_comparison {d K s₀ s₁ xl xr : ℝ} (hd : 0 ≤ d)
    {A ε : ℝ → ℝ} {z zs zx zxx Gb : ℝ → ℝ → ℝ} {Ψ Ψs Ψx Ψy Ψhh : ℝ → ℝ → ℝ → ℝ}
    (hεK : ∀ s ∈ Ioo s₀ s₁, ε s < K)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2) (Icc s₀ s₁ ×ˢ Icc xl xr))
    (hzs : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo xl xr, HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo xl xr, HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo xl xr, HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo s₀ s₁, ∀ x ∈ Ioo xl xr,
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x| ≤ Gb s x)
    (hΨc : ContinuousOn (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2)
      {p | p.1 ∈ Icc s₀ s₁ ∧ p.2.2 ≤ p.2.1})
    (hΨs : ∀ s ∈ Ioo s₀ s₁, ∀ x y, xl < y → y < x → x < xr →
      HasDerivAt (fun t => Ψ t x y) (Ψs s x y) s)
    (hΨx : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x → HasDerivAt (fun t => Ψ s t y) (Ψx s x y) x)
    (hΨy : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x → HasDerivAt (fun t => Ψ s x t) (Ψy s x y) y)
    (hΨh : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x →
      HasDerivAt (fun h => Ψ s (x + h) (y - h)) (Ψx s x y - Ψy s x y) 0)
    (hΨhh : ∀ s ∈ Ioo s₀ s₁, ∀ x y, y < x →
      HasDerivAt (fun h => Ψx s (x + h) (y - h) - Ψy s (x + h) (y - h)) (Ψhh s x y) 0)
    (hdiag : ∀ s ∈ Icc s₀ s₁, ∀ x, 0 ≤ Ψ s x x)
    (hint : ∀ s ∈ Ioo s₀ s₁, ∀ x y, xl < y → y < x → x < xr →
      Gb s x + Gb s y ≤ Ψs s x y - d * Ψhh s x y + A s * (x * Ψx s x y + y * Ψy s x y)
        - ε s * Ψ s x y)
    (hlat : ∀ s ∈ Icc s₀ s₁, ∀ x y, xl ≤ y → y ≤ x → x ≤ xr → (y = xl ∨ x = xr) →
      z s x - z s y ≤ Ψ s x y)
    (hinit : ∀ x y, xl ≤ y → y ≤ x → x ≤ xr → z s₀ x - z s₀ y ≤ Ψ s₀ x y) :
    ∀ s ∈ Icc s₀ s₁, ∀ x y, xl ≤ y → y ≤ x → x ≤ xr → z s x - z s y ≤ Ψ s x y := by
  intro sF hsF
  have hs₀₁ : s₀ ≤ s₁ := hsF.1.trans hsF.2
  have core : ∀ sb ∈ Ico s₀ s₁, ∀ xb yb, xl ≤ yb → yb ≤ xb → xb ≤ xr →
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
      {p | p.1 ∈ Icc s₀ sb ∧ xl ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ xr} := ⟨_, rfl⟩
    have hKmem : ∀ s x y, ((s, x, y) : ℝ × ℝ × ℝ) ∈ 𝒦 ↔
        s ∈ Icc s₀ sb ∧ xl ≤ y ∧ y ≤ x ∧ x ≤ xr := fun s x y => by rw [h𝒦]; rfl
    have hsbI : ∀ s ∈ Icc s₀ sb, s ∈ Icc s₀ s₁ := fun s hs => ⟨hs.1, hs.2.trans hsb.2.le⟩
    have hKclosed : IsClosed 𝒦 := by
      have h1 : IsClosed {p : ℝ × ℝ × ℝ | p.1 ∈ Icc s₀ sb} :=
        isClosed_Icc.preimage continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ × ℝ | xl ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have h3 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ p.2.1} :=
        isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)
      have h4 : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ≤ xr} :=
        isClosed_le (continuous_fst.comp continuous_snd) continuous_const
      rw [h𝒦]
      exact h1.inter (h2.inter (h3.inter h4))
    have hKsub : 𝒦 ⊆ Icc s₀ sb ×ˢ (Icc xl xr ×ˢ Icc xl xr) := by
      rintro ⟨s, x, y⟩ hp
      obtain ⟨hs, hy0, hyx, hxζ⟩ := (hKmem s x y).mp hp
      exact ⟨hs, ⟨hy0.trans hyx, hxζ⟩, ⟨hy0, hyx.trans hxζ⟩⟩
    have hKcompact : IsCompact 𝒦 :=
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hKclosed hKsub
    have hΦc : ContinuousOn Φ 𝒦 := by
      have hK' : ∀ p ∈ 𝒦, p.1 ∈ Icc s₀ sb ∧ xl ≤ p.2.2 ∧ p.2.2 ≤ p.2.1 ∧ p.2.1 ≤ xr :=
        fun p hp => by rw [h𝒦] at hp; exact hp
      have hz1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => z p.1 p.2.1) 𝒦 :=
        hzc.comp (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1) : ℝ × ℝ))
          (Continuous.continuousOn (by fun_prop))
          (fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.1.trans (hK' p hp).2.2.1,
            (hK' p hp).2.2.2⟩)
      have hz2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => z p.1 p.2.2) 𝒦 :=
        hzc.comp (f := fun p : ℝ × ℝ × ℝ => ((p.1, p.2.2) : ℝ × ℝ))
          (Continuous.continuousOn (by fun_prop))
          (fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.1,
            (hK' p hp).2.2.1.trans (hK' p hp).2.2.2⟩)
      have hΨ1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2) 𝒦 :=
        hΨc.mono fun p hp => ⟨hsbI p.1 (hK' p hp).1, (hK' p hp).2.2.1⟩
      have he : ContinuousOn (fun p : ℝ × ℝ × ℝ => η * Real.exp (K * (p.1 - s₀))) 𝒦 :=
        Continuous.continuousOn (by fun_prop)
      rw [hΦ]
      exact ((hz1.sub hz2).sub hΨ1).sub he
    have hTclosed : IsClosed (𝒦 ∩ Φ ⁻¹' Ici 0) :=
      hΦc.preimage_isClosed_of_isClosed hKclosed isClosed_Ici
    have hTcompact : IsCompact (𝒦 ∩ Φ ⁻¹' Ici 0) :=
      hKcompact.of_isClosed_subset hTclosed inter_subset_left
    have hsbmem : ((sb, xb, yb) : ℝ × ℝ × ℝ) ∈ 𝒦 ∩ Φ ⁻¹' Ici 0 := by
      refine ⟨(hKmem sb xb yb).mpr ⟨⟨hsb.1, le_rfl⟩, hyb0, hyx, hxζ⟩, ?_⟩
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
    have hbefore : ∀ s, s₀ ≤ s → s < st → ∀ x y, xl ≤ y → y ≤ x → x ≤ xr → Φ (s, x, y) < 0 := by
      intro s hs0 hsst x y hy0 hyx hxζ
      by_contra hc
      push Not at hc
      have := hmin s x y ((hKmem s x y).mpr ⟨⟨hs0, hsst.le.trans hstb⟩, hy0, hyx, hxζ⟩) hc
      linarith
    have hst_pos : s₀ < st := by
      rcases hst0.eq_or_lt with h | h
      · exfalso
        have h1 := hinit xt yt hyt0 hytx hxtζ
        rw [hΦv, ← h, sub_self, mul_zero, Real.exp_zero, mul_one] at hΦp
        linarith
      · exact h
    have hstoo : st ∈ Ioo s₀ s₁ := ⟨hst_pos, lt_of_le_of_lt hstb hsb.2⟩
    -- the slice at the first time
    have hslice : ∀ x y, xl ≤ y → y ≤ x → x ≤ xr → Φ (st, x, y) ≤ 0 := by
      intro x y hy0 hyx hxζ
      by_contra hc
      push Not at hc
      have hγK : ∀ s ∈ Icc s₀ st, ((s, x, y) : ℝ × ℝ × ℝ) ∈ 𝒦 := fun s hs =>
        (hKmem _ _ _).mpr ⟨⟨hs.1, hs.2.trans hstb⟩, hy0, hyx, hxζ⟩
      have hq : ContinuousWithinAt (fun s => Φ (s, x, y)) (Icc s₀ st) st :=
        ContinuousWithinAt.comp (f := fun s : ℝ => ((s, x, y) : ℝ × ℝ × ℝ))
          (hΦc _ (hγK st ⟨hst0, le_rfl⟩)) (Continuous.continuousWithinAt (by fun_prop)) hγK
      obtain ⟨δ, hδ, hδq⟩ := Metric.continuousWithinAt_iff.mp hq (Φ (st, x, y)) hc
      have hs'lt : max ((s₀ + st) / 2) (st - δ / 2) < st := max_lt (by linarith) (by linarith)
      have hs'0 : s₀ ≤ max ((s₀ + st) / 2) (st - δ / 2) :=
        le_trans (by linarith) (le_max_left _ _)
      have hs'd : dist (max ((s₀ + st) / 2) (st - δ / 2)) st < δ := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        have := le_max_right ((s₀ + st) / 2) (st - δ / 2)
        linarith
      have h1 := hδq ⟨hs'0, hs'lt.le⟩ hs'd
      rw [Real.dist_eq] at h1
      have h2 : 0 < Φ (max ((s₀ + st) / 2) (st - δ / 2), x, y) := by
        have := (abs_lt.mp h1).1
        linarith
      have h3 := hbefore _ hs'0 hs'lt x y hy0 hyx hxζ
      exact absurd h2 (not_lt.mpr h3.le)
    have hΦval : z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀)) = 0 := by
      rw [← hΦv]; exact le_antisymm (hslice xt yt hyt0 hytx hxtζ) hΦp
    have hsl : ∀ x y, xl ≤ y → y ≤ x → x ≤ xr →
        z st x - z st y - Ψ st x y - η * Real.exp (K * (st - s₀)) ≤ 0 := fun x y h1 h2 h3 => by
      rw [← hΦv]; exact hslice x y h1 h2 h3
    have heκ := Real.exp_pos (K * (st - s₀))
    -- the positions of the touching point
    rcases hytx.eq_or_lt with hdg | hlt
    · rw [hdg, sub_self] at hΦval
      have := hdiag st hstI xt
      nlinarith [mul_pos hη0 heκ]
    by_cases hbd : yt = xl ∨ xt = xr
    · have h1 := hlat st hstI xt yt hyt0 hytx hxtζ hbd
      nlinarith [mul_pos hη0 heκ]
    push Not at hbd
    have hypos : xl < yt := lt_of_le_of_ne hyt0 (Ne.symm hbd.1)
    have hxlt : xt < xr := lt_of_le_of_ne hxtζ hbd.2
    have hxtpos : xl < xt := hypos.trans hlt
    -- the time derivative
    have hTd : HasDerivAt
        (fun s => z s xt - z s yt - Ψ s xt yt - η * Real.exp (K * (s - s₀)))
        (zs st xt - zs st yt - Ψs st xt yt - η * (Real.exp (K * (st - s₀)) * K)) st := by
      have he : HasDerivAt (fun s : ℝ => η * Real.exp (K * (s - s₀)))
          (η * (Real.exp (K * (st - s₀)) * K)) st := by
        have h1 : HasDerivAt (fun s : ℝ => K * (s - s₀)) K st := by
          simpa using ((hasDerivAt_id st).sub_const s₀).const_mul K
        exact (h1.exp).const_mul η
      exact (((hzs st hstoo xt ⟨hxtpos, hxlt⟩).sub
        (hzs st hstoo yt ⟨hypos, hlt.trans hxlt⟩)).sub
        (hΨs st hstoo xt yt hypos hlt hxlt)).sub he
    have hT0 := hasDerivAt_nonneg_of_left_max hTd hst_pos (fun t ht => by
      show z t xt - z t yt - Ψ t xt yt - η * Real.exp (K * (t - s₀))
        ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
      rcases ht.2.eq_or_lt with h | h
      · rw [h]
      · have := hbefore t ht.1.le h xt yt hypos.le hlt.le hxlt.le
        rw [hΦv] at this
        linarith)
    -- the space derivatives vanish
    have hfx_d : HasDerivAt
        (fun x => z st x - z st yt - Ψ st x yt - η * Real.exp (K * (st - s₀)))
        (zx st xt - Ψx st xt yt) xt :=
      (((hzx st hstoo xt ⟨hxtpos, hxlt⟩).sub_const _).sub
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
      (((hzx st hstoo yt ⟨hypos, hlt.trans hxlt⟩).const_sub _).sub
        (hΨy st hstoo xt yt hlt)).sub_const _
    have hfy_max : IsLocalMax
        (fun y => z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀))) yt := by
      filter_upwards [Ioo_mem_nhds hypos hlt] with y hy
      have := hsl xt y hy.1.le hy.2.le hxlt.le
      show z st xt - z st y - Ψ st xt y - η * Real.exp (K * (st - s₀))
        ≤ z st xt - z st yt - Ψ st xt yt - η * Real.exp (K * (st - s₀))
      linarith
    have ey : -zx st yt - Ψy st xt yt = 0 := hfy_max.hasDerivAt_eq_zero hfy_d
    -- the second derivative along `(1, −1)`
    obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ yt - xl ∧ r ≤ xr - xt ∧
        r ≤ (xt - yt) / 2 :=
      ⟨min (min (yt - xl) (xr - xt)) ((xt - yt) / 2),
        lt_min (lt_min (by linarith) (by linarith)) (by linarith),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        min_le_right _ _⟩
    have hball : ∀ h ∈ Ioo (-r) r, xl < yt - h ∧ yt - h < xt + h ∧ xt + h < xr := fun h hh =>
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
        have h' := (hzx st hstoo (xt + h) ⟨by linarith, b3⟩).comp h
          ((hasDerivAt_id h).const_add xt)
        rw [mul_one] at h'
        exact h'
      have d2 : HasDerivAt (fun h => z st (yt - h)) (-zx st (yt - h)) h := by
        have h' := (hzx st hstoo (yt - h) ⟨b1, by linarith⟩).comp h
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
    rw [this]
    exact hinit x y hy0 hyx hxζ
  rw [hlast]
  by_contra hcon
  push Not at hcon
  have hmap1 : ContinuousWithinAt (fun s => z s x) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => z p.1 p.2)
      (f := fun s => ((s, x) : ℝ × ℝ))
      (hzc _ ⟨⟨hs₀₁, le_rfl⟩, hy0.trans hyx, hxζ⟩)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun s hs => ⟨hs, hy0.trans hyx, hxζ⟩)
  have hmap2 : ContinuousWithinAt (fun s => z s y) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ => z p.1 p.2)
      (f := fun s => ((s, y) : ℝ × ℝ))
      (hzc _ ⟨⟨hs₀₁, le_rfl⟩, hy0, hyx.trans hxζ⟩)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun s hs => ⟨hs, hy0, hyx.trans hxζ⟩)
  have hmap3 : ContinuousWithinAt (fun s => Ψ s x y) (Icc s₀ s₁) s₁ :=
    ContinuousWithinAt.comp (g := fun p : ℝ × ℝ × ℝ => Ψ p.1 p.2.1 p.2.2)
      (f := fun s => ((s, x, y) : ℝ × ℝ × ℝ))
      (hΨc _ ⟨⟨hs₀₁, le_rfl⟩, hyx⟩)
      (Continuous.continuousWithinAt (by fun_prop))
      (fun s hs => ⟨hs, hyx⟩)
  have hq := (hmap3.sub (hmap1.sub hmap2))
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
  simp only [Pi.sub_apply] at h1
  rw [Real.dist_eq] at h1
  have h2 := (abs_lt.mp h1).2
  have h3 := core (max ((s₀ + s₁) / 2) (s₁ - δ / 2)) ⟨hs'0, hs'lt⟩ x y hy0 hyx hxζ
  linarith

/-! ### The local barrier and the interior gradient estimate -/

/-- The derivative of a quadratic polynomial. -/
lemma hasDerivAt_quad (α β γ x : ℝ) :
    HasDerivAt (fun t : ℝ => α * t ^ 2 + β * t + γ) (2 * α * x + β) x := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h2 : HasDerivAt (fun t : ℝ => α * t ^ 2 + β * t + γ) (α * (2 * x) + β * 1) x :=
    ((h1.const_mul α).add ((hasDerivAt_id' x).const_mul β)).add_const γ
  convert h2 using 1
  ring

/-- The local barrier `Lt − (c/2)t² + K₂[(x − x_c)² + (y − x_c)²] + T(s_e − s)`, `t = x − y`. -/
noncomputable def locBar (L c K₂ T xc se s x y : ℝ) : ℝ :=
  L * (x - y) - c / 2 * (x - y) ^ 2 + K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) + T * (se - s)

lemma locBar_hasDerivAt_x (L c K₂ T xc se s x y : ℝ) :
    HasDerivAt (fun t => locBar L c K₂ T xc se s t y)
      (L - c * (x - y) + 2 * K₂ * (x - xc)) x := by
  have h := hasDerivAt_quad (K₂ - c / 2) (L + c * y - 2 * K₂ * xc)
    (-(L * y) - c / 2 * y ^ 2 + K₂ * xc ^ 2 + K₂ * (y - xc) ^ 2 + T * (se - s)) x
  have e : (fun t => locBar L c K₂ T xc se s t y) = fun t : ℝ =>
      (K₂ - c / 2) * t ^ 2 + (L + c * y - 2 * K₂ * xc) * t
        + (-(L * y) - c / 2 * y ^ 2 + K₂ * xc ^ 2 + K₂ * (y - xc) ^ 2 + T * (se - s)) := by
    funext t; unfold locBar; ring
  rw [e]
  convert h using 1
  ring

lemma locBar_hasDerivAt_y (L c K₂ T xc se s x y : ℝ) :
    HasDerivAt (fun t => locBar L c K₂ T xc se s x t)
      (-L + c * (x - y) + 2 * K₂ * (y - xc)) y := by
  have h := hasDerivAt_quad (K₂ - c / 2) (-L + c * x - 2 * K₂ * xc)
    (L * x - c / 2 * x ^ 2 + K₂ * (x - xc) ^ 2 + K₂ * xc ^ 2 + T * (se - s)) y
  have e : (fun t => locBar L c K₂ T xc se s x t) = fun t : ℝ =>
      (K₂ - c / 2) * t ^ 2 + (-L + c * x - 2 * K₂ * xc) * t
        + (L * x - c / 2 * x ^ 2 + K₂ * (x - xc) ^ 2 + K₂ * xc ^ 2 + T * (se - s)) := by
    funext t; unfold locBar; ring
  rw [e]
  convert h using 1
  ring

lemma locBar_hasDerivAt_s (L c K₂ T xc se s x y : ℝ) :
    HasDerivAt (fun t => locBar L c K₂ T xc se t x y) (-T) s := by
  have h := hasDerivAt_quad 0 (-T)
    (L * (x - y) - c / 2 * (x - y) ^ 2 + K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) + T * se) s
  have e : (fun t => locBar L c K₂ T xc se t x y) = fun t : ℝ =>
      0 * t ^ 2 + -T * t
        + (L * (x - y) - c / 2 * (x - y) ^ 2 + K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) + T * se) := by
    funext t; unfold locBar; ring
  rw [e]
  convert h using 1
  ring

lemma locBar_hasDerivAt_h (L c K₂ T xc se s x y : ℝ) :
    HasDerivAt (fun h => locBar L c K₂ T xc se s (x + h) (y - h))
      ((L - c * (x - y) + 2 * K₂ * (x - xc)) - (-L + c * (x - y) + 2 * K₂ * (y - xc))) 0 := by
  have h := hasDerivAt_quad (-2 * c + 2 * K₂)
    (2 * L - 2 * c * (x - y) + 2 * K₂ * (x - xc) - 2 * K₂ * (y - xc))
    (locBar L c K₂ T xc se s x y) 0
  have e : (fun h => locBar L c K₂ T xc se s (x + h) (y - h)) = fun h : ℝ =>
      (-2 * c + 2 * K₂) * h ^ 2
        + (2 * L - 2 * c * (x - y) + 2 * K₂ * (x - xc) - 2 * K₂ * (y - xc)) * h
        + locBar L c K₂ T xc se s x y := by
    funext h; unfold locBar; ring
  rw [e]
  convert h using 1
  ring

lemma locBar_hasDerivAt_hh (L c K₂ xc x y : ℝ) :
    HasDerivAt (fun h => (L - c * (x + h - (y - h)) + 2 * K₂ * (x + h - xc))
        - (-L + c * (x + h - (y - h)) + 2 * K₂ * (y - h - xc))) (-4 * c + 4 * K₂) 0 := by
  have h := hasDerivAt_quad 0 (-4 * c + 4 * K₂)
    (2 * L - 2 * c * (x - y) + 2 * K₂ * (x - xc) - 2 * K₂ * (y - xc)) 0
  have e : (fun h => (L - c * (x + h - (y - h)) + 2 * K₂ * (x + h - xc))
        - (-L + c * (x + h - (y - h)) + 2 * K₂ * (y - h - xc))) = fun h : ℝ =>
      0 * h ^ 2 + (-4 * c + 4 * K₂) * h
        + (2 * L - 2 * c * (x - y) + 2 * K₂ * (x - xc) - 2 * K₂ * (y - xc)) := by
    funext h; ring
  rw [e]
  convert h using 1
  ring

set_option maxHeartbeats 3200000 in
/-- **One-sided interior gradient bound by coupling.**  On a cylinder
`[s_b, s_e] × [x_c − r, x_c + r]`, for `|z_s − d z_xx + A x z_x − ε z| ≤ Γ` and `|z| ≤ M`:
`z_x(s_e, x_c) ≤ L` as soon as the drift is small at scale `r`, `L` dominates
`r⁻¹M + rΓ` and `Z(s_b) ≤ (L/2)(x − y) + T(s_e − s_b)` at the bottom. -/
theorem local_gradient_upper {d r sb se xc M Γ L T A₀ A₁ ε₀ : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hL : 0 ≤ L) {A ε : ℝ → ℝ} {z zs zx zxx : ℝ → ℝ → ℝ}
    (hA0 : ∀ s ∈ Ioo sb se, |A s| ≤ A₀)
    (hA1 : ∀ s ∈ Ioo sb se, ∀ x ∈ Icc (xc - r) (xc + r), |A s * x| ≤ A₁)
    (hε : ∀ s ∈ Ioo sb se, |ε s| ≤ ε₀)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2) (Icc sb se ×ˢ Icc (xc - r) (xc + r)))
    (hzs : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x| ≤ Γ)
    (hzM : ∀ s ∈ Icc sb se, ∀ x ∈ Icc (xc - r) (xc + r), |z s x| ≤ M)
    (hsmall : 4 * r ^ 2 * (A₀ + ε₀) ≤ d)
    (hLbig : T + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + ε₀ * (4 * M + T * (se - sb)) + 2 * Γ
      ≤ d * L / (2 * r))
    (hinit : ∀ x y, xc - r ≤ y → y ≤ x → x ≤ xc + r →
      z sb x - z sb y ≤ L / 2 * (x - y) + T * (se - sb))
    {zxe : ℝ} (hbe : sb ≤ se) (hzxe : HasDerivAt (z se) zxe xc) : zxe ≤ L := by
  obtain ⟨c, hc⟩ : ∃ c, c = L / (4 * r) := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = 2 * M / r ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  have hcr : c * r = L / 4 := by rw [hc]; field_simp
  have hKr : K₂ * r ^ 2 = 2 * M := by rw [hK₂]; field_simp
  -- elementary bounds on the triangle
  have htri : ∀ x y, xc - r ≤ y → y ≤ x → x ≤ xc + r →
      0 ≤ x - y ∧ x - y ≤ 2 * r ∧ (x - xc) ^ 2 ≤ r ^ 2 ∧ (y - xc) ^ 2 ≤ r ^ 2 ∧
      c * (x - y) ≤ L / 2 := by
    intro x y hy hyx hx
    have h1 : 0 ≤ x - y := by linarith
    have h2 : x - y ≤ 2 * r := by linarith
    have h3 : |x - xc| ≤ r := by rw [abs_le]; constructor <;> linarith
    have h4 : |y - xc| ≤ r := by rw [abs_le]; constructor <;> linarith
    have h5 : c * (x - y) ≤ c * (2 * r) := mul_le_mul_of_nonneg_left h2 hc0
    refine ⟨h1, h2, ?_, ?_, by linarith⟩
    · rw [← sq_abs (x - xc)]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    · rw [← sq_abs (y - xc)]; exact pow_le_pow_left₀ (abs_nonneg _) h4 2
  -- the concave part is nonnegative and at least `(L/2)t`
  have hconc : ∀ t : ℝ, 0 ≤ t → c * t ≤ L / 2 → L / 2 * t ≤ L * t - c / 2 * t ^ 2 ∧
      L * t - c / 2 * t ^ 2 ≤ L * t := by
    intro t ht hct
    constructor
    · have : c / 2 * t ^ 2 = (c * t) * t / 2 := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hct ht]
    · have : 0 ≤ c / 2 * t ^ 2 := by positivity
      linarith
  have hcmp := local_coupling_comparison (d := d) (K := ε₀ + 1) (s₀ := sb) (s₁ := se)
    (xl := xc - r) (xr := xc + r) (A := A) (ε := ε) (z := z) (zs := zs) (zx := zx) (zxx := zxx)
    (Gb := fun _ _ => Γ)
    (Ψ := fun s x y => locBar L c K₂ T xc se s x y)
    (Ψs := fun _ _ _ => -T)
    (Ψx := fun _ x y => L - c * (x - y) + 2 * K₂ * (x - xc))
    (Ψy := fun _ x y => -L + c * (x - y) + 2 * K₂ * (y - xc))
    (Ψhh := fun _ _ _ => -4 * c + 4 * K₂)
    hd.le (fun s hs => by
      have := hε s hs
      have := le_abs_self (ε s)
      linarith) hzc hzs hzx hzxx hG
    (Continuous.continuousOn (by unfold locBar; fun_prop))
    (fun s _ x y _ _ _ => locBar_hasDerivAt_s L c K₂ T xc se s x y)
    (fun s _ x y _ => locBar_hasDerivAt_x L c K₂ T xc se s x y)
    (fun s _ x y _ => locBar_hasDerivAt_y L c K₂ T xc se s x y)
    (fun s _ x y _ => locBar_hasDerivAt_h L c K₂ T xc se s x y)
    (fun s _ x y _ => locBar_hasDerivAt_hh L c K₂ xc x y)
    (fun s hs x => by
      show 0 ≤ locBar L c K₂ T xc se s x x
      unfold locBar
      have h1 : 0 ≤ T * (se - s) := mul_nonneg hT (by linarith [hs.2])
      have h2 : 0 ≤ K₂ * ((x - xc) ^ 2 + (x - xc) ^ 2) := by positivity
      rw [sub_self]
      simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
        zero_add]
      linarith) ?_ ?_ ?_
  · -- the conclusion
    have hfin : ∀ x, xc ≤ x → x ≤ xc + r →
        z se x - z se xc ≤ locBar L c K₂ T xc se se x xc :=
      fun x hx1 hx2 => hcmp se ⟨hbe, le_rfl⟩ x xc (by linarith) hx1 hx2
    have hgd : HasDerivAt (fun x => z se x - z se xc - locBar L c K₂ T xc se se x xc)
        (zxe - (L - c * (xc - xc) + 2 * K₂ * (xc - xc))) xc :=
      (hzxe.sub_const _).sub (locBar_hasDerivAt_x L c K₂ T xc se se xc xc)
    have h0 := hasDerivAt_nonpos_of_right_max hgd (show xc < xc + r by linarith) (fun t ht => by
      have h1 := hfin t ht.1 ht.2.le
      show z se t - z se xc - locBar L c K₂ T xc se se t xc
        ≤ z se xc - z se xc - locBar L c K₂ T xc se se xc xc
      have h2 : locBar L c K₂ T xc se se xc xc = 0 := by unfold locBar; simp
      rw [h2]
      linarith)
    rw [sub_self, mul_zero, mul_zero, sub_zero, add_zero] at h0
    linarith
  · -- the interior inequality
    intro s hs x y hy hyx hx
    obtain ⟨ht0, ht2, hx2, hy2, hct⟩ := htri x y hy.le hyx.le hx.le
    obtain ⟨hcv1, hcv2⟩ := hconc (x - y) ht0 hct
    have hA0s := hA0 s hs
    have hεs := hε s hs
    have hA₀0 : 0 ≤ A₀ := (abs_nonneg _).trans hA0s
    have hε₀0 : 0 ≤ ε₀ := (abs_nonneg _).trans hεs
    have hAx := hA1 s hs x ⟨by linarith, hx.le⟩
    have hAy := hA1 s hs y ⟨hy.le, by linarith⟩
    have hA₁0 : 0 ≤ A₁ := (abs_nonneg _).trans hAx
    show Γ + Γ ≤ -T - d * (-4 * c + 4 * K₂)
      + A s * (x * (L - c * (x - y) + 2 * K₂ * (x - xc))
        + y * (-L + c * (x - y) + 2 * K₂ * (y - xc)))
      - ε s * locBar L c K₂ T xc se s x y
    -- the drift terms
    have e1 : A s * (x * (L - c * (x - y) + 2 * K₂ * (x - xc))
          + y * (-L + c * (x - y) + 2 * K₂ * (y - xc)))
        = A s * ((L - c * (x - y)) * (x - y))
          + 2 * K₂ * (A s * x * (x - xc) + A s * y * (y - xc)) := by ring
    have hB1 : |A s * ((L - c * (x - y)) * (x - y))| ≤ A₀ * (L * (2 * r)) := by
      rw [abs_mul]
      have h1 : |(L - c * (x - y)) * (x - y)| ≤ L * (2 * r) := by
        rw [abs_of_nonneg (mul_nonneg (by linarith) ht0)]
        have : 0 ≤ c * (x - y) := mul_nonneg hc0 ht0
        exact mul_le_mul (by linarith) ht2 ht0 hL
      exact mul_le_mul hA0s h1 (abs_nonneg _) hA₀0
    have hxr : |x - xc| ≤ r := by rw [abs_le]; constructor <;> linarith
    have hyr : |y - xc| ≤ r := by rw [abs_le]; constructor <;> linarith
    have hB2 : |A s * x * (x - xc) + A s * y * (y - xc)| ≤ 2 * (A₁ * r) := by
      have h1 : |A s * x * (x - xc)| ≤ A₁ * r := by
        rw [abs_mul]; exact mul_le_mul hAx hxr (abs_nonneg _) hA₁0
      have h2 : |A s * y * (y - xc)| ≤ A₁ * r := by
        rw [abs_mul]; exact mul_le_mul hAy hyr (abs_nonneg _) hA₁0
      have := abs_add_le (A s * x * (x - xc)) (A s * y * (y - xc))
      linarith
    -- the size of the barrier
    have hΨ0 : 0 ≤ locBar L c K₂ T xc se s x y := by
      unfold locBar
      have h1 : 0 ≤ T * (se - s) := mul_nonneg hT (by linarith [hs.2])
      have h2 : 0 ≤ K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) := by positivity
      have h3 : 0 ≤ L / 2 * (x - y) := by positivity
      linarith
    have hΨ1 : locBar L c K₂ T xc se s x y ≤ L * (2 * r) + 4 * M + T * (se - sb) := by
      unfold locBar
      have h1 : T * (se - s) ≤ T * (se - sb) := mul_le_mul_of_nonneg_left (by linarith [hs.1]) hT
      have h2 : K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) ≤ K₂ * (r ^ 2 + r ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hK₂0
      have h3 : K₂ * (r ^ 2 + r ^ 2) = 4 * M := by
        have : K₂ * (r ^ 2 + r ^ 2) = 2 * (K₂ * r ^ 2) := by ring
        rw [this, hKr]; ring
      have h4 : L * (x - y) ≤ L * (2 * r) := mul_le_mul_of_nonneg_left ht2 hL
      linarith
    have hB3 : |ε s * locBar L c K₂ T xc se s x y|
        ≤ ε₀ * (L * (2 * r) + 4 * M + T * (se - sb)) := by
      rw [abs_mul, abs_of_nonneg hΨ0]
      exact mul_le_mul hεs hΨ1 hΨ0 hε₀0
    -- arithmetic
    have h4dc : d * (4 * c) = d * L / r := by rw [hc]; field_simp
    have h4dK : d * (4 * K₂) = 8 * d * M / r ^ 2 := by rw [hK₂]; field_simp; ring
    have hKA : 2 * K₂ * (2 * (A₁ * r)) = 8 * M * A₁ / r := by rw [hK₂]; field_simp; ring
    have hsm2 : (A₀ + ε₀) * (L * (2 * r)) ≤ d * L / (2 * r) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (A₀ + ε₀) * (L * (2 * r)) * (2 * r) = 4 * r ^ 2 * (A₀ + ε₀) * L := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hsmall hL
    have hdL : d * L / r = 2 * (d * L / (2 * r)) := by field_simp
    have hb1 := (abs_le.mp hB1).1
    have hb2 := (abs_le.mp hB2).1
    have hb3 := (abs_le.mp hB3).2
    have hK2b : -(2 * K₂ * (2 * (A₁ * r)))
        ≤ 2 * K₂ * (A s * x * (x - xc) + A s * y * (y - xc)) := by
      have := mul_le_mul_of_nonneg_left hb2 (by positivity : 0 ≤ 2 * K₂)
      linarith
    rw [e1]
    have e5 : -T - d * (-4 * c + 4 * K₂) = -T + d * (4 * c) - d * (4 * K₂) := by ring
    rw [e5, h4dc, h4dK, hdL]
    have e6 : ε₀ * (L * (2 * r) + 4 * M + T * (se - sb))
        = ε₀ * (L * (2 * r)) + ε₀ * (4 * M + T * (se - sb)) := by ring
    have e7 : (A₀ + ε₀) * (L * (2 * r)) = A₀ * (L * (2 * r)) + ε₀ * (L * (2 * r)) := by ring
    linarith
  · -- the lateral sides
    intro s hs x y hy hyx hx hbd
    obtain ⟨ht0, ht2, hx2, hy2, hct⟩ := htri x y hy hyx hx
    obtain ⟨hcv1, hcv2⟩ := hconc (x - y) ht0 hct
    have h1 := hzM s hs x ⟨by linarith, hx⟩
    have h2 := hzM s hs y ⟨hy, by linarith⟩
    have h3 : z s x - z s y ≤ 2 * M := by
      have := (abs_le.mp h1).2
      have := (abs_le.mp h2).1
      linarith
    show z s x - z s y ≤ locBar L c K₂ T xc se s x y
    unfold locBar
    have h4 : 0 ≤ T * (se - s) := mul_nonneg hT (by linarith [hs.2])
    have h5 : 0 ≤ L / 2 * (x - y) := by positivity
    have h6 : 2 * M ≤ K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) := by
      rw [← hKr]
      apply mul_le_mul_of_nonneg_left _ hK₂0
      rcases hbd with hb | hb
      · have : (y - xc) ^ 2 = r ^ 2 := by rw [hb]; ring
        nlinarith [sq_nonneg (x - xc)]
      · have : (x - xc) ^ 2 = r ^ 2 := by rw [hb]; ring
        nlinarith [sq_nonneg (y - xc)]
    linarith
  · -- the initial time
    intro x y hy hyx hx
    obtain ⟨ht0, ht2, hx2, hy2, hct⟩ := htri x y hy hyx hx
    obtain ⟨hcv1, hcv2⟩ := hconc (x - y) ht0 hct
    have h1 := hinit x y hy hyx hx
    show z sb x - z sb y ≤ locBar L c K₂ T xc se sb x y
    unfold locBar
    have h2 : 0 ≤ K₂ * ((x - xc) ^ 2 + (y - xc) ^ 2) := by positivity
    linarith

set_option maxHeartbeats 1600000 in
/-- **Interior gradient estimate from undifferentiated forcing** (the localized estimate
`|z_x| ≤ C{r⁻¹sup|z| + r sup|G|}` of Lemma `coldgradv5:strip`).  On a cylinder
`[s_b, s_e] × [x_c − r, x_c + r]` with `|z_s − d z_xx + A x z_x − ε z| ≤ Γ`, `|z| ≤ M`,
`|A| ≤ A₀`, `|Ax| ≤ A₁`, `|ε| ≤ ε₀` and `4r²(A₀ + ε₀) ≤ d`: if either the cylinder has the
full height `s_e − s_b = r²`, or `z(s_b)` is `S`-Lipschitz on the bottom (a cylinder meeting
the initial time), then
`|z_x(s_e, x_c)| ≤ 2S + (2r/d)(2M/r² + 8dM/r² + 8MA₁/r + 6Mε₀ + 2Γ)`. -/
theorem local_gradient_estimate {d r sb se xc M Γ S A₀ A₁ ε₀ : ℝ} (hd : 0 < d) (hr : 0 < r)
    (hM : 0 ≤ M) (hΓ : 0 ≤ Γ) (hS : 0 ≤ S) (hA₁ : 0 ≤ A₁) (hε₀ : 0 ≤ ε₀)
    {A ε : ℝ → ℝ} {z zs zx zxx : ℝ → ℝ → ℝ}
    (hA0 : ∀ s ∈ Ioo sb se, |A s| ≤ A₀)
    (hA1 : ∀ s ∈ Ioo sb se, ∀ x ∈ Icc (xc - r) (xc + r), |A s * x| ≤ A₁)
    (hε : ∀ s ∈ Ioo sb se, |ε s| ≤ ε₀)
    (hzc : ContinuousOn (fun p : ℝ × ℝ => z p.1 p.2) (Icc sb se ×ˢ Icc (xc - r) (xc + r)))
    (hzs : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (fun t => z t x) (zs s x) s)
    (hzx : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (z s) (zx s x) x)
    (hzxx : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r), HasDerivAt (zx s) (zxx s x) x)
    (hG : ∀ s ∈ Ioo sb se, ∀ x ∈ Ioo (xc - r) (xc + r),
      |zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x| ≤ Γ)
    (hzM : ∀ s ∈ Icc sb se, ∀ x ∈ Icc (xc - r) (xc + r), |z s x| ≤ M)
    (hsmall : 4 * r ^ 2 * (A₀ + ε₀) ≤ d)
    (hcase : se - sb = r ^ 2 ∨ ∀ x y, xc - r ≤ y → y ≤ x → x ≤ xc + r →
      |z sb x - z sb y| ≤ S * (x - y))
    {zxe : ℝ} (hbe : sb ≤ se) (hzxe : HasDerivAt (z se) zxe xc) :
    |zxe| ≤ 2 * S + 2 * r / d
      * (2 * M / r ^ 2 + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + 6 * M * ε₀ + 2 * Γ) := by
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * M / r ^ 2 + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + 6 * M * ε₀
      + 2 * Γ := ⟨_, rfl⟩
  rw [← hW]
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hL0 : 0 ≤ 2 * S + 2 * r / d * W := by positivity
  have hdL : d * (2 * S + 2 * r / d * W) / (2 * r) = d * S / r + W := by
    field_simp
  have hdS : 0 ≤ d * S / r := by positivity
  -- the parameter `T` and the two hypotheses of the one-sided bound, for `z` and `−z`
  obtain ⟨T, hT0, hLbig, hinit⟩ : ∃ T : ℝ, 0 ≤ T ∧
      T + 8 * d * M / r ^ 2 + 8 * M * A₁ / r + ε₀ * (4 * M + T * (se - sb)) + 2 * Γ
        ≤ d * (2 * S + 2 * r / d * W) / (2 * r) ∧
      ∀ x y, xc - r ≤ y → y ≤ x → x ≤ xc + r →
        |z sb x - z sb y| ≤ (2 * S + 2 * r / d * W) / 2 * (x - y) + T * (se - sb) := by
    rcases hcase with hfull | hlip
    · refine ⟨2 * M / r ^ 2, by positivity, ?_, ?_⟩
      · rw [hdL, hfull]
        have e : 2 * M / r ^ 2 * r ^ 2 = 2 * M := by field_simp
        rw [e, hW]
        have : ε₀ * (4 * M + 2 * M) = 6 * M * ε₀ := by ring
        linarith
      · intro x y hy hyx hx
        rw [hfull]
        have e : 2 * M / r ^ 2 * r ^ 2 = 2 * M := by field_simp
        rw [e]
        have h1 := hzM sb ⟨le_rfl, hbe⟩ x ⟨by linarith, hx⟩
        have h2 := hzM sb ⟨le_rfl, hbe⟩ y ⟨hy, by linarith⟩
        have h3 : |z sb x - z sb y| ≤ 2 * M := by
          have := abs_sub (z sb x) (z sb y)
          linarith
        have h4 : 0 ≤ (2 * S + 2 * r / d * W) / 2 * (x - y) :=
          mul_nonneg (by positivity) (by linarith)
        linarith
    · refine ⟨0, le_rfl, ?_, ?_⟩
      · rw [hdL, hW]
        have h1 : 0 ≤ 2 * M / r ^ 2 := by positivity
        have h2 : 0 ≤ 2 * M * ε₀ := by positivity
        have e : ε₀ * (4 * M + 0 * (se - sb)) = 4 * M * ε₀ := by ring
        rw [e]
        linarith
      · intro x y hy hyx hx
        have h1 := hlip x y hy hyx hx
        have h2 : S * (x - y) ≤ (2 * S + 2 * r / d * W) / 2 * (x - y) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have : 0 ≤ 2 * r / d * W := by positivity
          linarith
        linarith
  have hup := local_gradient_upper (A := A) (ε := ε) (z := z) (zs := zs) (zx := zx)
    (zxx := zxx) (T := T) hd hr hM hT0 hL0 hA0 hA1 hε hzc hzs hzx hzxx hG hzM hsmall hLbig
    (fun x y hy hyx hx => (le_abs_self _).trans (hinit x y hy hyx hx)) hbe hzxe
  have hlo := local_gradient_upper (A := A) (ε := ε) (z := fun s x => -z s x)
    (zs := fun s x => -zs s x) (zx := fun s x => -zx s x) (zxx := fun s x => -zxx s x) (T := T)
    hd hr hM hT0 hL0 hA0 hA1 hε hzc.neg (fun s hs x hx => (hzs s hs x hx).neg)
    (fun s hs x hx => (hzx s hs x hx).neg) (fun s hs x hx => (hzxx s hs x hx).neg)
    (fun s hs x hx => by
      have e : -zs s x - d * -zxx s x + A s * (x * -zx s x) - ε s * -z s x
          = -(zs s x - d * zxx s x + A s * (x * zx s x) - ε s * z s x) := by ring
      rw [e, abs_neg]
      exact hG s hs x hx)
    (fun s hs x hx => by rw [abs_neg]; exact hzM s hs x hx) hsmall hLbig
    (fun x y hy hyx hx => by
      have h1 := hinit x y hy hyx hx
      have h2 := neg_le_abs (z sb x - z sb y)
      have e : -z sb x - -z sb y = -(z sb x - z sb y) := by ring
      rw [e]
      linarith) hbe hzxe.neg
  rw [abs_le]
  constructor <;> linarith

end Coupling

end ThermoBlowup
