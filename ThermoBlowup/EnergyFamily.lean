/-
Copyright (c) 2026. All rights reserved.

# Lemma `uc8:energy`, as stated, for profiles satisfying the direct hypotheses

`WeightedEnergy.lean` and `EnergyDbound.lean` prove the energy identities, `(uc8:en1)`, `(uc8:en2)`
and `(uc8:Dbound)` given a lower bound for the reaction terms. This file derives that bound from
the profile hypotheses (H1)–(H4) at the strip width `M` (`DirectHypM`), as in the paper:

* `energy_reaction_lower`: `∫w(Q_u y_u + Q_v y_v)m ≥ -[(ρ_c + (1 + L)ρ_h)‖√w Y‖² + S_b∫_{I_M}m
  + L∫_{η > M log P}wE|y_u||y_v|m]` from the cold bound `E(f + L + Lf) ≤ ρ_c`, the strip bound and
  the hot bound `Ef ≤ ρ_h`;
* `energy_H_bound`: `𝓗_w ≤ (L + 1)a^{1/4}Y_e√20 P‖√w Y‖` (Cauchy–Schwarz, `w²E ≤ 20P²w`);
* `hot_poly_moment`: `∫_{ξ}^∞ (1 + x)^k m ≤ √e e^{-a/2}∫_0^∞(1 + x)^k e^{-x²/2}` (`ξ ≥ 1`);
* `uc8_energy_profile`: Lemma `uc8:energy` for every profile satisfying `DirectHypM M` with
  `M ≥ 150`, `ν ≥ 2/3`, `λ ≥ 0.9a`, beyond explicit largeness conditions;
* `uc8_energy_family`: the lemma for the constructed family at every fixed `M ≥ 150`.
-/
import ThermoBlowup.DirectHypM
import ThermoBlowup.WeightedEnergyInt

open Real Set Filter Topology MeasureTheory

namespace ThermoBlowup

/-! ### Elementary facts -/

lemma PolyGrowth.abs' {h : ℝ → ℝ} (hp : PolyGrowth h) : PolyGrowth fun x => |h x| := by
  obtain ⟨C, J, hb⟩ := hp
  exact ⟨C, J, fun x hx => by rw [abs_abs]; exact hb x hx⟩

/-- The Gaussian weight decreases on `[0, ∞)`. -/
lemma gw_anti_nonneg {b s t : ℝ} (hb : 0 ≤ b) (hs : 0 ≤ s) (hst : s ≤ t) : gw b t ≤ gw b s := by
  unfold gw
  apply exp_le_exp.mpr
  have : s ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs hst 2
  have := mul_le_mul_of_nonneg_left this hb
  linarith

/-- Pointwise: `E(u + fv)u - LE(u + fv)v ≥ -(Ef|u||v| + LE|u||v| + LEfv²)`. -/
lemma reaction_pointwise {E f L u v : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (hL : 0 ≤ L) :
    -(E * f * (|u| * |v|) + L * E * (|u| * |v|) + L * E * f * v ^ 2) ≤
      E * (u + f * v) * u + -(L * E * (u + f * v)) * v := by
  have h1 : -(|u| * |v|) ≤ u * v := by
    have := neg_abs_le (u * v)
    rw [abs_mul] at this
    exact this
  have h2 : u * v ≤ |u| * |v| := by
    rw [← abs_mul]; exact le_abs_self _
  have e : E * (u + f * v) * u + -(L * E * (u + f * v)) * v =
      E * u ^ 2 + E * f * (u * v) - L * E * (u * v) - L * E * f * v ^ 2 := by ring
  rw [e]
  have h3 : 0 ≤ E * u ^ 2 := mul_nonneg hE (sq_nonneg u)
  have h4 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hE hf)
  rw [mul_neg] at h4
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL hE)
  linarith

/-- The reaction majorant `r = Ef|u||v| + LE|u||v| + LEfv²` is at most `E(f + L + Lf)(u² + v²)`. -/
lemma reaction_major_sq {E f L u v : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (hL : 0 ≤ L) :
    E * f * (|u| * |v|) + L * E * (|u| * |v|) + L * E * f * v ^ 2 ≤
      E * (f + L + L * f) * (u ^ 2 + v ^ 2) := by
  have h1 : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    have := two_mul_le_add_sq |u| |v|
    rw [sq_abs, sq_abs] at this
    nlinarith [abs_nonneg u, abs_nonneg v]
  have h2 : v ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u]
  have hEf : 0 ≤ E * f := mul_nonneg hE hf
  have hLE : 0 ≤ L * E := mul_nonneg hL hE
  have hLEf : 0 ≤ L * E * f := mul_nonneg hLE hf
  have k1 := mul_le_mul_of_nonneg_left h1 hEf
  have k2 := mul_le_mul_of_nonneg_left h1 hLE
  have k3 := mul_le_mul_of_nonneg_left h2 hLEf
  have e : E * (f + L + L * f) * (u ^ 2 + v ^ 2) =
      E * f * (u ^ 2 + v ^ 2) + L * E * (u ^ 2 + v ^ 2) + L * E * f * (u ^ 2 + v ^ 2) := by ring
  linarith

/-- The reaction majorant is at most `E(f + L + Lf)(|u| + |v|)²`. -/
lemma reaction_major_abs {E f L u v : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (hL : 0 ≤ L) :
    E * f * (|u| * |v|) + L * E * (|u| * |v|) + L * E * f * v ^ 2 ≤
      E * (f + L + L * f) * (|u| + |v|) ^ 2 := by
  have h1 : |u| * |v| ≤ (|u| + |v|) ^ 2 := by nlinarith [abs_nonneg u, abs_nonneg v]
  have h2 : v ^ 2 ≤ (|u| + |v|) ^ 2 := by
    rw [← sq_abs v]; nlinarith [abs_nonneg u, abs_nonneg v]
  have hEf : 0 ≤ E * f := mul_nonneg hE hf
  have hLE : 0 ≤ L * E := mul_nonneg hL hE
  have hLEf : 0 ≤ L * E * f := mul_nonneg hLE hf
  have k1 := mul_le_mul_of_nonneg_left h1 hEf
  have k2 := mul_le_mul_of_nonneg_left h1 hLE
  have k3 := mul_le_mul_of_nonneg_left h2 hLEf
  have e : E * (f + L + L * f) * (|u| + |v|) ^ 2 =
      E * f * (|u| + |v|) ^ 2 + L * E * (|u| + |v|) ^ 2 + L * E * f * (|u| + |v|) ^ 2 := by ring
  linarith

/-- On the hot side: `r ≤ ρ_h(1 + L)(u² + v²) + LE|u||v|` when `Ef ≤ ρ_h`. -/
lemma reaction_major_hot {E f L u v ρh : ℝ} (hE : 0 ≤ E) (hf : 0 ≤ f) (hL : 0 ≤ L)
    (hEf : E * f ≤ ρh) :
    E * f * (|u| * |v|) + L * E * (|u| * |v|) + L * E * f * v ^ 2 ≤
      (1 + L) * ρh * (u ^ 2 + v ^ 2) + L * E * (|u| * |v|) := by
  have h1 : |u| * |v| ≤ u ^ 2 + v ^ 2 := by
    have := two_mul_le_add_sq |u| |v|
    rw [sq_abs, sq_abs] at this
    nlinarith [abs_nonneg u, abs_nonneg v]
  have h2 : v ^ 2 ≤ u ^ 2 + v ^ 2 := by nlinarith [sq_nonneg u]
  have hs : 0 ≤ u ^ 2 + v ^ 2 := by positivity
  have hEf0 : 0 ≤ E * f := mul_nonneg hE hf
  have k1 : E * f * (|u| * |v|) ≤ ρh * (u ^ 2 + v ^ 2) :=
    mul_le_mul hEf h1 (by positivity) (hEf0.trans hEf)
  have k2 : L * E * f * v ^ 2 ≤ L * ρh * (u ^ 2 + v ^ 2) := by
    have := mul_le_mul hEf h2 (sq_nonneg v) (hEf0.trans hEf)
    have e : L * E * f * v ^ 2 = L * (E * f * v ^ 2) := by ring
    rw [e, mul_assoc L ρh]
    exact mul_le_mul_of_nonneg_left this hL
  have e : (1 + L) * ρh * (u ^ 2 + v ^ 2) = ρh * (u ^ 2 + v ^ 2) + L * ρh * (u ^ 2 + v ^ 2) := by
    ring
  linarith

/-! ### The reaction lower bound -/

set_option maxHeartbeats 3200000 in
/-- **The reaction bound of Lemma `uc8:energy`**: with `r = Ef|u||v| + LE|u||v| + LEfv²`, the cold
bound `E(f + L + Lf) ≤ ρ_c` on `[0, ξ₋]`, the strip bound `wE(f + L + Lf)(|u| + |v|)² ≤ S_b` on
`[ξ₋, ξ₊]` and the hot bound `Ef ≤ ρ_h` on `[ξ₊, ∞)`,
`∫w(Q_u u + Q_v v)m ≥ -[(ρ_c + (1 + L)ρ_h)∫w(u² + v²)m + S_b∫_{ξ₋}^{ξ₊}m + L∫_{ξ₊}^∞wE|u||v|m]`
for `Q_u = E(u + fv)`, `Q_v = -LE(u + fv)`. -/
lemma energy_reaction_lower {a L ξm ξp ρc ρh Sb : ℝ} (ha : 0 < a) (hL : 0 ≤ L)
    (hξm : 0 ≤ ξm) (hξ : ξm ≤ ξp) (hρc : 0 ≤ ρc) (hρh : 0 ≤ ρh)
    {E f u v w : ℝ → ℝ}
    (cE : ContinuousOn E (Ici 0)) (cf : ContinuousOn f (Ici 0)) (cu : ContinuousOn u (Ici 0))
    (cv : ContinuousOn v (Ici 0)) (cw : ContinuousOn w (Ici 0))
    (pE : PolyGrowth E) (pf : PolyGrowth f) (pu : PolyGrowth u) (pv : PolyGrowth v)
    (pw : PolyGrowth w)
    (hE : ∀ x, 0 ≤ x → 0 ≤ E x) (hf : ∀ x, 0 ≤ x → 0 ≤ f x) (hw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (hcold : ∀ x ∈ Icc 0 ξm, E x * (f x + L + L * f x) ≤ ρc)
    (hstrip : ∀ x ∈ Icc ξm ξp, w x * (E x * (f x + L + L * f x) * (|u x| + |v x|) ^ 2) ≤ Sb)
    (hhot : ∀ x, ξp ≤ x → E x * f x ≤ ρh) :
    -((ρc + (1 + L) * ρh) * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) +
        (Sb * (∫ x in ξm..ξp, gw a x) +
          L * ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x)) ≤
      ∫ x in Ioi 0, w x * (E x * (u x + f x * v x) * u x + -(L * E x * (u x + f x * v x)) * v x) *
        gw a x := by
  -- continuity and growth
  have cau : ContinuousOn (fun x => |u x|) (Ici 0) := continuous_abs.comp_continuousOn cu
  have cav : ContinuousOn (fun x => |v x|) (Ici 0) := continuous_abs.comp_continuousOn cv
  have pau := pu.abs'
  have pav := pv.abs'
  set r : ℝ → ℝ := fun x => E x * f x * (|u x| * |v x|) + L * E x * (|u x| * |v x|) +
    L * E x * f x * v x ^ 2 with hr
  have cr : ContinuousOn r (Ici 0) :=
    (((cE.mul cf).mul (cau.mul cav)).add ((continuousOn_const.mul cE).mul (cau.mul cav))).add
      (((continuousOn_const.mul cE).mul cf).mul (cv.pow 2))
  have pr : PolyGrowth r :=
    (((pE.mul pf).mul (pau.mul pav)).add (((PolyGrowth.const L).mul pE).mul (pau.mul pav))).add
      ((((PolyGrowth.const L).mul pE).mul pf).mul (pv.pow 2))
  -- integrable pieces
  have iR : IntegrableOn (fun x => w x * r x * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn ha (pw.mul pr) (cw.mul cr)
  have iS : IntegrableOn (fun x => w x * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn ha (pw.mul ((pu.pow 2).add (pv.pow 2)))
      (cw.mul ((cu.pow 2).add (cv.pow 2)))
  have iH : IntegrableOn (fun x => w x * E x * (|u x| * |v x|) * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn ha ((pw.mul pE).mul (pau.mul pav)) ((cw.mul cE).mul (cau.mul cav))
  have iQ : IntegrableOn (fun x => w x * (E x * (u x + f x * v x) * u x +
      -(L * E x * (u x + f x * v x)) * v x) * gw a x) (Ioi 0) := by
    refine PolyGrowth.integrableOn ha (pw.mul (((pE.mul (pu.add (pf.mul pv))).mul pu).add
      ((((PolyGrowth.const L).mul pE).mul (pu.add (pf.mul pv))).neg.mul pv)))
      (cw.mul (((cE.mul (cu.add (cf.mul cv))).mul cu).add
      ((((continuousOn_const.mul cE).mul (cu.add (cf.mul cv))).neg).mul cv)))
  have ig : IntegrableOn (fun x => gw a x) (Ioi 0) := by
    have := PolyGrowth.integrableOn ha (PolyGrowth.const 1) continuousOn_const
    simpa using this
  -- the pointwise lower bound
  have hlow : -(∫ x in Ioi 0, w x * r x * gw a x) ≤
      ∫ x in Ioi 0, w x * (E x * (u x + f x * v x) * u x + -(L * E x * (u x + f x * v x)) * v x) *
        gw a x := by
    rw [← integral_neg]
    refine setIntegral_mono_on iR.neg iQ measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    have h := reaction_pointwise (u := u x) (v := v x) (hE x hx0) (hf x hx0) hL
    have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (hw x hx0))
      (gw_pos a x).le
    have e : w x * -(E x * f x * (|u x| * |v x|) + L * E x * (|u x| * |v x|) +
        L * E x * f x * v x ^ 2) * gw a x = -(w x * r x * gw a x) := by
      simp only [hr]; ring
    rw [e] at h'
    exact h'
  -- split the majorant integral
  have iRm : IntegrableOn (fun x => w x * r x * gw a x) (Ioi ξm) := iR.mono_set (Ioi_subset_Ioi hξm)
  have iRp : IntegrableOn (fun x => w x * r x * gw a x) (Ioi ξp) :=
    iR.mono_set (Ioi_subset_Ioi (hξm.trans hξ))
  have split1 := intervalIntegral.integral_interval_add_Ioi iR iRm
  have split2 := intervalIntegral.integral_interval_add_Ioi iRm iRp
  -- (i) the cold piece
  have hcoldI : ∫ x in (0 : ℝ)..ξm, w x * r x * gw a x ≤
      ρc * ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x := by
    have iRc : IntervalIntegrable (fun x => w x * r x * gw a x) volume 0 ξm :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hξm).mpr (iR.mono_set Ioc_subset_Ioi_self)
    have iSc : IntervalIntegrable (fun x => ρc * (w x * (u x ^ 2 + v x ^ 2) * gw a x)) volume 0 ξm :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hξm).mpr
        (iS.mono_set Ioc_subset_Ioi_self)).const_mul ρc
    have h1 : ∫ x in (0 : ℝ)..ξm, w x * r x * gw a x ≤
        ∫ x in (0 : ℝ)..ξm, ρc * (w x * (u x ^ 2 + v x ^ 2) * gw a x) := by
      refine intervalIntegral.integral_mono_on hξm iRc iSc fun x hx => ?_
      have hx0 : 0 ≤ x := hx.1
      have hm := reaction_major_sq (u := u x) (v := v x) (hE x hx0) (hf x hx0) hL
      have hc := hcold x hx
      have hs : 0 ≤ u x ^ 2 + v x ^ 2 := by positivity
      have h2 : r x ≤ ρc * (u x ^ 2 + v x ^ 2) :=
        hm.trans (mul_le_mul_of_nonneg_right hc hs)
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (hw x hx0))
        (gw_pos a x).le
      calc w x * r x * gw a x ≤ w x * (ρc * (u x ^ 2 + v x ^ 2)) * gw a x := h3
        _ = ρc * (w x * (u x ^ 2 + v x ^ 2) * gw a x) := by ring
    rw [intervalIntegral.integral_const_mul] at h1
    have h2 : ∫ x in (0 : ℝ)..ξm, w x * (u x ^ 2 + v x ^ 2) * gw a x ≤
        ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x := by
      rw [intervalIntegral.integral_of_le hξm]
      refine setIntegral_mono_set iS ?_ (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun x hx => mul_nonneg (mul_nonneg (hw x (le_of_lt hx)) (by positivity))
        (gw_pos a x).le
    calc ∫ x in (0 : ℝ)..ξm, w x * r x * gw a x
        ≤ ρc * ∫ x in (0 : ℝ)..ξm, w x * (u x ^ 2 + v x ^ 2) * gw a x := h1
      _ ≤ ρc * ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x :=
          mul_le_mul_of_nonneg_left h2 hρc
  -- (ii) the strip piece
  have hstripI : ∫ x in ξm..ξp, w x * r x * gw a x ≤ Sb * ∫ x in ξm..ξp, gw a x := by
    have iRs : IntervalIntegrable (fun x => w x * r x * gw a x) volume ξm ξp :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hξ).mpr
        (iR.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hξm)))
    have igs : IntervalIntegrable (fun x => Sb * gw a x) volume ξm ξp :=
      ((continuous_gw a).intervalIntegrable ξm ξp).const_mul Sb
    have h1 : ∫ x in ξm..ξp, w x * r x * gw a x ≤ ∫ x in ξm..ξp, Sb * gw a x := by
      refine intervalIntegral.integral_mono_on hξ iRs igs fun x hx => ?_
      have hx0 : 0 ≤ x := hξm.trans hx.1
      have hm := reaction_major_abs (u := u x) (v := v x) (hE x hx0) (hf x hx0) hL
      have h2 : w x * r x ≤ Sb :=
        (mul_le_mul_of_nonneg_left hm (hw x hx0)).trans (hstrip x hx)
      exact mul_le_mul_of_nonneg_right h2 (gw_pos a x).le
    rwa [intervalIntegral.integral_const_mul] at h1
  -- (iii) the hot piece
  have hhotI : ∫ x in Ioi ξp, w x * r x * gw a x ≤
      (1 + L) * ρh * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) +
        L * ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x := by
    have iSp : IntegrableOn (fun x => w x * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi ξp) :=
      iS.mono_set (Ioi_subset_Ioi (hξm.trans hξ))
    have iHp : IntegrableOn (fun x => w x * E x * (|u x| * |v x|) * gw a x) (Ioi ξp) :=
      iH.mono_set (Ioi_subset_Ioi (hξm.trans hξ))
    have h1 : ∫ x in Ioi ξp, w x * r x * gw a x ≤
        ∫ x in Ioi ξp, ((1 + L) * ρh * (w x * (u x ^ 2 + v x ^ 2) * gw a x) +
          L * (w x * E x * (|u x| * |v x|) * gw a x)) := by
      refine setIntegral_mono_on iRp ((iSp.const_mul _).add (iHp.const_mul _)) measurableSet_Ioi
        fun x hx => ?_
      have hx0 : 0 ≤ x := (hξm.trans hξ).trans (le_of_lt hx)
      have hm := reaction_major_hot (u := u x) (v := v x) (hE x hx0) (hf x hx0) hL
        (hhot x (le_of_lt hx))
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (hw x hx0))
        (gw_pos a x).le
      calc w x * r x * gw a x ≤ w x * ((1 + L) * ρh * (u x ^ 2 + v x ^ 2) +
            L * E x * (|u x| * |v x|)) * gw a x := h3
        _ = (1 + L) * ρh * (w x * (u x ^ 2 + v x ^ 2) * gw a x) +
            L * (w x * E x * (|u x| * |v x|) * gw a x) := by ring
    rw [integral_add (iSp.const_mul _) (iHp.const_mul _), integral_const_mul,
      integral_const_mul] at h1
    have h2 : ∫ x in Ioi ξp, w x * (u x ^ 2 + v x ^ 2) * gw a x ≤
        ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x := by
      refine setIntegral_mono_set iS ?_ (Filter.Eventually.of_forall (Ioi_subset_Ioi (hξm.trans hξ)))
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun x hx => mul_nonneg (mul_nonneg (hw x (le_of_lt hx)) (by positivity))
        (gw_pos a x).le
    have h3 : 0 ≤ (1 + L) * ρh := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    linarith
  -- assemble
  have htot : ∫ x in Ioi 0, w x * r x * gw a x ≤
      (ρc + (1 + L) * ρh) * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) +
        (Sb * (∫ x in ξm..ξp, gw a x) +
          L * ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x) := by
    rw [← split1, ← split2]
    have e : (ρc + (1 + L) * ρh) * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) =
        ρc * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) +
          (1 + L) * ρh * (∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := by ring
    linarith
  linarith

/-! ### Hot moments and the bound on `𝓗_w` -/

/-- `∫_ξ^∞ (1 + x)^k e^{-ax²/2} ≤ √e e^{-a/2} ∫_0^∞ (1 + x)^k e^{-x²/2}` for `a ≥ 1`, `ξ ≥ 1`. -/
lemma hot_poly_moment {a ξ : ℝ} (ha : 1 ≤ a) (hξ : 1 ≤ ξ) (k : ℕ) :
    ∫ x in Ioi ξ, (1 + x) ^ k * gw a x ≤
      exp (1 / 2) * exp (-(a / 2)) * ∫ x in Ioi 0, (1 + x) ^ k * gw 1 x := by
  have pk : PolyGrowth (fun x : ℝ => (1 + x) ^ k) :=
    ((PolyGrowth.const 1).add PolyGrowth.id').pow k
  have ck : ContinuousOn (fun x : ℝ => (1 + x) ^ k) (Ici 0) :=
    ((continuous_const.add continuous_id).pow k).continuousOn
  have i1 : IntegrableOn (fun x => (1 + x) ^ k * gw 1 x) (Ioi 0) :=
    PolyGrowth.integrableOn one_pos pk ck
  have ia : IntegrableOn (fun x => (1 + x) ^ k * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn (by linarith) pk ck
  have hsub : Ioi ξ ⊆ Ioi 0 := Ioi_subset_Ioi (by linarith)
  have hpt : ∀ x ∈ Ioi ξ, (1 + x) ^ k * gw a x ≤
      exp (1 / 2) * exp (-(a / 2)) * ((1 + x) ^ k * gw 1 x) := by
    intro x hx
    have hx1 : 1 ≤ x := hξ.trans (le_of_lt hx)
    have hg : gw a x ≤ exp (1 / 2) * exp (-(a / 2)) * gw 1 x := by
      unfold gw
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      have h1 : 0 ≤ (a - 1) * (x ^ 2 - 1) := mul_nonneg (by linarith) (by nlinarith)
      have e : (a - 1) * (x ^ 2 - 1) = a * x ^ 2 - a - x ^ 2 + 1 := by ring
      linarith
    have hp : 0 ≤ (1 + x) ^ k := by positivity
    calc (1 + x) ^ k * gw a x ≤ (1 + x) ^ k * (exp (1 / 2) * exp (-(a / 2)) * gw 1 x) :=
          mul_le_mul_of_nonneg_left hg hp
      _ = exp (1 / 2) * exp (-(a / 2)) * ((1 + x) ^ k * gw 1 x) := by ring
  have h1 : ∫ x in Ioi ξ, (1 + x) ^ k * gw a x ≤
      ∫ x in Ioi ξ, exp (1 / 2) * exp (-(a / 2)) * ((1 + x) ^ k * gw 1 x) :=
    setIntegral_mono_on (ia.mono_set hsub) ((i1.mono_set hsub).const_mul _) measurableSet_Ioi hpt
  rw [integral_const_mul] at h1
  have h2 : ∫ x in Ioi ξ, (1 + x) ^ k * gw 1 x ≤ ∫ x in Ioi 0, (1 + x) ^ k * gw 1 x := by
    refine setIntegral_mono_set i1 ?_ (Filter.Eventually.of_forall hsub)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => by
      have : (0 : ℝ) < x := hx
      exact mul_nonneg (by positivity) (gw_pos 1 x).le
  have h3 : 0 ≤ exp (1 / 2) * exp (-(a / 2)) := by positivity
  have h4 := mul_le_mul_of_nonneg_left h2 h3
  linarith

/-- `√E` has polynomial growth when `E` does. -/
lemma PolyGrowth.sqrt' {E : ℝ → ℝ} (hp : PolyGrowth E) : PolyGrowth fun x => √(E x) := by
  obtain ⟨C, J, hb⟩ := hp
  have hC : 0 ≤ C := by
    have := hb 0 le_rfl
    simp only [add_zero, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  refine ⟨1 + C, J, fun x hx => ?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : √(E x) ≤ √(|E x|) := Real.sqrt_le_sqrt (le_abs_self _)
  have h2 : √(|E x|) ≤ 1 + |E x| :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg (E x)]⟩
  have h3 : (1 : ℝ) ≤ (1 + x) ^ J := one_le_pow₀ (by linarith)
  have h4 := hb x hx
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The bound on `𝓗_w`**: `∫_{ξ₊}^∞ wE|u||v|m ≤ ‖√E u‖·√20 P‖√w Y‖` when `w²E ≤ 20P²w` there
(Cauchy–Schwarz). -/
lemma energy_H_bound {a P ξp Ye : ℝ} (ha : 0 < a) (hξp : 0 ≤ ξp) (hP : 0 ≤ P)
    {E u v w : ℝ → ℝ}
    (cE : ContinuousOn E (Ici 0)) (cu : ContinuousOn u (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (cw : ContinuousOn w (Ici 0))
    (pE : PolyGrowth E) (pu : PolyGrowth u) (pv : PolyGrowth v) (pw : PolyGrowth w)
    (hE : ∀ x, 0 ≤ x → 0 ≤ E x) (hw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (hww : ∀ x, ξp ≤ x → w x ^ 2 * E x ≤ 20 * P ^ 2 * w x)
    (hYe : √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye) :
    ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x ≤
      a ^ (1 / 4 : ℝ) * Ye * (√20 * P) * √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := by
  have hsub : Ioi ξp ⊆ Ioi 0 := Ioi_subset_Ioi hξp
  have cs : ContinuousOn (fun x => √(E x)) (Ici 0) := Real.continuous_sqrt.comp_continuousOn cE
  have ps := pE.sqrt'
  have cau : ContinuousOn (fun x => |u x|) (Ici 0) := continuous_abs.comp_continuousOn cu
  have cav : ContinuousOn (fun x => |v x|) (Ici 0) := continuous_abs.comp_continuousOn cv
  have pau := pu.abs'
  have pav := pv.abs'
  set A : ℝ → ℝ := fun x => √(E x) * |u x| with hA
  set C : ℝ → ℝ := fun x => w x * √(E x) * |v x| with hC
  have cA : ContinuousOn A (Ici 0) := cs.mul cau
  have cC : ContinuousOn C (Ici 0) := (cw.mul cs).mul cav
  have pA : PolyGrowth A := ps.mul pau
  have pC : PolyGrowth C := (pw.mul ps).mul pav
  have z0 : PolyGrowth (fun _ : ℝ => (0 : ℝ)) := PolyGrowth.const 0
  have cz : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Ici 0) := continuousOn_const
  have hAB : IntegrableOn (fun x => (A x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha ((pA.pow 2).add (z0.pow 2)) ((cA.pow 2).add (cz.pow 2))).mono_set
      hsub
  have hCD : IntegrableOn (fun x => (C x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha ((pC.pow 2).add (z0.pow 2)) ((cC.pow 2).add (cz.pow 2))).mono_set
      hsub
  have hX : IntegrableOn (fun x => (A x * C x + (fun _ : ℝ => (0 : ℝ)) x *
      (fun _ : ℝ => (0 : ℝ)) x) * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha ((pA.mul pC).add (z0.mul z0)) ((cA.mul cC).add (cz.mul cz))).mono_set
      hsub
  have hcs := pair_cs measurableSet_Ioi (fun x _ => (gw_pos a x).le) hAB hCD hX
  -- identify the three integrands
  have e1 : ∫ x in Ioi ξp, (A x * C x + (fun _ : ℝ => (0 : ℝ)) x * (fun _ : ℝ => (0 : ℝ)) x) *
      gw a x = ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := hξp.trans (le_of_lt hx)
    have hs := Real.mul_self_sqrt (hE x hx0)
    show (√(E x) * |u x| * (w x * √(E x) * |v x|) + 0 * 0) * gw a x =
      w x * E x * (|u x| * |v x|) * gw a x
    calc (√(E x) * |u x| * (w x * √(E x) * |v x|) + 0 * 0) * gw a x =
        w x * (√(E x) * √(E x)) * (|u x| * |v x|) * gw a x := by ring
      _ = w x * E x * (|u x| * |v x|) * gw a x := by rw [hs]
  have e2 : ∫ x in Ioi ξp, (A x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x =
      ∫ x in Ioi ξp, E x * u x ^ 2 * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := hξp.trans (le_of_lt hx)
    show ((√(E x) * |u x|) ^ 2 + 0 ^ 2) * gw a x = E x * u x ^ 2 * gw a x
    rw [mul_pow, Real.sq_sqrt (hE x hx0), sq_abs]; ring
  have e3 : ∫ x in Ioi ξp, (C x ^ 2 + (fun _ : ℝ => (0 : ℝ)) x ^ 2) * gw a x =
      ∫ x in Ioi ξp, w x ^ 2 * E x * v x ^ 2 * gw a x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := hξp.trans (le_of_lt hx)
    show ((w x * √(E x) * |v x|) ^ 2 + 0 ^ 2) * gw a x = w x ^ 2 * E x * v x ^ 2 * gw a x
    rw [mul_pow, mul_pow, Real.sq_sqrt (hE x hx0), sq_abs]; ring
  rw [e1, e2, e3] at hcs
  -- the first factor
  have iEu : IntegrableOn (fun x => E x * u x ^ 2 * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn ha (pE.mul (pu.pow 2)) (cE.mul (cu.pow 2))
  have f1 : √(∫ x in Ioi ξp, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye := by
    refine le_trans (Real.sqrt_le_sqrt ?_) hYe
    refine setIntegral_mono_set iEu ?_ (Filter.Eventually.of_forall hsub)
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => mul_nonneg (mul_nonneg (hE x (le_of_lt hx)) (sq_nonneg _))
      (gw_pos a x).le
  -- the second factor
  have iS : IntegrableOn (fun x => w x * (u x ^ 2 + v x ^ 2) * gw a x) (Ioi 0) :=
    PolyGrowth.integrableOn ha (pw.mul ((pu.pow 2).add (pv.pow 2)))
      (cw.mul ((cu.pow 2).add (cv.pow 2)))
  have iW : IntegrableOn (fun x => w x ^ 2 * E x * v x ^ 2 * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha (((pw.pow 2).mul pE).mul (pv.pow 2))
      (((cw.pow 2).mul cE).mul (cv.pow 2))).mono_set hsub
  have f2 : ∫ x in Ioi ξp, w x ^ 2 * E x * v x ^ 2 * gw a x ≤
      (√20 * P) ^ 2 * ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x := by
    have hsq : (√20 * P) ^ 2 = 20 * P ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    rw [hsq]
    have h1 : ∫ x in Ioi ξp, w x ^ 2 * E x * v x ^ 2 * gw a x ≤
        ∫ x in Ioi ξp, 20 * P ^ 2 * (w x * (u x ^ 2 + v x ^ 2) * gw a x) := by
      refine setIntegral_mono_on iW ((iS.mono_set hsub).const_mul _) measurableSet_Ioi
        fun x hx => ?_
      have hx0 : 0 ≤ x := hξp.trans (le_of_lt hx)
      have h2 := hww x (le_of_lt hx)
      have hv2 : v x ^ 2 ≤ u x ^ 2 + v x ^ 2 := by nlinarith [sq_nonneg (u x)]
      have h3 : w x ^ 2 * E x * v x ^ 2 ≤ 20 * P ^ 2 * w x * (u x ^ 2 + v x ^ 2) :=
        mul_le_mul h2 hv2 (sq_nonneg _) (by have := hw x hx0; positivity)
      have h4 := mul_le_mul_of_nonneg_right h3 (gw_pos a x).le
      calc w x ^ 2 * E x * v x ^ 2 * gw a x ≤ 20 * P ^ 2 * w x * (u x ^ 2 + v x ^ 2) * gw a x :=
            h4
        _ = 20 * P ^ 2 * (w x * (u x ^ 2 + v x ^ 2) * gw a x) := by ring
    rw [integral_const_mul] at h1
    have h2 : ∫ x in Ioi ξp, w x * (u x ^ 2 + v x ^ 2) * gw a x ≤
        ∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x := by
      refine setIntegral_mono_set iS ?_ (Filter.Eventually.of_forall hsub)
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      exact ae_of_all _ fun x hx => mul_nonneg (mul_nonneg (hw x (le_of_lt hx)) (by positivity))
        (gw_pos a x).le
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 20 * P ^ 2)
    linarith
  have f2' : √(∫ x in Ioi ξp, w x ^ 2 * E x * v x ^ 2 * gw a x) ≤
      √20 * P * √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := by
    have h := Real.sqrt_le_sqrt f2
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at h
    exact h
  have hA0 : 0 ≤ a ^ (1 / 4 : ℝ) * Ye := le_trans (Real.sqrt_nonneg _) hYe
  calc ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x
      ≤ √(∫ x in Ioi ξp, E x * u x ^ 2 * gw a x) *
          √(∫ x in Ioi ξp, w x ^ 2 * E x * v x ^ 2 * gw a x) := hcs
    _ ≤ (a ^ (1 / 4 : ℝ) * Ye) *
          (√20 * P * √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x)) :=
        mul_le_mul f1 f2' (Real.sqrt_nonneg _) hA0
    _ = a ^ (1 / 4 : ℝ) * Ye * (√20 * P) *
          √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := by ring

/-! ### Lemma `uc8:energy` for profiles satisfying the direct hypotheses -/

/-- `𝓗_w = (L + 1)∫_{η > M log P} wE|y_u||y_v|m`, `L = 1/ν`, `η = c₀ + P(x - 1)`. -/
noncomputable def energyHw (a ν M P : ℝ) (w E u v : ℝ → ℝ) : ℝ :=
  (ν⁻¹ + 1) * ∫ x in Ioi (1 + (M * log P - innerC0) / P), w x * E x * (|u x| * |v x|) * gw a x

/-- The strip constant `N(a) = 2700Ma³(4 + 3Ma)` of `(uc8:en1)`, `(uc8:en2)`. -/
noncomputable def energyN0 (M a : ℝ) : ℝ := 2700 * M * a ^ 3 * (4 + 3 * M * a)

/-- The constant of the pointwise variant, `10⁴∫_0^∞(1 + x)^{2J+2}e^{-x²/2}`. -/
noncomputable def energyNJ (J : ℕ) : ℝ :=
  10 ^ 4 * ∫ x in Ioi (0 : ℝ), (1 + x) ^ (2 * J + 2) * gw 1 x

/-- The facts on a profile satisfying `DirectHypM` used in Lemma `uc8:energy`. -/
structure EnergyRegions (M a ν μ P Cq : ℝ) (E f : ℝ → ℝ) : Prop where
  ha : 400 ≤ a
  hν0 : 0 < ν
  hν1 : ν ≤ 1
  hP : 160801 ≤ P
  hμ0 : 0 ≤ μ
  hμ1 : μ ≤ 1
  hL1 : 1 ≤ ν⁻¹
  hL2 : ν⁻¹ ≤ 3 / 2
  hξm : 0 ≤ 1 + (-(M * log P) - innerC0) / P
  hξ : 1 + (-(M * log P) - innerC0) / P ≤ 1 + (M * log P - innerC0) / P
  hξp1 : 1 ≤ 1 + (M * log P - innerC0) / P
  hξp2 : 1 + (M * log P - innerC0) / P ≤ 2
  hE0 : ∀ x, 0 ≤ x → 0 ≤ E x
  hEP : ∀ x, 0 ≤ x → E x ≤ P ^ 2 / 2
  hf0 : ∀ x, 0 ≤ x → 0 ≤ f x
  cE : ContinuousOn E (Ici 0)
  cf : ContinuousOn f (Ici 0)
  pE : PolyGrowth E
  pf : PolyGrowth f
  hcold : ∀ x ∈ Icc 0 (1 + (-(M * log P) - innerC0) / P),
    E x * (f x + ν⁻¹ + ν⁻¹ * f x) ≤ 5 * Cq * P ^ 3 * exp (-(M * log P))
  hhot : ∀ x, 1 + (M * log P - innerC0) / P ≤ x →
    E x * f x ≤ 12 * P ^ 2 * exp (-((M * log P - 20) / 50)) + exp (-(P / 50))
  hstripf : ∀ x ∈ Icc (1 + (-(M * log P) - innerC0) / P) (1 + (M * log P - innerC0) / P),
    E x * (f x + ν⁻¹ + ν⁻¹ * f x) ≤ P ^ 2 * (4 + 3 * M * a) ∧
      |innerC0 + P * (x - 1)| ≤ M * log P
  hρc : 0 ≤ 5 * Cq * P ^ 3 * exp (-(M * log P)) ∧ 5 * Cq * P ^ 3 * exp (-(M * log P)) ≤ 1 / 40
  hρh : 12 * P ^ 2 * exp (-((M * log P - 20) / 50)) + exp (-(P / 50)) ≤ 1 / 40
  hgs : ∫ x in (1 + (-(M * log P) - innerC0) / P)..(1 + (M * log P - innerC0) / P), gw a x ≤
    240 * exp 1 * M * a ^ 3 / P ^ 2
  hm1 : exp (-(a / 2)) ≤ 120 * a ^ 2 / P
  hEhot : ∀ x, 1 + (M * log P - innerC0) / P ≤ x → x ^ 2 * E x ≤ 20 * P ^ 2

set_option maxHeartbeats 8000000 in
/-- The region facts follow from `DirectHypM` at `M ≥ 150`, `ν ≥ 2/3`, beyond explicit
largeness conditions. -/
theorem energy_regions {M a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM M a ν μ P innerC0 Cq E F f f') (hM : 150 ≤ M) (hν : 2 / 3 ≤ ν)
    (hCqP : Cq * a ^ 6 ≤ P) (hPa2 : a * (M * log P + 1) ≤ P) (hPbig : 10 ^ 5 * a ^ 6 ≤ P) :
    EnergyRegions M a ν μ P Cq E f := by
  have ha := H.ha
  have ha0 : 0 < a := by linarith
  have hν0 : 0 < ν := by linarith
  have hν1 : ν ≤ 1 := H.hν2.le
  have hPl := P_large H.ha H.hPa.1
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hlogP : 0 ≤ log P := Real.log_nonneg hP1
  have hlog1 : 1 ≤ log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogPa : log P ≤ a := by
    have := Real.log_le_log hP0 H.hPa.2
    rwa [Real.log_exp] at this
  have hL1 : 1 ≤ ν⁻¹ := by
    have := one_div_le_one_div_of_le hν0 hν1
    simpa using this
  have hL2 : ν⁻¹ ≤ 3 / 2 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2 / 3) hν
    rw [one_div] at this
    norm_num at this
    linarith
  set Z := M * log P with hZdef
  have hZ : 150 ≤ Z := by
    have := mul_le_mul hM hlog1 (by norm_num) (by linarith)
    linarith
  have hZa : Z ≤ M * a := mul_le_mul_of_nonneg_left hlogPa (by linarith)
  have hc := innerC0_bounds
  have hcut := H.hcut
  -- the cut points
  have hξm : 0 ≤ 1 + (-Z - innerC0) / P := by
    have : -1 ≤ (-Z - innerC0) / P := by rw [le_div_iff₀ hP0]; linarith
    linarith
  have hξ : 1 + (-Z - innerC0) / P ≤ 1 + (Z - innerC0) / P := by
    have : (-Z - innerC0) / P ≤ (Z - innerC0) / P := div_le_div_of_nonneg_right (by linarith)
      hP0.le
    linarith
  have hξp1 : 1 ≤ 1 + (Z - innerC0) / P := by
    have : 0 ≤ (Z - innerC0) / P := div_nonneg (by linarith) hP0.le
    linarith
  have hξp2 : 1 + (Z - innerC0) / P ≤ 2 := by
    have : (Z - innerC0) / P ≤ 1 := by rw [div_le_iff₀ hP0]; linarith
    linarith
  -- the profile facts
  have hE0 : ∀ x, 0 ≤ x → 0 ≤ E x := fun x hx => (H.hE x hx).1
  have hEP : ∀ x, 0 ≤ x → E x ≤ P ^ 2 / 2 := fun x hx => by
    have h := (H.hE x hx).2
    have : ν * P ^ 2 / 2 ≤ P ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hν1 (sq_nonneg P)
      linarith
    linarith
  have hf0 : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => (H.henv x hx).1.le
  have hf00 : 0 < f 0 := (H.henv 0 le_rfl).1
  have pE : PolyGrowth E := ⟨P ^ 2 / 2, 0, fun x hx => by
    rw [abs_of_nonneg (hE0 x hx), pow_zero, mul_one]; exact hEP x hx⟩
  have pf : PolyGrowth f := ⟨f 0, 1, fun x hx => by
    rw [abs_of_nonneg (hf0 x hx), pow_one]
    have h1 := (H.henv x hx).2
    have h2 : (1 + x) ^ (1 / 4 : ℝ) ≤ 1 + x := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ 1 + x)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have := mul_le_mul_of_nonneg_left h2 hf00.le
    linarith⟩
  -- `μ`
  have hμ0 : 0 ≤ μ := le_trans (by positivity) H.hμ.1
  have hμ1 : μ ≤ 1 := by
    have h1 := H.hμ.2
    have h2 : P ^ (-(1 / ν)) ≤ P ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by
        have : 1 ≤ 1 / ν := by rw [one_div]; exact hL1
        linarith)
    rw [Real.rpow_neg_one] at h2
    have h3 : 10 ^ 5 * a ^ 6 * P ^ (-(1 / ν)) ≤ 10 ^ 5 * a ^ 6 * P⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : 10 ^ 5 * a ^ 6 * P⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hP0]; exact hPbig
    linarith
  -- `Cq ≥ 0`
  have hCq0 : 0 ≤ Cq := by
    have h := H.hH4 0 ⟨le_rfl, hξm⟩
    have h0 := hE0 0 le_rfl
    have hpos : 0 < P ^ 2 * exp (-(M * log P)) := by positivity
    by_contra hneg
    push Not at hneg
    have : Cq * P ^ 2 * exp (-(M * log P)) < 0 := by
      rw [mul_assoc]; exact mul_neg_of_neg_of_pos hneg hpos
    linarith
  -- `P³e^{-Z} ≤ 1/P` and `e^{-(Z - 20)/50} ≤ 2/P³`
  have hexpZ : P ^ 3 * exp (-Z) ≤ 1 / P := by
    have e1 : P ^ 3 = exp (3 * log P) := by
      rw [← Real.exp_log hP0]; rw [← Real.exp_nat_mul]; simp [Real.exp_log hP0]
    have e2 : 1 / P = exp (-(log P)) := by rw [Real.exp_neg, Real.exp_log hP0, one_div]
    rw [e1, e2, ← exp_add]
    apply exp_le_exp.mpr
    have : 4 * log P ≤ Z := by
      have := mul_le_mul_of_nonneg_right (by linarith : (4 : ℝ) ≤ M) hlogP
      linarith
    linarith
  have hexpZ50 : P ^ 2 * exp (-((Z - 20) / 50)) ≤ 2 / P := by
    have e1 : P ^ 2 = exp (2 * log P) := by
      rw [← Real.exp_log hP0]; rw [← Real.exp_nat_mul]; simp [Real.exp_log hP0]
    have e2 : 2 / P = exp (log 2 + -(log P)) := by
      rw [exp_add, Real.exp_log (by norm_num), Real.exp_neg, Real.exp_log hP0, div_eq_mul_inv]
    rw [e1, e2, ← exp_add]
    apply exp_le_exp.mpr
    have h1 : 3 * log P ≤ Z / 50 := by
      have := mul_le_mul_of_nonneg_right hM hlogP
      linarith
    have h2 : (2 : ℝ) / 5 ≤ log 2 := by
      have := Real.log_two_gt_d9; linarith
    linarith
  have hexpP : exp (-(P / 50)) ≤ 50 / P := by
    have h1 : P / 50 ≤ exp (P / 50) := by
      have := Real.add_one_le_exp (P / 50); linarith
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (exp_pos _) hP0]
    linarith
  refine
    { ha := ha
      hν0 := hν0
      hν1 := hν1
      hP := hPl
      hμ0 := hμ0
      hμ1 := hμ1
      hL1 := hL1
      hL2 := hL2
      hξm := hξm
      hξ := hξ
      hξp1 := hξp1
      hξp2 := hξp2
      hE0 := hE0
      hEP := hEP
      hf0 := hf0
      cE := H.hEc
      cf := H.hfc
      pE := pE
      pf := pf
      hcold := ?_
      hhot := ?_
      hstripf := ?_
      hρc := ?_
      hρh := ?_
      hgs := ?_
      hm1 := ?_
      hEhot := ?_ }
  · -- the cold side
    intro x hx
    have hE := H.hH4 x hx
    have hf1 : f x ≤ P := (H.hfcold x hx).trans H.hf0
    have hfx := hf0 x hx.1
    have hs : f x + ν⁻¹ + ν⁻¹ * f x ≤ 5 * P := by nlinarith
    have hs0 : 0 ≤ f x + ν⁻¹ + ν⁻¹ * f x := by positivity
    calc E x * (f x + ν⁻¹ + ν⁻¹ * f x) ≤ (Cq * P ^ 2 * exp (-Z)) * (5 * P) :=
          mul_le_mul hE hs hs0 (le_trans (hE0 x hx.1) hE)
      _ = 5 * Cq * P ^ 3 * exp (-Z) := by ring
  · -- the hot side
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hEf0 : 0 ≤ E x * f x := mul_nonneg (hE0 x hx0) (hf0 x hx0)
    have hA0 : 0 ≤ 12 * P ^ 2 * exp (-((Z - 20) / 50)) := by positivity
    have hB0 : 0 ≤ exp (-(P / 50)) := (exp_pos _).le
    rcases le_total x 2 with h2 | h2
    · have hη : Z ≤ innerC0 + P * (x - 1) := by
        have : P * ((Z - innerC0) / P) ≤ P * (x - 1) := mul_le_mul_of_nonneg_left (by linarith)
          hP0.le
        rw [mul_div_cancel₀ _ hP0.ne'] at this
        linarith
      have hf := H.hH3iii x (by linarith) h2
      have hf' : f x ≤ 23 * exp (-((Z - 20) / 50)) := by
        refine hf.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num))
        have : (Z - 20) / 50 ≤ (innerC0 + P * (x - 1) - 20) / 50 :=
          div_le_div_of_nonneg_right (by linarith) (by norm_num)
        linarith
      have h1 : E x * f x ≤ P ^ 2 / 2 * (23 * exp (-((Z - 20) / 50))) :=
        mul_le_mul (hEP x hx0) hf' (hf0 x hx0) (by positivity)
      have h3 : P ^ 2 / 2 * (23 * exp (-((Z - 20) / 50))) ≤ 12 * P ^ 2 * exp (-((Z - 20) / 50)) := by
        have : 0 ≤ P ^ 2 * exp (-((Z - 20) / 50)) := by positivity
        nlinarith
      linarith
    · have h := H.hH3iv x h2
      have h3 : exp (-(P / 50)) / (1 + x) ≤ exp (-(P / 50)) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith [exp_pos (-(P / 50))]
      linarith
  · -- the strip
    intro x hx
    have hx0 : 0 ≤ x := hξm.trans hx.1
    set η := innerC0 + P * (x - 1) with hηdef
    have hη1 : -Z ≤ η := by
      have : P * ((-Z - innerC0) / P) ≤ P * (x - 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.1]) hP0.le
      rw [mul_div_cancel₀ _ hP0.ne'] at this
      linarith
    have hη2 : η ≤ Z := by
      have : P * (x - 1) ≤ P * ((Z - innerC0) / P) :=
        mul_le_mul_of_nonneg_left (by linarith [hx.2]) hP0.le
      rw [mul_div_cancel₀ _ hP0.ne'] at this
      linarith
    have hηa : |η| ≤ Z := abs_le.mpr ⟨hη1, hη2⟩
    refine ⟨?_, hηa⟩
    have hxη : 1 + (η - innerC0) / P = x := by
      rw [hηdef]; field_simp; ring
    have h2 := H.hH2 η hηa
    rw [hxη] at h2
    have hδ : Cq * a ^ 6 / P * (1 + |η|) ≤ 1 + |η| := by
      have : Cq * a ^ 6 / P ≤ 1 := by rw [div_le_one hP0]; exact hCqP
      have h0 : 0 ≤ 1 + |η| := by positivity
      nlinarith
    have hθ := innerTheta_le_one_add_abs η
    have hfx : f x ≤ 2 * (1 + M * a) := by
      have := le_abs_self (f x - innerTheta η)
      have := abs_nonneg (E x / (ν * P ^ 2) - innerQ η)
      linarith
    have hfx0 := hf0 x hx0
    have hs : f x + ν⁻¹ + ν⁻¹ * f x ≤ 3 / 2 + 5 / 2 * f x := by nlinarith
    have hs0 : 0 ≤ f x + ν⁻¹ + ν⁻¹ * f x := by positivity
    have hMa : 0 ≤ M * a := by positivity
    calc E x * (f x + ν⁻¹ + ν⁻¹ * f x) ≤ P ^ 2 / 2 * (3 / 2 + 5 / 2 * (2 * (1 + M * a))) := by
          refine mul_le_mul (hEP x hx0) (hs.trans ?_) hs0 (by positivity)
          linarith
      _ ≤ P ^ 2 * (4 + 3 * M * a) := by nlinarith [sq_nonneg P]
  · -- `ρ_c ≤ 1/40`
    have h1 : 5 * Cq * P ^ 3 * exp (-Z) ≤ 5 * Cq * (1 / P) := by
      have := mul_le_mul_of_nonneg_left hexpZ (by positivity : (0 : ℝ) ≤ 5 * Cq)
      calc 5 * Cq * P ^ 3 * exp (-Z) = 5 * Cq * (P ^ 3 * exp (-Z)) := by ring
        _ ≤ 5 * Cq * (1 / P) := this
    have h2 : 5 * Cq * (1 / P) ≤ 1 / 40 := by
      rw [mul_one_div, div_le_div_iff₀ hP0 (by norm_num)]
      have ha6 : a ≤ a ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
      have : Cq * 200 ≤ Cq * a ^ 6 := mul_le_mul_of_nonneg_left (by linarith) hCq0
      linarith
    exact ⟨by positivity, h1.trans h2⟩
  · -- `ρ_h ≤ 1/40`
    have h1 : 12 * P ^ 2 * exp (-((Z - 20) / 50)) ≤ 24 / P := by
      have := mul_le_mul_of_nonneg_left hexpZ50 (by norm_num : (0 : ℝ) ≤ 12)
      calc 12 * P ^ 2 * exp (-((Z - 20) / 50)) = 12 * (P ^ 2 * exp (-((Z - 20) / 50))) := by ring
        _ ≤ 12 * (2 / P) := this
        _ = 24 / P := by ring
    have h2 : 24 / P + 50 / P ≤ 1 / 40 := by
      rw [← add_div, div_le_div_iff₀ hP0 (by norm_num)]
      linarith
    linarith
  · -- the strip integral of the weight
    set ξm := 1 + (-Z - innerC0) / P with hξmdef
    set ξp := 1 + (Z - innerC0) / P with hξpdef
    have hbd : ∀ x ∈ Icc ξm ξp, gw a x ≤ exp 1 * exp (-(a / 2)) := by
      intro x hx
      refine (gw_anti_nonneg ha0.le hξm hx.1).trans ?_
      unfold gw
      rw [← exp_add]
      apply exp_le_exp.mpr
      set t := (Z + innerC0) / P with ht
      have hξt : ξm = 1 - t := by rw [hξmdef, ht]; ring
      have hat : a * t ≤ 1 := by
        rw [ht, mul_div_assoc', div_le_one hP0]
        have : a * (Z + innerC0) ≤ a * (Z + 1) := mul_le_mul_of_nonneg_left (by linarith) ha0.le
        linarith
      rw [hξt]
      have : 0 ≤ a * t ^ 2 := by positivity
      nlinarith
    have h1 : ∫ x in ξm..ξp, gw a x ≤ ∫ x in ξm..ξp, exp 1 * exp (-(a / 2)) :=
      intervalIntegral.integral_mono_on hξ ((continuous_gw a).intervalIntegrable _ _)
        intervalIntegrable_const hbd
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : ξp - ξm = 2 * Z / P := by rw [hξpdef, hξmdef]; field_simp; ring
    rw [hlen] at h1
    have hm := H.hm1.2
    have hm' : exp (-(a / 2)) ≤ 120 * a ^ 2 / P := by
      rw [le_div_iff₀ hP0]; linarith
    calc ∫ x in ξm..ξp, gw a x ≤ 2 * Z / P * (exp 1 * exp (-(a / 2))) := h1
      _ ≤ 2 * (M * a) / P * (exp 1 * (120 * a ^ 2 / P)) := by
          apply mul_le_mul (div_le_div_of_nonneg_right (by linarith) hP0.le)
            (mul_le_mul_of_nonneg_left hm' (exp_pos 1).le) (by positivity) (by positivity)
      _ = 240 * exp 1 * M * a ^ 3 / P ^ 2 := by field_simp; ring
  · -- `e^{-a/2} ≤ 120a²/P`
    rw [le_div_iff₀ hP0]; linarith [H.hm1.2]
  · -- `x²E ≤ 20P²` on the hot side
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    rcases le_total x 2 with h2 | h2
    · have hx2 : x ^ 2 ≤ 4 := by nlinarith
      have := mul_le_mul hx2 (hEP x hx0) (hE0 x hx0) (by norm_num)
      nlinarith [sq_nonneg P]
    · have h := (H.hH3ii x h2).2
      have hpos : 0 < (1 + x) ^ 2 := by positivity
      rw [le_div_iff₀ hpos] at h
      have : x ^ 2 * E x ≤ (1 + x) ^ 2 * E x :=
        mul_le_mul_of_nonneg_right (by nlinarith) (hE0 x hx0)
      nlinarith

/-- `e^{1/2} ≤ 5/3`. -/
lemma exp_half_le : exp (1 / 2 : ℝ) ≤ 5 / 3 := by
  have h1 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← Real.exp_nat_mul]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 : exp (1 / 2 : ℝ) ^ 2 ≤ (5 / 3) ^ 2 := by rw [h1]; norm_num at h2 ⊢; linarith
  exact (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num) (by norm_num)).mp h3

set_option maxHeartbeats 4000000 in
/-- **The bound on `𝓗_w`** in the paper's form: `𝓗_w ≤ 12a^{1/4}P‖Y‖_{Y₀}‖√w Y‖`. -/
lemma energyHw_bound {M a ν μ P Cq : ℝ} {E f : ℝ → ℝ} (R : EnergyRegions M a ν μ P Cq E f)
    {u v w : ℝ → ℝ} (cu : ContinuousOn u (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (cw : ContinuousOn w (Ici 0)) (pu : PolyGrowth u) (pv : PolyGrowth v) (pw : PolyGrowth w)
    (hw : ∀ x, 0 ≤ x → 0 ≤ w x)
    (hww : ∀ x, 1 + (M * log P - innerC0) / P ≤ x → w x ^ 2 * E x ≤ 20 * P ^ 2 * w x)
    {Ys Ye : ℝ} (hYs0 : 0 ≤ Ys)
    (hYe : √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye) :
    energyHw a ν M P w E u v ≤
      12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) *
        √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := by
  have ha0 : 0 < a := by linarith [R.ha]
  have hP0 : 0 < P := by linarith [R.hP]
  have hξp0 : 0 ≤ 1 + (M * log P - innerC0) / P := by linarith [R.hξp1]
  have h := energy_H_bound ha0 hξp0 hP0.le R.cE cu cv cw R.pE pu pv pw R.hE0 hw hww hYe
  have hYe0 : 0 ≤ Ye := by
    have h1 := (Real.sqrt_nonneg _).trans hYe
    have h2 : 0 < a ^ (1 / 4 : ℝ) := by positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg h2 hneg
    linarith
  have hS : 0 ≤ √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x) := Real.sqrt_nonneg _
  have hA : 0 < a ^ (1 / 4 : ℝ) := by positivity
  have h20 : √20 ≤ 24 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL := R.hL2
  have hI0 : 0 ≤ ∫ x in Ioi (1 + (M * log P - innerC0) / P), w x * E x * (|u x| * |v x|) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx0 : 0 ≤ x := hξp0.trans (le_of_lt hx)
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw x hx0) (R.hE0 x hx0)) (by positivity))
        (gw_pos a x).le
  unfold energyHw
  set I := ∫ x in Ioi (1 + (M * log P - innerC0) / P), w x * E x * (|u x| * |v x|) * gw a x
  set S := √(∫ x in Ioi 0, w x * (u x ^ 2 + v x ^ 2) * gw a x)
  have h1 : (ν⁻¹ + 1) * I ≤ 5 / 2 * I := mul_le_mul_of_nonneg_right (by linarith) hI0
  have h2 : 5 / 2 * I ≤ 5 / 2 * (a ^ (1 / 4 : ℝ) * Ye * (√20 * P) * S) :=
    mul_le_mul_of_nonneg_left h (by norm_num)
  have h3 : 5 / 2 * (a ^ (1 / 4 : ℝ) * Ye * (√20 * P) * S) =
      (5 / 2 * √20) * (a ^ (1 / 4 : ℝ) * P * Ye * S) := by ring
  have h4 : (5 / 2 * √20) * (a ^ (1 / 4 : ℝ) * P * Ye * S) ≤ 12 * (a ^ (1 / 4 : ℝ) * P * Ye * S) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h5 : 12 * (a ^ (1 / 4 : ℝ) * P * Ye * S) ≤ 12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) * S := by
    have : a ^ (1 / 4 : ℝ) * P * Ye * S ≤ a ^ (1 / 4 : ℝ) * P * (Ys + Ye) * S := by
      apply mul_le_mul_of_nonneg_right _ hS
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **The pointwise variant**: if `|y_u| ≤ σ_u(1 + x)^J`, `|y_v| ≤ σ_v(1 + x)^J` for `η ≥ M log P`,
then `𝓗_w ≤ N_J(a)Pσ_uσ_v` with `N_J(a) = energyNJ J · a²`. -/
lemma energyHw_pointwise {M a ν μ P Cq : ℝ} {E f : ℝ → ℝ} (R : EnergyRegions M a ν μ P Cq E f)
    {u v w : ℝ → ℝ} (cu : ContinuousOn u (Ici 0)) (cv : ContinuousOn v (Ici 0))
    (cw : ContinuousOn w (Ici 0)) (pu : PolyGrowth u) (pv : PolyGrowth v) (pw : PolyGrowth w)
    (hw : ∀ x, 0 ≤ x → 0 ≤ w x ∧ w x ≤ (1 + x) ^ 2) (J : ℕ) {σu σv : ℝ}
    (hb : ∀ x, 1 + (M * log P - innerC0) / P ≤ x →
      |u x| ≤ σu * (1 + x) ^ J ∧ |v x| ≤ σv * (1 + x) ^ J) :
    energyHw a ν M P w E u v ≤ energyNJ J * a ^ 2 * P * σu * σv := by
  have ha0 : 0 < a := by linarith [R.ha]
  have ha1 : 1 ≤ a := by linarith [R.ha]
  have hP0 : 0 < P := by linarith [R.hP]
  set ξp := 1 + (M * log P - innerC0) / P with hξpdef
  have hξp1 : 1 ≤ ξp := R.hξp1
  have hξp0 : 0 ≤ ξp := by linarith
  have hsub : Ioi ξp ⊆ Ioi 0 := Ioi_subset_Ioi hξp0
  -- `σ ≥ 0`
  have hσu : 0 ≤ σu := by
    have h := (hb ξp le_rfl).1
    have hp : 0 < (1 + ξp) ^ J := by positivity
    by_contra hneg; push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (u ξp)]
  have hσv : 0 ≤ σv := by
    have h := (hb ξp le_rfl).2
    have hp : 0 < (1 + ξp) ^ J := by positivity
    by_contra hneg; push Not at hneg
    have := mul_neg_of_neg_of_pos hneg hp
    linarith [abs_nonneg (v ξp)]
  set k := 2 * J + 2 with hk
  have pk : PolyGrowth (fun x : ℝ => (1 + x) ^ k) := ((PolyGrowth.const 1).add PolyGrowth.id').pow k
  have ck : ContinuousOn (fun x : ℝ => (1 + x) ^ k) (Ici 0) :=
    ((continuous_const.add continuous_id).pow k).continuousOn
  have cau : ContinuousOn (fun x => |u x|) (Ici 0) := continuous_abs.comp_continuousOn cu
  have cav : ContinuousOn (fun x => |v x|) (Ici 0) := continuous_abs.comp_continuousOn cv
  have iH : IntegrableOn (fun x => w x * E x * (|u x| * |v x|) * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha0 ((pw.mul R.pE).mul (pu.abs'.mul pv.abs'))
      ((cw.mul R.cE).mul (cau.mul cav))).mono_set hsub
  have ik : IntegrableOn (fun x => (1 + x) ^ k * gw a x) (Ioi ξp) :=
    (PolyGrowth.integrableOn ha0 pk ck).mono_set hsub
  have h1 : ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x ≤
      ∫ x in Ioi ξp, 20 * P ^ 2 * σu * σv * ((1 + x) ^ k * gw a x) := by
    refine setIntegral_mono_on iH (ik.const_mul _) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := hξp0.trans (le_of_lt hx)
    obtain ⟨hu, hv⟩ := hb x (le_of_lt hx)
    obtain ⟨hw0, hw1⟩ := hw x hx0
    have hE := R.hE0 x hx0
    have hEP : E x ≤ 20 * P ^ 2 := by have := R.hEP x hx0; nlinarith [sq_nonneg P]
    have huv : |u x| * |v x| ≤ σu * (1 + x) ^ J * (σv * (1 + x) ^ J) :=
      mul_le_mul hu hv (abs_nonneg _) (by positivity)
    have hwE : w x * E x ≤ (1 + x) ^ 2 * (20 * P ^ 2) := mul_le_mul hw1 hEP hE (by positivity)
    have h2 : w x * E x * (|u x| * |v x|) ≤
        (1 + x) ^ 2 * (20 * P ^ 2) * (σu * (1 + x) ^ J * (σv * (1 + x) ^ J)) :=
      mul_le_mul hwE huv (by positivity) (by positivity)
    have e : (1 + x) ^ 2 * (20 * P ^ 2) * (σu * (1 + x) ^ J * (σv * (1 + x) ^ J)) =
        20 * P ^ 2 * σu * σv * (1 + x) ^ k := by
      rw [hk]; ring
    rw [e] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (gw_pos a x).le
    calc w x * E x * (|u x| * |v x|) * gw a x ≤ 20 * P ^ 2 * σu * σv * (1 + x) ^ k * gw a x := h3
      _ = 20 * P ^ 2 * σu * σv * ((1 + x) ^ k * gw a x) := by ring
  rw [integral_const_mul] at h1
  have h2 := hot_poly_moment ha1 hξp1 k
  set Mk := ∫ x in Ioi (0 : ℝ), (1 + x) ^ k * gw 1 x with hMk
  have hMk0 : 0 ≤ Mk := setIntegral_nonneg measurableSet_Ioi fun x hx => by
    have : (0 : ℝ) < x := hx
    exact mul_nonneg (by positivity) (gw_pos 1 x).le
  have hm := R.hm1
  have hI0 : 0 ≤ ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx0 : 0 ≤ x := hξp0.trans (le_of_lt hx)
      exact mul_nonneg (mul_nonneg (mul_nonneg (hw x hx0).1 (R.hE0 x hx0)) (by positivity))
        (gw_pos a x).le
  have hσ : 0 ≤ 20 * P ^ 2 * σu * σv := by positivity
  have h3 : ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x ≤
      20 * P ^ 2 * σu * σv * (exp (1 / 2) * (120 * a ^ 2 / P) * Mk) := by
    refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hσ)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (exp_pos _).le) hMk0
  have he := exp_half_le
  unfold energyHw energyNJ
  rw [← hξpdef, ← hk, ← hMk]
  have hL := R.hL2
  have h4 : (ν⁻¹ + 1) * ∫ x in Ioi ξp, w x * E x * (|u x| * |v x|) * gw a x ≤
      5 / 2 * (20 * P ^ 2 * σu * σv * (exp (1 / 2) * (120 * a ^ 2 / P) * Mk)) :=
    mul_le_mul (by linarith) h3 hI0 (by norm_num)
  have e5 : 5 / 2 * (20 * P ^ 2 * σu * σv * (exp (1 / 2) * (120 * a ^ 2 / P) * Mk)) =
      6000 * exp (1 / 2) * (Mk * a ^ 2 * P * σu * σv) := by field_simp; ring
  have h6 : 6000 * exp (1 / 2) * (Mk * a ^ 2 * P * σu * σv) ≤ 10 ^ 4 * (Mk * a ^ 2 * P * σu * σv) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have e7 : 10 ^ 4 * Mk * a ^ 2 * P * σu * σv = 10 ^ 4 * (Mk * a ^ 2 * P * σu * σv) := by ring
  rw [e7]
  linarith

set_option maxHeartbeats 16000000 in
/-- **Lemma `uc8:energy`** for a profile satisfying the direct hypotheses (H1)–(H4) at the strip
width `M ≥ 150` (`DirectHypM`), with `ν ≥ 2/3` and `λ ≥ 0.9a`, beyond the explicit largeness
conditions `C_qa⁶ ≤ P`, `a(M log P + 1) ≤ P`, `10⁵a⁶ ≤ P`: for `Y = (u, v)` of class `C²` on
`[0, ∞)` with `Y'(0) = 0`, `Y, Y'` of polynomial growth and `(λ - 𝓛)Y = g`, and for
`Y_s ≥ sup_{I_M}(|u| + |v|)`, `Y_e ≥ a^{-1/4}‖√E u‖` (so `‖Y‖_{Y₀} ≤ Y_s + Y_e`):
`(uc8:en1)` (when `g ∈ X²`), `(uc8:en2)` (when `xg ∈ X²`) with `N(a) = energyN0 M a`, the bounds
`𝓗_w ≤ 12a^{1/4}P‖Y‖_{Y₀}‖√w Y‖`, `(uc8:Dbound)` (when `(1 + x)g ∈ X²`) and the pointwise
variant. -/
theorem uc8_energy_profile {M a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM M a ν μ P innerC0 Cq E F f f') (hM : 150 ≤ M) (hν : 2 / 3 ≤ ν)
    (hCqP : Cq * a ^ 6 ≤ P) (hPa2 : a * (M * log P + 1) ≤ P) (hPbig : 10 ^ 5 * a ^ 6 ≤ P)
    {lam : ℝ} (hlam : 9 / 10 * a ≤ lam)
    {u u1 u2 v v1 v2 gu gv : ℝ → ℝ}
    (hu1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x)
    (hu2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x)
    (hv1 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x)
    (hv2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x)
    (hcu2 : ContinuousOn u2 (Ici 0)) (hcv2 : ContinuousOn v2 (Ici 0))
    (pu : PolyGrowth u) (pu1 : PolyGrowth u1)
    (pv : PolyGrowth v) (pv1 : PolyGrowth v1)
    (hneu : u1 0 = 0) (hnev : v1 0 = 0)
    (hequ : ∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x +
      E x * (u x + f x * v x) = gu x)
    (heqv : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) -
      ν⁻¹ * E x * (u x + f x * v x) = gv x)
    {Ys Ye : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P → |u x| + |v x| ≤ Ys)
    (hYe : √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye) :
    (IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      lam / 4 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun _ => 1) E u v) ∧
    (IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      lam / 4 * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) +
          ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun x => x ^ 2) E u v) ∧
    energyHw a ν M P (fun _ => 1) E u v ≤
      12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) * √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) ∧
    energyHw a ν M P (fun x => x ^ 2) E u v ≤
      12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) ∧
    (IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      8 * (1 + (energyN0 M a + 12 * a ^ (1 / 4 : ℝ))) *
        (√(∫ x in Ioi 0, (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye))) ∧
    (∀ (J : ℕ) (σu σv : ℝ), (∀ x, 1 + (M * log P - innerC0) / P ≤ x →
        |u x| ≤ σu * (1 + x) ^ J ∧ |v x| ≤ σv * (1 + x) ^ J) →
      energyHw a ν M P (fun _ => 1) E u v ≤ energyNJ J * a ^ 2 * P * σu * σv ∧
      energyHw a ν M P (fun x => x ^ 2) E u v ≤ energyNJ J * a ^ 2 * P * σu * σv) := by
  have R := energy_regions H hM hν hCqP hPa2 hPbig
  have ha0 : 0 < a := by linarith [R.ha]
  have hP0 : 0 < P := by linarith [R.hP]
  have hP1 : 1 ≤ P := by linarith [R.hP]
  have hlog1 : 1 ≤ log P := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith [R.hP]
  have hZ : 150 ≤ M * log P := by
    have := mul_le_mul hM hlog1 (by norm_num) (by linarith)
    linarith
  have cu : ContinuousOn u (Ici 0) := fun x hx => (hu1 x hx).continuousAt.continuousWithinAt
  have cv : ContinuousOn v (Ici 0) := fun x hx => (hv1 x hx).continuousAt.continuousWithinAt
  have cu1 : ContinuousOn u1 (Ici 0) := fun x hx => (hu2 x hx).continuousAt.continuousWithinAt
  have cv1 : ContinuousOn v1 (Ici 0) := fun x hx => (hv2 x hx).continuousAt.continuousWithinAt
  -- `Y_s, Y_e ≥ 0`
  have hYs0 : 0 ≤ Ys := by
    have hc := innerC0_bounds
    have h := hYs 1 zero_le_one (by
      rw [sub_self, mul_zero, add_zero, abs_le]; constructor <;> linarith)
    exact le_trans (by positivity) h
  have hYe0 : 0 ≤ Ye := by
    have h1 := (Real.sqrt_nonneg _).trans hYe
    have h2 : 0 < a ^ (1 / 4 : ℝ) := by positivity
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg h2 hneg
    linarith
  -- the constants
  set ρc := 5 * Cq * P ^ 3 * exp (-(M * log P)) with hρcdef
  set ρh := 12 * P ^ 2 * exp (-((M * log P - 20) / 50)) + exp (-(P / 50)) with hρhdef
  have hρh0 : 0 ≤ ρh := by positivity
  have hρ : ρc + (1 + ν⁻¹) * ρh ≤ 1 / 10 := by
    have h1 : (1 + ν⁻¹) * ρh ≤ 5 / 2 * (1 / 40) :=
      mul_le_mul (by linarith [R.hL2]) R.hρh hρh0 (by norm_num)
    linarith [R.hρc.2]
  have hm1 : (1 - ν) * (a / 2) + μ + (ρc + (1 + ν⁻¹) * ρh) ≤ 3 / 4 * lam := by
    have h1 : (1 - ν) * (a / 2) ≤ 1 / 3 * (a / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith [R.hμ1, R.ha]
  have hm2 : 3 / 2 * (1 - ν) * a + μ + (ρc + (1 + ν⁻¹) * ρh) ≤ 3 / 4 * lam := by
    have h1 : 3 / 2 * (1 - ν) * a ≤ 3 / 2 * (1 / 3) * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
        (by linarith)
    linarith [R.hμ1, R.ha]
  set Sb := 4 * (P ^ 2 * (4 + 3 * M * a)) * Ys ^ 2 with hSbdef
  have hstrip : ∀ w : ℝ → ℝ, (∀ x ∈ Icc (1 + (-(M * log P) - innerC0) / P)
      (1 + (M * log P - innerC0) / P), 0 ≤ w x ∧ w x ≤ 4) →
      ∀ x ∈ Icc (1 + (-(M * log P) - innerC0) / P) (1 + (M * log P - innerC0) / P),
        w x * (E x * (f x + ν⁻¹ + ν⁻¹ * f x) * (|u x| + |v x|) ^ 2) ≤ Sb := by
    intro w hw x hx
    obtain ⟨h1, hη⟩ := R.hstripf x hx
    have hx0 : 0 ≤ x := R.hξm.trans hx.1
    have hY := hYs x hx0 hη
    have hY2 : (|u x| + |v x|) ^ 2 ≤ Ys ^ 2 := pow_le_pow_left₀ (by positivity) hY 2
    have hE0 := R.hE0 x hx0
    have hf0 := R.hf0 x hx0
    have hL0 : 0 ≤ ν⁻¹ := by linarith [R.hL1]
    have hA0 : 0 ≤ E x * (f x + ν⁻¹ + ν⁻¹ * f x) := by positivity
    have hB : E x * (f x + ν⁻¹ + ν⁻¹ * f x) * (|u x| + |v x|) ^ 2 ≤
        P ^ 2 * (4 + 3 * M * a) * Ys ^ 2 :=
      mul_le_mul h1 hY2 (by positivity) (le_trans hA0 h1)
    have := mul_le_mul (hw x hx).2 hB (by positivity) (by norm_num)
    calc w x * (E x * (f x + ν⁻¹ + ν⁻¹ * f x) * (|u x| + |v x|) ^ 2)
        ≤ 4 * (P ^ 2 * (4 + 3 * M * a) * Ys ^ 2) := this
      _ = Sb := by rw [hSbdef]; ring
  have hSbG : Sb * (∫ x in (1 + (-(M * log P) - innerC0) / P)..(1 + (M * log P - innerC0) / P),
      gw a x) ≤ energyN0 M a * (Ys + Ye) ^ 2 := by
    have hSb0 : 0 ≤ Sb := by positivity
    have he := Real.exp_one_lt_d9
    set X := M * a ^ 3 * (4 + 3 * M * a) * Ys ^ 2 with hX
    have hX0 : 0 ≤ X := by have := R.ha; positivity
    have h1 : Sb * (∫ x in (1 + (-(M * log P) - innerC0) / P)..(1 + (M * log P - innerC0) / P),
        gw a x) ≤ Sb * (240 * exp 1 * M * a ^ 3 / P ^ 2) := mul_le_mul_of_nonneg_left R.hgs hSb0
    have e1 : Sb * (240 * exp 1 * M * a ^ 3 / P ^ 2) = 960 * (exp 1 * X) := by
      rw [hSbdef, hX]; field_simp; ring
    have h2 : exp 1 * X ≤ 2.7182818286 * X := mul_le_mul_of_nonneg_right he.le hX0
    have h3 : energyN0 M a * Ys ^ 2 = 2700 * X := by unfold energyN0; rw [hX]; ring
    have h4 : energyN0 M a * Ys ^ 2 ≤ energyN0 M a * (Ys + Ye) ^ 2 := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hYs0 (by linarith) 2)
      unfold energyN0; have := R.ha; positivity
    linarith
  -- the reaction bounds
  have hr1 := energy_reaction_lower (a := a) (L := ν⁻¹) ha0 (by linarith [R.hL1]) R.hξm R.hξ
    R.hρc.1 hρh0 R.cE R.cf cu cv (w := fun _ => (1 : ℝ)) continuousOn_const R.pE R.pf pu pv
    (PolyGrowth.const 1) R.hE0 R.hf0 (fun _ _ => zero_le_one) R.hcold
    (hstrip _ fun _ _ => ⟨zero_le_one, by norm_num⟩) R.hhot
  simp only [one_mul] at hr1
  have hwx : ∀ x ∈ Icc (1 + (-(M * log P) - innerC0) / P) (1 + (M * log P - innerC0) / P),
      0 ≤ x ^ 2 ∧ x ^ 2 ≤ 4 := by
    intro x hx
    have hx0 : 0 ≤ x := R.hξm.trans hx.1
    have hx2 : x ≤ 2 := hx.2.trans R.hξp2
    exact ⟨sq_nonneg x, by nlinarith⟩
  have hr2 := energy_reaction_lower (a := a) (L := ν⁻¹) ha0 (by linarith [R.hL1]) R.hξm R.hξ
    R.hρc.1 hρh0 R.cE R.cf cu cv (w := fun x => x ^ 2) (continuous_pow 2).continuousOn R.pE R.pf
    pu pv (PolyGrowth.id'.pow 2) R.hE0 R.hf0 (fun x _ => sq_nonneg x) R.hcold
    (hstrip _ hwx) R.hhot
  -- the reaction terms
  have cQu : ContinuousOn (fun x => E x * (u x + f x * v x)) (Ici 0) :=
    R.cE.mul (cu.add (R.cf.mul cv))
  have cQv : ContinuousOn (fun x => -(ν⁻¹ * E x * (u x + f x * v x))) (Ici 0) :=
    ((continuousOn_const.mul R.cE).mul (cu.add (R.cf.mul cv))).neg
  have pQu : PolyGrowth (fun x => E x * (u x + f x * v x)) := R.pE.mul (pu.add (R.pf.mul pv))
  have pQv : PolyGrowth (fun x => -(ν⁻¹ * E x * (u x + f x * v x))) :=
    (((PolyGrowth.const ν⁻¹).mul R.pE).mul (pu.add (R.pf.mul pv))).neg
  have heqv' : ∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) +
      -(ν⁻¹ * E x * (u x + f x * v x)) = gv x := fun x hx => by rw [← heqv x hx]; ring
  -- `(uc8:en1)`
  have en1 := fun hg1 => energy_estimate_one_int ha0 R.hν0 R.hν1 R.hμ0 hm1
    (Qu := fun x => E x * (u x + f x * v x)) (Qv := fun x => -(ν⁻¹ * E x * (u x + f x * v x)))
    hu1 hu2 hv1 hv2 hcu2 hcv2 cQu cQv pu pu1 pv pv1 pQu pQv hneu hnev hequ heqv' hg1 hr1
  -- `(uc8:en2)`
  have en2 := fun hg2 => energy_estimate_sq_int ha0 R.hν0 R.hν1 R.hμ0 hm2
    (Qu := fun x => E x * (u x + f x * v x)) (Qv := fun x => -(ν⁻¹ * E x * (u x + f x * v x)))
    hu1 hu2 hv1 hv2 hcu2 hcv2 cQu cQv pu pu1 pv pv1 pQu pQv hequ heqv' hg2 hr2
  -- the bounds on `𝓗_w`
  have hH1 := energyHw_bound R cu cv (w := fun _ => (1 : ℝ)) continuousOn_const pu pv
    (PolyGrowth.const 1) (fun _ _ => zero_le_one)
    (fun x hx => by
      have hx0 : 0 ≤ x := le_trans (by linarith [R.hξp1]) hx
      have := R.hEP x hx0
      nlinarith [sq_nonneg P]) hYs0 hYe
  have hH2 := energyHw_bound R cu cv (w := fun x => x ^ 2) (continuous_pow 2).continuousOn pu pv
    (PolyGrowth.id'.pow 2) (fun x _ => sq_nonneg x)
    (fun x hx => by
      have h := R.hEhot x hx
      have : (x ^ 2) ^ 2 * E x = x ^ 2 * (x ^ 2 * E x) := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h (sq_nonneg x)
      linarith) hYs0 hYe
  simp only [one_mul] at hH1
  -- `0 ≤` facts
  have hξp0 : 0 ≤ 1 + (M * log P - innerC0) / P := by linarith [R.hξp1]
  have hI1 : 0 ≤ ∫ x in Ioi (1 + (M * log P - innerC0) / P), E x * (|u x| * |v x|) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx0 : 0 ≤ x := hξp0.trans (le_of_lt hx)
      exact mul_nonneg (mul_nonneg (R.hE0 x hx0) (by positivity)) (gw_pos a x).le
  have hI2 : 0 ≤ ∫ x in Ioi (1 + (M * log P - innerC0) / P),
      x ^ 2 * E x * (|u x| * |v x|) * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => by
      have hx0 : 0 ≤ x := hξp0.trans (le_of_lt hx)
      exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (R.hE0 x hx0)) (by positivity))
        (gw_pos a x).le
  have hHw1 : energyHw a ν M P (fun _ => 1) E u v =
      (ν⁻¹ + 1) * ∫ x in Ioi (1 + (M * log P - innerC0) / P), E x * (|u x| * |v x|) * gw a x := by
    unfold energyHw; simp only [one_mul]
  have hHw2 : energyHw a ν M P (fun x => x ^ 2) E u v =
      (ν⁻¹ + 1) * ∫ x in Ioi (1 + (M * log P - innerC0) / P),
        x ^ 2 * E x * (|u x| * |v x|) * gw a x := rfl
  have hRle1 : ν⁻¹ * ∫ x in Ioi (1 + (M * log P - innerC0) / P), E x * (|u x| * |v x|) * gw a x ≤
      energyHw a ν M P (fun _ => 1) E u v := by
    rw [hHw1]; nlinarith
  have hRle2 : ν⁻¹ * ∫ x in Ioi (1 + (M * log P - innerC0) / P),
      x ^ 2 * E x * (|u x| * |v x|) * gw a x ≤ energyHw a ν M P (fun x => x ^ 2) E u v := by
    rw [hHw2]; nlinarith
  have hv1n : 0 ≤ ∫ x in Ioi 0, v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ => mul_nonneg (sq_nonneg _) (gw_pos a x).le
  have hv1n2 : 0 ≤ ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (gw_pos a x).le
  have hνv1 : ν * ∫ x in Ioi 0, v1 x ^ 2 * gw a x ≤ ∫ x in Ioi 0, v1 x ^ 2 * gw a x := by
    have := mul_le_mul_of_nonneg_right R.hν1 hv1n; linarith
  have hνv2 : ν * ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x ≤
      ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x := by
    have := mul_le_mul_of_nonneg_right R.hν1 hv1n2; linarith
  -- the Dbound
  set N₁ := energyN0 M a + 12 * a ^ (1 / 4 : ℝ) with hN₁
  have hN0 : 0 ≤ energyN0 M a := by unfold energyN0; have := R.ha; positivity
  have hA4 : 0 < a ^ (1 / 4 : ℝ) := by positivity
  have hN₁0 : 0 ≤ N₁ := by positivity
  have hX0 : 0 ≤ √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) := Real.sqrt_nonneg _
  have hRD : Sb * (∫ x in (1 + (-(M * log P) - innerC0) / P)..(1 + (M * log P - innerC0) / P),
      gw a x) + ν⁻¹ * ∫ x in Ioi (1 + (M * log P - innerC0) / P),
        x ^ 2 * E x * (|u x| * |v x|) * gw a x ≤
      N₁ * (Ys + Ye) ^ 2 + N₁ * P * (Ys + Ye) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) := by
    have h1 : energyN0 M a * (Ys + Ye) ^ 2 ≤ N₁ * (Ys + Ye) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) ≤
        N₁ * P * (Ys + Ye) * √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) := by
      apply mul_le_mul_of_nonneg_right _ hX0
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_right (by linarith) hP0.le
    linarith
  have hDB := fun hg2 => energy_Dbound_int ha0 R.hν0 R.hν1 R.hμ0 hm2 (by linarith [R.ha]) hN₁0 hP1
    (by linarith : 0 ≤ Ys + Ye)
    (Qu := fun x => E x * (u x + f x * v x)) (Qv := fun x => -(ν⁻¹ * E x * (u x + f x * v x)))
    hu1 hu2 hv1 hv2 hcu2 hcv2 cQu cQv pu pu1 pv pv1 pQu pQv hequ heqv' hg2 hr2 hRD
  -- the measurability of `g` (from the equations)
  have cGu : ContinuousOn (fun x => lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x +
      E x * (u x + f x * v x)) (Ici 0) :=
    (((continuousOn_const.mul cu).sub ((continuousOn_const.mul hcu2).sub
      ((continuousOn_const.mul continuousOn_id).mul cu1))).sub (continuousOn_const.mul cu)).add cQu
  have cGv : ContinuousOn (fun x => lam * v x - (v2 x - a * x * v1 x) +
      -(ν⁻¹ * E x * (u x + f x * v x))) (Ici 0) :=
    ((continuousOn_const.mul cv).sub (hcv2.sub ((continuousOn_const.mul continuousOn_id).mul
      cv1))).add cQv
  have mGu : AEStronglyMeasurable gu (volume.restrict (Ioi 0)) := by
    refine ((cGu.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => hequ x hx
  have mGv : AEStronglyMeasurable gv (volume.restrict (Ioi 0)) := by
    refine ((cGv.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).congr ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => heqv' x hx
  have iG1 : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      IntegrableOn (fun x => (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) := by
    intro hg1 hg2
    refine Integrable.mono' ((hg1.const_mul 2).add (hg2.const_mul 2)) ?_ ?_
    · exact ((((continuous_const.add continuous_id).pow 2).aestronglyMeasurable).mul
        ((mGu.pow 2).add (mGv.pow 2))).mul (continuous_gw a).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : 0 ≤ x := le_of_lt hx
      have hg0 := gw_pos a x
      have hs0 : 0 ≤ gu x ^ 2 + gv x ^ 2 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      show (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x ≤
        2 * ((gu x ^ 2 + gv x ^ 2) * gw a x) + 2 * (x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x)
      have h1 : (1 + x) ^ 2 ≤ 2 + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hs0) hg0.le
      nlinarith
  have hgle : IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) ≤
      √(∫ x in Ioi 0, (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) := by
    intro hg1 hg2
    apply Real.sqrt_le_sqrt
    refine setIntegral_mono_on hg2 (iG1 hg1 hg2) measurableSet_Ioi fun x hx => ?_
    have hx0 : 0 ≤ x := le_of_lt hx
    have : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0 (by linarith) 2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity))
      (gw_pos a x).le
  -- the constant of `energy_Dbound`
  have hlam1 : 1 ≤ lam := by linarith [R.ha]
  have hKc : 4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν) ≤
      8 * (1 + N₁) := by
    have h1 : 4 * (1 + N₁) / lam ≤ 4 * (1 + N₁) := div_le_self (by positivity) hlam1
    have h2 : (1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν ≤ (3 * (1 + N₁)) ^ 2 := by
      rw [div_le_iff₀ R.hν0]
      have h3 : (1 + N₁) * (4 * (1 + N₁) / lam + 2) ≤ (1 + N₁) * (6 * (1 + N₁)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 : (1 + N₁) * (6 * (1 + N₁)) ≤ (3 * (1 + N₁)) ^ 2 * ν := by
        have : 0 ≤ (1 + N₁) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    have h5 : √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν) ≤ 3 * (1 + N₁) := by
      have := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (by positivity)] at this
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `(uc8:en1)`
    intro hg1
    have := hSbG
    nlinarith [en1 hg1, hRle1, hνv1]
  · -- `(uc8:en2)`
    intro hg2
    nlinarith [en2 hg2, hRle2, hνv2, hSbG]
  · rw [hHw1]; rw [hHw1] at hH1; exact hH1
  · exact hH2
  · -- `(uc8:Dbound)`
    intro hg1 hg2
    have hS0 : 0 ≤ √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
        √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye) := by positivity
    calc √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
          √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x)
        ≤ (4 * (1 + N₁) / lam + 1 + √((1 + N₁) * (4 * (1 + N₁) / lam + 2) / ν)) *
          (√(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
            √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye)) := hDB hg2
      _ ≤ 8 * (1 + N₁) * (√(∫ x in Ioi 0, (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
            √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye)) := by
          apply mul_le_mul hKc _ hS0 (by positivity)
          linarith [hgle hg1 hg2]
  · -- the pointwise variant
    intro J σu σv hb
    refine ⟨energyHw_pointwise R cu cv (w := fun _ => (1 : ℝ)) continuousOn_const pu pv
      (PolyGrowth.const 1) (fun x hx => ⟨zero_le_one, by nlinarith⟩) J hb,
      energyHw_pointwise R cu cv (w := fun x => x ^ 2) (continuous_pow 2).continuousOn pu pv
      (PolyGrowth.id'.pow 2) (fun x hx => ⟨sq_nonneg x, by nlinarith⟩) J hb⟩

/-- **The statement of Lemma `uc8:energy`** for the operator `𝓛` with coefficients `a, ν, μ, E, f`
(`L = 1/ν`, `(λ - 𝓛)Y = g` written out on `(0, ∞)`), at strip width `M` and scale `P`: for every
`λ ≥ 0.9a`, every `Y = (u, v)` of class `C²` on `[0, ∞)` with `Y'(0) = 0` and `Y, Y'` of
polynomial growth, and all `Y_s ≥ sup_{I_M}(|u| + |v|)`, `Y_e ≥ a^{-1/4}‖√E u‖_X` (so
`‖Y‖_{Y₀} ≤ Y_s + Y_e`): `(uc8:en1)` when `g ∈ X²`, `(uc8:en2)` when `xg ∈ X²` (with
`N(a) = energyN0 M a`), `𝓗_w ≤ 12a^{1/4}P(Y_s + Y_e)‖√w Y‖` for `w = 1, x²`, `(uc8:Dbound)` when
`(1 + x)g ∈ X²`, and the pointwise variant with `N_J(a) = energyNJ J · a²`. (When the relevant norm
of `g` is infinite the paper's inequality is trivial.) -/
def UC8Energy (M a ν μ P : ℝ) (E f : ℝ → ℝ) : Prop :=
  ∀ lam : ℝ, 9 / 10 * a ≤ lam →
  ∀ u u1 u2 v v1 v2 gu gv : ℝ → ℝ,
    (∀ x ∈ Ici (0 : ℝ), HasDerivAt u (u1 x) x) → (∀ x ∈ Ici (0 : ℝ), HasDerivAt u1 (u2 x) x) →
    (∀ x ∈ Ici (0 : ℝ), HasDerivAt v (v1 x) x) → (∀ x ∈ Ici (0 : ℝ), HasDerivAt v1 (v2 x) x) →
    ContinuousOn u2 (Ici 0) → ContinuousOn v2 (Ici 0) →
    PolyGrowth u → PolyGrowth u1 → PolyGrowth v → PolyGrowth v1 → u1 0 = 0 → v1 0 = 0 →
    (∀ x ∈ Ioi (0 : ℝ), lam * u x - (ν * u2 x - a * x * u1 x) - μ * u x +
      E x * (u x + f x * v x) = gu x) →
    (∀ x ∈ Ioi (0 : ℝ), lam * v x - (v2 x - a * x * v1 x) -
      ν⁻¹ * E x * (u x + f x * v x) = gv x) →
    ∀ Ys Ye : ℝ, (∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ M * log P → |u x| + |v x| ≤ Ys) →
    √(∫ x in Ioi 0, E x * u x ^ 2 * gw a x) ≤ a ^ (1 / 4 : ℝ) * Ye →
    (IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      lam / 4 * (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, (gu x ^ 2 + gv x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun _ => 1) E u v) ∧
    (IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      lam / 4 * (∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        ν * ((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) +
          ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      √(∫ x in Ioi 0, x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) *
          √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        (∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) +
        energyN0 M a * (Ys + Ye) ^ 2 + energyHw a ν M P (fun x => x ^ 2) E u v) ∧
    energyHw a ν M P (fun _ => 1) E u v ≤
      12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) * √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) ∧
    energyHw a ν M P (fun x => x ^ 2) E u v ≤
      12 * a ^ (1 / 4 : ℝ) * P * (Ys + Ye) *
        √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) ∧
    (IntegrableOn (fun x => (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      IntegrableOn (fun x => x ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) (Ioi 0) →
      √(∫ x in Ioi 0, x ^ 2 * (u x ^ 2 + v x ^ 2) * gw a x) +
        √((∫ x in Ioi 0, x ^ 2 * u1 x ^ 2 * gw a x) + ∫ x in Ioi 0, x ^ 2 * v1 x ^ 2 * gw a x) ≤
      8 * (1 + (energyN0 M a + 12 * a ^ (1 / 4 : ℝ))) *
        (√(∫ x in Ioi 0, (1 + x) ^ 2 * (gu x ^ 2 + gv x ^ 2) * gw a x) +
          √(∫ x in Ioi 0, (u x ^ 2 + v x ^ 2) * gw a x) + P * (Ys + Ye))) ∧
    (∀ (J : ℕ) (σu σv : ℝ), (∀ x, 1 + (M * log P - innerC0) / P ≤ x →
        |u x| ≤ σu * (1 + x) ^ J ∧ |v x| ≤ σv * (1 + x) ^ J) →
      energyHw a ν M P (fun _ => 1) E u v ≤ energyNJ J * a ^ 2 * P * σu * σv ∧
      energyHw a ν M P (fun x => x ^ 2) E u v ≤ energyNJ J * a ^ 2 * P * σu * σv)

/-- `uc8_energy_profile` in the bundled form. -/
theorem uc8Energy_of_hyp {M a ν μ P Cq : ℝ} {E F f f' : ℝ → ℝ}
    (H : DirectHypM M a ν μ P innerC0 Cq E F f f') (hM : 150 ≤ M) (hν : 2 / 3 ≤ ν)
    (hCqP : Cq * a ^ 6 ≤ P) (hPa2 : a * (M * log P + 1) ≤ P) (hPbig : 10 ^ 5 * a ^ 6 ≤ P) :
    UC8Energy M a ν μ P E f :=
  fun _lam hlam _u _u1 _u2 _v _v1 _v2 _gu _gv hu1 hu2 hv1 hv2 hcu2 hcv2 pu pu1 pv pv1
    hneu hnev hequ heqv _Ys _Ye hYs hYe =>
  uc8_energy_profile H hM hν hCqP hPa2 hPbig hlam hu1 hu2 hv1 hv2 hcu2 hcv2 pu pu1 pv pv1
    hneu hnev hequ heqv hYs hYe

variable {K K' : ℝ → ℝ → ℝ}

set_option maxHeartbeats 4000000 in
/-- **Lemma `uc8:energy` for the constructed family**: for every fixed strip width `M ≥ 150`,
for all large `β` and every `ν ∈ [2/3, 1)`, the linearized operator at the matching zero (with the
true scale `P`, `E(ξ_m) = νP²/2`) satisfies the lemma (`UC8Energy`). -/
theorem uc8_energy_family (hF : ColdFamily K K') {M : ℝ} (hM : 150 ≤ M) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 2 / 3 ≤ ν → ν < 1 →
      ∃ P : ℝ, (∃ ξm, 0 ≤ ξm ∧ profE K K' β ν (mZero K K' β ν) ξm = ν * P ^ 2 / 2) ∧
        UC8Energy M (mZero K K' β ν).2.2.2.1 ν (famMu K K' ν β) P
          (profE K K' β ν (mZero K K' β ν)) (asmF K K' β ν (mZero K K' β ν)) := by
  obtain ⟨Cq, hCq, β₁, hD⟩ := directHypM_family hF (by linarith : (10 : ℝ) ≤ M)
  -- `D a⁶ ≤ e^{a/3}` for all large `a`
  set D := Cq + 10 ^ 5 + M + 1 with hDdef
  have hD0 : 0 < D := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, ‖x ^ 6‖ ≤ (1 / D) * ‖exp (1 / 3 * x)‖ :=
    (isLittleO_pow_exp_pos_mul_atTop 6 (by norm_num : (0 : ℝ) < 1 / 3)).bound (by positivity)
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (hev.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨max β₁ (2 * exp A₀ + 2), fun β hβ ν hν1 hν2 => ?_⟩
  have hββ₁ : β₁ ≤ β := le_trans (le_max_left _ _) hβ
  have hβA : 2 * exp A₀ + 2 ≤ β := le_trans (le_max_right _ _) hβ
  obtain ⟨P, H, hξ, hβP⟩ := hD β hββ₁ ν (by linarith) hν2
  refine ⟨P, hξ, ?_⟩
  set a := (mZero K K' β ν).2.2.2.1 with hadef
  have hP0 : 0 < P := by linarith [P_large H.ha H.hPa.1]
  -- `a ≥ A₀`
  have hlogPa : log P ≤ a := by
    have := Real.log_le_log hP0 H.hPa.2
    rwa [Real.log_exp] at this
  have haA : A₀ ≤ a := by
    have h1 : exp A₀ ≤ β * ν := by nlinarith [exp_pos A₀]
    have h2 : exp A₀ ≤ P := h1.trans hβP
    have h3 := Real.log_le_log (exp_pos A₀) h2
    rw [Real.log_exp] at h3
    linarith
  obtain ⟨hA, ha1⟩ := hA₀ a haA
  have ha0 : 0 ≤ a := by linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (exp_pos _).le] at hA
  have hDa : D * a ^ 6 ≤ exp (a / 3) := by
    have h := mul_le_mul_of_nonneg_left hA hD0.le
    have e : D * (1 / D * exp (1 / 3 * a)) = exp (1 / 3 * a) := by field_simp
    rw [e] at h
    rw [show a / 3 = 1 / 3 * a by ring]
    exact h
  have hPe := H.hPa.1
  have ha6 : 0 ≤ a ^ 6 := by positivity
  have hCqP : Cq * a ^ 6 ≤ P := by
    have : Cq * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by linarith) ha6
    linarith
  have hPbig : 10 ^ 5 * a ^ 6 ≤ P := by
    have : 10 ^ 5 * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by linarith) ha6
    linarith
  have hPa2 : a * (M * log P + 1) ≤ P := by
    have h1 : a * (M * log P + 1) ≤ a * (M * a + 1) :=
      mul_le_mul_of_nonneg_left (by nlinarith) ha0
    have h2 : a * (M * a + 1) ≤ (M + 1) * a ^ 6 := by
      have h3 : a ≤ a ^ 2 := by nlinarith
      have h4 : a ^ 2 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
      nlinarith
    have h5 : (M + 1) * a ^ 6 ≤ D * a ^ 6 := mul_le_mul_of_nonneg_right (by linarith) ha6
    linarith
  exact uc8Energy_of_hyp H hM hν1 hCqP hPa2 hPbig

end ThermoBlowup
