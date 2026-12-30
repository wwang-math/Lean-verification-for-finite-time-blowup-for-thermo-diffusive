/-
Copyright (c) 2026. All rights reserved.

# Column bounds and the dilation of the scaling column

* `ColBound`: the bounds of a column `Y` and of its dilation `DY` used in Theorem
  `filteredprepv6:theorem`, closed under linear combinations (`ColBound.smul`, `ColBound.add`);
* **`Fa_dilation_family`**: Theorem `geomprepv4:theorem` for `DF_a` with its natural fuel norms;
* **`colBound_family`**: the column bounds of `F_a` and of the pinned central columns `χ_s, χ_amp`.
-/
import ThermoBlowup.CentralPairs
import ThermoBlowup.CentralNorms

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.CentralCol

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.FimiSpec ThermoBlowup.BurnRows
open ThermoBlowup.SemigroupReal ThermoBlowup.FrameCol

/-! ### Linear operations on `L²` classes -/

lemma toLpOU_add_le {b : ℝ} {f g : ℝ → ℂ} (hf : MemLp f 2 (ouMeasure b))
    (hg : MemLp g 2 (ouMeasure b)) :
    MemLp (fun x => f x + g x) 2 (ouMeasure b) ∧
      ‖R10.toLpOU b (fun x => f x + g x)‖ ≤ ‖R10.toLpOU b f‖ + ‖R10.toLpOU b g‖ := by
  have h : MemLp (fun x => f x + g x) 2 (ouMeasure b) := hf.add hg
  refine ⟨h, ?_⟩
  rw [R10.toLpOU_eq_of_memLp h, R10.toLpOU_eq_of_memLp hf, R10.toLpOU_eq_of_memLp hg]
  have e : h.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  rw [e]
  exact norm_add_le _ _

lemma toLpOU_smul_eq {b : ℝ} {f : ℝ → ℂ} (c : ℂ) (hf : MemLp f 2 (ouMeasure b)) :
    MemLp (fun x => c * f x) 2 (ouMeasure b) ∧
      ‖R10.toLpOU b (fun x => c * f x)‖ = ‖c‖ * ‖R10.toLpOU b f‖ := by
  have h : MemLp (fun x => c * f x) 2 (ouMeasure b) := hf.const_smul c
  refine ⟨h, ?_⟩
  rw [R10.toLpOU_eq_of_memLp h, R10.toLpOU_eq_of_memLp hf]
  have e : h.toLp (fun x => c * f x) = c • hf.toLp f := MemLp.toLp_const_smul c hf
  rw [e, norm_smul]

lemma ae_pos_ouMeasure (b : ℝ) : ∀ᵐ x ∂(ouMeasure b), 0 < x :=
  (ouMeasure_ac' b).ae_le (ae_restrict_mem measurableSet_Ioi)

/-! ### Column bounds -/

/-- **The bounds of a column `Y = (y_u, y_v)` and of its dilation `DY = (d_u, d_v)`** used in Theorem
`filteredprepv6:theorem`: values `A_v(1 + x)²`; supremum `A_s` on the strip `I_M`; weighted fuel
`a^{−1/4}‖√E y_u‖_X ≤ A_f`; norms `A_t` in `X̃ = L²(e^{−ax²/4})`; for `DY`: `sup_{[0,3]} ≤ A_d`, fuel
tail `A_dP^{−H}(1 + x)^J` beyond `x(K)`, envelope `A_d(1 + x)⁴`, moments `‖(1 + x)^qDY‖_X ≤ A_q(q)`,
natural mass `∫ m_ν|d_u| ≤ A_m` and natural norm `‖d_u‖_{L²(m_ν)} ≤ A_n`. -/
structure ColBound (a P ν H J K M : ℝ) (E : ℝ → ℝ) (Av As Af At Ad Am An : ℝ) (Aq : ℕ → ℝ)
    (yu yv du dv : ℝ → ℂ) : Prop where
  val : ∀ x, 0 ≤ x → ‖yu x‖ ≤ Av * (1 + x) ^ 2 ∧ ‖yv x‖ ≤ Av * (1 + x) ^ 2
  strip : ∀ x ∈ stripSet P M, ‖yu x‖ ≤ As ∧ ‖yv x‖ ≤ As
  fuelM : MemLp (fun x => ((√(E x) : ℝ) : ℂ) * yu x) 2 (ouMeasure a)
  fuel : a ^ (-(1 / 4 : ℝ)) * ‖R10.toLpOU a (fun x => ((√(E x) : ℝ) : ℂ) * yu x)‖ ≤ Af
  wuM : MemLp yu 2 (ouMeasure (a / 2))
  wu : ‖R10.toLpOU (a / 2) yu‖ ≤ At
  wvM : MemLp yv 2 (ouMeasure (a / 2))
  wv : ‖R10.toLpOU (a / 2) yv‖ ≤ At
  dsup : ∀ x ∈ Icc (0 : ℝ) 3, ‖du x‖ ≤ Ad ∧ ‖dv x‖ ≤ Ad
  dtail : ∀ x, 0 ≤ x → cutPoint K P ≤ x → ‖du x‖ ≤ Ad * P ^ (-H) * (1 + x) ^ J
  denv : ∀ x, 0 ≤ x → ‖du x‖ ≤ Ad * (1 + x) ^ 4 ∧ ‖dv x‖ ≤ Ad * (1 + x) ^ 4
  duM : ∀ q : ℕ, MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * du x) 2 (ouMeasure a)
  duq : ∀ q : ℕ, ‖R10.toLpOU a (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * du x)‖ ≤ Aq q
  dvM : ∀ q : ℕ, MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * dv x) 2 (ouMeasure a)
  dvq : ∀ q : ℕ, ‖R10.toLpOU a (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * dv x)‖ ≤ Aq q
  massM : IntegrableOn (fun x => gwNu a ν x * ‖du x‖) (Ioi 0)
  mass : ∫ x in Ioi 0, gwNu a ν x * ‖du x‖ ≤ Am
  natM : MemLp du 2 (ouMeasure (a / ν))
  nat : ‖R10.toLpOU (a / ν) du‖ ≤ An

section

variable {a P ν H J K M : ℝ} {E : ℝ → ℝ} {Av As Af At Ad Am An : ℝ} {Aq : ℕ → ℝ}
  {yu yv du dv : ℝ → ℂ}

/-- Column bounds are homogeneous. -/
lemma ColBound.smul (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq yu yv du dv) (c : ℂ) :
    ColBound a P ν H J K M E (‖c‖ * Av) (‖c‖ * As) (‖c‖ * Af) (‖c‖ * At) (‖c‖ * Ad) (‖c‖ * Am)
      (‖c‖ * An) (fun q => ‖c‖ * Aq q) (fun x => c * yu x) (fun x => c * yv x)
      (fun x => c * du x) (fun x => c * dv x) := by
  have hc := norm_nonneg c
  have key : ∀ {z : ℂ} {t : ℝ}, ‖z‖ ≤ t → ‖c * z‖ ≤ ‖c‖ * t := by
    intro z t hz
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz hc
  have swap : ∀ (g f : ℝ → ℂ), (fun x => g x * (c * f x)) = fun x => c * (g x * f x) := by
    intro g f; funext x; ring
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, (toLpOU_smul_eq c h.wuM).1, ?_,
    (toLpOU_smul_eq c h.wvM).1, ?_, fun x hx => ?_, fun x hx hK => ?_, fun x hx => ?_, fun q => ?_,
    fun q => ?_, fun q => ?_, fun q => ?_, ?_, ?_, (toLpOU_smul_eq c h.natM).1, ?_⟩
  · obtain ⟨h1, h2⟩ := h.val x hx
    exact ⟨(key h1).trans (le_of_eq (by ring)), (key h2).trans (le_of_eq (by ring))⟩
  · obtain ⟨h1, h2⟩ := h.strip x hx
    exact ⟨key h1, key h2⟩
  · rw [swap]; exact (toLpOU_smul_eq c h.fuelM).1
  · rw [swap, (toLpOU_smul_eq c h.fuelM).2]
    have := mul_le_mul_of_nonneg_left h.fuel hc
    linarith
  · rw [(toLpOU_smul_eq c h.wuM).2]; exact mul_le_mul_of_nonneg_left h.wu hc
  · rw [(toLpOU_smul_eq c h.wvM).2]; exact mul_le_mul_of_nonneg_left h.wv hc
  · obtain ⟨h1, h2⟩ := h.dsup x hx
    exact ⟨key h1, key h2⟩
  · exact (key (h.dtail x hx hK)).trans (le_of_eq (by ring))
  · obtain ⟨h1, h2⟩ := h.denv x hx
    exact ⟨(key h1).trans (le_of_eq (by ring)), (key h2).trans (le_of_eq (by ring))⟩
  · rw [swap]; exact (toLpOU_smul_eq c (h.duM q)).1
  · rw [swap, (toLpOU_smul_eq c (h.duM q)).2]; exact mul_le_mul_of_nonneg_left (h.duq q) hc
  · rw [swap]; exact (toLpOU_smul_eq c (h.dvM q)).1
  · rw [swap, (toLpOU_smul_eq c (h.dvM q)).2]; exact mul_le_mul_of_nonneg_left (h.dvq q) hc
  · have e : (fun x => gwNu a ν x * ‖c * du x‖) = fun x => ‖c‖ * (gwNu a ν x * ‖du x‖) := by
      funext x; rw [norm_mul]; ring
    rw [e]; exact h.massM.const_mul _
  · have e : (fun x => gwNu a ν x * ‖c * du x‖) = fun x => ‖c‖ * (gwNu a ν x * ‖du x‖) := by
      funext x; rw [norm_mul]; ring
    rw [e, integral_const_mul]; exact mul_le_mul_of_nonneg_left h.mass hc
  · rw [(toLpOU_smul_eq c h.natM).2]; exact mul_le_mul_of_nonneg_left h.nat hc

/-- Column bounds are subadditive. -/
lemma ColBound.add {Av' As' Af' At' Ad' Am' An' : ℝ} {Aq' : ℕ → ℝ} {yu' yv' du' dv' : ℝ → ℂ}
    (ha : 0 ≤ a) (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq yu yv du dv)
    (h' : ColBound a P ν H J K M E Av' As' Af' At' Ad' Am' An' Aq' yu' yv' du' dv') :
    ColBound a P ν H J K M E (Av + Av') (As + As') (Af + Af') (At + At') (Ad + Ad') (Am + Am')
      (An + An') (fun q => Aq q + Aq' q) (fun x => yu x + yu' x) (fun x => yv x + yv' x)
      (fun x => du x + du' x) (fun x => dv x + dv' x) := by
  have key : ∀ {z z' : ℂ} {t t' : ℝ}, ‖z‖ ≤ t → ‖z'‖ ≤ t' → ‖z + z'‖ ≤ t + t' :=
    fun hz hz' => (norm_add_le _ _).trans (add_le_add hz hz')
  have dist : ∀ (g f f' : ℝ → ℂ), (fun x => g x * (f x + f' x)) = fun x => g x * f x + g x * f' x := by
    intro g f f'; funext x; ring
  have ha4 : 0 ≤ a ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg ha _
  have hgν : ∀ x, 0 ≤ gwNu a ν x := fun x => (Real.exp_pos _).le
  have hmass : ∀ x, gwNu a ν x * ‖du x + du' x‖ ≤ gwNu a ν x * ‖du x‖ + gwNu a ν x * ‖du' x‖ := by
    intro x
    have := mul_le_mul_of_nonneg_left (norm_add_le (du x) (du' x)) (hgν x)
    linarith
  have hsum := h.massM.add h'.massM
  have hmeas : AEStronglyMeasurable (fun x => gwNu a ν x * ‖du x + du' x‖)
      (volume.restrict (Ioi 0)) := by
    have m1 : AEStronglyMeasurable (fun x => du x + du' x) (volume.restrict (Ioi 0)) :=
      ((toLpOU_add_le h.natM h'.natM).1.aestronglyMeasurable).mono_ac (ouMeasure_ac _)
    have m2 : Continuous (gwNu a ν) := by unfold gwNu; fun_prop
    exact m2.aestronglyMeasurable.mul m1.norm
  have hint : IntegrableOn (fun x => gwNu a ν x * ‖du x + du' x‖) (Ioi 0) := by
    refine Integrable.mono' hsum hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hgν x) (norm_nonneg _))]
    exact hmass x
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, (toLpOU_add_le h.wuM h'.wuM).1,
    (toLpOU_add_le h.wuM h'.wuM).2.trans (add_le_add h.wu h'.wu), (toLpOU_add_le h.wvM h'.wvM).1,
    (toLpOU_add_le h.wvM h'.wvM).2.trans (add_le_add h.wv h'.wv), fun x hx => ?_, fun x hx hK => ?_,
    fun x hx => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, hint, ?_,
    (toLpOU_add_le h.natM h'.natM).1,
    (toLpOU_add_le h.natM h'.natM).2.trans (add_le_add h.nat h'.nat)⟩
  · obtain ⟨h1, h2⟩ := h.val x hx
    obtain ⟨h3, h4⟩ := h'.val x hx
    exact ⟨(key h1 h3).trans (le_of_eq (by ring)), (key h2 h4).trans (le_of_eq (by ring))⟩
  · obtain ⟨h1, h2⟩ := h.strip x hx
    obtain ⟨h3, h4⟩ := h'.strip x hx
    exact ⟨key h1 h3, key h2 h4⟩
  · rw [dist]; exact (toLpOU_add_le h.fuelM h'.fuelM).1
  · rw [dist]
    have h1 := mul_le_mul_of_nonneg_left (toLpOU_add_le h.fuelM h'.fuelM).2 ha4
    have h2 := h.fuel
    have h3 := h'.fuel
    linarith
  · obtain ⟨h1, h2⟩ := h.dsup x hx
    obtain ⟨h3, h4⟩ := h'.dsup x hx
    exact ⟨key h1 h3, key h2 h4⟩
  · exact (key (h.dtail x hx hK) (h'.dtail x hx hK)).trans (le_of_eq (by ring))
  · obtain ⟨h1, h2⟩ := h.denv x hx
    obtain ⟨h3, h4⟩ := h'.denv x hx
    exact ⟨(key h1 h3).trans (le_of_eq (by ring)), (key h2 h4).trans (le_of_eq (by ring))⟩
  · rw [dist]; exact (toLpOU_add_le (h.duM q) (h'.duM q)).1
  · rw [dist]; exact (toLpOU_add_le (h.duM q) (h'.duM q)).2.trans (add_le_add (h.duq q) (h'.duq q))
  · rw [dist]; exact (toLpOU_add_le (h.dvM q) (h'.dvM q)).1
  · rw [dist]; exact (toLpOU_add_le (h.dvM q) (h'.dvM q)).2.trans (add_le_add (h.dvq q) (h'.dvq q))
  · have h1 : ∫ x in Ioi 0, gwNu a ν x * ‖du x + du' x‖ ≤
        ∫ x in Ioi 0, (gwNu a ν x * ‖du x‖ + gwNu a ν x * ‖du' x‖) :=
      setIntegral_mono_on hint hsum measurableSet_Ioi fun x _ => hmass x
    rw [integral_add h.massM h'.massM] at h1
    exact h1.trans (add_le_add h.mass h'.mass)

/-- Column bounds depend only on the values on `[0, ∞)`. -/
lemma ColBound.congr {zu zv eu ev : ℝ → ℂ}
    (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq yu yv du dv)
    (e1 : ∀ x, 0 ≤ x → zu x = yu x) (e2 : ∀ x, 0 ≤ x → zv x = yv x)
    (e3 : ∀ x, 0 ≤ x → eu x = du x) (e4 : ∀ x, 0 ≤ x → ev x = dv x) :
    ColBound a P ν H J K M E Av As Af At Ad Am An Aq zu zv eu ev := by
  have key : ∀ (b : ℝ) (f f' : ℝ → ℂ), (∀ x, 0 ≤ x → f' x = f x) → MemLp f 2 (ouMeasure b) →
      MemLp f' 2 (ouMeasure b) ∧ R10.toLpOU b f' = R10.toLpOU b f := by
    intro b f f' hff hf
    have hae : f =ᵐ[ouMeasure b] f' := by
      filter_upwards [ae_pos_ouMeasure b] with x hx using (hff x hx.le).symm
    have hf' := (memLp_congr_ae hae).mp hf
    refine ⟨hf', ?_⟩
    rw [R10.toLpOU_eq_of_memLp hf', R10.toLpOU_eq_of_memLp hf]
    exact (MemLp.toLp_eq_toLp_iff hf' hf).mpr hae.symm
  have kg : ∀ (g f f' : ℝ → ℂ), (∀ x, 0 ≤ x → f' x = f x) → ∀ x : ℝ, 0 ≤ x →
      g x * f' x = g x * f x := fun g f f' hff x hx => by rw [hff x hx]
  have hm : ∀ x ∈ Ioi (0 : ℝ), gwNu a ν x * ‖eu x‖ = gwNu a ν x * ‖du x‖ := fun x hx => by
    rw [e3 x (le_of_lt hx)]
  refine ⟨fun x hx => by rw [e1 x hx, e2 x hx]; exact h.val x hx,
    fun x hx => by rw [e1 x hx.1, e2 x hx.1]; exact h.strip x hx,
    (key _ _ _ (kg _ _ _ e1) h.fuelM).1, by rw [(key _ _ _ (kg _ _ _ e1) h.fuelM).2]; exact h.fuel,
    (key _ _ _ e1 h.wuM).1, by rw [(key _ _ _ e1 h.wuM).2]; exact h.wu,
    (key _ _ _ e2 h.wvM).1, by rw [(key _ _ _ e2 h.wvM).2]; exact h.wv,
    fun x hx => by rw [e3 x hx.1, e4 x hx.1]; exact h.dsup x hx,
    fun x hx hK => by rw [e3 x hx]; exact h.dtail x hx hK,
    fun x hx => by rw [e3 x hx, e4 x hx]; exact h.denv x hx,
    fun q => (key _ _ _ (kg _ _ _ e3) (h.duM q)).1,
    fun q => by rw [(key _ _ _ (kg _ _ _ e3) (h.duM q)).2]; exact h.duq q,
    fun q => (key _ _ _ (kg _ _ _ e4) (h.dvM q)).1,
    fun q => by rw [(key _ _ _ (kg _ _ _ e4) (h.dvM q)).2]; exact h.dvq q, ?_, ?_,
    (key _ _ _ e3 h.natM).1, by rw [(key _ _ _ e3 h.natM).2]; exact h.nat⟩
  · exact h.massM.congr_fun (fun x hx => (hm x hx).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hm]; exact h.mass

/-- Column bounds are monotone in the amplitudes. -/
lemma ColBound.mono {Av' As' Af' At' Ad' Am' An' : ℝ} {Aq' : ℕ → ℝ} (hP : 0 ≤ P)
    (h : ColBound a P ν H J K M E Av As Af At Ad Am An Aq yu yv du dv)
    (h1 : Av ≤ Av') (h2 : As ≤ As') (h3 : Af ≤ Af') (h4 : At ≤ At') (h5 : Ad ≤ Ad') (h6 : Am ≤ Am')
    (h7 : An ≤ An') (h8 : ∀ q, Aq q ≤ Aq' q) :
    ColBound a P ν H J K M E Av' As' Af' At' Ad' Am' An' Aq' yu yv du dv := by
  have hp : 0 ≤ P ^ (-H) := Real.rpow_nonneg hP _
  exact ⟨fun x hx => ⟨(h.val x hx).1.trans (mul_le_mul_of_nonneg_right h1 (by positivity)),
      (h.val x hx).2.trans (mul_le_mul_of_nonneg_right h1 (by positivity))⟩,
    fun x hx => ⟨(h.strip x hx).1.trans h2, (h.strip x hx).2.trans h2⟩, h.fuelM, h.fuel.trans h3,
    h.wuM, h.wu.trans h4, h.wvM, h.wv.trans h4,
    fun x hx => ⟨(h.dsup x hx).1.trans h5, (h.dsup x hx).2.trans h5⟩,
    fun x hx hK => (h.dtail x hx hK).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h5 hp) (Real.rpow_nonneg (by linarith) _)),
    fun x hx => ⟨(h.denv x hx).1.trans (mul_le_mul_of_nonneg_right h5 (by positivity)),
      (h.denv x hx).2.trans (mul_le_mul_of_nonneg_right h5 (by positivity))⟩,
    h.duM, fun q => (h.duq q).trans (h8 q), h.dvM, fun q => (h.dvq q).trans (h8 q), h.massM,
    h.mass.trans h6, h.natM, h.nat.trans h7⟩

end

/-! ### Function-level form of the observation norm -/

lemma stripSet_eq_obsStrip (P M : ℝ) : stripSet P M = R10.obsStrip P M := rfl

/-- The weighted fuel operator on a class with representative `y`. -/
lemma weighted_rep {ν β : ℝ} (D : ProfileCoupledData ν β (refA ν β)) {w : HSpace (refA ν β)}
    {y : ℝ → ℂ} (h : (w : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] y) :
    MemLp (fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * y x) 2 (ouMeasure (refA ν β)) ∧
      R10.toLpOU (refA ν β) (fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * y x) =
        (D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) w := by
  have hae : ((D.prof.SE.op : HSpace (refA ν β) →L[ℂ] HSpace (refA ν β)) w : ℝ → ℂ)
      =ᵐ[ouMeasure (refA ν β)] fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * y x := by
    filter_upwards [D.prof.SE.op_ae w, h, ae_pos_ouMeasure (refA ν β)] with x e1 e2 hx
    rw [e1, e2, profEvalE_eq_profE hx.le, ← congrFun D.hE_eq x]
    rfl
  have hm : MemLp (fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * y x) 2 (ouMeasure (refA ν β)) :=
    (memLp_congr_ae hae).mp (Lp.memLp _)
  refine ⟨hm, ?_⟩
  rw [R10.toLpOU_eq_of_memLp hm]
  exact Lp.ext (hm.coeFn_toLp.trans hae.symm)

/-- Strip supremum and weighted fuel from the observation norm. -/
lemma obs_of_y0Norm {ν β P M B : ℝ} (hP : 0 < P) (D : ProfileCoupledData ν β (refA ν β))
    {W : H2Space (refA ν β)} (hW : R10.pairFormDomain D.ha W) {yu yv : ℝ → ℂ}
    (e1 : ∀ x, 0 ≤ x → ouRep D.ha W.1 x = yu x) (e2 : ∀ x, 0 ≤ x → ouRep D.ha W.2 x = yv x)
    (hB : R10.y0Norm D.ha D.prof P M W ≤ B) :
    (∀ x ∈ stripSet P M, ‖yu x‖ ≤ B ∧ ‖yv x‖ ≤ B) ∧
      MemLp (fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * yu x) 2 (ouMeasure (refA ν β)) ∧
      refA ν β ^ (-(1 / 4 : ℝ)) *
        ‖R10.toLpOU (refA ν β) (fun x => ((√(profEvalE ν β x) : ℝ) : ℂ) * yu x)‖ ≤ B := by
  have hrep : (W.1 : ℝ → ℂ) =ᵐ[ouMeasure (refA ν β)] yu := by
    filter_upwards [(ouRep_spec D.ha hW.1).2.1, ae_pos_ouMeasure (refA ν β)] with x h1 hx
    rw [h1, e1 x hx.le]
  obtain ⟨m1, m2⟩ := weighted_rep D hrep
  refine ⟨fun x hx => ?_, m1, ?_⟩
  · have h0 := R10.stripSup_le_y0Norm D.ha D.prof P M W
    rw [← e1 x hx.1, ← e2 x hx.1]
    exact ⟨(R10.norm_ouRep_fst_le_stripSup hP hW hx).trans (h0.trans hB),
      (R10.norm_ouRep_snd_le_stripSup hP hW hx).trans (h0.trans hB)⟩
  · rw [m2]
    exact (R10.weightedFuel_le_y0Norm D.ha D.prof P M W).trans hB

/-! ### The scaling column -/

set_option maxHeartbeats 2000000 in
/-- **The dilation of the scaling column** (Theorem `geomprepv4:theorem` for `DF_a`, with its natural
fuel norms): with `DF_a = (−xF_{a,u}', −xF_{a,v}')`, `|DF_a| ≤ NP²(1 + x)³`, `sup_{[0,3]}|DF_a| ≤ NP²`,
`|(DF_a)_u| ≤ P^{−H−2}(1 + x)³` beyond `x(K)`, `‖(1 + x)^qDF_a‖_{X²} ≤ C_qa³P`,
`∫ m_ν|(DF_a)_u| ≤ NμP` and `‖(DF_a)_u‖_{L²(m_ν)} ≤ N√μP^{3/2}`. -/
theorem Fa_dilation_family {ω : ℝ → ℝ} (hω : IsPinWeight ω) {H K : ℝ} (hH : 0 ≤ H)
    (hK : 190 * H + 2500 ≤ K) :
    ∃ (C : ℝ) (Cq : ℝ → ℝ), 1 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν, 1 / 2 ≤ ν → ν < 1 →
      ∀ (P N : ℝ) (Du Dv : ℝ → ℂ), P = Dyn.refP ν β → N = C * refA ν β ^ 3 →
        Du = (fun x : ℝ => -((x : ℂ) * (refFaU1 ν β x : ℂ))) →
        Dv = (fun x : ℝ => -((x : ℂ) * (refFaV1 ν β x : ℂ))) →
        (∀ x ∈ Icc (0 : ℝ) 3, ‖Du x‖ ≤ N * P ^ 2 ∧ ‖Dv x‖ ≤ N * P ^ 2) ∧
        (∀ x, 0 ≤ x → ‖Du x‖ ≤ N * P ^ 2 * (1 + x) ^ 3 ∧ ‖Dv x‖ ≤ N * P ^ 2 * (1 + x) ^ 3) ∧
        (∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ P ^ (-H) * (1 + x) ^ 3) ∧
        (∀ q : ℝ, 0 ≤ q →
          (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x) 2 (ouMeasure (refA ν β)) ∧
            ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Du x)‖ ≤
              Cq q * refA ν β ^ 3 * P) ∧
          (MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x) 2 (ouMeasure (refA ν β)) ∧
            ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Dv x)‖ ≤
              Cq q * refA ν β ^ 3 * P)) ∧
        (IntegrableOn (fun x => gwNu (refA ν β) ν x * ‖Du x‖) (Ioi 0) ∧
          ∫ x in Ioi 0, gwNu (refA ν β) ν x * ‖Du x‖ ≤ N * (refMu ν β * P)) ∧
        MemLp Du 2 (ouMeasure (refA ν β / ν)) ∧
          ‖R10.toLpOU (refA ν β / ν) Du‖ ≤ N * (√(refMu ν β) * (P * √P)) := by
  obtain ⟨KZ, Cr, hKZ, hCr, β₁, hD⟩ := frameData_family hω.1.continuous hω.2.1 hω.2.2 hH hK
  obtain ⟨β₂, hFR⟩ := faRegional_at (H := H + 2) (K := K) (by linarith) (by linarith)
  obtain ⟨β₃, h3⟩ := assembled_mu canonColdFamily
  obtain ⟨β₄, h4⟩ := mZero_spec canonColdFamily
  obtain ⟨β₅, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  obtain ⟨m₁, hm₁⟩ : ∃ m, m = momC (3 / 2) := ⟨_, rfl⟩
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact momC_nonneg _
  obtain ⟨m₂, hm₂⟩ : ∃ m, m = momC 3 := ⟨_, rfl⟩
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact momC_nonneg _
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 10 ^ 10 * KZ := ⟨_, rfl⟩
  have hL1 : 10 ^ 10 ≤ L := by rw [hL]; linarith
  refine ⟨L + m₁ + m₂, fun q => √(L * 3 ^ (2 * q) + 36 * momC (q + 3)), by linarith,
    max (max β₁ β₂) (max β₃ (max β₄ β₅)), fun β hβ ν hν1 hν2 P N Du Dv hP hN hDu hDv => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4, b5⟩ := hβ
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hν0 : 0 < ν := by linarith
  obtain ⟨xc, s, xh, Z, F⟩ := hD β b1 ν hν1 hν2
  have FR := hFR β b2 ν hν1 hν2
  have F0 := hC β b5 ν hνI
  obtain ⟨hy, -⟩ := h4 β b4 ν hνI
  have hmu : |refMu ν β - refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))| ≤
      5 / refA ν β * (refA ν β * √(2 * refA ν β / (π * ν)) * Real.exp (-(refA ν β / (2 * ν)))) :=
    h3 β b3 ν hνI _ hy
  have hexpP : Real.exp (refA ν β / 2) ≤ P := by rw [hP]; exact F0.hexpP
  rw [← hP] at F FR
  obtain ⟨-, m2⟩ := EdgeFam.mu_compare F.ha hν1 hν2.le hmu
  obtain ⟨hP0, ha1, hx0, hx1, hcZ, hZ1, hZ2, -, -⟩ := F.zones
  have ha0 : 0 < refA ν β := by linarith
  have hP12 := F.hP12
  have hP1 : 1 ≤ P := by linarith
  have hKc := F.hxcK
  have hC1 := F.hK1
  have hC0 : 0 ≤ cutPoint (-K) P := hx0.trans hKc
  have hC9 : 9 / 10 ≤ cutPoint (-K) P := F.hxc1.trans hKc
  have hCZ : cutPoint (-K) P ≤ cutPoint K P := by linarith
  have hμ0 := F.hμ0
  have hμ1 := F.hμ1
  have hlen : P * (cutPoint K P - cutPoint (-K) P) ≤ 9 * KZ * refA ν β := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hP0.le) F.hlenP
    linarith [F.hxhK]
  have hlen1 : cutPoint K P - cutPoint (-K) P ≤ 1 := by linarith
  have hlen0 : 0 ≤ cutPoint K P - cutPoint (-K) P := by linarith
  have ha2 : 1 ≤ refA ν β ^ 2 := one_le_pow₀ ha1
  have ha3 : refA ν β ≤ refA ν β ^ 3 := le_self_pow₀ ha1 (by norm_num)
  have ha23 : refA ν β ^ 2 ≤ refA ν β ^ 3 := pow_le_pow_right₀ ha1 (by norm_num)
  have ha31 : 1 ≤ refA ν β ^ 3 := one_le_pow₀ ha1
  have hPP : P ≤ P ^ 2 := le_self_pow₀ hP1 (by norm_num)
  have hP21 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hN5 : 10 ^ 10 * refA ν β ^ 3 ≤ N := by
    rw [hN]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hN5
  obtain ⟨-, cu, cv, -, -⟩ := refFa_deriv FR
  -- the two derivative components
  have eu : ∀ x, ‖Du x‖ = |x| * |refFaU1 ν β x| := by
    intro x; rw [hDu]; beta_reduce
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have ev : ∀ x, ‖Dv x‖ = |x| * |refFaV1 ν β x| := by
    intro x; rw [hDv]; beta_reduce
    rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have cDu : ContinuousOn Du (Ici 0) := by
    rw [hDu]
    exact (Complex.continuous_ofReal.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn cu)).neg
  have cDv : ContinuousOn Dv (Ici 0) := by
    rw [hDv]
    exact (Complex.continuous_ofReal.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn cv)).neg
  -- the cold interval
  have cold1 : ∀ x ∈ Icc 0 (cutPoint (-K) P),
      ouW (refA ν β / ν) x * ‖Du x‖ ≤ 72 * refA ν β * (refMu ν β * P) ∧
      ‖Du x‖ ≤ 144 * refA ν β ^ 3 * P ∧ ‖Dv x‖ ≤ 14 * refA ν β ^ 2 * P := by
    intro x hx
    obtain ⟨-, k1, k2⟩ := FR.cold x hx
    have hx1' : x ≤ 1 := hx.2.trans hC1
    have hsq : x ^ 2 ≤ 1 := pow_le_one₀ hx.1 hx1'
    have r1 : |refFaU1 ν β x| = |asmF' canonK canonK' β ν (mZero canonK canonK' β ν) x +
        x * f2 (refA ν β) (refMu ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmF' canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
      unfold refFaU1; rw [abs_neg]
    have r2 : |refFaV1 ν β x| = |asmW' canonK canonK' β ν (mZero canonK canonK' β ν) x +
        x * w2 (refA ν β) ν (asmF canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW canonK canonK' β ν (mZero canonK canonK' β ν))
          (asmW' canonK canonK' β ν (mZero canonK canonK' β ν)) x| := by
      unfold refFaV1; rw [abs_neg]
    rw [← r1] at k1
    rw [← r2] at k2
    have b1 : ‖Du x‖ ≤ |refFaU1 ν β x| := by
      rw [eu, abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (abs_nonneg _) hx1'
    have b2 : ‖Dv x‖ ≤ |refFaV1 ν β x| := by
      rw [ev, abs_of_nonneg hx.1]; exact mul_le_of_le_one_left (abs_nonneg _) hx1'
    have w1 : Real.exp (-(refA ν β / (2 * ν))) ≤ ouW (refA ν β / ν) x := by
      unfold ouW
      refine Real.exp_le_exp.mpr ?_
      have h5 := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ refA ν β / (2 * ν))
      have e : refA ν β / ν * x ^ 2 / 2 = refA ν β / (2 * ν) * x ^ 2 := by field_simp
      rw [e]; linarith
    have w2' : Real.exp (-(refA ν β / 2)) ≤ ouW (refA ν β) x := by
      unfold ouW
      refine Real.exp_le_exp.mpr ?_
      have h5 := mul_le_mul_of_nonneg_left hsq ha0.le
      linarith
    refine ⟨?_, b1.trans ?_, b2.trans ?_⟩
    · have := mul_le_mul_of_nonneg_left b1 (ouW_pos (refA ν β / ν) x).le
      linarith
    · have h5 := mul_le_mul_of_nonneg_right w1 (abs_nonneg (refFaU1 ν β x))
      have h6 : 72 * refA ν β * (refMu ν β * P) ≤ 72 * refA ν β *
          (2 * refA ν β ^ 2 * Real.exp (-(refA ν β / (2 * ν))) * P) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right m2 hP0.le) (by positivity)
      have h7 : Real.exp (-(refA ν β / (2 * ν))) * |refFaU1 ν β x| ≤
          Real.exp (-(refA ν β / (2 * ν))) * (144 * refA ν β ^ 3 * P) := by
        refine (h5.trans (k1.trans h6)).trans (le_of_eq (by ring))
      exact le_of_mul_le_mul_left h7 (Real.exp_pos _)
    · have h5 := mul_le_mul_of_nonneg_right w2' (abs_nonneg (refFaV1 ν β x))
      have h6 := mul_le_mul_of_nonneg_left (h5.trans k2) (Real.exp_pos (refA ν β / 2)).le
      have h7 : Real.exp (refA ν β / 2) * (Real.exp (-(refA ν β / 2)) * |refFaV1 ν β x|) =
          |refFaV1 ν β x| := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [h7] at h6
      have h8 := mul_le_mul_of_nonneg_right hexpP (by positivity : 0 ≤ 14 * refA ν β ^ 2)
      linarith
  -- the strip
  have strip1 : ∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P),
      ‖Du x‖ ≤ 2200 * refA ν β * P ^ 2 ∧ ‖Dv x‖ ≤ 2200 * refA ν β * P ^ 2 := by
    intro x hx
    have hx0' : 0 ≤ x := hC0.trans hx.1
    have k := FR.strip x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have r1 : |refFaU1 ν β x| + |refFaV1 ν β x| ≤ 2000 * refA ν β * P ^ 2 := by
      unfold refFaU1 refFaV1; rw [abs_neg, abs_neg]; exact k
    have a1 := abs_nonneg (refFaU1 ν β x)
    have a2 := abs_nonneg (refFaV1 ν β x)
    have hx11 : x ≤ 11 / 10 := hx.2.trans hZ2
    rw [eu, ev, abs_of_nonneg hx0']
    constructor
    · have := mul_le_mul hx11 (by linarith : |refFaU1 ν β x| ≤ 2000 * refA ν β * P ^ 2) a1
        (by norm_num)
      linarith
    · have := mul_le_mul hx11 (by linarith : |refFaV1 ν β x| ≤ 2000 * refA ν β * P ^ 2) a2
        (by norm_num)
      linarith
  -- the hot half-line
  have hp0 : 0 < P ^ (-(H + 2)) := Real.rpow_pos_of_pos hP0 _
  have hot1 : ∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ P ^ (-(H + 2)) * (1 + x) ^ 3 ∧
      ‖Dv x‖ ≤ 6 * (1 + x) ^ 3 := by
    intro x hx
    have hx0' : 0 ≤ x := by linarith
    obtain ⟨k1, k2⟩ := FR.hot x hx
    have r1 : |refFaU1 ν β x| ≤ P ^ (-(H + 2)) * (1 + x) ^ 2 := by
      unfold refFaU1; rw [abs_neg]
      refine le_trans ?_ k2
      exact le_add_of_nonneg_left (abs_nonneg _)
    have r2 : |refFaV1 ν β x| ≤ 6 := by unfold refFaV1; rw [abs_neg]; exact k1
    rw [eu, ev, abs_of_nonneg hx0']
    constructor
    · have := mul_le_mul (by linarith : x ≤ 1 + x) r1 (abs_nonneg _) (by linarith)
      refine this.trans (le_of_eq (by ring))
    · have h1 := mul_le_mul (by linarith : x ≤ 1 + x) r2 (abs_nonneg _) (by linarith)
      have h2 : 1 + x ≤ (1 + x) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
  have hpμ : P ^ (-(H + 2)) ≤ refMu ν β * P := by
    have h1 : P ^ (-(H + 2)) ≤ P ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
    have h2 : P ^ (-2 : ℝ) = P ^ (-3 : ℝ) * P := by
      rw [← Real.rpow_add_one hP0.ne']; norm_num
    have h3 := mul_le_mul_of_nonneg_right FR.hμ hP0.le
    linarith
  have hp1 : P ^ (-(H + 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hP1 (by linarith)
  have hpH : P ^ (-(H + 2)) ≤ P ^ (-H) := Real.rpow_le_rpow_of_exponent_le hP1 (by linarith)
  -- the global bounds
  have w3 : 144 * refA ν β ^ 3 * P ≤ N * P ^ 2 := by
    have h1 : 144 * refA ν β ^ 3 * P ≤ 144 * refA ν β ^ 3 * P ^ 2 :=
      mul_le_mul_of_nonneg_left hPP (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hN5 (by positivity : 0 ≤ P ^ 2)
    have h3 : 0 ≤ refA ν β ^ 3 * P ^ 2 := by positivity
    linarith
  have w4 : 14 * refA ν β ^ 2 * P ≤ N * P ^ 2 := by
    refine le_trans ?_ w3
    have h1 := mul_le_mul_of_nonneg_right ha23 hP0.le
    have h2 : 0 ≤ refA ν β ^ 3 * P := by positivity
    linarith
  have w5 : 2200 * refA ν β * P ^ 2 ≤ N * P ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    linarith
  have w6 : 384 ≤ N * P ^ 2 := by
    have h1 : 1 * 1 ≤ refA ν β ^ 3 * P ^ 2 := mul_le_mul ha31 hP21 zero_le_one (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hN5 (by positivity : 0 ≤ P ^ 2)
    linarith
  have zones3 : ∀ x : ℝ, 0 ≤ x → (x ∈ Icc 0 (cutPoint (-K) P)) ∨
      (x ∈ Icc (cutPoint (-K) P) (cutPoint K P)) ∨ cutPoint K P ≤ x := by
    intro x hx
    rcases le_total x (cutPoint (-K) P) with h1 | h1
    · exact Or.inl ⟨hx, h1⟩
    rcases le_total x (cutPoint K P) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h2)
  -- the moments
  have mom : ∀ (q : ℝ), 0 ≤ q → ∀ Df : ℝ → ℂ, ContinuousOn Df (Ici 0) →
      (∀ x ∈ Icc 0 (cutPoint (-K) P), ‖Df x‖ ≤ 144 * refA ν β ^ 3 * P) →
      (∀ x ∈ Icc (cutPoint (-K) P) (cutPoint K P), ‖Df x‖ ≤ 2200 * refA ν β * P ^ 2) →
      (∀ x, cutPoint K P ≤ x → ‖Df x‖ ≤ 6 * (1 + x) ^ 3) →
      MemLp (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Df x) 2 (ouMeasure (refA ν β)) ∧
      ‖R10.toLpOU (refA ν β) (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * Df x)‖ ≤
        √(L * 3 ^ (2 * q) + 36 * momC (q + 3)) * refA ν β ^ 3 * P := by
    intro q hq Df hDf h1 h2 h3
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 3 ^ (2 * q) := ⟨_, rfl⟩
    have hE1 : 1 ≤ E := by rw [hE]; exact Real.one_le_rpow (by norm_num) (by linarith)
    have hmq := momC_nonneg (q + 3)
    rw [← hE]
    have hqc : ContinuousOn (fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ)) (Ici 0) := by
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact (continuousOn_const.add continuousOn_id).rpow_const fun x _ => Or.inr hq
    have hn : ∀ x : ℝ, 0 ≤ x → ‖(((1 + x) ^ q : ℝ) : ℂ) * Df x‖ ^ 2 =
        (1 + x) ^ (2 * q) * ‖Df x‖ ^ 2 := by
      intro x hx
      have e2 : ((1 + x) ^ q) ^ 2 = (1 + x) ^ (2 * q) := by
        rw [← Real.rpow_natCast ((1 + x) ^ q) 2, ← Real.rpow_mul (by linarith)]
        congr 1; push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (by linarith) _), mul_pow, e2]
    have hq3 : ∀ x : ℝ, 0 ≤ x → x ≤ 2 → (1 + x) ^ (2 * q) ≤ E := by
      intro x hx hx2
      rw [hE]; exact Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)
    refine zone_norm (b := refA ν β) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := E * (144 * refA ν β ^ 3 * P) ^ 2)
      (A₂ := 50 * refA ν β ^ 2 / P * (E * (2200 * refA ν β * P ^ 2) ^ 2))
      (A₃ := 36) (J := q + 3) ha1 hC0 hCZ (by linarith) (hqc.mul hDf) (by norm_num)
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by positivity) ?_
    · rw [hn x hx.1.le]
      have q1 := pow_le_pow_left₀ (norm_nonneg _) (h1 x ⟨hx.1.le, hx.2⟩) 2
      have q2 := mul_le_mul (hq3 x hx.1.le (by linarith [hx.2])) q1 (sq_nonneg _) (by linarith)
      have q3 := mul_le_mul (ouW_le_one' (x := x) ha0.le) q2 (mul_nonneg
        (Real.rpow_nonneg (by linarith [hx.1]) _) (sq_nonneg _)) zero_le_one
      linarith
    · have hx0' : 0 ≤ x := hC0.trans hx.1.le
      rw [hn x hx0']
      have q1 := pow_le_pow_left₀ (norm_nonneg _) (h2 x ⟨hx.1.le, hx.2⟩) 2
      have q2 := mul_le_mul (hq3 x hx0' (by linarith [hx.2])) q1 (sq_nonneg _) (by linarith)
      exact mul_le_mul (strip_mass F (hKc.trans hx.1.le)) q2 (mul_nonneg
        (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)) (by positivity)
    · have hx0' : 0 ≤ x := by linarith
      rw [hn x hx0']
      have q1 := pow_le_pow_left₀ (norm_nonneg _) (h3 x hx.le) 2
      have q2 := mul_le_mul_of_nonneg_left q1 (Real.rpow_nonneg (by linarith : 0 ≤ 1 + x) (2 * q))
      refine q2.trans (le_of_eq ?_)
      have e : (1 + x) ^ (2 * (q + 3)) = (1 + x) ^ (2 * q) * (1 + x) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast (1 + x) 6, ← Real.rpow_add (by linarith)]
        congr 1; push_cast; ring
      rw [e]; ring
    · have e : (√(L * E + 36 * momC (q + 3)) * refA ν β ^ 3 * P) ^ 2 =
          (L * E + 36 * momC (q + 3)) * (refA ν β ^ 6 * P ^ 2) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [e]
      have a65 : refA ν β ^ 5 ≤ refA ν β ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
      have a61 : 1 ≤ refA ν β ^ 6 := one_le_pow₀ ha1
      have t1 : E * (144 * refA ν β ^ 3 * P) ^ 2 * cutPoint (-K) P ≤
          20736 * E * (refA ν β ^ 6 * P ^ 2) := by
        refine (mul_le_of_le_one_right (by positivity) hC1).trans (le_of_eq (by ring))
      have t2 : 50 * refA ν β ^ 2 / P * (E * (2200 * refA ν β * P ^ 2) ^ 2) *
          (cutPoint K P - cutPoint (-K) P) ≤ 2178000000 * KZ * E * (refA ν β ^ 6 * P ^ 2) := by
        have e1 : 50 * refA ν β ^ 2 / P * (E * (2200 * refA ν β * P ^ 2) ^ 2) *
            (cutPoint K P - cutPoint (-K) P) = 242000000 * E * refA ν β ^ 4 * P ^ 2 *
              (P * (cutPoint K P - cutPoint (-K) P)) := by field_simp; ring
        rw [e1]
        have h4 := mul_le_mul_of_nonneg_left hlen
          (by positivity : 0 ≤ 242000000 * E * refA ν β ^ 4 * P ^ 2)
        have h5 := mul_le_mul_of_nonneg_left a65
          (by positivity : 0 ≤ 2178000000 * KZ * E * P ^ 2)
        linarith
      have t3 : 36 * momC (q + 3) ≤ 36 * momC (q + 3) * (refA ν β ^ 6 * P ^ 2) := by
        refine le_mul_of_one_le_right (by positivity) ?_
        exact one_le_mul_of_one_le_of_one_le a61 hP21
      have t4 : (20736 * E + 2178000000 * KZ * E) * (refA ν β ^ 6 * P ^ 2) ≤
          L * E * (refA ν β ^ 6 * P ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : 20736 + 2178000000 * KZ ≤ L := by rw [hL]; linarith
        have := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ E)
        linarith
      linarith
  have hDv6 : ∀ x ∈ Icc 0 (cutPoint (-K) P), ‖Dv x‖ ≤ 144 * refA ν β ^ 3 * P := by
    intro x hx
    refine (cold1 x hx).2.2.trans ?_
    have h1 := mul_le_mul_of_nonneg_right ha23 hP0.le
    have h2 : 0 ≤ refA ν β ^ 3 * P := by positivity
    linarith
  have hDu6 : ∀ x, cutPoint K P ≤ x → ‖Du x‖ ≤ 6 * (1 + x) ^ 3 := by
    intro x hx
    have hx0' : 0 ≤ x := by linarith
    refine (hot1 x hx).1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  -- the natural weight
  have hb1 : 1 ≤ refA ν β / ν := by rw [le_div_iff₀ hν0]; linarith
  have hgν : ∀ x, gwNu (refA ν β) ν x = ouW (refA ν β / ν) x := fun x => by
    unfold gwNu ouW; congr 1; ring
  have hwν : ∀ x, cutPoint (-K) P ≤ x → ouW (refA ν β / ν) x ≤ refMu ν β := by
    intro x hx
    refine le_trans ?_ FR.wν
    unfold ouW
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hC0 hx 2)
      (by linarith : 0 ≤ refA ν β / ν)
    linarith
  have hμP0 : 0 < refMu ν β * P := by positivity
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun q hq => ⟨mom q hq Du cDu
    (fun x hx => (cold1 x hx).2.1) (fun x hx => (strip1 x hx).1) hDu6, mom q hq Dv cDv hDv6
    (fun x hx => (strip1 x hx).2) fun x hx => (hot1 x hx).2⟩, ?_, ?_⟩
  · rcases zones3 x hx.1 with h1 | h1 | h1
    · exact ⟨(cold1 x h1).2.1.trans w3, (cold1 x h1).2.2.trans w4⟩
    · exact ⟨(strip1 x h1).1.trans w5, (strip1 x h1).2.trans w5⟩
    · have h2 : (1 + x) ^ 3 ≤ 64 := by
        have := pow_le_pow_left₀ (by linarith [hx.1]) (by linarith [hx.2] : 1 + x ≤ 4) 3
        norm_num at this; exact this
      constructor
      · have := hDu6 x h1; linarith
      · have := (hot1 x h1).2; linarith
  · have h3 : 1 ≤ (1 + x) ^ 3 := one_le_pow₀ (by linarith)
    have up : ∀ {t : ℝ}, t ≤ N * P ^ 2 → t ≤ N * P ^ 2 * (1 + x) ^ 3 := fun ht =>
      ht.trans (le_mul_of_one_le_right (by positivity) h3)
    rcases zones3 x hx with h1 | h1 | h1
    · exact ⟨up ((cold1 x h1).2.1.trans w3), up ((cold1 x h1).2.2.trans w4)⟩
    · exact ⟨up ((strip1 x h1).1.trans w5), up ((strip1 x h1).2.trans w5)⟩
    · have h2 : 6 * (1 + x) ^ 3 ≤ N * P ^ 2 * (1 + x) ^ 3 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact ⟨(hDu6 x h1).trans h2, (hot1 x h1).2.trans h2⟩
  · have hx0' : 0 ≤ x := by linarith
    exact (hot1 x hx).1.trans (mul_le_mul_of_nonneg_right hpH (by positivity))
  · simp only [hgν]
    have h1 := zone_integral (b := refA ν β / ν) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := 72 * refA ν β * (refMu ν β * P)) (A₂ := refMu ν β * (2200 * refA ν β * P ^ 2))
      (A₃ := refMu ν β * P) (J := 3 / 2) hb1 hC0 hCZ (by norm_num) (f := fun x => ‖Du x‖) cDu.norm
      (fun x _ => norm_nonneg _) hμP0.le (fun x hx => (cold1 x ⟨hx.1.le, hx.2⟩).1)
      (fun x hx => mul_le_mul (hwν x hx.1.le) (strip1 x ⟨hx.1.le, hx.2⟩).1 (norm_nonneg _) hμ0.le)
      (fun x hx => by
        have hx0' : 0 ≤ x := by linarith
        have e : (1 + x) ^ (2 * (3 / 2 : ℝ)) = (1 + x) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast]; norm_num
        rw [e]
        exact (hot1 x hx.le).1.trans (mul_le_mul_of_nonneg_right hpμ (by positivity)))
    refine ⟨h1.1, h1.2.trans ?_⟩
    have t1 : 72 * refA ν β * (refMu ν β * P) * cutPoint (-K) P ≤
        72 * refA ν β * (refMu ν β * P) := mul_le_of_le_one_right (by positivity) hC1
    have t2 : refMu ν β * (2200 * refA ν β * P ^ 2) * (cutPoint K P - cutPoint (-K) P) ≤
        19800 * KZ * refA ν β ^ 2 * (refMu ν β * P) := by
      have h4 := mul_le_mul_of_nonneg_left hlen
        (by positivity : 0 ≤ 2200 * refA ν β * (refMu ν β * P))
      linarith
    have t3 : (72 * refA ν β + 19800 * KZ * refA ν β ^ 2 + m₁) * (refMu ν β * P) ≤
        N * (refMu ν β * P) := by
      refine mul_le_mul_of_nonneg_right ?_ hμP0.le
      have h5 : 19800 * KZ * refA ν β ^ 2 ≤ 19800 * KZ * refA ν β ^ 3 :=
        mul_le_mul_of_nonneg_left ha23 (by positivity)
      have h6 : m₁ ≤ m₁ * refA ν β ^ 3 := le_mul_of_one_le_right hm₁0 ha31
      have h7 : (72 + 19800 * KZ + m₁) * refA ν β ^ 3 ≤ (L + m₁ + m₂) * refA ν β ^ 3 := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [hL]; linarith
      rw [hN]; linarith
    rw [← hm₁]
    linarith
  · refine zone_norm (b := refA ν β / ν) (r₁ := cutPoint (-K) P) (r₂ := cutPoint K P)
      (A₁ := 72 * refA ν β * (refMu ν β * P) * (144 * refA ν β ^ 3 * P))
      (A₂ := refMu ν β * (2200 * refA ν β * P ^ 2) ^ 2) (A₃ := refMu ν β * P) (J := 3) hb1 hC0 hCZ
      (by norm_num) cDu hμP0.le (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      (by positivity) ?_
    · obtain ⟨k1, k2, -⟩ := cold1 x ⟨hx.1.le, hx.2⟩
      have := mul_le_mul k1 k2 (norm_nonneg _) (by positivity)
      have e : ouW (refA ν β / ν) x * ‖Du x‖ ^ 2 = ouW (refA ν β / ν) x * ‖Du x‖ * ‖Du x‖ := by ring
      rw [e]; exact this
    · exact mul_le_mul (hwν x hx.1.le) (pow_le_pow_left₀ (norm_nonneg _)
        (strip1 x ⟨hx.1.le, hx.2⟩).1 2) (sq_nonneg _) hμ0.le
    · have hx0' : 0 ≤ x := by linarith
      have e : (1 + x) ^ (2 * (3 : ℝ)) = (1 + x) ^ (6 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e]
      have k1 := pow_le_pow_left₀ (norm_nonneg _) (hot1 x hx.le).1 2
      have k2 : (P ^ (-(H + 2))) ^ 2 ≤ refMu ν β * P := by
        have h3 : (P ^ (-(H + 2))) ^ 2 ≤ P ^ (-(H + 2)) := by
          have := mul_le_mul_of_nonneg_left hp1 hp0.le
          have e2 : (P ^ (-(H + 2))) ^ 2 = P ^ (-(H + 2)) * P ^ (-(H + 2)) := by ring
          linarith
        exact h3.trans hpμ
      have k3 := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ (1 + x) ^ 6)
      refine k1.trans (le_trans (le_of_eq ?_) k3)
      ring
    · have e : (N * (√(refMu ν β) * (P * √P))) ^ 2 = N ^ 2 * (refMu ν β * P ^ 3) := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hμ0.le, Real.sq_sqrt hP0.le]; ring
      rw [e, ← hm₂]
      have hP23 : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
      have hP13 : P ≤ P ^ 3 := le_self_pow₀ hP1 (by norm_num)
      have hμP3 : 0 < refMu ν β * P ^ 3 := by positivity
      have t1 : 72 * refA ν β * (refMu ν β * P) * (144 * refA ν β ^ 3 * P) * cutPoint (-K) P ≤
          10368 * refA ν β ^ 6 * (refMu ν β * P ^ 3) := by
        refine (mul_le_of_le_one_right (by positivity) hC1).trans ?_
        have h4 : refA ν β ^ 4 ≤ refA ν β ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
        have h5 := mul_le_mul h4 hP23 (by positivity) (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 10368 * refMu ν β)
        linarith
      have t2 : refMu ν β * (2200 * refA ν β * P ^ 2) ^ 2 *
          (cutPoint K P - cutPoint (-K) P) ≤ 43560000 * KZ * refA ν β ^ 6 * (refMu ν β * P ^ 3) := by
        have h4 := mul_le_mul_of_nonneg_left hlen
          (by positivity : 0 ≤ 4840000 * refA ν β ^ 2 * (refMu ν β * P ^ 3))
        have h5 : refA ν β ^ 3 ≤ refA ν β ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
        have h6 := mul_le_mul_of_nonneg_left h5
          (by positivity : 0 ≤ 43560000 * KZ * (refMu ν β * P ^ 3))
        linarith
      have t3 : refMu ν β * P * m₂ ≤ m₂ * refA ν β ^ 6 * (refMu ν β * P ^ 3) := by
        have h4 : 1 ≤ refA ν β ^ 6 := one_le_pow₀ ha1
        have h5 := mul_le_mul h4 (mul_le_mul_of_nonneg_left hP13 hμ0.le) (by positivity)
          (by positivity)
        have h6 := mul_le_mul_of_nonneg_left h5 hm₂0
        linarith
      have t4 : (10368 + 43560000 * KZ + m₂) * refA ν β ^ 6 * (refMu ν β * P ^ 3) ≤
          N ^ 2 * (refMu ν β * P ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ hμP3.le
        have h7 : N ^ 2 = (L + m₁ + m₂) ^ 2 * refA ν β ^ 6 := by rw [hN]; ring
        rw [h7]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h8 : 10368 + 43560000 * KZ + m₂ ≤ L + m₁ + m₂ := by rw [hL]; linarith
        exact h8.trans (le_self_pow₀ (by linarith) (by norm_num))
      linarith

set_option maxHeartbeats 2000000 in
/-- **The column bounds of the scaling column and of the pinned central columns** (Lemmas
`filteredprepv6:pinned`, `filteredprepv6:columns` and Theorem `geomprepv4:theorem`) in one form. -/
theorem colBound_family {ν : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {lamS lamA : ℝ → ℝ}
    (hlam : CentralEigenvalues ν lamS lamA) {ω : ℝ → ℝ} (hω : IsPinWeight ω) (H J M : ℝ)
    (hH : 1 ≤ H) (hJ : 3 ≤ J) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ (C : ℝ) (n : ℕ) (Cq : ℕ → ℝ), 1 ≤ C ∧ (∀ q, 0 ≤ Cq q) ∧
      ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ D : ProfileCoupledData ν β (refA ν β), ∀ P N μ : ℝ,
        P = Dyn.refP ν β → N = C * refA ν β ^ n → μ = refMu ν β →
        ColBound (refA ν β) P ν H J K M (profEvalE ν β) (N * P) (N * P) (N * P) (N * P) (N * P ^ 2)
          (N * (μ * P)) (N * (√μ * (P * √P))) (fun q => Cq q * refA ν β ^ n * P)
          (fun x => (refFaU ν β x : ℂ)) (fun x => (refFaV ν β x : ℂ))
          (fun x => -((x : ℂ) * (refFaU1 ν β x : ℂ))) (fun x => -((x : ℂ) * (refFaV1 ν β x : ℂ))) ∧
        ∀ (l : ℝ) (φ : (ouDomain D.ha).prod (ouDomain D.ha)),
          D.linOp φ = (l : ℂ) • (φ : H2Space (refA ν β)) →
          (l = lamS β ∧ ‖(φ : H2Space (refA ν β))‖ = 1 ∨
            l = lamA β ∧ ouRep D.ha (φ : H2Space (refA ν β)).1 0 = 1) →
          ∀ (c : ℂ) (χ : H2Space (refA ν β)),
            c = R10.pinX D.ha ω P (profW' ν β) (φ : H2Space (refA ν β)) →
            χ = (φ : H2Space (refA ν β)) - c • refColAt ν β (refA ν β) →
            χ ∈ (ouDomain D.ha).prod (ouDomain D.ha) ∧ ‖c‖ ≤ N / P ∧
            ColBound (refA ν β) P ν H J K M (profEvalE ν β) N (N / P) (N / P) N N (N * μ) (N * √μ)
              (fun q => Cq q * refA ν β ^ n / √P) (ouRep D.ha χ.1) (ouRep D.ha χ.2)
              (fun x => -((x : ℂ) * ouRepD D.ha χ.1 x)) (fun x => -((x : ℂ) * ouRepD D.ha χ.2 x)) := by
  obtain ⟨K₁, -, hpin⟩ := filteredprepv6_pinned_of hν1 hν2 hlam hω H J hH hJ
  obtain ⟨C₂, n₂, hC₂, β₂, h2⟩ := filteredprepv6_columns_of hν1 hν2 hlam hω M
  obtain ⟨β₄, hC⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max K₁ (190 * H + 2500), fun K hK => ?_⟩
  obtain ⟨C₁, Cq₁, n₁, hC₁, β₁, h1⟩ := hpin K ((le_max_left _ _).trans hK)
  obtain ⟨C₃, Cq₃, hC₃, β₃, h3⟩ := Fa_dilation_family hω (H := H) (K := K) (by linarith)
    ((le_max_right _ _).trans hK)
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  refine ⟨C₁ + C₂ + C₃, n₁ + n₂ + 3, fun q => |Cq₁ q| + |Cq₃ q|, by linarith,
    fun q => by positivity, max (max β₁ β₂) (max β₃ β₄), fun β hβ D P N μ hP hN hμ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hβ
  have F0 := hC β b4 ν hνI
  have ha5 : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hβ1 : 1 < β := F0.hβ
  have hP1 : 1 ≤ P := by rw [hP]; linarith
  have hP0 : 0 < P := by linarith
  have ha1 : 1 ≤ refA ν β := by linarith
  have ha0 : 0 < refA ν β := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; exact F0.hmu
  have hsP0 : 0 < √P := Real.sqrt_pos.mpr hP0
  -- comparison of the polynomial amplitudes
  have pw : ∀ {k : ℕ}, k ≤ n₁ + n₂ + 3 → refA ν β ^ k ≤ refA ν β ^ (n₁ + n₂ + 3) := fun hk =>
    pow_le_pow_right₀ ha1 hk
  have amp : ∀ {c : ℝ} {k : ℕ}, 0 ≤ c → c ≤ C₁ + C₂ + C₃ → k ≤ n₁ + n₂ + 3 →
      c * refA ν β ^ k ≤ N := by
    intro c k hc0 hc hk
    rw [hN]; exact mul_le_mul hc (pw hk) (by positivity) (by linarith)
  have N1 : C₁ * refA ν β ^ n₁ ≤ N := amp (by linarith) (by linarith) (by omega)
  have N2 : C₂ * refA ν β ^ n₂ ≤ N := amp (by linarith) (by linarith) (by omega)
  have N3 : C₃ * refA ν β ^ 3 ≤ N := amp (by linarith) (by linarith) (by omega)
  have hN0 : 0 < N := by rw [hN]; positivity
  have hN1 : 1 ≤ N := le_trans (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ ha1)) N1
  have cq1 : ∀ q : ℕ, Cq₁ q * refA ν β ^ n₁ ≤
      (|Cq₁ q| + |Cq₃ q|) * refA ν β ^ (n₁ + n₂ + 3) := by
    intro q
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_right (abs_nonneg _)) (pw (by omega)) (by positivity)
      (by positivity)
  have cq3 : ∀ q : ℕ, Cq₃ q * refA ν β ^ 3 ≤
      (|Cq₁ q| + |Cq₃ q|) * refA ν β ^ (n₁ + n₂ + 3) := by
    intro q
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_
    exact mul_le_mul (le_add_of_nonneg_left (abs_nonneg _)) (pw (by omega)) (by positivity)
      (by positivity)
  have hfun : ∀ (q : ℕ) (f : ℝ → ℂ), (fun x : ℝ => (((1 + x) ^ (q : ℝ) : ℝ) : ℂ) * f x) =
      fun x : ℝ => (((1 + x) ^ q : ℝ) : ℂ) * f x := by
    intro q f; funext x; rw [Real.rpow_natCast]
  have h34 : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 3 ≤ (1 + x) ^ 4 := fun x hx =>
    pow_le_pow_right₀ (by linarith) (by norm_num)
  have h3J : ∀ x : ℝ, 0 ≤ x → (1 + x) ^ 3 ≤ (1 + x) ^ J := by
    intro x hx
    calc (1 + x) ^ 3 = (1 + x) ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ (1 + x) ^ J := Real.rpow_le_rpow_of_exponent_le (by linarith) hJ
  have hpH0 : 0 < P ^ (-H) := Real.rpow_pos_of_pos hP0 _
  obtain ⟨⟨⟨hdom, hrep⟩, -, hval, ⟨⟨w1, w2⟩, w3, w4⟩, hy0⟩, hcol⟩ := h2 β b2 D P
    (C₂ * refA ν β ^ n₂) hP rfl
  constructor
  · -- the scaling column
    obtain ⟨d1, d2, d3, d4, d5, d6, d7⟩ := h3 β b3 ν hν1 hν2 P (C₃ * refA ν β ^ 3) _ _ hP rfl rfl rfl
    have hNP : C₂ * refA ν β ^ n₂ * P ≤ N * P := mul_le_mul_of_nonneg_right N2 hP0.le
    have hNP2 : C₃ * refA ν β ^ 3 * P ^ 2 ≤ N * P ^ 2 := mul_le_mul_of_nonneg_right N3 (by positivity)
    obtain ⟨o1, o2, o3⟩ := obs_of_y0Norm hP0 D (R10.pairFormDomain.of_ouDomain hdom)
      (yu := fun x => (refFaU ν β x : ℂ)) (yv := fun x => (refFaV ν β x : ℂ))
      (fun x hx => (hrep x hx).1) (fun x hx => (hrep x hx).2) hy0
    refine ⟨fun x hx => ?_, fun x hx => ⟨(o1 x hx).1.trans hNP, (o1 x hx).2.trans hNP⟩, o2,
      o3.trans hNP, w1, w3.trans hNP, w2, w4.trans hNP,
      fun x hx => ⟨(d1 x hx).1.trans hNP2, (d1 x hx).2.trans hNP2⟩, fun x hx hKx => ?_,
      fun x hx => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, d5.1, ?_, d6, ?_⟩
    · obtain ⟨k1, k2⟩ := hval x hx
      have h5 : C₂ * refA ν β ^ n₂ * P * (1 + x) ≤ N * P * (1 + x) ^ 2 :=
        mul_le_mul hNP (le_self_pow₀ (by linarith) (by norm_num)) (by linarith) (by positivity)
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact ⟨k1.trans h5, k2.trans h5⟩
    · refine (d3 x hKx).trans ?_
      have h5 : 1 * P ^ (-H) ≤ N * P ^ 2 * P ^ (-H) :=
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hN1 (one_le_pow₀ hP1)) hpH0.le
      rw [one_mul] at h5
      exact mul_le_mul h5 (h3J x hx) (by positivity) (by positivity)
    · obtain ⟨k1, k2⟩ := d2 x hx
      have h5 : C₃ * refA ν β ^ 3 * P ^ 2 * (1 + x) ^ 3 ≤ N * P ^ 2 * (1 + x) ^ 4 :=
        mul_le_mul hNP2 (h34 x hx) (by positivity) (by positivity)
      exact ⟨k1.trans h5, k2.trans h5⟩
    · have := (d4 (q : ℝ) (Nat.cast_nonneg q)).1.1
      rwa [hfun] at this
    · have := (d4 (q : ℝ) (Nat.cast_nonneg q)).1.2
      rw [hfun] at this
      exact this.trans (mul_le_mul_of_nonneg_right (cq3 q) hP0.le)
    · have := (d4 (q : ℝ) (Nat.cast_nonneg q)).2.1
      rwa [hfun] at this
    · have := (d4 (q : ℝ) (Nat.cast_nonneg q)).2.2
      rw [hfun] at this
      exact this.trans (mul_le_mul_of_nonneg_right (cq3 q) hP0.le)
    · rw [hμ]
      exact d5.2.trans (mul_le_mul_of_nonneg_right N3 (by rw [← hμ]; positivity))
    · rw [hμ]
      exact d7.trans (mul_le_mul_of_nonneg_right N3 (by positivity))
  · -- the pinned columns
    intro l φ hφ hor c χ hc hχ
    obtain ⟨e1, e2, e3, e4⟩ := hcol l φ hφ hor c χ hc hχ
    obtain ⟨g1, -, -, g4, g5, g6, g7, g8, g9, g10⟩ := h1 β b1 D l φ hφ hor P (C₁ * refA ν β ^ n₁) c χ
      _ _ hP rfl hc hχ rfl rfl
    have hNPi : C₂ * refA ν β ^ n₂ / P ≤ N / P := div_le_div_of_nonneg_right N2 hP0.le
    obtain ⟨o1, o2, o3⟩ := obs_of_y0Norm hP0 D (R10.pairFormDomain.of_ouDomain g1)
      (yu := ouRep D.ha χ.1) (yv := ouRep D.ha χ.2) (fun x _ => rfl) (fun x _ => rfl) e4
    refine ⟨g1, e1.trans hNPi, fun x hx => ?_,
      fun x hx => ⟨(o1 x hx).1.trans hNPi, (o1 x hx).2.trans hNPi⟩, o2, o3.trans hNPi, e3.1.1,
      e3.2.1.trans N2, e3.1.2, e3.2.2.trans N2,
      fun x hx => ⟨(g6 x hx).1.trans N1, (g6 x hx).2.trans N1⟩, fun x hx hKx => ?_,
      fun x hx => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, g8.1, ?_, g9, ?_⟩
    · obtain ⟨k1, k2⟩ := e2 x hx
      have h6 : (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ 2 := by
        calc (1 + x) ^ (1 / 2 : ℝ) ≤ (1 + x) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = (1 + x) ^ 2 := by rw [← Real.rpow_natCast]; norm_num
      have h5 : C₂ * refA ν β ^ n₂ * (1 + x) ^ (1 / 2 : ℝ) ≤ N * (1 + x) ^ 2 :=
        mul_le_mul N2 h6 (Real.rpow_nonneg (by linarith) _) hN0.le
      exact ⟨k1.trans h5, k2.trans h5⟩
    · refine (g7 x hKx).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right N1 hpH0.le) (h3J x hx) (by positivity)
        (by positivity)
    · obtain ⟨k1, k2⟩ := g5 x hx
      have h5 : C₁ * refA ν β ^ n₁ * (1 + x) ^ 3 ≤ N * (1 + x) ^ 4 :=
        mul_le_mul N1 (h34 x hx) (by positivity) hN0.le
      exact ⟨k1.trans h5, k2.trans h5⟩
    · have := (g4 (q : ℝ) (Nat.cast_nonneg q)).1.1
      rwa [hfun] at this
    · have := (g4 (q : ℝ) (Nat.cast_nonneg q)).1.2
      rw [hfun] at this
      exact this.trans (div_le_div_of_nonneg_right (cq1 q) hsP0.le)
    · have := (g4 (q : ℝ) (Nat.cast_nonneg q)).2.1
      rwa [hfun] at this
    · have := (g4 (q : ℝ) (Nat.cast_nonneg q)).2.2
      rw [hfun] at this
      exact this.trans (div_le_div_of_nonneg_right (cq1 q) hsP0.le)
    · rw [hμ]
      exact g8.2.trans (mul_le_mul_of_nonneg_right N1 (by rw [← hμ]; exact hμ0.le))
    · rw [hμ]
      exact g10.trans (mul_le_mul_of_nonneg_right N1 (Real.sqrt_nonneg _))

end ThermoBlowup.CentralCol
