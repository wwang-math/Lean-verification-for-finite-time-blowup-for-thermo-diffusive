import ThermoBlowup.EnergyApprox

/-!
# The energy estimates of Lemma `uc8:energy` on the whole domain `D(𝓛)`

* **`dom_energy_L2`**: the estimates `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` for every `Y ∈ D(𝓛)` with
  `(1 + x)(λ − 𝓛)Y ∈ X²` (paper, Proposition `rc9:Qfree`(ii)).
-/

open Set Filter Topology MeasureTheory Metric Real

namespace ThermoBlowup.EnergyDom

open ThermoBlowup.FastCol ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.AgmonScalar

section Approx

variable {ν β a : ℝ}

lemma tendsto_reSq_add {F G : ℕ → HSpace a} {F₀ G₀ : HSpace a} (hF : Tendsto F atTop (𝓝 F₀))
    (hG : Tendsto G atTop (𝓝 G₀)) :
    Tendsto (fun n => reSq (F n) + reSq (G n)) atTop (𝓝 (reSq F₀ + reSq G₀)) :=
  ((continuous_reSq.tendsto F₀).comp hF).add ((continuous_reSq.tendsto G₀).comp hG)

lemma tendsto_reReact (M : Mult) {F G : ℕ → HSpace a} {F₀ G₀ : HSpace a} (hF : Tendsto F atTop (𝓝 F₀))
    (hG : Tendsto G atTop (𝓝 G₀)) :
    Tendsto (fun n => reReact M (F n) (G n)) atTop (𝓝 (reReact M F₀ G₀)) := by
  obtain ⟨R, hR⟩ : ∃ R : HSpace a × HSpace a → ℝ, R = fun p => reReact M p.1 p.2 := ⟨_, rfl⟩
  have hc : Continuous R := by rw [hR]; exact continuous_reReact M
  have h1 : Tendsto (fun n => (F n, G n)) atTop (𝓝 (F₀, G₀)) := hF.prodMk_nhds hG
  have h2 : Tendsto (fun n => R (F n, G n)) atTop (𝓝 (R (F₀, G₀))) := (hc.tendsto _).comp h1
  have e : ∀ x y, R (x, y) = reReact M x y := fun x y => by rw [hR]
  simpa only [e] using h2

/-- The three inequalities as inequalities of real numbers. -/
def EnergyReal (ν P N₀ N₁ lam s1 s2 s3 s4 s5 s6 g1 g2 g3 Y : ℝ) : Prop :=
  (lam / 4 * s1 + ν * s2 ≤ √g1 * √s1 + (N₀ * Y ^ 2 + (ν⁻¹ + 1) * s5)) ∧
  (lam / 4 * s3 + ν * s4 ≤ √g2 * √s3 + s1 + (N₀ * Y ^ 2 + (ν⁻¹ + 1) * s6)) ∧
  √s3 + √s4 ≤ N₁ * (√g3 + √s1 + P * Y)

lemma EnergyReal.limit {ν P N₀ N₁ lam : ℝ} {s1 s2 s3 s4 s5 s6 g1 g2 g3 Y : ℕ → ℝ}
    {t1 t2 t3 t4 t5 t6 q1 q2 q3 Z : ℝ}
    (h : ∀ n, EnergyReal ν P N₀ N₁ lam (s1 n) (s2 n) (s3 n) (s4 n) (s5 n) (s6 n) (g1 n) (g2 n) (g3 n) (Y n))
    (a1 : Tendsto s1 atTop (𝓝 t1)) (a2 : Tendsto s2 atTop (𝓝 t2)) (a3 : Tendsto s3 atTop (𝓝 t3))
    (a4 : Tendsto s4 atTop (𝓝 t4)) (a5 : Tendsto s5 atTop (𝓝 t5)) (a6 : Tendsto s6 atTop (𝓝 t6))
    (a7 : Tendsto g1 atTop (𝓝 q1)) (a8 : Tendsto g2 atTop (𝓝 q2)) (a9 : Tendsto g3 atTop (𝓝 q3))
    (hY : Tendsto Y atTop (𝓝 Z)) : EnergyReal ν P N₀ N₁ lam t1 t2 t3 t4 t5 t6 q1 q2 q3 Z := by
  have a10 := (hY.pow 2).const_mul N₀
  have b1 := (a1.const_mul (lam / 4)).add (a2.const_mul ν)
  have b2 := (a7.sqrt.mul a1.sqrt).add (a10.add (a5.const_mul (ν⁻¹ + 1)))
  have b3 := (a3.const_mul (lam / 4)).add (a4.const_mul ν)
  have b4 := ((a8.sqrt.mul a3.sqrt).add a1).add (a10.add (a6.const_mul (ν⁻¹ + 1)))
  have b5 := a3.sqrt.add a4.sqrt
  have b6 := ((a9.sqrt.add a1.sqrt).add (hY.const_mul P)).const_mul N₁
  exact ⟨le_of_tendsto_of_tendsto' b1 b2 fun n => (h n).1, le_of_tendsto_of_tendsto' b3 b4 fun n => (h n).2.1,
    le_of_tendsto_of_tendsto' b5 b6 fun n => (h n).2.2⟩

/-- `EnergyClasses` is closed under limits. -/
lemma EnergyClasses.limit {ha : 0 < a} {M : Mult} {ν P N₀ N₁ lam : ℝ} {U V : ℕ → ouDomain ha} {U₀ V₀ : ouDomain ha}
    {Gu Gv Xu Xv Wu Wv : ℕ → HSpace a} {Gu₀ Gv₀ Xu₀ Xv₀ Wu₀ Wv₀ : HSpace a} {Y : ℕ → ℝ} {Y₀ : ℝ}
    (h : ∀ n, EnergyClasses M ν P N₀ N₁ lam (U n) (V n) (Gu n) (Gv n) (Xu n) (Xv n) (Wu n) (Wv n) (Y n))
    (hU : GraphTendsto U U₀) (hV : GraphTendsto V V₀) (h1 : Tendsto Gu atTop (𝓝 Gu₀)) (h2 : Tendsto Gv atTop (𝓝 Gv₀))
    (h3 : Tendsto Xu atTop (𝓝 Xu₀)) (h4 : Tendsto Xv atTop (𝓝 Xv₀)) (h5 : Tendsto Wu atTop (𝓝 Wu₀))
    (h6 : Tendsto Wv atTop (𝓝 Wv₀)) (hY : Tendsto Y atTop (𝓝 Y₀)) :
    EnergyClasses M ν P N₀ N₁ lam U₀ V₀ Gu₀ Gv₀ Xu₀ Xv₀ Wu₀ Wv₀ Y₀ :=
  EnergyReal.limit h (tendsto_reSq_add hU.val hV.val) (tendsto_reSq_add hU.d hV.d) (tendsto_reSq_add hU.x hV.x)
    (tendsto_reSq_add hU.dil hV.dil) (tendsto_reReact M hU.val hV.val) (tendsto_reReact M hU.x hV.x)
    (tendsto_reSq_add h1 h2) (tendsto_reSq_add h3 h4) (tendsto_reSq_add h5 h6) hY

set_option maxHeartbeats 1000000 in
/-- **The estimates `(uc8:en1)`, `(uc8:en2)`, `(uc8:Dbound)` for every `Y ∈ D(𝓛)` with `(1 + x)(λ − 𝓛)Y ∈ X²`**, with
`Y_s ≥ sup_{I_K}(|Re Y_u| + |Re Y_v|)` and `Y_e = a^{-1/4}‖√E Re Y_u‖`. -/
theorem dom_energy_L2 (D : ProfileCoupledData ν β a) (hν2 : ν < 1) (hEc : Continuous D.prof.E)
    (hFc : Continuous D.prof.F) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ x → D.prof.F x = D.prof.E x * f x) {K P : ℝ} (hP : 0 < P)
    (hU : UC8Energy K a ν D.prof.μ P D.prof.E f) (ha1 : 1 ≤ a) (hξ : 0 ≤ 1 + (K * log P - innerC0) / P)
    {z₀ : ℂ} (hz₀ : z₀ ∈ nonEig D.linOp) {lam : ℝ} (hlam : 9 / 10 * a ≤ lam)
    (Y : (ouDomain D.ha).prod (ouDomain D.ha)) {g : H2Space a}
    (hY : (lam : ℂ) • (Y : H2Space a) - D.linOp Y = g) {Wu Wv : HSpace a}
    (hWu : (Wu : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.1 : ℝ → ℂ) x)
    (hWv : (Wv : ℝ → ℂ) =ᵐ[ouMeasure a] fun x => ((1 + x : ℝ) : ℂ) * (g.2 : ℝ → ℂ) x) {Ys : ℝ}
    (hYs : ∀ x, 0 ≤ x → |innerC0 + P * (x - 1)| ≤ K * log P →
      |(ouRep D.ha (Y : H2Space a).1 x).re| + |(ouRep D.ha (Y : H2Space a).2 x).re| ≤ Ys) :
    EnergyClasses (cutMult hEc (fun x => ⟨D.prof.hE0 x, D.prof.hEb x⟩) (1 + (K * log P - innerC0) / P)) ν P
      (energyN0 K a) (8 * (1 + (energyN0 K a + 12 * a ^ (1 / 4 : ℝ)))) lam (cmp1 Y) (cmp2 Y) g.1 g.2
      ((ratMult.op : HSpace a →L[ℂ] HSpace a) Wu) ((ratMult.op : HSpace a →L[ℂ] HSpace a) Wv) Wu Wv
      (Ys + a ^ (-(1 / 4 : ℝ)) * √(reSq ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Y : H2Space a).1))) := by
  have ha := D.ha
  obtain ⟨y, gn, gu, gv, WU, WV, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := exists_approx D hz₀ Y hY hWu hWv
  obtain ⟨X, hX⟩ : ∃ X, X = 1 + (K * log P - innerC0) / P := ⟨_, rfl⟩
  obtain ⟨δ₁, d1, d1'⟩ := k8.unif X
  obtain ⟨δ₂, d2, d2'⟩ := k9.unif X
  have hG1 : ∀ n, (invMult.op : HSpace a →L[ℂ] HSpace a) (WU n) = (gn n).1 := fun n =>
    Lp.ext ((invMult_ae (k4 n)).trans (k3 n).1.symm)
  have hG2 : ∀ n, (invMult.op : HSpace a →L[ℂ] HSpace a) (WV n) = (gn n).2 := fun n =>
    Lp.ext ((invMult_ae (k5 n)).trans (k3 n).2.symm)
  have hG1' : (invMult.op : HSpace a →L[ℂ] HSpace a) Wu = g.1 := Lp.ext (invMult_ae hWu)
  have hG2' : (invMult.op : HSpace a →L[ℂ] HSpace a) Wv = g.2 := Lp.ext (invMult_ae hWv)
  have t1 : Tendsto (fun n => (gn n).1) atTop (𝓝 g.1) := by
    rw [← hG1']
    exact (((invMult.op : HSpace a →L[ℂ] HSpace a).continuous.tendsto Wu).comp k6).congr hG1
  have t2 : Tendsto (fun n => (gn n).2) atTop (𝓝 g.2) := by
    rw [← hG2']
    exact (((invMult.op : HSpace a →L[ℂ] HSpace a).continuous.tendsto Wv).comp k7).congr hG2
  have t3 := ((ratMult.op : HSpace a →L[ℂ] HSpace a).continuous.tendsto Wu).comp k6
  have t4 := ((ratMult.op : HSpace a →L[ℂ] HSpace a).continuous.tendsto Wv).comp k7
  have t5 : Tendsto (fun n => a ^ (-(1 / 4 : ℝ)) *
      √(reSq ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (cmp1 (y n) : HSpace a)))) atTop
      (𝓝 (a ^ (-(1 / 4 : ℝ)) * √(reSq ((D.prof.SE.op : HSpace a →L[ℂ] HSpace a) (Y : H2Space a).1)))) :=
    (((continuous_reSq.tendsto _).comp (((D.prof.SE.op : HSpace a →L[ℂ] HSpace a).continuous.tendsto _).comp
      k8.val)).sqrt).const_mul _
  have t6 : Tendsto (fun n => Ys + (δ₁ n + δ₂ n)) atTop (𝓝 Ys) := by
    simpa using (d1.add d2).const_add Ys
  refine EnergyClasses.limit (U := fun n => cmp1 (y n)) (V := fun n => cmp2 (y n)) (fun n => ?_) k8 k9 t1 t2 t3 t4 k6 k7
    (t6.add t5)
  have mW : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gu n x) 2 (ouMeasure a) := (memLp_congr_ae (k4 n)).mp (Lp.memLp _)
  have mW' : MemLp (fun x => ((1 + x : ℝ) : ℂ) * gv n x) 2 (ouMeasure a) := (memLp_congr_ae (k5 n)).mp (Lp.memLp _)
  refine dom_energy_at D hν2 hEc hFc hf hU ha1 hξ hlam (y n) (k1 n) (k2 n).1 (k2 n).2 (k3 n).1 (k3 n).2 mW mW'
    (fun x hx0 hx => ?_) ?_ rfl rfl (ratMult_ae (k4 n)) (ratMult_ae (k5 n)) (k4 n) (k5 n)
  · have hxX : x ≤ X := by
      have h1 := (abs_le.mp hx).2
      rw [hX]
      have h2 : x - 1 ≤ (K * log P - innerC0) / P := by rw [le_div_iff₀ hP]; linarith
      linarith
    have h1 := (d1' n x hx0 hxX).2
    have h2 := (d2' n x hx0 hxX).2
    have h3 := hYs x hx0 hx
    show |(ouRep D.ha (cmp1 (y n) : HSpace a) x).re| + |(ouRep D.ha (cmp2 (y n) : HSpace a) x).re| ≤ _
    have h4 : |(ouRep D.ha (cmp1 Y : HSpace a) x).re| + |(ouRep D.ha (cmp2 Y : HSpace a) x).re| ≤ Ys := h3
    linarith
  · rw [← mul_assoc, ← Real.rpow_add ha]
    norm_num
    exact le_rfl

end Approx

end ThermoBlowup.EnergyDom
