import ThermoBlowup.ExactGaugeDeriv
import ThermoBlowup.FastColumnThm

/-!
# The temperature component dominates the weak and the fast column

The five-mode package normalizes the weak and the fast column by the maximum of the norms of the two components. This
maximum is a `C¹` function of `β` once one component is strictly larger.

* `dom_abstract`, **`fast_dominated`**: `‖φ_{f,u}‖ < ‖φ_{f,v}‖` for all large `β`. With `w = u + v` the two components
  of the eigenvalue equation give `ν(𝒜₁ − λ)w = (1 − ν)axu' + ((1 − ν)λ − μ)u`; if `‖v‖ ≤ ‖u‖ = 1`, the pairings with `w`
  and with `u` give `(1 − ν)λ − μ ≤ N(a)P^{3/2}`, which is false for `λ ≥ cP²`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped Real

namespace ThermoBlowup.Dyn.Final

open ThermoBlowup.Dyn ThermoBlowup.SemigroupReal ThermoBlowup.Wave2 ThermoBlowup.Modes
open ThermoBlowup.FimiSpec ThermoBlowup.FastCol ThermoBlowup.BurnRows ThermoBlowup.FrameCol
open ThermoBlowup.CentralCol ThermoBlowup.Reg ThermoBlowup.DynCold ThermoBlowup.Exact

/-- The pairings with `w` and `u` in the comparison of the components of the fast column. -/
lemma dom_abstract {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {u v w X Lw Lu : E}
    {ν lam Λ M Y : ℝ} (hν : 0 < ν) (hlam : 0 < lam) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hw : w = u + v)
    (h1 : ((ν : ℝ) : ℂ) • Lw = ((ν * lam : ℝ) : ℂ) • w + X + ((Λ : ℝ) : ℂ) • u)
    (h2 : (inner ℂ w Lw).re ≤ 0) (h3 : inner ℂ u Lw = inner ℂ Lu w) (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1)
    (hX : ‖X‖ ≤ Y) (hMu : ν * ‖Lu‖ ≤ M) : Λ ≤ Y / (ν * lam) * M + Y := by
  by_cases hΛ : Λ ≤ 0
  · have : 0 ≤ Y / (ν * lam) * M := by positivity
    linarith
  push Not at hΛ
  have hνl : 0 < ν * lam := mul_pos hν hlam
  -- `Re⟨w, u⟩ ≥ ‖w‖²/2`
  have e1 : v = w - u := by rw [hw]; abel
  have e2 : ‖v‖ ^ 2 = ‖w‖ ^ 2 - 2 * (inner ℂ w u).re + ‖u‖ ^ 2 := by
    rw [e1, @norm_sub_sq ℂ]; rfl
  have e3 : ‖v‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have e4 : ‖w‖ ^ 2 ≤ 2 * (inner ℂ w u).re := by rw [hu] at e2; linarith
  -- pairing with `w`
  have k1 := congrArg (fun z => (inner ℂ w z).re) h1
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul] at k1
  have k2 : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
  rw [k2] at k1
  have k3 : |(inner ℂ w X).re| ≤ ‖w‖ * Y :=
    ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have k4 := (abs_le.mp k3).1
  have k5 : ν * (inner ℂ w Lw).re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hν.le h2
  have k6 : 0 ≤ Λ * (inner ℂ w u).re := mul_nonneg hΛ.le (by nlinarith [sq_nonneg ‖w‖])
  have k7 : ν * lam * ‖w‖ ^ 2 ≤ ‖w‖ * Y := by linarith
  have k8 : ‖w‖ ≤ Y / (ν * lam) := by
    rcases (norm_nonneg w).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · rw [le_div_iff₀ hνl]
      have : ‖w‖ * (‖w‖ * (ν * lam)) ≤ ‖w‖ * Y := by
        calc ‖w‖ * (‖w‖ * (ν * lam)) = ν * lam * ‖w‖ ^ 2 := by ring
          _ ≤ _ := k7
      exact le_of_mul_le_mul_left this h0
  -- pairing with `u`
  have m1 := congrArg (fun z => (inner ℂ u z).re) h1
  simp only [inner_add_right, inner_smul_right, Complex.add_re, Complex.re_ofReal_mul] at m1
  have m2 : (inner ℂ u u).re = 1 := by
    have : (inner ℂ u u).re = ‖u‖ ^ 2 := by rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl
    rw [this, hu]; norm_num
  have m3 : (inner ℂ u w).re = (inner ℂ w u).re := by
    rw [← inner_conj_symm u w, Complex.conj_re]
  rw [m2, m3, h3] at m1
  have m4 : |(inner ℂ Lu w).re| ≤ ‖Lu‖ * ‖w‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have m5 : |(inner ℂ u X).re| ≤ Y := by
    refine ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans ?_
    rw [hu, one_mul]; exact hX
  have m6 := (abs_le.mp m5).1
  have m7 : ν * (inner ℂ Lu w).re ≤ M * ‖w‖ := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans m4) hν.le
    calc ν * (inner ℂ Lu w).re ≤ ν * (‖Lu‖ * ‖w‖) := this
      _ = (ν * ‖Lu‖) * ‖w‖ := by ring
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right hMu (norm_nonneg _)
  have m8 : 0 ≤ ν * lam * (inner ℂ w u).re := mul_nonneg hνl.le (by nlinarith [sq_nonneg ‖w‖])
  have m9 : M * ‖w‖ ≤ Y / (ν * lam) * M := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right k8 hM
  linarith

/-- A multiplier bounded by `K` on `(0, ∞)`. -/
lemma toLpOU_le_of_abs_le {a K : ℝ} {f g : ℝ → ℝ} (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a))
    (hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a)) (h : ∀ x, 0 < x → |f x| ≤ K * |g x|) :
    ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ≤ K * ‖R10.toLpOU a (fun x => (g x : ℂ))‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [R10.toLpOU_coeFn_of_memLp hf, R10.toLpOU_coeFn_of_memLp hg, ae_pos_ouMeasure a] with x h1 h2 h3
  rw [h1, h2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact h x h3

/-- Linear combinations of three functions in the Gaussian space. -/
lemma toLpOU_lin3 {a c₁ c₂ c₃ : ℝ} {g g₁ g₂ g₃ : ℝ → ℝ} (h1 : MemLp (fun x => (g₁ x : ℂ)) 2 (ouMeasure a))
    (h2 : MemLp (fun x => (g₂ x : ℂ)) 2 (ouMeasure a)) (h3 : MemLp (fun x => (g₃ x : ℂ)) 2 (ouMeasure a))
    (h : ∀ x, 0 < x → g x = c₁ * g₁ x + c₂ * g₂ x + c₃ * g₃ x) :
    MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) ∧
    R10.toLpOU a (fun x => (g x : ℂ)) = ((c₁ : ℝ) : ℂ) • R10.toLpOU a (fun x => (g₁ x : ℂ)) +
      ((c₂ : ℝ) : ℂ) • R10.toLpOU a (fun x => (g₂ x : ℂ)) +
      ((c₃ : ℝ) : ℂ) • R10.toLpOU a (fun x => (g₃ x : ℂ)) := by
  have hm := ((h1.const_smul ((c₁ : ℝ) : ℂ)).add (h2.const_smul ((c₂ : ℝ) : ℂ))).add
    (h3.const_smul ((c₃ : ℝ) : ℂ))
  have hae : (fun x => (g x : ℂ)) =ᵐ[ouMeasure a] (((c₁ : ℝ) : ℂ) • fun x => (g₁ x : ℂ)) +
      (((c₂ : ℝ) : ℂ) • fun x => (g₂ x : ℂ)) + (((c₃ : ℝ) : ℂ) • fun x => (g₃ x : ℂ)) := by
    filter_upwards [ae_pos_ouMeasure a] with x hx
    rw [h x hx]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  have hg : MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) := (memLp_congr_ae hae).mpr hm
  refine ⟨hg, ?_⟩
  rw [R10.toLpOU_eq_of_memLp hg, R10.toLpOU_eq_of_memLp h1, R10.toLpOU_eq_of_memLp h2,
    R10.toLpOU_eq_of_memLp h3]
  refine (MemLp.toLp_congr hg hm hae).trans ?_
  rfl

/-- Two multipliers bounded by `K₁`, `K₂` on `(0, ∞)`. -/
lemma toLpOU_le_of_abs_le2 {a K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) {f g₁ g₂ : ℝ → ℝ}
    (hf : MemLp (fun x => (f x : ℂ)) 2 (ouMeasure a)) (h1 : MemLp (fun x => (g₁ x : ℂ)) 2 (ouMeasure a))
    (h2 : MemLp (fun x => (g₂ x : ℂ)) 2 (ouMeasure a))
    (h : ∀ x, 0 < x → |f x| ≤ K₁ * |g₁ x| + K₂ * |g₂ x|) :
    ‖R10.toLpOU a (fun x => (f x : ℂ))‖ ≤ K₁ * ‖R10.toLpOU a (fun x => (g₁ x : ℂ))‖ +
      K₂ * ‖R10.toLpOU a (fun x => (g₂ x : ℂ))‖ := by
  have key : ∀ {g : ℝ → ℝ}, MemLp (fun x => (g x : ℂ)) 2 (ouMeasure a) →
      MemLp (fun x => ((|g x| : ℝ) : ℂ)) 2 (ouMeasure a) ∧
        ‖R10.toLpOU a (fun x => ((|g x| : ℝ) : ℂ))‖ ≤ 1 * ‖R10.toLpOU a (fun x => (g x : ℂ))‖ := by
    intro g hg
    have hm : MemLp (fun x => ((|g x| : ℝ) : ℂ)) 2 (ouMeasure a) := by
      have := hg.norm.ofReal (K := ℂ)
      refine (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp this
      show ((‖(g x : ℂ)‖ : ℝ) : ℂ) = _
      rw [Complex.norm_real, Real.norm_eq_abs]
    exact ⟨hm, toLpOU_le_of_abs_le hm hg fun x _ => by rw [abs_abs, one_mul]⟩
  obtain ⟨m1, n1⟩ := key h1
  obtain ⟨m2, n2⟩ := key h2
  obtain ⟨m3, e3⟩ := toLpOU_lin3 (c₁ := K₁) (c₂ := K₂) (c₃ := 0)
    (g := fun x => K₁ * |g₁ x| + K₂ * |g₂ x|) m1 m2 m2 (fun x _ => by ring)
  have h3 := toLpOU_le_of_abs_le (K := 1) hf m3 fun x hx => by
    rw [one_mul, abs_of_nonneg (by positivity : 0 ≤ K₁ * |g₁ x| + K₂ * |g₂ x|)]
    exact h x hx
  rw [one_mul] at h3 n1 n2
  refine h3.trans ?_
  rw [e3, Complex.ofReal_zero, zero_smul, add_zero]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hK₁, abs_of_nonneg hK₂]
  exact add_le_add (mul_le_mul_of_nonneg_left n1 hK₁) (mul_le_mul_of_nonneg_left n2 hK₂)

set_option maxHeartbeats 1000000 in
/-- **The comparison of the components** for a classical eigenvector `(u, v)` with eigenvalue `l > 0`, if
`‖v‖ ≤ ‖u‖ = 1`: `(1 − ν)l − μ ≤ Y(νl)⁻¹(Y + (C_Λ + 103)P²) + Y` with `Y ≥ a‖xu'‖`. -/
lemma dom_ineq {a ν : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) {u u1 u2 v v1 v2 E F : ℝ → ℝ}
    (cu : ClassicalNeumann u u1 u2) (cv : ClassicalNeumann v v1 v2) {l μ P CΛ Y : ℝ}
    (hu2 : ∀ x, u2 x = ν⁻¹ * (a * x * u1 x + (l - μ + E x) * u x + F x * v x))
    (hv2 : ∀ x, v2 x = a * x * v1 x + l * v x - ν⁻¹ * E x * u x - ν⁻¹ * F x * v x)
    (hE : ∀ x, 0 ≤ x → 0 ≤ E x ∧ E x ≤ 2 * P ^ 2) (hF : ∀ x, 0 ≤ x → 0 ≤ F x ∧ F x ≤ 100 * P ^ 2)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hl0 : 0 < l) (hl : l ≤ CΛ * P ^ 2) (hP1 : 1 ≤ P)
    (nu : ‖R10.toLpOU a (fun x => (u x : ℂ))‖ = 1) (nv : ‖R10.toLpOU a (fun x => (v x : ℂ))‖ ≤ 1)
    (hX : a * ‖R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ))‖ ≤ Y) :
    (1 - ν) * l - μ ≤ Y / (ν * l) * (Y + (CΛ + 103) * P ^ 2) + Y := by
  have hν0 : 0 < ν := by linarith
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hY : 0 ≤ Y := (mul_nonneg ha.le (norm_nonneg _)).trans hX
  have cw := ClassicalNeumann.add_mul cu cv 1
  have mu := memLp_complex (cu.memLp0 ha)
  have mv := memLp_complex (cv.memLp0 ha)
  have mw := memLp_complex (cw.memLp0 ha)
  -- `x u'`
  have mx : MemLp (fun x => ((x * u1 x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    obtain ⟨C, k, hC⟩ := cu.growth
    refine memLp_poly ha (A := C) (k := k + 1) (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.mul cu.cont1)) fun x hx => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx, pow_succ]
    have h1 := (hC x hx).2.1
    calc x * |u1 x| ≤ (1 + x) * (C * (1 + x) ^ k) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  -- the element `𝒜₁w`
  obtain ⟨mLw, eLw⟩ := toLpOU_lin3 (c₁ := l) (c₂ := (1 - ν) * a / ν) (c₃ := ((1 - ν) * l - μ) / ν)
    (g := fun x => u2 x + 1 * v2 x - a * x * (u1 x + 1 * v1 x)) mw mx mu fun x _ => by
      rw [hu2, hv2]; field_simp; ring
  -- the element `𝒜₁u`
  have mg : MemLp (fun x => ((ν * u2 x - a * x * u1 x : ℝ) : ℂ)) 2 (ouMeasure a) := by
    have h1 := toLpOU_lin3 (c₁ := ν) (c₂ := ν * a - a) (c₃ := 0) (g := fun x => ν * u2 x - a * x * u1 x)
      (memLp_complex (cu.memLpOU ha)) mx mu fun x _ => by ring
    exact h1.1
  obtain ⟨mLu, eLu⟩ := toLpOU_lin3 (c₁ := ν⁻¹) (c₂ := ν⁻¹ * ((1 - ν) * a)) (c₃ := 0)
    (g := fun x => u2 x - a * x * u1 x) mg mx mu fun x _ => by field_simp; ring
  have hge : ‖R10.toLpOU a (fun x => ((ν * u2 x - a * x * u1 x : ℝ) : ℂ))‖ ≤ (CΛ + 103) * P ^ 2 := by
    have hK1 : 0 ≤ CΛ * P ^ 2 + 1 + 2 * P ^ 2 := by linarith
    have h1 := toLpOU_le_of_abs_le2 (K₁ := CΛ * P ^ 2 + 1 + 2 * P ^ 2) (K₂ := 100 * P ^ 2) hK1
      (by positivity) mg mu mv fun x hx => by
        have e : ν * u2 x - a * x * u1 x = (l - μ + E x) * u x + F x * v x := by
          rw [hu2]; field_simp; ring
        rw [e]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          obtain ⟨q1, q2⟩ := hE x hx.le
          rw [abs_le]; constructor <;> linarith
        · rw [abs_mul, abs_of_nonneg (hF x hx.le).1]
          exact mul_le_mul_of_nonneg_right (hF x hx.le).2 (abs_nonneg _)
    rw [nu, mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left nv (by positivity : 0 ≤ 100 * P ^ 2)
    linarith
  have t1 : R10.toLpOU a (fun x => ((u x + 1 * v x : ℝ) : ℂ)) = cw.toH ha := R10.toLpOU_eq_of_memLp _
  have t2 : R10.toLpOU a (fun x => (u x : ℂ)) = cu.toH ha := R10.toLpOU_eq_of_memLp _
  have t3 : R10.toLpOU a (fun x => ((u2 x + 1 * v2 x - a * x * (u1 x + 1 * v1 x) : ℝ) : ℂ)) = cw.ouH ha :=
    R10.toLpOU_eq_of_memLp _
  have t4 : R10.toLpOU a (fun x => ((u2 x - a * x * u1 x : ℝ) : ℂ)) = cu.ouH ha := R10.toLpOU_eq_of_memLp _
  refine dom_abstract (u := R10.toLpOU a (fun x => (u x : ℂ))) (v := R10.toLpOU a (fun x => (v x : ℂ)))
    (w := R10.toLpOU a (fun x => ((u x + 1 * v x : ℝ) : ℂ)))
    (X := (((1 - ν) * a : ℝ) : ℂ) • R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ)))
    (Lw := R10.toLpOU a (fun x => ((u2 x + 1 * v2 x - a * x * (u1 x + 1 * v1 x) : ℝ) : ℂ)))
    (Lu := R10.toLpOU a (fun x => ((u2 x - a * x * u1 x : ℝ) : ℂ))) hν0 hl0 hY ?_ ?_ ?_ ?_ ?_ nu nv ?_ ?_
  · have : 0 ≤ (CΛ + 103) * P ^ 2 := (norm_nonneg _).trans hge
    linarith
  · obtain ⟨-, e⟩ := toLpOU_lin3 (c₁ := 1) (c₂ := 1) (c₃ := 0) (g := fun x => u x + 1 * v x) mu mv mu
      fun x _ => by ring
    rw [e]; simp
  · rw [eLw, smul_add, smul_add, smul_smul, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    have q2 : ν * ((1 - ν) * a / ν) = (1 - ν) * a := by field_simp
    have q3 : ν * (((1 - ν) * l - μ) / ν) = (1 - ν) * l - μ := by field_simp
    rw [q2, q3]
  · rw [t1, t3, ← cw.ouGen_eq ha]
    have h1 := re_inner_ouGen ha ⟨_, cw.mem_ouDomain ha⟩
    have h2 : 0 ≤ ∑' n : ℕ, 2 * a * n * ‖((hermiteBasis ha).repr
        ((⟨_, cw.mem_ouDomain ha⟩ : ouDomain ha) : Lp ℂ 2 (ouMeasure a)) : ℕ → ℂ) n‖ ^ 2 :=
      tsum_nonneg fun n => by positivity
    linarith
  · rw [t1, t2, t3, t4, ← cw.ouGen_eq ha, ← cu.ouGen_eq ha]
    exact inner_ouGen ha ⟨_, cu.mem_ouDomain ha⟩ ⟨_, cw.mem_ouDomain ha⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    refine le_trans ?_ hX
    have := norm_nonneg (R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ)))
    refine mul_le_mul_of_nonneg_right ?_ this
    exact mul_le_of_le_one_left ha.le (by linarith)
  · rw [eLu, Complex.ofReal_zero, zero_smul, add_zero]
    have h1 := norm_add_le (((ν⁻¹ : ℝ) : ℂ) • R10.toLpOU a (fun x => ((ν * u2 x - a * x * u1 x : ℝ) : ℂ)))
      (((ν⁻¹ * ((1 - ν) * a) : ℝ) : ℂ) • R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ)))
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hν0), abs_of_nonneg (mul_nonneg (inv_pos.mpr hν0).le (by nlinarith))] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hν0.le
    refine h2.trans ?_
    have h3 : (1 - ν) * a * ‖R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ))‖ ≤ Y := by
      refine le_trans ?_ hX
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact mul_le_of_le_one_left ha.le (by linarith)
    have h4 : ν * (ν⁻¹ * ‖R10.toLpOU a (fun x => ((ν * u2 x - a * x * u1 x : ℝ) : ℂ))‖ +
        ν⁻¹ * ((1 - ν) * a) * ‖R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ))‖) =
        ‖R10.toLpOU a (fun x => ((ν * u2 x - a * x * u1 x : ℝ) : ℂ))‖ +
          (1 - ν) * a * ‖R10.toLpOU a (fun x => ((x * u1 x : ℝ) : ℂ))‖ := by
      field_simp
    rw [h4]; linarith

section Family

variable {ν : ℝ} {ω : ℝ → ℝ} {βmin : ℝ} {PF : ProfileFamily ν ω βmin} {lam : ModeIdx → ℝ → ℝ}

/-- The arithmetic at the end of `fast_dominated`: `r = a²/√P`, `Y = CrP²`. -/
lemma fast_dom_arith {κ cL CΛ C r P ν l Λ Y M : ℝ} (hκ : 0 < κ) (hcL : 0 < cL) (hCΛ : 0 ≤ CΛ) (hC : 1 ≤ C)
    (hr : 0 ≤ r) (hP : 0 < P) (hν : 1 / 2 ≤ ν) (hl : cL * P ^ 2 ≤ l) (hY : Y = C * r * P ^ 2)
    (hM : M = Y + (CΛ + 103) * P ^ 2) (hrC : C * r ≤ 1)
    (hrB : r * (2 * C * (CΛ + 104) / cL + C) ≤ κ / 4) (hP2 : 4 / κ ≤ P ^ 2) (hΛ : κ * P ^ 2 - 1 ≤ Λ)
    (h : Λ ≤ Y / (ν * l) * M + Y) : False := by
  have hP20 : 0 < P ^ 2 := by positivity
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have e1 : cL / 2 * P ^ 2 ≤ ν * l := by
    have := mul_le_mul hν hl (by positivity) (by linarith)
    linarith
  have e2 : Y / (ν * l) ≤ 2 * C * r / cL := by
    rw [div_le_div_iff₀ (by positivity) hcL, hY]
    have := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ 2 * C * r)
    calc C * r * P ^ 2 * cL = 2 * C * r * (cL / 2 * P ^ 2) := by ring
      _ ≤ _ := this
  have e3 : M ≤ (CΛ + 104) * P ^ 2 := by
    have : Y ≤ 1 * P ^ 2 := by rw [hY]; exact mul_le_mul_of_nonneg_right hrC hP20.le
    rw [hM]; linarith
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have e4 : Y / (ν * l) * M ≤ 2 * C * r / cL * ((CΛ + 104) * P ^ 2) :=
    mul_le_mul e2 e3 hM0 (by positivity)
  have e5 : 2 * C * r / cL * ((CΛ + 104) * P ^ 2) + Y = r * (2 * C * (CΛ + 104) / cL + C) * P ^ 2 := by
    rw [hY]; field_simp
  have e6 : r * (2 * C * (CΛ + 104) / cL + C) * P ^ 2 ≤ κ / 4 * P ^ 2 :=
    mul_le_mul_of_nonneg_right hrB hP20.le
  have e7 : 1 ≤ κ / 4 * P ^ 2 := by
    rw [div_le_iff₀ hκ] at hP2; linarith
  have e8 : 0 < κ * P ^ 2 := by positivity
  linarith

set_option maxHeartbeats 2000000 in
/-- **The temperature component dominates the fast column** for all large `β`: `‖φ_{f,u}‖ < ‖φ_{f,v}‖`. -/
theorem fast_dominated (h : IsNamed PF lam) : ∃ β₀ : ℝ, ∀ β (hβ : βmin ≤ β), β₀ ≤ β →
    ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).1‖ <
      ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ := by
  have hν1 := PF.hν1
  have hν2 := PF.hν2
  have hν0 : 0 < ν := by linarith
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  have hω := PF.hwPin
  obtain ⟨Ω, hF⟩ := h.named.fast
  obtain ⟨hcL0, β₁, h1⟩ := hF.bounds hνI
  have hcL1 : min (Ω / 2) 1 ≤ 1 := min_le_right _ _
  have hCΛ1 : 100 ≤ max (2 * Ω) 100 := le_max_right _ _
  generalize min (Ω / 2) 1 = cL at hcL0 h1 hcL1
  generalize max (2 * Ω) 100 = CΛ at h1 hCΛ1
  obtain ⟨C, hC, h2⟩ := fastcol_norms_family hcL0 hcL1 hCΛ1 hω.1.continuous hω.2.1 hω.2.2
  obtain ⟨K₀, -, h3⟩ := h2 0 2 0 le_rfl le_rfl le_rfl
  obtain ⟨β₂, h4⟩ := h3 K₀ le_rfl
  obtain ⟨β₃, h5⟩ := h.columns_classical
  obtain ⟨β₄, h6⟩ := fastProfile_family (H₁ := 0) (Kc := 300) le_rfl (by norm_num)
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = (1 - ν) * cL := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; exact mul_pos (by linarith) hcL0
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * C * (CΛ + 104) / cL + C := ⟨_, rfl⟩
  have hB0 : 0 < B := by
    have : 0 ≤ 2 * C * (CΛ + 104) / cL := by positivity
    rw [hB]; linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r, r = min (1 / C) (κ / (4 * B)) := ⟨_, rfl⟩
  have hr₀0 : 0 < r₀ := by rw [hr₀]; exact lt_min (by positivity) (by positivity)
  have hlim := (pow_div_scale hνI 4).eventually (gt_mem_nhds (show (0 : ℝ) < r₀ ^ 2 by positivity))
  obtain ⟨β₅, h7⟩ := eventually_atTop.mp hlim
  obtain ⟨βC, hCF⟩ := cold_facts canonColdFamily (Kc := 7) le_rfl
  refine ⟨max (max β₁ β₂) (max (max β₃ β₄) (max β₅ (max βC (4 / κ + 1)))), fun β hβ hb => ?_⟩
  simp only [max_le_iff] at hb
  obtain ⟨⟨b1, b2⟩, ⟨b3, b4⟩, b5, b6, b7⟩ := hb
  obtain ⟨l1, l2⟩ := h1 β b1
  have FP := h6 β b4 ν hν1 hν2
  have F0 := hCF β b6 ν hνI
  have ha : 50000 ≤ refA ν β := F0.ha
  have hPβ : β ≤ Dyn.refP ν β := F0.hPβ
  have hβ1 : 1 ≤ β := F0.hβ.le
  have hP1 : 1 ≤ Dyn.refP ν β := hβ1.trans hPβ
  obtain ⟨cu, cv⟩ := h5 β hβ b3 .fast
  have he := h.eig_eq β hβ .fast
  have hφ := (PF.five β hβ).hphi_eig .fast
  have hn := (PF.five β hβ).hnorm_fast
  by_contra hcon
  push Not at hcon
  rw [Prod.norm_def, max_eq_left hcon] at hn
  have hn2 : ‖((PF.five β hβ).phi .fast : H2Space (refA ν β)).2‖ ≤ 1 := hcon.trans hn.le
  have ha0 : 0 < refA ν β := by linarith
  have hP0 : 0 < Dyn.refP ν β := by linarith
  have hφe := phi_eq_toX2 (PF.five β hβ) .fast
  -- the dilation
  rw [he] at hφ
  obtain ⟨mD, -, hprep, -⟩ := h4 β b2 ν hν1 hν2 (PF.coupled β hβ) _ _ hφ l1 l2 hn.le hn2 _ _ _ rfl rfl rfl
  have hDn := hprep.hnorm_fst
  have mx : MemLp (fun x => ((x * phiU1 (PF.five β hβ) .fast x : ℝ) : ℂ)) 2 (ouMeasure (refA ν β)) := by
    obtain ⟨A, k, hA⟩ := cu.growth
    refine memLp_poly ha0 (A := A) (k := k + 1) (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.mul cu.cont1)) fun x hx => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hx, pow_succ]
    have h1 := (hA x hx).2.1
    calc x * |phiU1 (PF.five β hβ) .fast x| ≤ (1 + x) * (A * (1 + x) ^ k) :=
          mul_le_mul (by linarith) h1 (abs_nonneg _) (by linarith)
      _ = _ := by ring
  have hXn : ‖R10.toLpOU (refA ν β) (fun x => ((x * phiU1 (PF.five β hβ) .fast x : ℝ) : ℂ))‖ ≤
      C * refA ν β * Dyn.refP ν β ^ 2 / √(Dyn.refP ν β) := by
    refine le_trans ?_ hDn
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [R10.toLpOU_coeFn_of_memLp mx, R10.toLpOU_coeFn_of_memLp mD, ae_pos_ouMeasure (refA ν β)]
      with x e1 e2 hx
    rw [e1]
    refine le_of_le_of_eq ?_ (congrArg norm e2).symm
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  -- the scales
  have hs0 : 0 < √(Dyn.refP ν β) := Real.sqrt_pos.mpr hP0
  obtain ⟨r, hr⟩ : ∃ r, r = refA ν β ^ 2 / √(Dyn.refP ν β) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrr : r ≤ r₀ := by
    have h1 : r ^ 2 = refA ν β ^ 4 / Dyn.refP ν β := by
      rw [hr, div_pow, Real.sq_sqrt hP0.le]; ring
    have h2 := h7 β b5
    rw [← h1] at h2
    exact le_of_lt (lt_of_pow_lt_pow_left₀ 2 hr₀0.le h2)
  have hr1 : r ≤ 1 / C := hrr.trans (hr₀ ▸ min_le_left _ _)
  have hr2 : r ≤ κ / (4 * B) := hrr.trans (hr₀ ▸ min_le_right _ _)
  have hC0 : 0 < C := by linarith
  obtain ⟨Y, hY⟩ : ∃ Y, Y = C * r * Dyn.refP ν β ^ 2 := ⟨_, rfl⟩
  have hXY : refA ν β * ‖R10.toLpOU (refA ν β) (fun x => ((x * phiU1 (PF.five β hβ) .fast x : ℝ) : ℂ))‖ ≤ Y := by
    refine (mul_le_mul_of_nonneg_left hXn ha0.le).trans (le_of_eq ?_)
    rw [hY, hr]; ring
  have e1 : (PF.coupled β hβ).prof.μ = refMu ν β := (PF.coupled β hβ).hμ_eq
  have key := dom_ineq (μ := (PF.coupled β hβ).prof.μ) (l := (PF.five β hβ).eig .fast) (P := Dyn.refP ν β)
    (CΛ := CΛ) (Y := Y) (E := (PF.coupled β hβ).prof.E) (F := (PF.coupled β hβ).prof.F) ha0 hν1 hν2 cu cv
    (fun x => rfl) (fun x => rfl) (fun x hx => by rw [(PF.coupled β hβ).hE_eq]; exact FP.hE x hx)
    (fun x hx => by rw [(PF.coupled β hβ).hF_eq]; exact FP.hF x hx) (by rw [e1]; exact FP.hμ0)
    (by rw [e1]; exact FP.hμ1) (by rw [he]; exact lt_of_lt_of_le (by positivity) l1) (by rw [he]; exact l2)
    hP1 (by rw [← hn, hφe]; rfl) (by rw [hφe] at hn2; exact hn2) hXY
  rw [he, e1] at key
  refine fast_dom_arith (κ := κ) (cL := cL) (CΛ := CΛ) (C := C) (r := r) (P := Dyn.refP ν β) (ν := ν)
    (l := lam .fast β) (Y := Y) (Λ := (1 - ν) * lam .fast β - refMu ν β) hκ0 hcL0 (by linarith) hC hr0 hP0 hν1
    l1 hY rfl ?_ ?_ ?_ ?_ key
  · have := mul_le_mul_of_nonneg_left hr1 hC0.le
    rwa [mul_one_div_cancel hC0.ne'] at this
  · rw [← hB]
    have := mul_le_mul_of_nonneg_right hr2 hB0.le
    refine this.trans (le_of_eq ?_)
    field_simp
  · have h1 : Dyn.refP ν β ≤ Dyn.refP ν β ^ 2 := le_self_pow₀ hP1 two_ne_zero
    linarith
  · have h1 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ 1 - ν)
    have h2 := FP.hμ1
    rw [hκ]; linarith

end Family

end ThermoBlowup.Dyn.Final
