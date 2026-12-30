import ThermoBlowup.KernelIdentRows
import ThermoBlowup.ThermalWide
import ThermoBlowup.LowKernelsFamily
import ThermoBlowup.PocketKernels

/-!
# `greenV4:scalar`, `greenV4:bracket`, `lowv4:kernels` and `pocketv4:kernels` for the kernel functions themselves

The three lemmas bound the values of the conjugated scalar kernels and the `L²` norms of their rows and columns; the corollary is the
formula and the bound for the kernel of the scalar bracket `Γ_z(I − EΦ_z)`. In the modules in which they are proved the rows and
columns appear as vectors that represent point values. `KernelIdentRows.lean` identifies them with the rows and columns of one kernel
function, and here the four results are stated for this function.
-/

open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ComplexConjugate

namespace ThermoBlowup.KernelId

local notation "𝓗[" a "]" => Lp ℂ 2 (ouMeasure a)

/-- `Φ = (z − T)⁻¹` for an operator `T` on the Hermite domain: `Φ` maps into the domain, `(z − T)Φg = g` and `Φ(z − T)u = u`. -/
def IsInverseAt {a : ℝ} (ha : 0 < a) (T : ouDomain ha → 𝓗[a]) (z : ℂ) (Φ : 𝓗[a] →L[ℂ] 𝓗[a]) : Prop :=
  (∃ hm : ∀ g, Φ g ∈ ouDomain ha, ∀ g, z • Φ g - T ⟨Φ g, hm g⟩ = g) ∧ ∀ u : ouDomain ha, Φ (z • (u : 𝓗[a]) - T u) = u

/-- The `L²` norm of a function on `(0, ∞)`. -/
noncomputable def l2 (f : ℝ → ℂ) : ℝ := √(∫ t in Ioi 0, ‖f t‖ ^ 2)

/-- **The kernel function of an operator that has row and column representers and bounded kernel values.** The `L²` norms of the rows
and columns of the kernel are the norms of the representers. -/
theorem exists_kernel_core {a : ℝ} {ha : 0 < a} {Φ : 𝓗[a] →L[ℂ] 𝓗[a]} {B : ℝ}
    (hmem : ∀ g, Φ g ∈ formDomain ha) (hadj : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ formDomain ha)
    (hrow : ∀ x, 0 ≤ x → ∃ k : 𝓗[a], ∀ g, conjRep ha (Φ g) x = inner ℂ k g)
    (hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗[a], j ∈ formDomain ha ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) ∧ ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ B) :
    ∃ K : ℝ → ℝ → ℂ, IsConjKernel ha Φ K ∧ (∀ x y, 0 ≤ x → 0 ≤ y → ‖K x y‖ ≤ B) ∧
      (∀ x, 0 ≤ x → ∀ k : 𝓗[a], (∀ g, conjRep ha (Φ g) x = inner ℂ k g) →
        IntegrableOn (fun y => ‖K x y‖ ^ 2) (Ioi 0) ∧ l2 (fun y => K x y) = ‖k‖) ∧
      ∀ y, 0 ≤ y → ∀ j : 𝓗[a], (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) →
        IntegrableOn (fun x => ‖K x y‖ ^ 2) (Ioi 0) ∧ l2 (fun x => K x y) = ‖j‖ ∧ ∀ x, K x y = conjRep ha j x := by
  classical
  choose r hr2 using hrow
  choose c hc0 hc2 hc3 using hcol
  obtain ⟨row, hrowdef⟩ : ∃ row : ℝ → 𝓗[a], ∀ x (hx : 0 ≤ x), row x = r x hx :=
    ⟨fun x => if hx : 0 ≤ x then r x hx else 0, fun x hx => dite_eq_left hx⟩
  obtain ⟨col, hcoldef⟩ : ∃ col : ℝ → 𝓗[a], ∀ y (hy : 0 ≤ y), col y = c y hy :=
    ⟨fun y => if hy : 0 ≤ y then c y hy else 0, fun y hy => dite_eq_left hy⟩
  have h : RowCol ha Φ row col B :=
    { mem := hmem
      adj := hadj
      row_spec := fun x hx g => by rw [hrowdef x hx]; exact hr2 x hx g
      col_mem := fun y hy => by rw [hcoldef y hy]; exact hc0 y hy
      col_spec := fun y hy g => by rw [hcoldef y hy]; exact hc2 y hy g
      bound := fun y hy x hx => by rw [hcoldef y hy]; exact hc3 y hy x hx }
  obtain ⟨h1, h2, h3⟩ := h.main
  refine ⟨fun x y => conjRep ha (col y) x, h1, fun x y hx hy => h.bound y hy x hx, fun x hx k hk => ⟨(h2 x hx).1, ?_⟩,
    fun y hy j hj => ?_⟩
  · have e : row x = k := ext_inner_right ℂ fun g => by rw [← h.row_spec x hx g, hk g]
    show √(∫ y in Ioi 0, ‖conjRep ha (col y) x‖ ^ 2) = ‖k‖
    rw [(h2 x hx).2, Real.sqrt_sq (norm_nonneg _), e]
  · have e : col y = j := ext_inner_right ℂ fun g => by rw [← h.col_spec y hy g, hj g]
    refine ⟨(h3 y hy).1, ?_, fun x => ?_⟩
    · show √(∫ x in Ioi 0, ‖conjRep ha (col y) x‖ ^ 2) = ‖j‖
      rw [(h3 y hy).2, Real.sqrt_sq (norm_nonneg _), e]
    · show conjRep ha (col y) x = conjRep ha j x
      rw [e]

/-- **The kernel function of an operator with bounded rows, columns and point values.** -/
theorem exists_kernel {a : ℝ} {ha : 0 < a} {Φ : 𝓗[a] →L[ℂ] 𝓗[a]} {R C B : ℝ}
    (hmem : ∀ g, Φ g ∈ formDomain ha) (hadj : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ formDomain ha)
    (hrow : ∀ x, 0 ≤ x → ∃ k : 𝓗[a], ‖k‖ ≤ R ∧ ∀ g, conjRep ha (Φ g) x = inner ℂ k g)
    (hcol : ∀ y, 0 ≤ y → ∃ j : 𝓗[a], j ∈ formDomain ha ∧ ‖j‖ ≤ C ∧
      (∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ j g) ∧ ∀ x, 0 ≤ x → ‖conjRep ha j x‖ ≤ B) :
    ∃ K : ℝ → ℝ → ℂ, IsConjKernel ha Φ K ∧ (∀ x y, 0 ≤ x → 0 ≤ y → ‖K x y‖ ≤ B) ∧
      (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖K x y‖ ^ 2) (Ioi 0) ∧ l2 (fun y => K x y) ≤ R) ∧
      (∀ y, 0 ≤ y → IntegrableOn (fun x => ‖K x y‖ ^ 2) (Ioi 0) ∧ l2 (fun x => K x y) ≤ C) ∧
      ∀ j : ℝ → 𝓗[a], (∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (j y) g) →
        ∀ x y, 0 ≤ y → K x y = conjRep ha (j y) x := by
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_kernel_core (B := B) hmem hadj
    (fun x hx => by obtain ⟨k, -, hk⟩ := hrow x hx; exact ⟨k, hk⟩)
    (fun y hy => by obtain ⟨j, j1, -, j2, j3⟩ := hcol y hy; exact ⟨j, j1, j2, j3⟩)
  refine ⟨K, h1, h2, fun x hx => ?_, fun y hy => ?_, fun j hj x y hy => (h4 y hy (j y) (hj y hy)).2.2 x⟩
  · obtain ⟨k, k1, k2⟩ := hrow x hx
    obtain ⟨m1, m2⟩ := h3 x hx k k2
    exact ⟨m1, by rw [m2]; exact k1⟩
  · obtain ⟨j, -, j1, j2, -⟩ := hcol y hy
    obtain ⟨m1, m2, -⟩ := h4 y hy j j2
    exact ⟨m1, by rw [m2]; exact j1⟩

/-- The adjoint of the inverse of `z − T`, `T = ν∂² − ax∂ + V`, maps into the Hermite domain. -/
theorem adjoint_mem_of_inverse {a ν : ℝ} {ha : 0 < a} {hν1 : 1 / 2 ≤ ν} {hν2 : ν ≤ 1} {V : ℝ → ℝ} {hV : Measurable V} {K₀ : ℝ}
    {hK0 : 0 ≤ K₀} {hK : ∀ x, |V x| ≤ K₀} {z : ℂ} {Φ : 𝓗[a] →L[ℂ] 𝓗[a]}
    (h : IsInverseAt ha (commonOp ha hν1 hν2 V hV hK0 hK) z Φ) (g : 𝓗[a]) : ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha := by
  refine adjoint_mem_ouDomain (hν1 := hν1) (hν2 := hν2) (hV := hV) (hK0 := hK0) (hK := hK) _
    (conj z • ContinuousLinearMap.adjoint Φ g - g) fun u => ?_
  have h1 : inner ℂ (z • (u : 𝓗[a]) - commonOp ha hν1 hν2 V hV hK0 hK u) (ContinuousLinearMap.adjoint Φ g) =
      inner ℂ (u : 𝓗[a]) g := by
    rw [ContinuousLinearMap.adjoint_inner_right, h.2]
  rw [inner_sub_left, inner_smul_left] at h1
  rw [inner_sub_right, inner_smul_right]
  linear_combination -h1

lemma rpow_aux4 {R : ℝ} (hR : 0 < R) : (R ^ (-(3 / 4) : ℝ)) ^ 4 = (R ^ 3)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 3, ← Real.rpow_neg hR.le]
  norm_num

lemma rpow_aux8 {R : ℝ} (hR : 0 < R) : (R ^ (-(1 / 2) : ℝ)) ^ 8 = (R ^ 4)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR.le, ← Real.rpow_natCast R 4, ← Real.rpow_neg hR.le]
  norm_num

/-- Rows and columns: from `t⁴ ≤ A/R³ + Da/R⁴`, `3a ≤ R` and `A + D/3 ≤ c⁴` follows `t ≤ cR^{−3/4}`. -/
lemma le_of_fourth {t A D c a R : ℝ} (hR : 0 < R) (haR : 3 * a ≤ R) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hAc : A + D / 3 ≤ c ^ 4) (h : t ^ 4 ≤ A / R ^ 3 + D * a / R ^ 4) : t ≤ c * R ^ (-(3 / 4) : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (h.trans ?_)
  rw [mul_pow, rpow_aux4 hR]
  have h1 : D * a / R ^ 4 ≤ D / 3 / R ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : D * a ≤ D / 3 * R := by nlinarith
    calc D * a * R ^ 3 ≤ D / 3 * R * R ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = D / 3 * R ^ 4 := by ring
  calc A / R ^ 3 + D * a / R ^ 4 ≤ A / R ^ 3 + D / 3 / R ^ 3 := by linarith
    _ = (A + D / 3) * (R ^ 3)⁻¹ := by field_simp
    _ ≤ c ^ 4 * (R ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hAc (by positivity)

lemma le_of_eighth {t A c R : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hAc : A ≤ c ^ 8) (h : t ^ 8 ≤ A / R ^ 4) :
    t ≤ c * R ^ (-(1 / 2) : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) (h.trans ?_)
  rw [mul_pow, rpow_aux8 hR, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hAc (by positivity)

/-- The bracket `Γ − ΓWΦ`: its range, the range of its adjoint, and its row representers. -/
theorem bracket_facts {a : ℝ} {ha : 0 < a} {Γ Φ W : 𝓗[a] →L[ℂ] 𝓗[a]} (hmΓ : ∀ g, Γ g ∈ ouDomain ha)
    (hadjΓ : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha) (hadjΦ : ∀ g, ContinuousLinearMap.adjoint Φ g ∈ ouDomain ha)
    (hrow : ∀ x, 0 ≤ x → ∃ k : 𝓗[a], ∀ g, conjRep ha (Γ g) x = inner ℂ k g) :
    (∀ g, (Γ - Γ.comp (W.comp Φ)) g ∈ formDomain ha) ∧
      (∀ g, ContinuousLinearMap.adjoint (Γ - Γ.comp (W.comp Φ)) g ∈ formDomain ha) ∧
      ∀ x, 0 ≤ x → ∃ k : 𝓗[a], ∀ g, conjRep ha ((Γ - Γ.comp (W.comp Φ)) g) x = inner ℂ k g := by
  have hm : ∀ g, (Γ - Γ.comp (W.comp Φ)) g ∈ formDomain ha := fun g =>
    mem_formDomain_of_ouDomain ha ⟨_, Submodule.sub_mem _ (hmΓ g) (hmΓ (W (Φ g)))⟩
  refine ⟨hm, fun g => ?_, fun x hx => ?_⟩
  · have e : ContinuousLinearMap.adjoint (Γ - Γ.comp (W.comp Φ)) g = ContinuousLinearMap.adjoint Γ g -
        ContinuousLinearMap.adjoint Φ (ContinuousLinearMap.adjoint W (ContinuousLinearMap.adjoint Γ g)) := by
      rw [map_sub, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
      rfl
    rw [e]
    exact mem_formDomain_of_ouDomain ha ⟨_, Submodule.sub_mem _ (hadjΓ g) (hadjΦ _)⟩
  · obtain ⟨k, k2⟩ := hrow x hx
    refine ⟨k - ContinuousLinearMap.adjoint (W.comp Φ) k, fun g => ?_⟩
    have e : (Γ - Γ.comp (W.comp Φ)) g = Γ g - Γ ((W.comp Φ) g) := rfl
    have h1 := hm g
    rw [e] at h1 ⊢
    rw [conjRep_sub_of_mem ha (mem_formDomain_of_ouDomain ha ⟨_, hmΓ g⟩)
      (mem_formDomain_of_ouDomain ha ⟨_, hmΓ _⟩) h1 hx, k2, k2, inner_sub_left, ContinuousLinearMap.adjoint_inner_left]

/-- **The physical kernel**: if `K` is the conjugated kernel of `Φ`, then `(Φg)(x) = ∫₀^∞√(m(y)/m(x))K(x, y)g(y)dy`. -/
theorem IsConjKernel.phys {a : ℝ} {ha : 0 < a} {Φ : 𝓗[a] →L[ℂ] 𝓗[a]} {K : ℝ → ℝ → ℂ} (h : IsConjKernel ha Φ K) {x : ℝ}
    (hx : 0 ≤ x) (g : 𝓗[a]) :
    IntegrableOn (fun y => ((√(ouW a y / ouW a x) : ℝ) : ℂ) * K x y * g y) (Ioi 0) ∧
      ouRep ha (Φ g) x = ∫ y in Ioi 0, ((√(ouW a y / ouW a x) : ℝ) : ℂ) * K x y * g y := by
  obtain ⟨h1, h2⟩ := h x hx g
  have e : (fun y => ((√(ouW a y / ouW a x) : ℝ) : ℂ) * K x y * g y) =
      fun y => ((Real.exp (a * x ^ 2 / 4) : ℝ) : ℂ) * (K x y * ((Real.exp (-(a * y ^ 2) / 4) : ℂ) * g y)) := by
    funext y
    rw [← exp_eq_sqrt_ouW_ratio, show a * (x ^ 2 - y ^ 2) / 4 = a * x ^ 2 / 4 + -(a * y ^ 2) / 4 by ring, Real.exp_add]
    push_cast; ring
  rw [e]
  refine ⟨h1.const_mul _, ?_⟩
  rw [integral_const_mul, ← h2, conjRep, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
    show a * x ^ 2 / 4 + -(a * x ^ 2) / 4 = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul]

set_option maxHeartbeats 1600000 in
/-- The two scalar inverses and their kernels on `Re z ≥ −ca`, `|z| ≥ (4c + 3)a`, with the kernel values given by the column
representers. -/
theorem green_scalar_core {c : ℝ} (hc : 0 ≤ c) {a ν μ KV : ℝ} (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) {E : ℝ → ℝ}
    (hE : Measurable E) (hE0 : ∀ x, 0 ≤ E x) (hKV0 : 0 ≤ KV) (hKV : ∀ x, |μ - E x| ≤ KV) (hμa : μ ≤ a) {z : ℂ}
    (hzre : -(c * a) ≤ z.re) (hzR : (4 * c + 3) * a ≤ ‖z‖) :
    ∃ (Φ Γ : 𝓗[a] →L[ℂ] 𝓗[a]) (F G : ℝ → ℝ → ℂ),
      (IsInverseAt ha (commonOp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hE) hKV0 hKV) z Φ ∧
        IsInverseAt ha (ouGen ha) z Γ ∧
        IsConjKernel ha Φ F ∧ IsConjKernel ha Γ G ∧
        ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        (∀ x y, 0 ≤ x → 0 ≤ y → ‖F x y‖ + ‖G x y‖ ≤ 26 * ‖z‖ ^ (-(1 / 2) : ℝ)) ∧
        (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun y => ‖G x y‖ ^ 2) (Ioi 0)) ∧
        (∀ y, 0 ≤ y → IntegrableOn (fun x => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun x => ‖G x y‖ ^ 2) (Ioi 0)) ∧
        ∀ x y, 0 ≤ x → 0 ≤ y →
          l2 (fun t => F x t) + l2 (fun t => F t y) + l2 (fun t => G x t) + l2 (fun t => G t y) ≤
            26 * ‖z‖ ^ (-(3 / 4) : ℝ)) ∧
      Γ = freeResolventW ha ⟨c, hc, hzre, hzR⟩ ∧ (∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha) ∧
      (∀ x, 0 ≤ x → ∃ k : 𝓗[a], ∀ g, conjRep ha (Γ g) x = inner ℂ k g) ∧
      (∀ j : ℝ → 𝓗[a], (∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Φ g) y = inner ℂ (j y) g) →
        ∀ x y, 0 ≤ y → F x y = conjRep ha (j y) x) ∧
      ∀ j : ℝ → 𝓗[a], (∀ y, 0 ≤ y → ∀ g, conjRep ha (ContinuousLinearMap.adjoint Γ g) y = inner ℂ (j y) g) →
        ∀ x y, 0 ≤ y → G x y = conjRep ha (j y) x := by
  have hR : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzR
  have haR : 3 * a ≤ ‖z‖ := by nlinarith
  have hVμ : ∀ x, μ - E x ≤ μ := fun x => by linarith [hE0 x]
  -- the fuel inverse
  obtain ⟨Φ, hm, hΦ⟩ := commonOp_green_inverse (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := fun x => μ - E x)
    (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR
  have hleft := green_left_inverse (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := fun x => μ - E x)
    (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR Φ hm hΦ
  have hinv : IsInverseAt ha (commonOp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hE) hKV0 hKV) z Φ :=
    ⟨⟨hm, hΦ⟩, hleft⟩
  have hadj := adjoint_mem_of_inverse hinv
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := exists_kernel (ha := ha) (Φ := Φ) (R := 9 * ‖z‖ ^ (-(3 / 4) : ℝ))
    (C := 9 * ‖z‖ ^ (-(3 / 4) : ℝ)) (B := 20 * ‖z‖ ^ (-(1 / 2) : ℝ))
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, hm g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadj g⟩)
    (fun x hx => by
      obtain ⟨k, k1, k2⟩ := green_fuel_kernel_row (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := fun x => μ - E x)
        (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR Φ hm hΦ hx
      exact ⟨k, le_of_fourth hR haR (by norm_num) (by norm_num) (by norm_num) k1, k2⟩)
    (fun y hy => by
      obtain ⟨j, j1, j2, j3, -, j4⟩ := green_fuel_point_kernel (ha := ha) (hν1 := hν1) (hν2 := hν2)
        (V := fun x => μ - E x) (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR Φ hm hΦ hy
      exact ⟨j, j1, le_of_fourth hR haR (by norm_num) (by norm_num) (by norm_num) j3, j2, fun x hx =>
        le_of_eighth hR (by norm_num) (by norm_num) (j4 x hx)⟩)
  obtain ⟨jF, jF1, jF2⟩ := green_fuel_kernel_continuous (ha := ha) (hν1 := hν1) (hν2 := hν2)
    (V := fun x => μ - E x) (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR Φ hm hΦ
  -- the thermal inverse
  obtain ⟨T1, T2, -, T4, jG, T5, T6⟩ := greenV4_scalar_thermal_wide ha hc hzre hzR
  have hw : WideZ a z := ⟨c, hc, hzre, hzR⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = freeResolventW ha hw := ⟨_, rfl⟩
  have hmΓ : ∀ g, Γ g ∈ ouDomain ha := fun g => by rw [hΓ]; exact freeResolventW_mem_ouDomain ha _ g
  have hadjΓ : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := fun g => by
    rw [hΓ, adjoint_freeResolventW]; exact freeResolventW_mem_ouDomain ha _ g
  obtain ⟨G, G1, G2, G3, G4, G5⟩ := exists_kernel (ha := ha) (Φ := Γ) (R := 3 * ‖z‖ ^ (-(3 / 4) : ℝ))
    (C := 3 * ‖z‖ ^ (-(3 / 4) : ℝ)) (B := 6 * ‖z‖ ^ (-(1 / 2) : ℝ))
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, hmΓ g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadjΓ g⟩)
    (fun x hx => by
      obtain ⟨k, k1, k2⟩ := T4 x hx
      exact ⟨k, le_of_fourth hR haR (by norm_num) (by norm_num) (by norm_num) k1, by rw [hΓ]; exact k2⟩)
    (fun y hy => by
      obtain ⟨j1, j2, j3, j4⟩ := T5 y hy
      exact ⟨jG y, j1, le_of_fourth hR haR (by norm_num) (by norm_num) (by norm_num) j3, by rw [hΓ]; exact j2,
        fun x hx => le_of_eighth hR (by norm_num) (by norm_num) (j4 x hx)⟩)
  refine ⟨Φ, Γ, F, G, ⟨hinv, ⟨⟨hmΓ, ?_⟩, ?_⟩, F1, G1, ?_, ?_, ?_, fun x hx => ⟨(F3 x hx).1, (G3 x hx).1⟩,
    fun y hy => ⟨(F4 y hy).1, (G4 y hy).1⟩, ?_⟩, hΓ, hadjΓ,
    fun x hx => by obtain ⟨k, -, k2⟩ := T4 x hx; exact ⟨k, by rw [hΓ]; exact k2⟩, F5, G5⟩
  · subst hΓ; exact T1
  · subst hΓ; exact T2
  · exact jF2.congr fun p hp => F5 jF jF1 p.1 p.2 hp.2
  · refine T6.congr fun p hp => G5 jG (fun y hy => ?_) p.1 p.2 hp.2
    rw [hΓ]; exact (T5 y hy).2.1
  · intro x y hx hy
    have h1 := F2 x y hx hy
    have h2 := G2 x y hx hy
    linarith
  · intro x y hx hy
    have h0 : 0 ≤ ‖z‖ ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg hR.le _
    have h1 := (F3 x hx).2
    have h2 := (F4 y hy).2
    have h3 := (G3 x hx).2
    have h4 := (G4 y hy).2
    linarith

/-- **Lemma `greenV4:scalar` (uniform scalar kernel rows, columns, and point values), as stated.** Fix the strip width `c ≥ 0`.
With `M = 4c + 3` and `C = 26`, which do not depend on `a, ν, E, μ`: for `a > 0`, `ν ∈ [1/2, 1]`, `μ ≤ a`, every bounded
measurable `E ≥ 0`, and `Re z ≥ −ca`, `R = |z| ≥ Ma`, both scalar inverses `Φ_z = (z − ν∂² + ax∂ − μ + E)⁻¹` and
`Γ_z = (z − ∂² + ax∂)⁻¹` (Neumann condition at `0`, on `L²(e^{−ax²/2})`) exist. Their conjugated kernels `F_z`, `G_z`
(`√m(x)(Φ_zg)(x) = ∫₀^∞F_z(x, y)√m(y)g(y)dy`) are jointly continuous on `[0, ∞)²`, `|F_z(x, y)| + |G_z(x, y)| ≤ CR^{−1/2}`, and
`‖F_z(x, ·)‖₂ + ‖F_z(·, y)‖₂ + ‖G_z(x, ·)‖₂ + ‖G_z(·, y)‖₂ ≤ CR^{−3/4}`. No bound on `‖E‖_∞` enters the constants. -/
theorem greenV4_scalar_stated {c : ℝ} (hc : 0 ≤ c) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ (a ν μ KV : ℝ) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (E : ℝ → ℝ)
      (hE : Measurable E) (_ : ∀ x, 0 ≤ E x) (hKV0 : 0 ≤ KV) (hKV : ∀ x, |μ - E x| ≤ KV) (_ : μ ≤ a) (z : ℂ),
      -(c * a) ≤ z.re → M * a ≤ ‖z‖ →
      ∃ (Φ Γ : 𝓗[a] →L[ℂ] 𝓗[a]) (F G : ℝ → ℝ → ℂ),
        IsInverseAt ha (commonOp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hE) hKV0 hKV) z Φ ∧
        IsInverseAt ha (ouGen ha) z Γ ∧
        IsConjKernel ha Φ F ∧ IsConjKernel ha Γ G ∧
        ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        (∀ x y, 0 ≤ x → 0 ≤ y → ‖F x y‖ + ‖G x y‖ ≤ C * ‖z‖ ^ (-(1 / 2) : ℝ)) ∧
        (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun y => ‖G x y‖ ^ 2) (Ioi 0)) ∧
        (∀ y, 0 ≤ y → IntegrableOn (fun x => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun x => ‖G x y‖ ^ 2) (Ioi 0)) ∧
        ∀ x y, 0 ≤ x → 0 ≤ y →
          l2 (fun t => F x t) + l2 (fun t => F t y) + l2 (fun t => G x t) + l2 (fun t => G t y) ≤
            C * ‖z‖ ^ (-(3 / 4) : ℝ) := by
  refine ⟨4 * c + 3, 26, by positivity, by norm_num, ?_⟩
  intro a ν μ KV ha hν1 hν2 E hE hE0 hKV0 hKV hμa z hzre hzR
  obtain ⟨Φ, Γ, F, G, h, -⟩ := green_scalar_core hc ha hν1 hν2 hE hE0 hKV0 hKV hμa hzre hzR
  exact ⟨Φ, Γ, F, G, h⟩

lemma rpow_half_inv {R : ℝ} (hR : 0 < R) : 1 / √R = R ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hR.le, one_div]

lemma rpow_three_half_inv {R : ℝ} (hR : 0 < R) : 1 / (R * √R) = R ^ (-(3 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hR.le, one_div]
  congr 1
  nth_rewrite 1 [← Real.rpow_one R]
  rw [← Real.rpow_add hR]
  norm_num

set_option maxHeartbeats 1600000 in
/-- **Corollary `greenV4:bracket` (the scalar bracket kernel), as stated.** In the situation of Lemma `greenV4:scalar` suppose
in addition `‖E‖_∞ ≤ C_EP²` with `P ≥ 1`. The conjugated kernel of the bounded operator `𝒦_z = Γ_z(I − EΦ_z)` is exactly
`K̂_z(x, y) = G_z(x, y) − ∫₀^∞G_z(x, t)E(t)F_z(t, y)dt`, with an absolutely convergent integral, it satisfies
`|K̂_z(x, y)| ≤ C(R^{−1/2} + P²R^{−3/2})` for all `x, y ≥ 0`, and the physical kernel against `dy` is
`K_z^{phys}(x, y) = √(m(y)/m(x))K̂_z(x, y)`. The constants `M`, `C` depend only on `c` and `C_E`. -/
theorem greenV4_bracket_stated {c CE : ℝ} (hc : 0 ≤ c) (hCE : 0 ≤ CE) :
    ∃ M C : ℝ, 0 < M ∧ 0 < C ∧ ∀ (a ν μ KV KE P : ℝ) (ha : 0 < a) (hν1 : 1 / 2 ≤ ν) (hν2 : ν ≤ 1) (E : ℝ → ℝ)
      (hE : Measurable E) (_ : ∀ x, 0 ≤ E x) (hKV0 : 0 ≤ KV) (hKV : ∀ x, |μ - E x| ≤ KV) (hKE0 : 0 ≤ KE)
      (hKE : ∀ x, |E x| ≤ KE) (_ : μ ≤ a) (_ : 1 ≤ P) (_ : KE ≤ CE * P ^ 2) (z : ℂ), -(c * a) ≤ z.re → M * a ≤ ‖z‖ →
      ∃ (Φ Γ : 𝓗[a] →L[ℂ] 𝓗[a]) (F G Kb : ℝ → ℝ → ℂ),
        IsInverseAt ha (commonOp ha hν1 hν2 (fun x => μ - E x) (measurable_const.sub hE) hKV0 hKV) z Φ ∧
        IsInverseAt ha (ouGen ha) z Γ ∧
        IsConjKernel ha Φ F ∧ IsConjKernel ha Γ G ∧
        ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (Ici 0 ×ˢ Ici 0) ∧
        IsConjKernel ha (Γ - Γ.comp ((mulOp E hE hKE0 hKE).comp Φ)) Kb ∧
        (∀ x y, 0 ≤ x → 0 ≤ y → IntegrableOn (fun t => G x t * (E t : ℂ) * F t y) (Ioi 0) ∧
          Kb x y = G x y - ∫ t in Ioi 0, G x t * (E t : ℂ) * F t y) ∧
        (∀ x y, 0 ≤ x → 0 ≤ y →
          ‖Kb x y‖ ≤ C * (‖z‖ ^ (-(1 / 2) : ℝ) + P ^ 2 * ‖z‖ ^ (-(3 / 2) : ℝ))) ∧
        ∀ x, 0 ≤ x → ∀ g : 𝓗[a],
          IntegrableOn (fun y => ((√(ouW a y / ouW a x) : ℝ) : ℂ) * Kb x y * g y) (Ioi 0) ∧
          ouRep ha ((Γ - Γ.comp ((mulOp E hE hKE0 hKE).comp Φ)) g) x =
            ∫ y in Ioi 0, ((√(ouW a y / ouW a x) : ℝ) : ℂ) * Kb x y * g y := by
  refine ⟨4 * c + 3, max 6 (22 * CE), by positivity, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro a ν μ KV KE P ha hν1 hν2 E hE hE0 hKV0 hKV hKE0 hKE hμa hP hKEP z hzre hzR
  have hR : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) hzR
  have hVμ : ∀ x, μ - E x ≤ μ := fun x => by linarith [hE0 x]
  obtain ⟨Φ, Γ, F, G, ⟨iΦ, iΓ, F1, G1, F2, G2, -⟩, hΓ, hadjΓ, hrowΓ, F5, G5⟩ :=
    green_scalar_core hc ha hν1 hν2 hE hE0 hKV0 hKV hμa hzre hzR
  obtain ⟨JK, JΓ, JΦ, j1, j2, j3, j4⟩ := greenV4_bracket_wide (ha := ha) (hν1 := hν1) (hν2 := hν2) (V := fun x => μ - E x)
    (hV := measurable_const.sub hE) (hK0 := hKV0) (hK := hKV) hVμ hμa hc hzre hzR Φ iΦ.1.choose iΦ.1.choose_spec E hE hKE0 hKE
  rw [← hΓ] at j1 j2
  obtain ⟨b1, b2, b3⟩ := bracket_facts (W := mulOp E hE hKE0 hKE) iΓ.1.choose hadjΓ (adjoint_mem_of_inverse iΦ) hrowΓ
  have hbd : ∀ x y, 0 ≤ x → 0 ≤ y → ‖conjRep ha (JK y) x‖ ≤
      max 6 (22 * CE) * (‖z‖ ^ (-(1 / 2) : ℝ) + P ^ 2 * ‖z‖ ^ (-(3 / 2) : ℝ)) := fun x y hx hy => by
    have h := (j4 x y hx hy).2.2.2.1 CE P hCE hKEP
    rwa [← rpow_half_inv hR, ← rpow_three_half_inv hR, mul_one_div]
  obtain ⟨Kb, B1, B2, -, B4⟩ := exists_kernel_core (ha := ha) b1 b2 b3
    (fun y hy => ⟨JK y, (j1 y hy).1, (j1 y hy).2, fun x hx => hbd x y hx hy⟩)
  refine ⟨Φ, Γ, F, G, Kb, iΦ, iΓ, F1, G1, F2, G2, B1, fun x y hx hy => ?_, B2, fun x hx g => B1.phys hx g⟩
  obtain ⟨h1, h2, -⟩ := j4 x y hx hy
  have e1 : EqOn (fun t => conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t) (fun t => G x t * (E t : ℂ) * F t y)
      (Ioi 0) := fun t ht => by
    show conjRep ha (JΓ t) x * (E t : ℂ) * conjRep ha (JΦ y) t = G x t * (E t : ℂ) * F t y
    rw [G5 JΓ j2 x t (le_of_lt ht), F5 JΦ j3 t y hy]
  refine ⟨h1.congr_fun e1 measurableSet_Ioi, ?_⟩
  rw [(B4 y hy (JK y) (j1 y hy).2).2.2 x, h2, ← G5 JΓ j2 x y hy]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi e1

variable {K K' : ℝ → ℝ → ℝ}

lemma sqrt_aux1 {a : ℝ} (ha : 0 < a) : 1 / √(√(a ^ 3)) = a ^ (-(3 / 4) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha.le, ← Real.rpow_mul ha.le,
    Real.rpow_neg ha.le, one_div]
  norm_num

lemma sqrt_aux2 {a : ℝ} (ha : 0 < a) : √(√a) = a ^ (1 / 4 : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul ha.le]
  norm_num

lemma sqrt_aux3 {a : ℝ} (ha : 0 < a) : 1 / √a = a ^ (-(1 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg ha.le, one_div]

set_option maxHeartbeats 3200000 in
/-- **Lemma `pocketv4:kernels` (scalar kernels with their zero residues displayed) for the constructed family, as stated.** Fix
`ν ∈ [1/2, 1)`, `c > 0` and the cut constant `K_Z > 0`. There is `C` such that for all large `β` and every `0 < |z| ≤ a/32` the
two scalar inverses `Φ_z`, `Γ_z` exist, and their conjugated kernels `Φ̂_z`, `Γ̂_z` satisfy for all `x, y ≥ 0`
`|Φ̂_z(x, y)| + |Γ̂_z(x, y)| ≤ C(a^{−1/2} + a^{1/2}/|z|)`,
`‖Φ̂_z(x, ·)‖₂ + ‖Φ̂_z(·, y)‖₂ + ‖Γ̂_z(x, ·)‖₂ + ‖Γ̂_z(·, y)‖₂ ≤ C(a^{−3/4} + a^{1/4}/|z|)`, and, if `|z| ≥ ca²/P`,
`|Γ̂_z(x, y)| ≤ Ca^{−1/2}` for `x, y ≥ x_c = x(−K_Z log P)`; `P` is the scale of the maximum of `w`. -/
theorem pocketv4_kernels_stated (hF : ColdFamily K K') {ν c Kz : ℝ} (hν1 : 1 / 2 ≤ ν) (hν2 : ν < 1) (hc : 0 < c)
    (hKz : 0 < Kz) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (P : CoupledProfile) (Ps : ℝ), 0 < Ps ∧
      P.E = profE K K' β ν (mZero K K' β ν) ∧ P.μ = mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 ∧
      (∀ x, P.F x = profE K K' β ν (mZero K K' β ν) x * asmF K K' β ν (mZero K K' β ν) (max x 0)) ∧
      (∃ ξm ≥ 0, (∀ ξ ≥ 0, asmW K K' β ν (mZero K K' β ν) ξ ≤ asmW K K' β ν (mZero K K' β ν) ξm) ∧
        Ps = asmP K K' β ν (mZero K K' β ν) ξm) ∧
      ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ (mZero K K' β ν).2.2.2.1 / 32 →
        ∃ (Φ Γ : 𝓗[(mZero K K' β ν).2.2.2.1] →L[ℂ] 𝓗[(mZero K K' β ν).2.2.2.1]) (F G : ℝ → ℝ → ℂ),
          IsInverseAt ha (commonOp ha hν1 hν2.le P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound) z Φ ∧ IsInverseAt ha (ouGen ha) z Γ ∧
          IsConjKernel ha Φ F ∧ IsConjKernel ha Γ G ∧
          (∀ x y, 0 ≤ x → 0 ≤ y → ‖F x y‖ + ‖G x y‖ ≤
            C * ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2) : ℝ) + (mZero K K' β ν).2.2.2.1 ^ (1 / 2 : ℝ) / ‖z‖)) ∧
          (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun y => ‖G x y‖ ^ 2) (Ioi 0)) ∧
          (∀ y, 0 ≤ y → IntegrableOn (fun x => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun x => ‖G x y‖ ^ 2) (Ioi 0)) ∧
          (∀ x y, 0 ≤ x → 0 ≤ y → l2 (fun t => F x t) + l2 (fun t => F t y) + l2 (fun t => G x t) + l2 (fun t => G t y) ≤
            C * ((mZero K K' β ν).2.2.2.1 ^ (-(3 / 4) : ℝ) + (mZero K K' β ν).2.2.2.1 ^ (1 / 4 : ℝ) / ‖z‖)) ∧
          (c * (mZero K K' β ν).2.2.2.1 ^ 2 / Ps ≤ ‖z‖ → ∀ x y, 0 ≤ x → 0 ≤ y →
            xof Ps innerC0 (-(Kz * Real.log Ps)) ≤ x → xof Ps innerC0 (-(Kz * Real.log Ps)) ≤ y →
            ‖G x y‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2) : ℝ)) := by
  have hνI : ν ∈ Icc (1 / 2 : ℝ) 1 := ⟨hν1, hν2.le⟩
  obtain ⟨C, hC, β₁, h1⟩ := pocketv4_kernels_family hF hν1 hν2 hc hKz
  obtain ⟨β₂, h2⟩ := fuelcommonv4_family_uniform hF
  refine ⟨4 * C, by positivity, max β₁ β₂, fun β hβ => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hβ
  obtain ⟨ha, P, Γ, Φ, Ps, hPs, e1, e2, e3, HΓ, HΦ, e4, hz⟩ := h1 β hβ.1
  obtain ⟨ha', hEm, KEf, hEK, hcn, H, -⟩ := h2 β hβ.2 ν hνI
  refine ⟨ha, P, Ps, hPs, e1, e2, e3, e4, fun z hz0 hzs => ?_⟩
  obtain ⟨hr, hcl⟩ := hz z hz0 hzs
  have hzre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hz16 : -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re := by linarith
  have hz8 : -((mZero K K' β ν).2.2.2.1 / 8) ≤ z.re := by linarith
  have hzΓ : z ∈ nonEig (ouGenLin ha) := mem_nonEig_ouGenLin ha hz8 hz0
  have hVm : P.Vm.f = fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x := by
    funext x
    show P.μ - P.E x = _
    rw [e1, e2]
  have hzΦ : z ∈ nonEig (commonLin ha hν1 hν2.le P.Vm) := mem_nonEig_commonLin ha hν1 hν2.le H P.Vm hVm hz16 hz0
  have iΦ : IsInverseAt ha (commonOp ha hν1 hν2.le P.Vm.f P.Vm.meas P.Vm.K0 P.Vm.bound) z (Φ z) :=
    ⟨⟨fun g => HΦ.mem z hzΦ g, fun g => HΦ.right z hzΦ g⟩, fun u => HΦ.left z hzΦ u⟩
  have iΓ : IsInverseAt ha (ouGen ha) z (Γ z) :=
    ⟨⟨fun g => HΓ.mem z hzΓ g, fun g => HΓ.right z hzΓ g⟩, fun u => HΓ.left z hzΓ u⟩
  have hadjΓ : ∀ g, ContinuousLinearMap.adjoint (Γ z) g ∈ ouDomain ha := fun g => by
    rw [resolvent_eq_freeResolvent ha HΓ hzΓ hz8 hz0, adjoint_freeResolvent]
    exact freeResolvent_mem_ouDomain ha _ _ g
  have hadjΦ := adjoint_mem_of_inverse iΦ
  choose jΦ jΓ c1 c2 c3 c4 c5 using hcl
  obtain ⟨F, F1, F2, F3, F4, F5⟩ := exists_kernel (ha := ha) (Φ := Φ z)
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, HΦ.mem z hzΦ g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadjΦ g⟩)
    (fun x hx => by
      obtain ⟨kΦ, kΓ, k1, k2⟩ := hr x hx
      exact ⟨kΦ, (le_add_of_nonneg_right (norm_nonneg kΓ)).trans k1, fun g => (k2 g).1⟩)
    (fun y hy => ⟨jΦ y hy, c1 y hy, (le_add_of_nonneg_right (norm_nonneg (jΓ y hy))).trans (c3 y hy),
      fun g => (c4 y hy g).1, fun x hx => (le_add_of_nonneg_right (norm_nonneg _)).trans (c5 y hy x hx).1⟩)
  obtain ⟨G, G1, G2, G3, G4, G5⟩ := exists_kernel (ha := ha) (Φ := Γ z)
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, HΓ.mem z hzΓ g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadjΓ g⟩)
    (fun x hx => by
      obtain ⟨kΦ, kΓ, k1, k2⟩ := hr x hx
      exact ⟨kΓ, (le_add_of_nonneg_left (norm_nonneg kΦ)).trans k1, fun g => (k2 g).2⟩)
    (fun y hy => ⟨jΓ y hy, c2 y hy, (le_add_of_nonneg_left (norm_nonneg (jΦ y hy))).trans (c3 y hy),
      fun g => (c4 y hy g).2, fun x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (c5 y hy x hx).1⟩)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have p1 : 0 ≤ 1 / √(mZero K K' β ν).2.2.2.1 + √(mZero K K' β ν).2.2.2.1 / ‖z‖ := by positivity
  have p2 : 0 ≤ 1 / √(√((mZero K K' β ν).2.2.2.1 ^ 3)) + √(√(mZero K K' β ν).2.2.2.1) / ‖z‖ := by positivity
  refine ⟨Φ z, Γ z, F, G, iΦ, iΓ, F1, G1, fun x y hx hy => ?_, fun x hx => ⟨(F3 x hx).1, (G3 x hx).1⟩,
    fun y hy => ⟨(F4 y hy).1, (G4 y hy).1⟩, fun x y hx hy => ?_, fun hzc x y hx hy hxc hyc => ?_⟩
  · rw [← sqrt_aux3 ha, ← Real.sqrt_eq_rpow]
    have h3 := F2 x y hx hy
    have h4 := G2 x y hx hy
    have h5 : C * (1 / √(mZero K K' β ν).2.2.2.1 + √(mZero K K' β ν).2.2.2.1 / ‖z‖) ≥ 0 := mul_nonneg hC p1
    linarith
  · rw [← sqrt_aux1 ha, ← sqrt_aux2 ha]
    have h3 := (F3 x hx).2
    have h4 := (F4 y hy).2
    have h5 := (G3 x hx).2
    have h6 := (G4 y hy).2
    linarith
  · rw [← sqrt_aux3 ha, mul_one_div]
    have h3 : G x y = conjRep ha (jΓ y hy) x := by
      have h4 := G5 (fun y => if h : 0 ≤ y then jΓ y h else 0) (fun y' hy' g => by
        rw [dite_eq_left hy']; exact (c4 y' hy' g).2) x y hy
      rw [h4, dite_eq_left hy]
    rw [h3]
    refine ((c5 y hy x hx).2 hzc hxc hyc).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

set_option maxHeartbeats 6400000 in
/-- **Lemma `lowv4:kernels` (global scalar kernels on a fixed low annulus) for the constructed family, as stated.** For fixed
`ρ, B > 0` there is `C` such that for all large `β`, uniformly in `ν ∈ [1/2, 1]`, on the annulus `Re z ≥ −a/16`,
`ρa ≤ |z| ≤ Ba` (every strip width `c_strip ≤ 1/16`): the scalar thermal and fuel inverses `Γ_z`, `Φ_z` exist, their conjugated
kernels have point bounds `Ca^{−1/2}` and row and column `L²` bounds `Ca^{−3/4}`, and the conjugated kernel of the scalar bracket
`𝒦_z = Γ_z(I − EΦ_z)` satisfies `|K̂_z(x, y)| ≤ C(a^{−1/2} + P²a^{−3/2})`, `P = P_*(a)`. -/
theorem lowv4_kernels_stated (hF : ColdFamily K K') {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ ν (hν : ν ∈ Icc (1 / 2 : ℝ) 1),
      ∃ (ha : 0 < (mZero K K' β ν).2.2.2.1) (hEm : Measurable (profE K K' β ν (mZero K K' β ν))) (KE : ℝ) (hKE0 : 0 ≤ KE)
        (hEK : ∀ x, |profE K K' β ν (mZero K K' β ν) x| ≤ KE) (KV : ℝ) (hKV0 : 0 ≤ KV)
        (hKV : ∀ x, |mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 - profE K K' β ν (mZero K K' β ν) x| ≤ KV),
        ∀ z : ℂ, -((mZero K K' β ν).2.2.2.1 / 16) ≤ z.re → ρ * (mZero K K' β ν).2.2.2.1 ≤ ‖z‖ →
          ‖z‖ ≤ B * (mZero K K' β ν).2.2.2.1 →
          ∃ (Φ Γ : 𝓗[(mZero K K' β ν).2.2.2.1] →L[ℂ] 𝓗[(mZero K K' β ν).2.2.2.1]) (F G Kb : ℝ → ℝ → ℂ),
            IsInverseAt ha (commonOp ha hν.1 hν.2 (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
              profE K K' β ν (mZero K K' β ν) x) (measurable_const.sub hEm) hKV0 hKV) z Φ ∧
            IsInverseAt ha (ouGen ha) z Γ ∧ IsConjKernel ha Φ F ∧ IsConjKernel ha Γ G ∧
            IsConjKernel ha (Γ - Γ.comp ((mulOp (profE K K' β ν (mZero K K' β ν)) hEm hKE0 hEK).comp Φ)) Kb ∧
            (∀ x y, 0 ≤ x → 0 ≤ y → ‖F x y‖ + ‖G x y‖ ≤ C * (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2) : ℝ)) ∧
            (∀ x, 0 ≤ x → IntegrableOn (fun y => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun y => ‖G x y‖ ^ 2) (Ioi 0)) ∧
            (∀ y, 0 ≤ y → IntegrableOn (fun x => ‖F x y‖ ^ 2) (Ioi 0) ∧ IntegrableOn (fun x => ‖G x y‖ ^ 2) (Ioi 0)) ∧
            (∀ x y, 0 ≤ x → 0 ≤ y → l2 (fun t => F x t) + l2 (fun t => F t y) + l2 (fun t => G x t) + l2 (fun t => G t y) ≤
              C * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 4) : ℝ)) ∧
            ∀ x y, 0 ≤ x → 0 ≤ y → ‖Kb x y‖ ≤ C * ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2) : ℝ) +
              Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨C, hC, β₀, h1⟩ := lowv4_kernels_family hF hρ hB
  refine ⟨4 * C, by positivity, β₀, fun β hβ ν hν => ?_⟩
  obtain ⟨ha, hEm, KE, hEK, hcn, H, hz⟩ := h1 β hβ ν hν
  have hE0 := profE_nonneg K K' β ν (mZero K K' β ν)
  have hKE0 : 0 ≤ KE := (hE0 0).trans (hEK 0)
  have hEabs : ∀ x, |profE K K' β ν (mZero K K' β ν) x| ≤ KE := fun x => by rw [abs_of_nonneg (hE0 x)]; exact hEK x
  refine ⟨ha, hEm, KE, hKE0, hEabs, _, fuel_K_nonneg hE0 hEK, fuel_V_bound hE0 hEK, fun z hz16 hzρ hzB => ?_⟩
  obtain ⟨hz8, hz0, ⟨hm, hΦ⟩, huniq, r1, c1, r2, c2, br⟩ := hz z hz16 hzρ hzB
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ, Φ = z⁻¹ • commonProj (nullH ha hν.1 hν.2 hcn) (hcn.toH ha) + H.regRes z hz16 := ⟨_, rfl⟩
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ, Γ = freeResolvent ha hz8 hz0 := ⟨_, rfl⟩
  have iΦ : IsInverseAt ha (commonOp ha hν.1 hν.2 (fun x => mMu K ν (mZero K K' β ν).2.2.2.1 (mZero K K' β ν).2.2.1 -
      profE K K' β ν (mZero K K' β ν) x) (measurable_const.sub hEm) (fuel_K_nonneg hE0 hEK) (fuel_V_bound hE0 hEK)) z Φ := by
    subst hΦdef
    exact ⟨⟨hm, hΦ⟩, fun u => (huniq _ u rfl).symm⟩
  have iΓ : IsInverseAt ha (ouGen ha) z Γ := by
    subst hΓdef
    exact ⟨⟨freeResolvent_mem_ouDomain ha hz8 hz0, resolvent_right_inverse ha hz8 hz0⟩, resolvent_left_inverse ha hz8 hz0⟩
  have hmΦ : ∀ g, Φ g ∈ ouDomain ha := iΦ.1.choose
  have hmΓ : ∀ g, Γ g ∈ ouDomain ha := iΓ.1.choose
  have hadjΓ : ∀ g, ContinuousLinearMap.adjoint Γ g ∈ ouDomain ha := fun g => by
    rw [hΓdef, adjoint_freeResolvent]
    exact freeResolvent_mem_ouDomain ha _ _ g
  have hadjΦ := adjoint_mem_of_inverse iΦ
  rw [← hΓdef] at r1 c1
  rw [← hΦdef] at r2 c2
  obtain ⟨F, F1, F2, F3, F4, -⟩ := exists_kernel (ha := ha) (Φ := Φ)
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, hmΦ g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadjΦ g⟩)
    r2 (fun y hy => by obtain ⟨j, j1, j2, j3, j4⟩ := c2 y hy; exact ⟨j, j1, j3, j2, j4⟩)
  obtain ⟨G, G1, G2, G3, G4, -⟩ := exists_kernel (ha := ha) (Φ := Γ)
    (fun g => mem_formDomain_of_ouDomain ha ⟨_, hmΓ g⟩) (fun g => mem_formDomain_of_ouDomain ha ⟨_, hadjΓ g⟩)
    r1 (fun y hy => by obtain ⟨j, j1, j2, j3, j4⟩ := c1 y hy; exact ⟨j, j1, j3, j2, j4⟩)
  -- the bracket
  have br' := br KE hKE0 hEabs
  rw [← hΓdef, ← hΦdef] at br'
  obtain ⟨b1, b2, b3⟩ := bracket_facts (W := mulOp (profE K K' β ν (mZero K K' β ν)) hEm hKE0 hEabs) hmΓ hadjΓ hadjΦ
    (fun x hx => by obtain ⟨k, -, k2⟩ := r1 x hx; exact ⟨k, k2⟩)
  obtain ⟨Kb, B1, B2, -, -⟩ := exists_kernel_core (ha := ha) b1 b2 b3 br'
  have ha12 : 0 ≤ (mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
  have ha32 : 0 ≤ (mZero K K' β ν).2.2.2.1 ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg ha.le _
  refine ⟨Φ, Γ, F, G, Kb, iΦ, iΓ, F1, G1, B1, fun x y hx hy => ?_,
    fun x hx => ⟨(F3 x hx).1, (G3 x hx).1⟩, fun y hy => ⟨(F4 y hy).1, (G4 y hy).1⟩, fun x y hx hy => ?_, fun x y hx hy => ?_⟩
  · have h3 := F2 x y hx hy
    have h4 := G2 x y hx hy
    have h5 := mul_nonneg hC ha12
    linarith
  · have h3 := (F3 x hx).2
    have h4 := (F4 y hy).2
    have h5 := (G3 x hx).2
    have h6 := (G4 y hy).2
    linarith
  · have h3 := B2 x y hx hy
    have h5 : 0 ≤ C * ((mZero K K' β ν).2.2.2.1 ^ (-(1 / 2 : ℝ)) +
      Pstar (mZero K K' β ν).2.2.2.1 ^ 2 * (mZero K K' β ν).2.2.2.1 ^ (-(3 / 2 : ℝ))) := by positivity
    linarith


end ThermoBlowup.KernelId
