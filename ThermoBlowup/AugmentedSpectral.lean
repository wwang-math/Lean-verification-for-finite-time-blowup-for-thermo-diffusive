import ThermoBlowup.ProjectedEvolution

/-!
# Spectral data of the frozen augmented operator: `fimiv7:spectral`

* `frozen_conjugation`: `(W, k) ↦ (W + kF, k)` conjugates `B(W, k) = (𝒜(W + kF) - (PℓW)F, PℓW)` to
  the block-triangular `𝔅(R, k) = (𝒜R, P(ℓR - k))` (using `ℓF = 1`).
* `triangular_bijective`: `z - 𝔅` is bijective iff `z - 𝒜` is bijective and `z ≠ -P`; this is
  `σ(B_s) = σ(𝒜_s) ∪ {-P_s}`.
* `artificial_bijective`, `artificial_pole`, `artificial_restrict`: for `𝒜 = 𝓛Q - aΠ` with a
  projection `Π` commuting with `𝓛`, `z - 𝒜` is bijective iff `z - 𝓛` is bijective on
  `ran Q = ker Π` and (`z ≠ -a` or `Π = 0`); i.e. `σ(𝒜) = σ(𝓛|_{ran Q}) ∪ {-a}`.
* `rows_annihilate`, `unstable_projection`, `unstable_projection_kills`: left eigenrows vanish
  on eigenvectors of other eigenvalues; `P⁺ = ΣⱼΦⱼΨⱼ` is a projection commuting with `B`, with
  `ΨᵢP⁺ = Ψᵢ`, and `P⁺v = 0` for an eigenvector `v` whose eigenvalue is not an unstable one.
* `frozen_conjugation`, `frozenB_left`, `frozenB_biorth`, `frozenB_neg_P`, `frozenB_artificial`,
  `frozen_kprime`:
  `Ψⱼ(W, k) = ψⱼ(W + kF)` is a left eigenrow of `B` with `ΨᵢΦⱼ = ψᵢφⱼ`; `(-F, 1)` is an
  eigenvector for `-P`; `(φᵢ - kᵢF, kᵢ)`, `kᵢ = Pℓφᵢ/(P - a)`, are eigenvectors for `-a`; and the
  `k'` component of `Φⱼ` is `λⱼkⱼ`.

The location of the three unstable eigenvalues and the bound `Re z < -a/32` for the rest of the
spectrum are Theorem `frozenallv4:five`; the identification `σ(𝓛|_{ran Q}) = σ(𝓛) ∖ {λ_s, λ_amp}`
is the Riesz decomposition of the central splitting.

> **Lemma `fimiv7:spectral`.** The spectrum of `B_s` is `σ(𝒜_s) ∪ {-P_s}`, where
> `σ(𝒜_s) = (σ(𝓛_s) ∖ {λ_s, λ_amp}) ∪ {-a_s}`; … `Φⱼ = (φⱼ - kⱼF_s, kⱼ)`,
> `kⱼ = P_sℓ_sφⱼ/(λⱼ + P_s)`, `Ψⱼ(W, k) = ψⱼ(W + kF_s)` are a right eigenvector and left eigenrow
> with `ΨⱼΦⱼ = 1`; `-P_s` has eigenvector `(-F_s, 1)`; `-a_s` has eigenvectors
> `(φᵢ - kᵢF_s, kᵢ)`, `kᵢ = P_sℓ_sφᵢ/(P_s - a_s)`; `P_s⁺ = ΣⱼΦⱼΨⱼ`, `P_s⁻ = I - P_s⁺`; … and the
> `k'` component of `Φⱼ` is `λⱼkⱼ`.
-/

namespace ThermoBlowup

/-! ### The triangular form -/

section Triangular

variable {𝕜 : Type*} [Field 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- **`σ(𝔅) = σ(𝒜) ∪ {-P}`.** `(z - 𝔅)(R, k) = (zR - 𝒜R, zk - P(ℓR - k))` is bijective iff
`z - 𝒜` is bijective and `z + P ≠ 0`. -/
theorem triangular_bijective (A : V →ₗ[𝕜] V) (ℓ : V →ₗ[𝕜] 𝕜) (P z : 𝕜) :
    Function.Bijective (fun x : V × 𝕜 => (z • x.1 - A x.1, z * x.2 - P * (ℓ x.1 - x.2))) ↔
      Function.Bijective (fun v : V => z • v - A v) ∧ z + P ≠ 0 := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    have hzP : z + P ≠ 0 := by
      intro h
      have hval : (fun x : V × 𝕜 => (z • x.1 - A x.1, z * x.2 - P * (ℓ x.1 - x.2)))
          ((0 : V), (1 : 𝕜)) =
          (fun x : V × 𝕜 => (z • x.1 - A x.1, z * x.2 - P * (ℓ x.1 - x.2)))
          ((0 : V), (0 : 𝕜)) := by
        refine Prod.ext rfl ?_
        show z * 1 - P * (ℓ 0 - 1) = z * 0 - P * (ℓ 0 - 0)
        rw [map_zero]
        linear_combination h
      have h1 := hinj hval
      simp at h1
    have hk : ∀ u : V, z * (P * ℓ u / (z + P)) - P * (ℓ u - P * ℓ u / (z + P)) = 0 := by
      intro u
      have e : z * (P * ℓ u / (z + P)) - P * (ℓ u - P * ℓ u / (z + P)) =
          P * ℓ u / (z + P) * (z + P) - P * ℓ u := by ring
      rw [e, div_mul_cancel₀ _ hzP, sub_self]
    refine ⟨⟨fun v w hvw => ?_, fun g => ?_⟩, hzP⟩
    · have hval : (fun x : V × 𝕜 => (z • x.1 - A x.1, z * x.2 - P * (ℓ x.1 - x.2)))
          (v, P * ℓ v / (z + P)) =
          (fun x : V × 𝕜 => (z • x.1 - A x.1, z * x.2 - P * (ℓ x.1 - x.2)))
          (w, P * ℓ w / (z + P)) := by
        refine Prod.ext hvw ?_
        show z * (P * ℓ v / (z + P)) - P * (ℓ v - P * ℓ v / (z + P)) =
          z * (P * ℓ w / (z + P)) - P * (ℓ w - P * ℓ w / (z + P))
        rw [hk v, hk w]
      exact congrArg Prod.fst (hinj hval)
    · obtain ⟨x, hx⟩ := hsurj (g, 0)
      exact ⟨x.1, congrArg Prod.fst hx⟩
  · rintro ⟨⟨hinj, hsurj⟩, hzP⟩
    refine ⟨fun x y hxy => ?_, fun g => ?_⟩
    · have h1 : x.1 = y.1 := hinj (congrArg Prod.fst hxy)
      have h2 : z * x.2 - P * (ℓ x.1 - x.2) = z * y.2 - P * (ℓ y.1 - y.2) :=
        congrArg Prod.snd hxy
      rw [h1] at h2
      have h3 : (z + P) * (x.2 - y.2) = 0 := by linear_combination h2
      rcases mul_eq_zero.mp h3 with h | h
      · exact absurd h hzP
      · exact Prod.ext h1 (sub_eq_zero.mp h)
    · obtain ⟨R, hR⟩ := hsurj g.1
      refine ⟨(R, (g.2 + P * ℓ R) / (z + P)), Prod.ext hR ?_⟩
      show z * ((g.2 + P * ℓ R) / (z + P)) - P * (ℓ R - (g.2 + P * ℓ R) / (z + P)) = g.2
      have e : z * ((g.2 + P * ℓ R) / (z + P)) - P * (ℓ R - (g.2 + P * ℓ R) / (z + P)) =
          (g.2 + P * ℓ R) / (z + P) * (z + P) - P * ℓ R := by ring
      rw [e, div_mul_cancel₀ _ hzP]
      ring

/-! ### The artificial operator `𝒜 = 𝓛Q - aΠ` -/

/-- **`σ(𝒜) ⊆ σ(𝓛|_{ran Q}) ∪ {-a}`.** If `Π² = Π`, `𝓛Π = Π𝓛`, `z + a ≠ 0` and `z - 𝓛` is
bijective on `ker Π`, then `z - 𝒜` is bijective, `𝒜x = 𝓛(x - Πx) - aΠx`. -/
theorem artificial_bijective (L Pr : V →ₗ[𝕜] V) {a z : 𝕜} (hPr : ∀ x, Pr (Pr x) = Pr x)
    (hcomm : ∀ x, L (Pr x) = Pr (L x)) (hza : z + a ≠ 0)
    (hinj : ∀ y, Pr y = 0 → z • y - L y = 0 → y = 0)
    (hsurj : ∀ g, Pr g = 0 → ∃ y, Pr y = 0 ∧ z • y - L y = g) :
    Function.Bijective (fun x => z • x - (L (x - Pr x) - a • Pr x)) := by
  refine ⟨fun x x' h => ?_, fun g => ?_⟩
  · have h' : z • x - (L (x - Pr x) - a • Pr x) = z • x' - (L (x' - Pr x') - a • Pr x') := h
    set y := x - x' with hy_def
    have hy : z • y - (L (y - Pr y) - a • Pr y) = 0 := by
      calc z • y - (L (y - Pr y) - a • Pr y)
          = (z • x - (L (x - Pr x) - a • Pr x)) - (z • x' - (L (x' - Pr x') - a • Pr x')) := by
            rw [hy_def]
            simp only [map_sub, smul_sub]
            abel
        _ = 0 := by rw [h', sub_self]
    have h2 := congrArg Pr hy
    simp only [map_sub, map_smul, ← hcomm, hPr, sub_self, map_zero] at h2
    have h3 : (z + a) • Pr y = 0 := by
      calc (z + a) • Pr y = z • Pr y - (0 - a • Pr y) := by rw [add_smul]; abel
        _ = 0 := h2
    have hPy : Pr y = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact absurd h hza
      · exact h
    have h4 : z • y - L y = 0 := by
      rw [hPy, sub_zero, smul_zero, sub_zero] at hy
      exact hy
    exact sub_eq_zero.mp (hinj y hPy h4)
  · obtain ⟨y, hPy, hy⟩ := hsurj (g - Pr g) (by rw [map_sub, hPr, sub_self])
    refine ⟨y + (z + a)⁻¹ • Pr g, ?_⟩
    have hPx : Pr (y + (z + a)⁻¹ • Pr g) = (z + a)⁻¹ • Pr g := by
      rw [map_add, map_smul, hPy, hPr, zero_add]
    show z • (y + (z + a)⁻¹ • Pr g) -
      (L ((y + (z + a)⁻¹ • Pr g) - Pr (y + (z + a)⁻¹ • Pr g)) -
        a • Pr (y + (z + a)⁻¹ • Pr g)) = g
    rw [hPx, add_sub_cancel_right]
    have e1 : z • (y + (z + a)⁻¹ • Pr g) - (L y - a • ((z + a)⁻¹ • Pr g)) =
        (z • y - L y) + ((z + a) * (z + a)⁻¹) • Pr g := by
      rw [smul_add, smul_smul, smul_smul, add_mul]
      module
    rw [e1, hy, mul_inv_cancel₀ hza, one_smul, sub_add_cancel]

/-- **`-a ∈ σ(𝒜)`.** If `Πφ = φ`, then `𝒜φ = -aφ`. -/
theorem artificial_pole (L Pr : V →ₗ[𝕜] V) {a : 𝕜} {φ : V} (hφ : Pr φ = φ) :
    L (φ - Pr φ) - a • Pr φ = (-a) • φ := by
  rw [hφ, sub_self, map_zero, zero_sub, neg_smul]

/-- **`σ(𝓛|_{ran Q}) ⊆ σ(𝒜)`.** If `z - 𝒜` is bijective, `Π² = Π`, `𝓛Π = Π𝓛` and
`z + a ≠ 0`, then `z - 𝓛` is bijective on `ker Π`. -/
theorem artificial_restrict (L Pr : V →ₗ[𝕜] V) {a z : 𝕜} (hPr : ∀ x, Pr (Pr x) = Pr x)
    (hcomm : ∀ x, L (Pr x) = Pr (L x)) (hza : z + a ≠ 0)
    (hbij : Function.Bijective (fun x => z • x - (L (x - Pr x) - a • Pr x))) :
    (∀ y, Pr y = 0 → z • y - L y = 0 → y = 0) ∧
      (∀ g, Pr g = 0 → ∃ y, Pr y = 0 ∧ z • y - L y = g) := by
  refine ⟨fun y hPy hy => ?_, fun g hPg => ?_⟩
  · apply hbij.1
    show z • y - (L (y - Pr y) - a • Pr y) = z • 0 - (L (0 - Pr 0) - a • Pr 0)
    simp only [hPy, sub_zero, smul_zero, map_zero, sub_self]
    exact hy
  · obtain ⟨x, hx⟩ := hbij.2 g
    have hx' : z • x - (L (x - Pr x) - a • Pr x) = g := hx
    have h2 := congrArg Pr hx'
    simp only [map_sub, map_smul, ← hcomm, hPr, sub_self, hPg] at h2
    have h3 : (z + a) • Pr x = 0 := by
      calc (z + a) • Pr x = z • Pr x - (0 - a • Pr x) := by rw [add_smul]; abel
        _ = 0 := h2
    have hPx : Pr x = 0 := by
      rcases smul_eq_zero.mp h3 with h | h
      · exact absurd h hza
      · exact h
    refine ⟨x, hPx, ?_⟩
    rw [hPx, sub_zero, smul_zero, sub_zero] at hx'
    exact hx'

end Triangular

/-! ### The unstable projection -/

section Projection

variable {𝕜 : Type*} [Field 𝕜] {M : Type*} [AddCommGroup M] [Module 𝕜 M]

/-- **Left eigenrows vanish on other eigenvectors.** If `Ψ B = λΨ`, `Bv = μv` and `λ ≠ μ`, then
`Ψ(v) = 0`. -/
theorem rows_annihilate (B : M →ₗ[𝕜] M) (Ψ : M →ₗ[𝕜] 𝕜) {lam μ : 𝕜} {v : M}
    (hΨ : ∀ x, Ψ (B x) = lam * Ψ x) (hv : B v = μ • v) (hne : lam ≠ μ) : Ψ v = 0 := by
  have h := hΨ v
  rw [hv, map_smul, smul_eq_mul] at h
  have h2 : (lam - μ) * Ψ v = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (sub_eq_zero.mp h3) hne
  · exact h3

/-- **`P⁺ = ΣⱼΦⱼΨⱼ`.** With `ΨᵢΦⱼ = δᵢⱼ`, `BΦⱼ = λⱼΦⱼ` and `ΨⱼB = λⱼΨⱼ`: `ΨᵢP⁺ = Ψᵢ`,
`P⁺P⁺ = P⁺` and `BP⁺ = P⁺B`. -/
theorem unstable_projection {ι : Type*} [Fintype ι] [DecidableEq ι] (B : M →ₗ[𝕜] M)
    (Φ : ι → M) (Ψ : ι → M →ₗ[𝕜] 𝕜) (lam : ι → 𝕜)
    (hbi : ∀ i j, Ψ i (Φ j) = if i = j then 1 else 0) (hΦ : ∀ j, B (Φ j) = lam j • Φ j)
    (hΨ : ∀ j x, Ψ j (B x) = lam j * Ψ j x) (x : M) :
    (∀ i, Ψ i (∑ j, Ψ j x • Φ j) = Ψ i x) ∧
      ∑ i, Ψ i (∑ j, Ψ j x • Φ j) • Φ i = ∑ j, Ψ j x • Φ j ∧
      B (∑ j, Ψ j x • Φ j) = ∑ j, Ψ j (B x) • Φ j := by
  have h1 : ∀ i, Ψ i (∑ j, Ψ j x • Φ j) = Ψ i x := by
    intro i
    simp only [map_sum, map_smul, hbi, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  refine ⟨h1, ?_, ?_⟩
  · exact Finset.sum_congr rfl fun i _ => by rw [h1 i]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hΦ, hΨ, smul_smul, mul_comm]

/-- **Stable eigenvectors.** If `ΨⱼB = λⱼΨⱼ` for every unstable index and `Bv = μv` with `μ`
different from every `λⱼ`, then `P⁺v = ΣⱼΨⱼ(v)Φⱼ = 0`, so `v ∈ ran P⁻`. -/
theorem unstable_projection_kills {ι : Type*} [Fintype ι] (B : M →ₗ[𝕜] M) (Φ : ι → M)
    (Ψ : ι → M →ₗ[𝕜] 𝕜) (lam : ι → 𝕜) {μ : 𝕜} {v : M}
    (hΨ : ∀ j x, Ψ j (B x) = lam j * Ψ j x) (hv : B v = μ • v) (hne : ∀ j, lam j ≠ μ) :
    ∑ j, Ψ j v • Φ j = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [rows_annihilate B (Ψ j) (hΨ j) hv (hne j), zero_smul]

end Projection

/-! ### The eigenvectors and rows of `B` -/

section Frozen

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The conjugation.** With `T(W, k) = (W + kF, k)` and `ℓF = 1`,
`T(B(W, k)) = 𝔅(T(W, k))` for `𝔅(R, k) = (𝒜R, P(ℓR - k))`. -/
theorem frozen_conjugation (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) {F : V} {P : ℝ} (hF : ℓ F = 1)
    (W : V) (k : ℝ) :
    ((frozenB A ℓ F P (W, k)).1 + (frozenB A ℓ F P (W, k)).2 • F, (frozenB A ℓ F P (W, k)).2) =
      (A (W + k • F), P * (ℓ (W + k • F) - k)) := by
  refine Prod.ext ?_ ?_
  · show A (W + k • F) - (P * ℓ W) • F + (P * ℓ W) • F = A (W + k • F)
    abel
  · show P * ℓ W = P * (ℓ (W + k • F) - k)
    rw [map_add, map_smul, hF, smul_eq_mul, mul_one, add_sub_cancel_right]

/-- **The left eigenrows.** If `ψ𝒜 = λψ`, then `Ψ(W, k) = ψ(W + kF)` satisfies
`Ψ(B(W, k)) = λΨ(W, k)`. -/
theorem frozenB_left (A : V →ₗ[ℝ] V) (ℓ ψ : V →ₗ[ℝ] ℝ) (F : V) (P lam : ℝ)
    (hψ : ∀ v, ψ (A v) = lam * ψ v) (W : V) (k : ℝ) :
    ψ ((frozenB A ℓ F P (W, k)).1 + (frozenB A ℓ F P (W, k)).2 • F) = lam * ψ (W + k • F) := by
  show ψ (A (W + k • F) - (P * ℓ W) • F + (P * ℓ W) • F) = lam * ψ (W + k • F)
  rw [sub_add_cancel, hψ]

/-- **Biorthogonality.** `Ψᵢ(Φⱼ) = ψᵢ((φⱼ - kⱼF) + kⱼF) = ψᵢ(φⱼ)`. -/
theorem frozenB_biorth (ψ : V →ₗ[ℝ] ℝ) (φ F : V) (k : ℝ) :
    ψ ((φ - k • F) + k • F) = ψ φ := by
  rw [sub_add_cancel]

/-- **The eigenvalue `-P`.** If `ℓF = 1`, then `B(-F, 1) = -P(-F, 1)`. -/
theorem frozenB_neg_P (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) {F : V} (P : ℝ) (hF : ℓ F = 1) :
    frozenB A ℓ F P (-F, 1) = (-P) • (-F, (1 : ℝ)) := by
  refine Prod.ext ?_ ?_
  · show A (-F + (1 : ℝ) • F) - (P * ℓ (-F)) • F = (-P) • (-F)
    rw [one_smul, neg_add_cancel, map_zero, map_neg, hF]
    module
  · show P * ℓ (-F) = (-P) * 1
    rw [map_neg, hF]
    ring

/-- **The artificial eigenvalue `-a`.** If `𝒜φ = -aφ` and `P ≠ a`, then
`(φ - kF, k)` with `k = Pℓφ/(P - a)` is an eigenvector of `B` for `-a`. -/
theorem frozenB_artificial (A : V →ₗ[ℝ] V) (ℓ : V →ₗ[ℝ] ℝ) {F : V} (φ : V) {P a : ℝ}
    (hF : ℓ F = 1) (hPa : P - a ≠ 0) (hφ : A φ = (-a) • φ) :
    frozenB A ℓ F P (φ - (P * ℓ φ / (P - a)) • F, P * ℓ φ / (P - a)) =
      (-a) • (φ - (P * ℓ φ / (P - a)) • F, P * ℓ φ / (P - a)) := by
  rw [frozenB_eigen_iff]
  refine ⟨hφ, ?_⟩
  rw [map_sub, map_smul, hF, smul_eq_mul, mul_one, ← sub_eq_zero]
  have e : P * (ℓ φ - P * ℓ φ / (P - a)) - -a * (P * ℓ φ / (P - a)) =
      P * ℓ φ - P * ℓ φ / (P - a) * (P - a) := by ring
  rw [e, div_mul_cancel₀ _ hPa, sub_self]

/-- **The `k'` component.** For `kⱼ = Pℓφⱼ/(λⱼ + P)`: `P(ℓφⱼ - kⱼ) = λⱼkⱼ`. -/
theorem frozen_kprime {P lam ℓφ : ℝ} (h : lam + P ≠ 0) :
    P * (ℓφ - P * ℓφ / (lam + P)) = lam * (P * ℓφ / (lam + P)) := by
  rw [← sub_eq_zero]
  have e : P * (ℓφ - P * ℓφ / (lam + P)) - lam * (P * ℓφ / (lam + P)) =
      P * ℓφ - P * ℓφ / (lam + P) * (lam + P) := by ring
  rw [e, div_mul_cancel₀ _ h, sub_self]

end Frozen

end ThermoBlowup
