import ThermoBlowup.GramInverse

/-!
# The projected evolution and the row equations:
`fimiv7:projected`, `fimiv7:unstableODE`, `uc8:centralODE`

The central projection at parameter `t` is `Π(t)x = Σᵢψᵢ(t)(x)φᵢ(t)` with biorthogonal columns
and rows `ψᵢ(t)(φⱼ(t)) = δᵢⱼ`, and `Q(t) = I - Π(t)`. Along the chart the columns and rows move
with velocity `e` times their physical derivatives: `φᵢ' = eφ̇ᵢ`, `ψᵢ' = eψ̇ᵢ`.

* `biorth_deriv`: `eψ̇ᵢ(φⱼ) = -eψᵢ(φ̇ⱼ)`.
* `projected_raw`, `projected_identity`, `projected_R_deriv` (equation `fimiv7:Req`): for
  `R(t) = Q(t)U(t)` and `U' = 𝓛U + εU + 𝒢`, with `Q𝓛 = 𝓛Q`,
  `R' = 𝓛R + εR + Q𝒢 - eΣᵢψ̇ᵢ(R)φᵢ - eΣᵢqᵢQφ̇ᵢ`, `qᵢ = ψᵢ(U)`.
* `filter_eq_W` (equation `fimiv7:keq`): `P(ℓR - k) = PℓW` for `W = R - kF_a`, `ℓF_a = 1`.
* `projected_divided`, `projected_kbar` (equation `fimiv7:divided`): with `J' = εJ`,
  `(R/J)' = 𝓛(R/J) + X/J` when `R' = 𝓛R + εR + X`, and `(k/J)' = k'/J - ε(k/J)`;
  `artificial_on_range`: `𝒜R̄ = 𝓛R̄` when `ΠR̄ = 0`.
* `row_artificial`, `zeta_ode`, `rowderivative_family`, `split_identity`
  (Proposition `fimiv7:unstableODE`): `ψⱼ𝒜 = λⱼψⱼ` for a row annihilating the central columns;
  `ζⱼ' = λⱼζⱼ + ψⱼ(H) + eψ̇ⱼ(R̄)`; `ψ̇ⱼ(R̄) = -γⱼζⱼ + ψⱼ(𝓛̇SⱼR̄)` for a `C¹` family of
  eigenrows and columns, `γⱼ = ψⱼ(φ̇ⱼ)`; and `x = (x - Σⱼζⱼ(x)Φⱼ) + Σⱼζⱼ(x)Φⱼ`.
* `centralODE_full`, `centralODE_bounds` (Lemma `uc8:centralODE`):
  `qᵢ' = (λᵢ + ε)qᵢ + ψᵢ(𝒢_U) + e[Σᵢ'qᵢ'ψ̇ᵢ(φᵢ') + ψ̇ᵢ(R)]`, `|ψ̇ᵢ(φᵢ')| ≤ ‖ψ̇ᵢ‖‖φᵢ'‖`,
  `|ψ̇ᵢ(R)| ≤ ‖ψ̇ᵢ‖‖R‖`.

> **Lemma `fimiv7:projected`.** `R' = (𝓛_β + ε)R + Q𝒢_U - eΣᵢφᵢψ̇ᵢ(R) - eΣᵢqᵢMᵢ`,
> `k' = P(ℓR - k) = PℓW`; with `J' = εJ`, `R̄ = R/J`, `k̄ = k/J`:
> `R̄' = 𝒜R̄ + H`, `k̄' = PℓW̄ - εk̄`, `𝒜 = 𝓛Q - aΠ`.

> **Proposition `fimiv7:unstableODE`.** `ζⱼ' = λⱼζⱼ + ψⱼ(H) + eψ̇ⱼ(R̄)`,
> `ψ̇ⱼ(R̄) = -γⱼζⱼ + ψⱼ(𝓛̇SⱼR̄)`, and `(W̄, k̄)(s) = e^{B_s(s-s₀)}P_s⁻(W̄, k̄)(s₀) +
> ∫_{s₀}^s e^{B_s(s-t)}P_s⁻𝔉_s(t)dt + Σⱼζⱼ(s)Φⱼ`.

> **Lemma `uc8:centralODE`.** `qᵢ' = (λᵢ + ε)qᵢ + 𝔉ᵢ`,
> `𝔉ᵢ = ψᵢ(𝒢_U) + e[Σᵢ'qᵢ'ψ̇ᵢ(φᵢ') + ψ̇ᵢ(R)]`; `ψ̇_amp(φ_amp) = -γ_amp`, … ,
> `|ψ̇ᵢ(R)| ≤ N(a)‖R‖_{X²}`.
-/

namespace ThermoBlowup

open Finset

section Projected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

omit [Fintype ι] in
/-- **Lemma `fimiv7:projected`, the moving biorthogonality.** If `ψᵢ(t)(φⱼ(t)) = δᵢⱼ` and the
columns and rows move with velocities `eφ̇ⱼ`, `eψ̇ᵢ`, then `eψ̇ᵢ(φⱼ) = -eψᵢ(φ̇ⱼ)`. -/
theorem biorth_deriv {φ : ι → ℝ → E} {φd : ι → E} {ψ : ι → ℝ → E →L[ℝ] ℝ}
    {ψd : ι → E →L[ℝ] ℝ} {e s : ℝ} (hφ : ∀ i, HasDerivAt (φ i) (e • φd i) s)
    (hψ : ∀ i, HasDerivAt (ψ i) (e • ψd i) s)
    (hbi : ∀ t i j, ψ i t (φ j t) = if i = j then 1 else 0) (i j : ι) :
    e * ψd i (φ j s) = -(e * ψ i s (φd j)) := by
  have h := (hψ i).clm_apply (hφ j)
  have h0 : HasDerivAt (fun t => ψ i t (φ j t)) 0 s := by
    have hf : (fun t => ψ i t (φ j t)) = fun _ => (if i = j then (1 : ℝ) else 0) :=
      funext fun t => hbi t i j
    rw [hf]
    exact hasDerivAt_const _ _
  have h1 := h.unique h0
  simp only [smul_apply, map_smul, smul_eq_mul] at h1
  linarith

omit [DecidableEq ι] in
/-- **Lemma `fimiv7:projected`, the raw derivative.** For `R(t) = U(t) - Σᵢψᵢ(t)(U(t))φᵢ(t)`,
`R' = QU' - eΣᵢψ̇ᵢ(U)φᵢ - eΣᵢψᵢ(U)φ̇ᵢ`. -/
theorem projected_raw {U : ℝ → E} {U' : E} {e s : ℝ} {φ : ι → ℝ → E} {φd : ι → E}
    {ψ : ι → ℝ → E →L[ℝ] ℝ} {ψd : ι → E →L[ℝ] ℝ}
    (hφ : ∀ i, HasDerivAt (φ i) (e • φd i) s) (hψ : ∀ i, HasDerivAt (ψ i) (e • ψd i) s)
    (hU : HasDerivAt U U' s) :
    HasDerivAt (fun t => U t - ∑ i, ψ i t (U t) • φ i t)
      (U' - ∑ i, ψ i s U' • φ i s - e • ∑ i, ψd i (U s) • φ i s
        - e • ∑ i, ψ i s (U s) • φd i) s := by
  have h := hU.sub (HasDerivAt.fun_sum (u := Finset.univ)
    fun i _ => ((hψ i).clm_apply hU).smul (hφ i))
  convert h using 1
  rw [sub_sub, sub_sub, sub_right_inj, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_apply, smul_eq_mul, add_smul, smul_smul]
  module

omit [DecidableEq ι] in
/-- **Lemma `fimiv7:projected`, the identity.** With `eψ̇ᵢ(φⱼ) = -eψᵢ(φ̇ⱼ)`,
`U' = 𝓛U + εU + 𝒢` and `Q𝓛 = 𝓛Q`, the raw derivative equals
`𝓛R + εR + Q𝒢 - eΣᵢψ̇ᵢ(R)φᵢ - eΣᵢqᵢQφ̇ᵢ`. -/
theorem projected_identity {U' G Us : E} {L : E →L[ℝ] E} {ε e : ℝ} {φs φd : ι → E}
    {ψs ψd : ι → E →L[ℝ] ℝ} (hbd : ∀ i j, e * ψd i (φs j) = -(e * ψs i (φd j)))
    (hU' : U' = L Us + ε • Us + G)
    (hQL : ∀ x, L x - ∑ i, ψs i (L x) • φs i = L (x - ∑ i, ψs i x • φs i)) :
    U' - ∑ i, ψs i U' • φs i - e • ∑ i, ψd i Us • φs i - e • ∑ i, ψs i Us • φd i =
      L (Us - ∑ i, ψs i Us • φs i) + ε • (Us - ∑ i, ψs i Us • φs i)
        + (G - ∑ i, ψs i G • φs i)
        - e • ∑ i, ψd i (Us - ∑ j, ψs j Us • φs j) • φs i
        - e • ∑ i, ψs i Us • (φd i - ∑ j, ψs j (φd i) • φs j) := by
  have e1 : ∑ i, ψs i (L Us + ε • Us + G) • φs i =
      ∑ i, ψs i (L Us) • φs i + ε • ∑ i, ψs i Us • φs i + ∑ i, ψs i G • φs i := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add, map_add, map_smul, smul_eq_mul, add_smul, add_smul, smul_smul]
  have hQU : U' - ∑ i, ψs i U' • φs i =
      L (Us - ∑ i, ψs i Us • φs i) + ε • (Us - ∑ i, ψs i Us • φs i)
        + (G - ∑ i, ψs i G • φs i) := by
    rw [hU', e1, ← hQL]
    module
  have k1 : ∑ i, ψd i (Us - ∑ j, ψs j Us • φs j) • φs i =
      ∑ i, ψd i Us • φs i - ∑ i, ∑ j, (ψs j Us * ψd i (φs j)) • φs i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sub, map_sum, sub_smul, Finset.sum_smul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  have k2 : e • ∑ i, ∑ j, (ψs j Us * ψd i (φs j)) • φs i =
      -(e • ∑ j, ψs j Us • ∑ i, ψs i (φd j) • φs i) := by
    simp only [Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    linear_combination ψs j Us * hbd i j
  have k3 : ∑ i, ψs i Us • (φd i - ∑ j, ψs j (φd i) • φs j) =
      ∑ i, ψs i Us • φd i - ∑ i, ψs i Us • ∑ j, ψs j (φd i) • φs j := by
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub]
  rw [hQU, k1, k3, smul_sub, smul_sub, k2]
  module

/-- **Lemma `fimiv7:projected`, equation `fimiv7:Req`.** Along `U' = 𝓛U + εU + 𝒢` with moving
biorthogonal columns and rows and `Q𝓛 = 𝓛Q` at `s`, `R = QU` satisfies
`R' = 𝓛R + εR + Q𝒢 - eΣᵢψ̇ᵢ(R)φᵢ - eΣᵢqᵢQφ̇ᵢ`. -/
theorem projected_R_deriv {U : ℝ → E} {L : E →L[ℝ] E} {G : E} {ε e s : ℝ}
    {φ : ι → ℝ → E} {φd : ι → E} {ψ : ι → ℝ → E →L[ℝ] ℝ} {ψd : ι → E →L[ℝ] ℝ}
    (hφ : ∀ i, HasDerivAt (φ i) (e • φd i) s) (hψ : ∀ i, HasDerivAt (ψ i) (e • ψd i) s)
    (hbi : ∀ t i j, ψ i t (φ j t) = if i = j then 1 else 0)
    (hU : HasDerivAt U (L (U s) + ε • U s + G) s)
    (hQL : ∀ x, L x - ∑ i, ψ i s (L x) • φ i s = L (x - ∑ i, ψ i s x • φ i s)) :
    HasDerivAt (fun t => U t - ∑ i, ψ i t (U t) • φ i t)
      (L (U s - ∑ i, ψ i s (U s) • φ i s) + ε • (U s - ∑ i, ψ i s (U s) • φ i s)
        + (G - ∑ i, ψ i s G • φ i s)
        - e • ∑ i, ψd i (U s - ∑ j, ψ j s (U s) • φ j s) • φ i s
        - e • ∑ i, ψ i s (U s) • (φd i - ∑ j, ψ j s (φd i) • φ j s)) s :=
  (projected_raw hφ hψ hU).congr_deriv
    (projected_identity (biorth_deriv hφ hψ hbi) rfl hQL)

omit [DecidableEq ι] in
/-- **`ψⱼ𝒜 = λⱼψⱼ`.** If `ψ𝓛 = λψ` and `ψ` annihilates the central columns, then
`ψ(𝓛(x - Πx) - aΠx) = λψ(x)`. -/
theorem row_artificial (ψ : E →L[ℝ] ℝ) (L : E →L[ℝ] E) {lam a : ℝ} (φs : ι → E)
    (ψs : ι → E →L[ℝ] ℝ) (hψ : ∀ x, ψ (L x) = lam * ψ x) (hann : ∀ i, ψ (φs i) = 0)
    (x : E) :
    ψ (L (x - ∑ i, ψs i x • φs i) - a • ∑ i, ψs i x • φs i) = lam * ψ x := by
  have h0 : ψ (∑ i, ψs i x • φs i) = 0 := by
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hann i, smul_zero]
  rw [map_sub, hψ, map_sub, map_smul, h0, smul_zero]
  ring

end Projected

/-- **Lemma `fimiv7:projected`, equation `fimiv7:keq`.** For `W = R - kF_a` with `ℓF_a = 1`,
`P(ℓR - k) = PℓW`. -/
theorem filter_eq_W {V : Type*} [AddCommGroup V] [Module ℝ V] (ℓ : V →ₗ[ℝ] ℝ) {R F : V}
    {k P : ℝ} (hF : ℓ F = 1) : P * (ℓ R - k) = P * ℓ (R - k • F) := by
  rw [map_sub, map_smul, hF, smul_eq_mul, mul_one]

/-- **Lemma `fimiv7:projected`, the division by `J`.** If `R' = 𝓛R + εR + X` and `J' = εJ`
with `J ≠ 0`, then `(R/J)' = 𝓛(R/J) + X/J`. -/
theorem projected_divided {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ → E}
    {J : ℝ → ℝ} {L : E →L[ℝ] E} {X : E} {ε s : ℝ}
    (hR : HasDerivAt R (L (R s) + ε • R s + X) s) (hJ : HasDerivAt J (ε * J s) s)
    (hJ0 : J s ≠ 0) :
    HasDerivAt (fun t => (J t)⁻¹ • R t) (L ((J s)⁻¹ • R s) + (J s)⁻¹ • X) s := by
  have h2 := (hJ.inv hJ0).smul hR
  convert h2 using 1
  have hc : -(ε * J s) / J s ^ 2 = -(ε * (J s)⁻¹) := by
    field_simp
  rw [map_smul, hc]
  module

/-- **Lemma `fimiv7:projected`, the divided filter.** If `J' = εJ`, `J ≠ 0`, then
`(k/J)' = k'/J - ε(k/J)`; with `k' = PℓW` this is `k̄' = PℓW̄ - εk̄`. -/
theorem projected_kbar {k J : ℝ → ℝ} {k' ε s : ℝ} (hk : HasDerivAt k k' s)
    (hJ : HasDerivAt J (ε * J s) s) (hJ0 : J s ≠ 0) :
    HasDerivAt (fun t => k t / J t) (k' / J s - ε * (k s / J s)) s := by
  convert hk.div hJ hJ0 using 1
  field_simp

/-- **Lemma `fimiv7:projected`, `𝒜R̄ = 𝓛R̄`.** If `ΠR̄ = 0` then `𝓛(R̄ - ΠR̄) - aΠR̄ = 𝓛R̄`. -/
theorem artificial_on_range {V : Type*} [AddCommGroup V] [Module ℝ V] (L Pr : V →ₗ[ℝ] V)
    {a : ℝ} {R : V} (hR : Pr R = 0) : L (R - Pr R) - a • Pr R = L R := by
  rw [hR, sub_zero, smul_zero, sub_zero]

/-! ### `fimiv7:unstableODE` -/

section Unstable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Proposition `fimiv7:unstableODE`, equation `fimiv7:zetaODE`.** If `ψ' = eψ̇`,
`R̄' = 𝒜R̄ + H` and `ψ𝒜 = λψ` at `s`, then `(ψ(R̄))' = λψ(R̄) + ψ(H) + eψ̇(R̄)`. -/
theorem zeta_ode {ψ : ℝ → E →L[ℝ] ℝ} {ψd : E →L[ℝ] ℝ} {R : ℝ → E} {A : E →L[ℝ] E} {H : E}
    {lam e s : ℝ} (hψ : HasDerivAt ψ (e • ψd) s) (hR : HasDerivAt R (A (R s) + H) s)
    (heig : ∀ v, ψ s (A v) = lam * ψ s v) :
    HasDerivAt (fun t => ψ t (R t)) (lam * ψ s (R s) + ψ s H + e * ψd (R s)) s := by
  refine (hψ.clm_apply hR).congr_deriv ?_
  rw [smul_apply, smul_eq_mul, map_add, heig]
  ring

/-- **Proposition `fimiv7:unstableODE`, equation `fimiv7:rowderivative`.** For a `C¹` family of
eigenrows `ψ(b)𝓛(b) = λ(b)ψ(b)` and columns with `ψ(b)φ(b) = 1`, and the reduced resolvent at
`b` (`(𝓛 - λ)SR = -(R - ψ(R)φ)`, `ψ(SR) = 0`): `ψ̇(R) = -γψ(R) + ψ(𝓛̇SR)` with `γ = ψ(φ̇)`. -/
theorem rowderivative_family {ψ : ℝ → E →L[ℝ] ℝ} {ψd : E →L[ℝ] ℝ} {φ : ℝ → E} {φd : E}
    {L : ℝ → E →L[ℝ] E} {Ld : E →L[ℝ] E} {lam : ℝ → ℝ} {lamd b : ℝ} {S : E →L[ℝ] E} {R : E}
    (hψ : HasDerivAt ψ ψd b) (hφ : HasDerivAt φ φd b) (hL : HasDerivAt L Ld b)
    (hlam : HasDerivAt lam lamd b) (heig : ∀ t v, ψ t (L t v) = lam t * ψ t v)
    (hnorm : ∀ t, ψ t (φ t) = 1)
    (hS : L b (S R) - lam b • S R = -(R - ψ b R • φ b)) (hSψ : ψ b (S R) = 0) :
    ψd R = -(ψ b φd) * ψ b R + ψ b (Ld (S R)) :=
  row_derivative_formula (fun v => row_eigen_deriv v hψ hL hlam (fun t => heig t v)) hS hSψ
    (row_dot_column hψ hφ hnorm)

/-- **Proposition `fimiv7:unstableODE`, equation `fimiv7:split`.** With the coordinates
`ζⱼ = Ψⱼ(x)` and `P⁺x = Σⱼζⱼ(x)Φⱼ`: `x = P⁻x + Σⱼζⱼ(x)Φⱼ`, `P⁻ = I - P⁺`. -/
theorem split_identity {M : Type*} [AddCommGroup M] [Module ℝ M] {ι : Type*} [Fintype ι]
    (Φ : ι → M) (Ψ : ι → M →ₗ[ℝ] ℝ) (x : M) :
    x = (x - ∑ j, Ψ j x • Φ j) + ∑ j, Ψ j x • Φ j := by
  abel

/-! ### `uc8:centralODE` -/

/-- **Lemma `uc8:centralODE`, equation `uc8:qODE`.** Along `U' = 𝓛U + εU + 𝒢_U` with
`ψ' = eψ̇`, `ψ𝓛 = λψ` and `U = Σᵢ'qᵢ'φᵢ' + R` at `s`:
`(ψ(U))' = (λ + ε)ψ(U) + ψ(𝒢_U) + e[Σᵢ'qᵢ'ψ̇(φᵢ') + ψ̇(R)]`. -/
theorem centralODE_full {ι : Type*} [Fintype ι] {ψ : ℝ → E →L[ℝ] ℝ} {ψd : E →L[ℝ] ℝ}
    {U : ℝ → E} {L : E →L[ℝ] E} {G : E} {lam ε e s : ℝ} {φs : ι → E} {q : ι → ℝ} {R : E}
    (hψ : HasDerivAt ψ (e • ψd) s) (hU : HasDerivAt U (L (U s) + ε • U s + G) s)
    (heig : ∀ v, ψ s (L v) = lam * ψ s v) (hdecomp : U s = ∑ i, q i • φs i + R) :
    HasDerivAt (fun t => ψ t (U t))
      ((lam + ε) * ψ s (U s) + (ψ s G + e * (∑ i, q i * ψd (φs i) + ψd R))) s := by
  refine (row_ode hψ hU heig).congr_deriv ?_
  rw [smul_apply, smul_eq_mul, hdecomp]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  ring

/-- **Lemma `uc8:centralODE`, the bounds.** `|ψ̇(φ)| ≤ NM` and `|ψ̇(R)| ≤ N‖R‖` for
`‖ψ̇‖ ≤ N`, `‖φ‖ ≤ M`. -/
theorem centralODE_bounds (ψd : E →L[ℝ] ℝ) (φ R : E) {N M : ℝ} (hψ : ‖ψd‖ ≤ N)
    (hφ : ‖φ‖ ≤ M) : |ψd φ| ≤ N * M ∧ |ψd R| ≤ N * ‖R‖ := by
  have hN : 0 ≤ N := le_trans (norm_nonneg _) hψ
  refine ⟨?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    calc ‖ψd φ‖ ≤ ‖ψd‖ * ‖φ‖ := ψd.le_opNorm φ
      _ ≤ N * M := mul_le_mul hψ hφ (norm_nonneg _) hN
  · rw [← Real.norm_eq_abs]
    calc ‖ψd R‖ ≤ ‖ψd‖ * ‖R‖ := ψd.le_opNorm R
      _ ≤ N * ‖R‖ := mul_le_mul_of_nonneg_right hψ (norm_nonneg _)

end Unstable

end ThermoBlowup
