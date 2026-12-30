import ThermoBlowup.CoefficientBarriers

/-!
# The resolvent of the artificial operator: `uc8:Sj`

The artificial operator is `𝒜 = 𝓛Q - aΠ` with `Q = I - Π`, where `Π` is the central projection
(`Π² = Π`, `𝓛Π = Π𝓛`). Proposition `uc8:Sj` rests on the exact formula
`(z - 𝒜)⁻¹ = (z - 𝓛)⁻¹Q + Π/(z + a)` and on its consequence
`S_j^𝒜 = S_jQ + Π/(λ_j + a)` for the reduced resolvents at a frame root `λ_j`.

The operators are elements of an algebra `R` over a field `𝕜` (bounded operators, or resolvents
of unbounded ones), and `(z - 𝓛)⁻¹` is any two-sided inverse of `z - 𝓛` in `R`.

* `resolvent_comm_proj`: the resolvent commutes with `Π`.
* `artificial_resolvent`: `z - 𝒜` has the two-sided inverse `(z - 𝓛)⁻¹Q + Π/(z + a)` for
  `z ≠ -a`.
* `artificial_reduced`: if `Π_jQ = Π_j`, then
  `(z - 𝒜)⁻¹ - uΠ_j = ((z - 𝓛)⁻¹ - uΠ_j)Q + Π/(z + a)` for every scalar `u`.
* `artificial_reduced_limit`: in a normed algebra, if `(z - 𝓛)⁻¹ - Π_j/(z - λ_j) → S_j` as
  `z → λ_j`, then `(z - 𝒜)⁻¹ - Π_j/(z - λ_j) → S_jQ + Π/(λ_j + a)`, i.e.
  `S_j^𝒜 = S_jQ + Π/(λ_j + a)`; in particular `S_j^𝒜R = S_jR` for `R ∈ ran Q` when `ΠR = 0`.

> **Proposition `uc8:Sj`.** For `j ∈ {1, 2}` let `S_j = (λ_j - 𝓛)⁻¹(I - Π_j)` and
> `S_j^𝒜 = lim_{z→λ_j}[(z - 𝒜)⁻¹ - Π_j/(z - λ_j)]`. Then `S_j^𝒜 = S_jQ + Π/(λ_j + a)`, in
> particular `S_j^𝒜R = S_jR` for `R ∈ ran Q`, and [bounds].
> *Proof.* `(z - 𝒜)⁻¹ = (z - 𝓛)⁻¹Q + Π/(z + a)` and `Π_jΠ = 0` give the relation with `S_j`. …
-/

namespace ThermoBlowup

open Filter Topology

section Algebraic

variable {𝕜 : Type*} [Field 𝕜] {R : Type*} [Ring R] [Algebra 𝕜 R]

/-- A resolvent of `𝓛` commutes with every projection that commutes with `𝓛`. -/
theorem resolvent_comm_proj {L Pr Rz : R} {z : 𝕜} (hcomm : L * Pr = Pr * L)
    (hR1 : (algebraMap 𝕜 R z - L) * Rz = 1) (hR2 : Rz * (algebraMap 𝕜 R z - L) = 1) :
    Rz * Pr = Pr * Rz := by
  have hc : Pr * (algebraMap 𝕜 R z - L) = (algebraMap 𝕜 R z - L) * Pr := by
    rw [mul_sub, sub_mul, hcomm, Algebra.commutes]
  calc Rz * Pr = Rz * Pr * ((algebraMap 𝕜 R z - L) * Rz) := by rw [hR1, mul_one]
    _ = Rz * (Pr * (algebraMap 𝕜 R z - L)) * Rz := by simp only [mul_assoc]
    _ = Rz * ((algebraMap 𝕜 R z - L) * Pr) * Rz := by rw [hc]
    _ = (Rz * (algebraMap 𝕜 R z - L)) * Pr * Rz := by simp only [mul_assoc]
    _ = Pr * Rz := by rw [hR2, one_mul]

/-- **Proposition `uc8:Sj`, the resolvent of `𝒜 = 𝓛Q - aΠ`.** If `Π² = Π`, `𝓛Π = Π𝓛`,
`(z - 𝓛)R_z = R_z(z - 𝓛) = 1` and `z + a ≠ 0`, then `R_zQ + Π/(z + a)` is a two-sided inverse
of `z - 𝒜`, `Q = 1 - Π`. -/
theorem artificial_resolvent {L Pr Rz : R} {z a : 𝕜} (hPr : Pr * Pr = Pr)
    (hcomm : L * Pr = Pr * L)
    (hR1 : (algebraMap 𝕜 R z - L) * Rz = 1) (hR2 : Rz * (algebraMap 𝕜 R z - L) = 1)
    (hza : z + a ≠ 0) :
    (algebraMap 𝕜 R z - (L * (1 - Pr) - algebraMap 𝕜 R a * Pr)) *
        (Rz * (1 - Pr) + algebraMap 𝕜 R (z + a)⁻¹ * Pr) = 1 ∧
      (Rz * (1 - Pr) + algebraMap 𝕜 R (z + a)⁻¹ * Pr) *
        (algebraMap 𝕜 R z - (L * (1 - Pr) - algebraMap 𝕜 R a * Pr)) = 1 := by
  have hRP := resolvent_comm_proj hcomm hR1 hR2
  have hc : Pr * (algebraMap 𝕜 R z - L) = (algebraMap 𝕜 R z - L) * Pr := by
    rw [mul_sub, sub_mul, hcomm, Algebra.commutes]
  have hw : algebraMap 𝕜 R (z + a)⁻¹ * algebraMap 𝕜 R (z + a) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hza, map_one]
  have hw' : algebraMap 𝕜 R (z + a) * algebraMap 𝕜 R (z + a)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hza, map_one]
  have hsplit : algebraMap 𝕜 R z - (L * (1 - Pr) - algebraMap 𝕜 R a * Pr) =
      (algebraMap 𝕜 R z - L) * (1 - Pr) + algebraMap 𝕜 R (z + a) * Pr := by
    rw [map_add]
    noncomm_ring
  have hQP : (1 - Pr) * Pr = 0 := by rw [sub_mul, one_mul, hPr, sub_self]
  have hPQ : Pr * (1 - Pr) = 0 := by rw [mul_sub, mul_one, hPr, sub_self]
  have hQQ : (1 - Pr) * (1 - Pr) = 1 - Pr := by rw [sub_mul, one_mul, hPQ, sub_zero]
  have hQR : (1 - Pr) * Rz = Rz * (1 - Pr) := by
    rw [sub_mul, mul_sub, one_mul, mul_one, hRP]
  have hQL : (1 - Pr) * (algebraMap 𝕜 R z - L) = (algebraMap 𝕜 R z - L) * (1 - Pr) := by
    rw [sub_mul, one_mul, hc, mul_sub, mul_one]
  have hwc : ∀ (c : 𝕜) (x : R), algebraMap 𝕜 R c * x = x * algebraMap 𝕜 R c :=
    fun c x => Algebra.commutes c x
  rw [hsplit]
  constructor
  · simp only [mul_add, add_mul]
    have e1 : (algebraMap 𝕜 R z - L) * (1 - Pr) * (Rz * (1 - Pr)) = 1 - Pr := by
      calc (algebraMap 𝕜 R z - L) * (1 - Pr) * (Rz * (1 - Pr))
          = (algebraMap 𝕜 R z - L) * ((1 - Pr) * Rz) * (1 - Pr) := by simp only [mul_assoc]
        _ = (algebraMap 𝕜 R z - L) * (Rz * (1 - Pr)) * (1 - Pr) := by rw [hQR]
        _ = ((algebraMap 𝕜 R z - L) * Rz) * ((1 - Pr) * (1 - Pr)) := by simp only [mul_assoc]
        _ = 1 - Pr := by rw [hR1, one_mul, hQQ]
    have e2 : (algebraMap 𝕜 R z - L) * (1 - Pr) * (algebraMap 𝕜 R (z + a)⁻¹ * Pr) = 0 := by
      calc (algebraMap 𝕜 R z - L) * (1 - Pr) * (algebraMap 𝕜 R (z + a)⁻¹ * Pr)
          = (algebraMap 𝕜 R z - L) * ((1 - Pr) * algebraMap 𝕜 R (z + a)⁻¹) * Pr := by
            simp only [mul_assoc]
        _ = (algebraMap 𝕜 R z - L) * (algebraMap 𝕜 R (z + a)⁻¹ * (1 - Pr)) * Pr := by
            rw [hwc]
        _ = (algebraMap 𝕜 R z - L) * algebraMap 𝕜 R (z + a)⁻¹ * ((1 - Pr) * Pr) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hQP, mul_zero]
    have e3 : algebraMap 𝕜 R (z + a) * Pr * (Rz * (1 - Pr)) = 0 := by
      calc algebraMap 𝕜 R (z + a) * Pr * (Rz * (1 - Pr))
          = algebraMap 𝕜 R (z + a) * (Pr * Rz) * (1 - Pr) := by simp only [mul_assoc]
        _ = algebraMap 𝕜 R (z + a) * (Rz * Pr) * (1 - Pr) := by rw [hRP]
        _ = algebraMap 𝕜 R (z + a) * Rz * (Pr * (1 - Pr)) := by simp only [mul_assoc]
        _ = 0 := by rw [hPQ, mul_zero]
    have e4 : algebraMap 𝕜 R (z + a) * Pr * (algebraMap 𝕜 R (z + a)⁻¹ * Pr) = Pr := by
      calc algebraMap 𝕜 R (z + a) * Pr * (algebraMap 𝕜 R (z + a)⁻¹ * Pr)
          = algebraMap 𝕜 R (z + a) * (Pr * algebraMap 𝕜 R (z + a)⁻¹) * Pr := by
            simp only [mul_assoc]
        _ = algebraMap 𝕜 R (z + a) * (algebraMap 𝕜 R (z + a)⁻¹ * Pr) * Pr := by
            rw [← hwc]
        _ = (algebraMap 𝕜 R (z + a) * algebraMap 𝕜 R (z + a)⁻¹) * (Pr * Pr) := by
            simp only [mul_assoc]
        _ = Pr := by rw [hw', one_mul, hPr]
    rw [e1, e2, e3, e4, add_zero, zero_add, sub_add_cancel]
  · simp only [mul_add, add_mul]
    have e1 : Rz * (1 - Pr) * ((algebraMap 𝕜 R z - L) * (1 - Pr)) = 1 - Pr := by
      calc Rz * (1 - Pr) * ((algebraMap 𝕜 R z - L) * (1 - Pr))
          = Rz * ((1 - Pr) * (algebraMap 𝕜 R z - L)) * (1 - Pr) := by simp only [mul_assoc]
        _ = Rz * ((algebraMap 𝕜 R z - L) * (1 - Pr)) * (1 - Pr) := by rw [hQL]
        _ = (Rz * (algebraMap 𝕜 R z - L)) * ((1 - Pr) * (1 - Pr)) := by simp only [mul_assoc]
        _ = 1 - Pr := by rw [hR2, one_mul, hQQ]
    have e2 : Rz * (1 - Pr) * (algebraMap 𝕜 R (z + a) * Pr) = 0 := by
      calc Rz * (1 - Pr) * (algebraMap 𝕜 R (z + a) * Pr)
          = Rz * ((1 - Pr) * algebraMap 𝕜 R (z + a)) * Pr := by simp only [mul_assoc]
        _ = Rz * (algebraMap 𝕜 R (z + a) * (1 - Pr)) * Pr := by rw [hwc]
        _ = Rz * algebraMap 𝕜 R (z + a) * ((1 - Pr) * Pr) := by simp only [mul_assoc]
        _ = 0 := by rw [hQP, mul_zero]
    have e3 : algebraMap 𝕜 R (z + a)⁻¹ * Pr * ((algebraMap 𝕜 R z - L) * (1 - Pr)) = 0 := by
      calc algebraMap 𝕜 R (z + a)⁻¹ * Pr * ((algebraMap 𝕜 R z - L) * (1 - Pr))
          = algebraMap 𝕜 R (z + a)⁻¹ * (Pr * (algebraMap 𝕜 R z - L)) * (1 - Pr) := by
            simp only [mul_assoc]
        _ = algebraMap 𝕜 R (z + a)⁻¹ * ((algebraMap 𝕜 R z - L) * Pr) * (1 - Pr) := by
            rw [hc]
        _ = algebraMap 𝕜 R (z + a)⁻¹ * (algebraMap 𝕜 R z - L) * (Pr * (1 - Pr)) := by
            simp only [mul_assoc]
        _ = 0 := by rw [hPQ, mul_zero]
    have e4 : algebraMap 𝕜 R (z + a)⁻¹ * Pr * (algebraMap 𝕜 R (z + a) * Pr) = Pr := by
      calc algebraMap 𝕜 R (z + a)⁻¹ * Pr * (algebraMap 𝕜 R (z + a) * Pr)
          = algebraMap 𝕜 R (z + a)⁻¹ * (Pr * algebraMap 𝕜 R (z + a)) * Pr := by
            simp only [mul_assoc]
        _ = algebraMap 𝕜 R (z + a)⁻¹ * (algebraMap 𝕜 R (z + a) * Pr) * Pr := by rw [← hwc]
        _ = (algebraMap 𝕜 R (z + a)⁻¹ * algebraMap 𝕜 R (z + a)) * (Pr * Pr) := by
            simp only [mul_assoc]
        _ = Pr := by rw [hw, one_mul, hPr]
    rw [e1, e2, e3, e4, add_zero, zero_add, sub_add_cancel]

/-- **Proposition `uc8:Sj`, the reduced resolvents.** If `Π_jQ = Π_j` (i.e. `Π_jΠ = 0`), then
for every scalar `u`, `(R_zQ + Π/(z + a)) - uΠ_j = (R_z - uΠ_j)Q + Π/(z + a)`. -/
theorem artificial_reduced {Pr Pj Rz : R} {z a u : 𝕜} (hPj : Pj * (1 - Pr) = Pj) :
    Rz * (1 - Pr) + algebraMap 𝕜 R (z + a)⁻¹ * Pr - algebraMap 𝕜 R u * Pj =
      (Rz - algebraMap 𝕜 R u * Pj) * (1 - Pr) + algebraMap 𝕜 R (z + a)⁻¹ * Pr := by
  rw [sub_mul, mul_assoc, hPj]
  abel

end Algebraic

/-- **Proposition `uc8:Sj`, `S_j^𝒜 = S_jQ + Π/(λ_j + a)`.** In a normed algebra, if
`H(z) = (z - 𝓛)⁻¹ - Π_j/(z - λ_j)` tends to `S_j` as `z → λ_j` (along a filter `l`), and
`λ_j + a ≠ 0`, then `H(z)Q + Π/(z + a) → S_jQ + Π/(λ_j + a)`. -/
theorem artificial_reduced_limit {𝕜 : Type*} [NontriviallyNormedField 𝕜] {R : Type*}
    [NormedRing R] [NormedAlgebra 𝕜 R] {H : 𝕜 → R} {S Pr : R} {lam a : 𝕜} {l : Filter 𝕜}
    (hl : l ≤ 𝓝 lam) (hla : lam + a ≠ 0) (hH : Tendsto H l (𝓝 S)) :
    Tendsto (fun z => H z * (1 - Pr) + algebraMap 𝕜 R (z + a)⁻¹ * Pr) l
      (𝓝 (S * (1 - Pr) + algebraMap 𝕜 R (lam + a)⁻¹ * Pr)) := by
  have hinv : Tendsto (fun z : 𝕜 => (z + a)⁻¹) l (𝓝 (lam + a)⁻¹) := by
    have h1 : Tendsto (fun z : 𝕜 => z + a) l (𝓝 (lam + a)) :=
      ((continuous_id.add continuous_const).tendsto lam).mono_left hl
    exact h1.inv₀ hla
  have halg : Tendsto (fun z : 𝕜 => algebraMap 𝕜 R (z + a)⁻¹) l
      (𝓝 (algebraMap 𝕜 R (lam + a)⁻¹)) :=
    ((continuous_algebraMap 𝕜 R).tendsto _).comp hinv
  exact (hH.mul_const _).add (halg.mul_const _)

end ThermoBlowup
