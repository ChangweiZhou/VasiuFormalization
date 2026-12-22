import RequestProject.Vasiu.ModularCurveSpecialPointCentralizer

/-!
# The centralizer of a special-point witness is a rank-two commutative group

`ModularCurveSpecialPointCentralizer` constructs, for every represented modular
special Hodge point `J`, the closed subgroup scheme of `GL₂/ℚ` centralizing the
selected noncentral rational witness `Q`.  It names that subgroup
`rationalTorus`, but proves nothing about its shape.

This module supplies the two structural facts that make the name honest, at
every represented special point and over every commutative `ℚ`-algebra `B`:

* **Structure.**  A matrix over `B` commutes with `Q` exactly when it is a
  `B`-linear combination `u · 1 + v · Q`
  (`RationalMatrixCentralizer.commute_iff_mem_span`).  The hypothesis is that
  `Q` is not a scalar matrix, which is exactly the noncentrality clause carried
  by a special point (`RationalMatrixCentralizer.nonscalar_of_notMem_center`).
* **Commutativity.**  Consequently the group of `B`-points of the centralizer
  is commutative (`RationalMatrixCentralizer.points_mul_comm`), and `1` and `Q`
  are `B`-linearly independent, so the centralizer algebra is free of rank two
  (`RationalMatrixCentralizer.span_linearIndependent`).

Together these say that the group scheme constructed at a special point is the
unit group of the rank-two commutative algebra `B ⊕ B·Q`, i.e. the CM torus of
the point, rather than merely some closed subgroup of `GL₂`.

The last section identifies the rational fibre of that algebra with the
imaginary quadratic field `ModularCurveShimura.SpecialQuadraticField` attached
to the point: `specialQuadraticFieldAlgHom` is an injective `ℚ`-algebra map
from the field into `M₂(ℚ)` sending the canonical root to the witness matrix,
and `specialQuadraticFieldAlgHom_range` proves that its image is exactly the
commutant of the witness.  So the CM field of the point acts on the standard
rational vector space with the constructed group as the unit group of its
image.
-/

namespace VasiuICM

namespace RationalMatrixCentralizer

open scoped Polynomial

/-! ## Entrywise equality of `2 × 2` matrices -/

/-- Two `2 × 2` matrices agreeing entrywise are equal. -/
theorem matrix_fin_two_ext {B : Type*} [CommRing B]
    (M N : Matrix (Fin 2) (Fin 2) B)
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

/-! ## Noncentrality as nonscalarity -/

/-- A rational `2 × 2` invertible matrix outside the centre of `GL₂(ℚ)` is not
a scalar matrix: one of its off-diagonal entries is nonzero, or its two
diagonal entries differ. -/
theorem nonscalar_of_notMem_center {g : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (hg : g ∉ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℚ)) :
    (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1 ≠ 0 ∨
      (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0 ≠ 0 ∨
      (g : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ≠ (g : Matrix (Fin 2) (Fin 2) ℚ) 1 1 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨h01, h10, h11⟩ := hcon
  apply hg
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨(g : Matrix (Fin 2) (Fin 2) ℚ) 0 0, ?_⟩
  refine matrix_fin_two_ext _ _ ?_ ?_ ?_ ?_
  · simp [Matrix.scalar_apply]
  · simp [Matrix.scalar_apply, h01]
  · simp [Matrix.scalar_apply, h10]
  · simp [Matrix.scalar_apply, h11]

/-! ## The centralizer of a nonscalar matrix -/

variable {B : Type*} [CommRing B] [Algebra ℚ B]

/-- **Structure of the centralizer.**  For a nonscalar rational matrix `Q` and
any commutative `ℚ`-algebra `B`, a matrix over `B` commutes with `Q` exactly
when it is a `B`-linear combination of `1` and `Q`. -/
theorem commute_iff_mem_span (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q 0 1 ≠ 0 ∨ Q 1 0 ≠ 0 ∨ Q 0 0 ≠ Q 1 1)
    (M : Matrix (Fin 2) (Fin 2) B) :
    M * Q.map (algebraMap ℚ B) = Q.map (algebraMap ℚ B) * M ↔
      ∃ u v : B, M = u • (1 : Matrix (Fin 2) (Fin 2) B) + v • Q.map (algebraMap ℚ B) := by
  constructor
  · intro h
    have e00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 0) h
    have e01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 1) h
    have e10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 1 0) h
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at e00 e01 e10
    rcases hQ with hb | hc | hd
    · set w : B := algebraMap ℚ B (Q 0 1)⁻¹ with hw
      have hinv : w * algebraMap ℚ B (Q 0 1) = 1 := by
        rw [hw, ← map_mul, inv_mul_cancel₀ hb, map_one]
      refine ⟨M 0 0 - w * M 0 1 * algebraMap ℚ B (Q 0 0), w * M 0 1,
          matrix_fin_two_ext _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.one_apply_ne, mul_one, mul_zero, zero_add,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ne_eq,
          not_false_eq_true]
      · ring
      · calc M 0 1 = 1 * M 0 1 := (one_mul _).symm
          _ = (w * algebraMap ℚ B (Q 0 1)) * M 0 1 := by rw [hinv]
          _ = w * M 0 1 * algebraMap ℚ B (Q 0 1) := by ring
      · have h2 : M 0 1 * algebraMap ℚ B (Q 1 0)
            = algebraMap ℚ B (Q 0 1) * M 1 0 := by linear_combination e00
        calc M 1 0 = (w * algebraMap ℚ B (Q 0 1)) * M 1 0 := by rw [hinv, one_mul]
          _ = w * (algebraMap ℚ B (Q 0 1) * M 1 0) := by ring
          _ = w * (M 0 1 * algebraMap ℚ B (Q 1 0)) := by rw [h2]
          _ = w * M 0 1 * algebraMap ℚ B (Q 1 0) := by ring
      · have h2 : algebraMap ℚ B (Q 0 1) * (M 0 0 - M 1 1)
            = M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1)) := by
          linear_combination e01
        have key : w * M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
            = M 0 0 - M 1 1 := by
          calc w * M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
              = w * (M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) := by ring
            _ = w * (algebraMap ℚ B (Q 0 1) * (M 0 0 - M 1 1)) := by rw [h2]
            _ = (w * algebraMap ℚ B (Q 0 1)) * (M 0 0 - M 1 1) := by ring
            _ = M 0 0 - M 1 1 := by rw [hinv, one_mul]
        linear_combination key
    · set w : B := algebraMap ℚ B (Q 1 0)⁻¹ with hw
      have hinv : w * algebraMap ℚ B (Q 1 0) = 1 := by
        rw [hw, ← map_mul, inv_mul_cancel₀ hc, map_one]
      refine ⟨M 0 0 - w * M 1 0 * algebraMap ℚ B (Q 0 0), w * M 1 0,
          matrix_fin_two_ext _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.one_apply_ne, mul_one, mul_zero, zero_add,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ne_eq,
          not_false_eq_true]
      · ring
      · have h2 : M 0 1 * algebraMap ℚ B (Q 1 0)
            = algebraMap ℚ B (Q 0 1) * M 1 0 := by linear_combination e00
        calc M 0 1 = (w * algebraMap ℚ B (Q 1 0)) * M 0 1 := by rw [hinv, one_mul]
          _ = w * (M 0 1 * algebraMap ℚ B (Q 1 0)) := by ring
          _ = w * (algebraMap ℚ B (Q 0 1) * M 1 0) := by rw [h2]
          _ = w * M 1 0 * algebraMap ℚ B (Q 0 1) := by ring
      · calc M 1 0 = (w * algebraMap ℚ B (Q 1 0)) * M 1 0 := by rw [hinv, one_mul]
          _ = w * M 1 0 * algebraMap ℚ B (Q 1 0) := by ring
      · have h2 : M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
            = algebraMap ℚ B (Q 1 0) * (M 0 0 - M 1 1) := by linear_combination e10
        have key : w * M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
            = M 0 0 - M 1 1 := by
          calc w * M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
              = w * (M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) := by ring
            _ = w * (algebraMap ℚ B (Q 1 0) * (M 0 0 - M 1 1)) := by rw [h2]
            _ = (w * algebraMap ℚ B (Q 1 0)) * (M 0 0 - M 1 1) := by ring
            _ = M 0 0 - M 1 1 := by rw [hinv, one_mul]
        linear_combination key
    · have hd' : Q 0 0 - Q 1 1 ≠ 0 := sub_ne_zero.mpr hd
      set w : B := algebraMap ℚ B (Q 0 0 - Q 1 1)⁻¹ with hw
      have hinv : w * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1)) = 1 := by
        rw [hw, ← map_sub, ← map_mul, inv_mul_cancel₀ hd', map_one]
      refine ⟨M 0 0 - w * (M 0 0 - M 1 1) * algebraMap ℚ B (Q 0 0), w * (M 0 0 - M 1 1),
          matrix_fin_two_ext _ _ ?_ ?_ ?_ ?_⟩ <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          Matrix.one_apply_eq, Matrix.one_apply_ne, mul_one, mul_zero, zero_add,
          (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ne_eq,
          not_false_eq_true]
      · ring
      · have h2 : algebraMap ℚ B (Q 0 1) * (M 0 0 - M 1 1)
            = M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1)) := by
          linear_combination e01
        calc M 0 1 = (w * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) * M 0 1 := by
              rw [hinv, one_mul]
          _ = w * (M 0 1 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) := by ring
          _ = w * (algebraMap ℚ B (Q 0 1) * (M 0 0 - M 1 1)) := by rw [h2]
          _ = w * (M 0 0 - M 1 1) * algebraMap ℚ B (Q 0 1) := by ring
      · have h2 : M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
            = algebraMap ℚ B (Q 1 0) * (M 0 0 - M 1 1) := by linear_combination e10
        calc M 1 0 = (w * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) * M 1 0 := by
              rw [hinv, one_mul]
          _ = w * (M 1 0 * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) := by ring
          _ = w * (algebraMap ℚ B (Q 1 0) * (M 0 0 - M 1 1)) := by rw [h2]
          _ = w * (M 0 0 - M 1 1) * algebraMap ℚ B (Q 1 0) := by ring
      · have key : w * (M 0 0 - M 1 1) * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
            = M 0 0 - M 1 1 := by
          calc w * (M 0 0 - M 1 1) * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))
              = (w * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) * (M 0 0 - M 1 1) := by
                ring
            _ = M 0 0 - M 1 1 := by rw [hinv, one_mul]
        linear_combination key
  · rintro ⟨u, v, rfl⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Two matrices in the span of `1` and `Q` commute with one another. -/
theorem commute_of_mem_span (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {M N : Matrix (Fin 2) (Fin 2) B}
    (hM : ∃ u v : B, M = u • (1 : Matrix (Fin 2) (Fin 2) B) + v • Q.map (algebraMap ℚ B))
    (hN : ∃ u v : B, N = u • (1 : Matrix (Fin 2) (Fin 2) B) + v • Q.map (algebraMap ℚ B)) :
    M * N = N * M := by
  obtain ⟨u, v, rfl⟩ := hM
  obtain ⟨u', v', rfl⟩ := hN
  have hQQ : Commute (Q.map (algebraMap ℚ B)) (Q.map (algebraMap ℚ B)) := Commute.refl _
  have h1Q : Commute (1 : Matrix (Fin 2) (Fin 2) B) (Q.map (algebraMap ℚ B)) :=
    Commute.one_left _
  have hQ1 : Commute (Q.map (algebraMap ℚ B)) (1 : Matrix (Fin 2) (Fin 2) B) :=
    Commute.one_right _
  have h11 : Commute (1 : Matrix (Fin 2) (Fin 2) B) (1 : Matrix (Fin 2) (Fin 2) B) :=
    Commute.one_left _
  exact ((((h11.smul_left u).smul_right u').add_right
      (((h1Q.smul_left u).smul_right v'))).add_left
    ((((hQ1.smul_left v).smul_right u')).add_right ((hQQ.smul_left v).smul_right v')))

/-- **Linear independence.**  For a nonscalar rational matrix `Q`, the matrices
`1` and `Q` are linearly independent over every commutative `ℚ`-algebra: the
centralizer algebra is free of rank two. -/
theorem span_linearIndependent (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q 0 1 ≠ 0 ∨ Q 1 0 ≠ 0 ∨ Q 0 0 ≠ Q 1 1) (u v : B)
    (h : u • (1 : Matrix (Fin 2) (Fin 2) B) + v • Q.map (algebraMap ℚ B) = 0) :
    u = 0 ∧ v = 0 := by
  have e00 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 0) h
  have e01 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 0 1) h
  have e10 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 1 0) h
  have e11 := congrArg (fun N : Matrix (Fin 2) (Fin 2) B => N 1 1) h
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Matrix.zero_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
    (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), ne_eq, not_false_eq_true,
    mul_one, mul_zero, zero_add] at e00 e01 e10 e11
  have hv : v = 0 := by
    rcases hQ with hb | hc | hd
    · have hinv : algebraMap ℚ B (Q 0 1)⁻¹ * algebraMap ℚ B (Q 0 1) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hb, map_one]
      calc v = (algebraMap ℚ B (Q 0 1)⁻¹ * algebraMap ℚ B (Q 0 1)) * v := by rw [hinv, one_mul]
        _ = algebraMap ℚ B (Q 0 1)⁻¹ * (v * algebraMap ℚ B (Q 0 1)) := by ring
        _ = 0 := by rw [e01]; ring
    · have hinv : algebraMap ℚ B (Q 1 0)⁻¹ * algebraMap ℚ B (Q 1 0) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
      calc v = (algebraMap ℚ B (Q 1 0)⁻¹ * algebraMap ℚ B (Q 1 0)) * v := by rw [hinv, one_mul]
        _ = algebraMap ℚ B (Q 1 0)⁻¹ * (v * algebraMap ℚ B (Q 1 0)) := by ring
        _ = 0 := by rw [e10]; ring
    · have hd' : Q 0 0 - Q 1 1 ≠ 0 := sub_ne_zero.mpr hd
      have hinv : algebraMap ℚ B (Q 0 0 - Q 1 1)⁻¹ *
          (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1)) = 1 := by
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ hd', map_one]
      have hdiff : v * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1)) = 0 := by
        linear_combination e00 - e11
      calc v = (algebraMap ℚ B (Q 0 0 - Q 1 1)⁻¹ *
              (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) * v := by rw [hinv, one_mul]
        _ = algebraMap ℚ B (Q 0 0 - Q 1 1)⁻¹ *
              (v * (algebraMap ℚ B (Q 0 0) - algebraMap ℚ B (Q 1 1))) := by ring
        _ = 0 := by rw [hdiff]; ring
  refine ⟨?_, hv⟩
  rw [hv] at e00
  simpa using! e00

/-! ## The group of points of the centralizer is commutative -/

/-- **The centralizer group scheme of a nonscalar matrix is commutative.**  Over
every commutative `ℚ`-algebra `B`, any two `B`-points of the centralizer
subgroup commute. -/
theorem points_mul_comm (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q 0 1 ≠ 0 ∨ Q 1 0 ≠ 0 ∨ Q 0 0 ≠ Q 1 1)
    {g h : ambientGroup.Points B}
    (hg : g ∈ (closedSubgroup Q).points B) (hh : h ∈ (closedSubgroup Q).points B) :
    g * h = h * g := by
  rw [mem_closedSubgroup_points_iff_commutes] at hg hh
  have hgspan := (commute_iff_mem_span Q hQ _).mp hg
  have hhspan := (commute_iff_mem_span Q hQ _).mp hh
  have hmat := commute_of_mem_span Q hgspan hhspan
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
    (A := B)).injective
  rw [map_mul, map_mul]
  ext i j
  exact congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) hmat

end RationalMatrixCentralizer

/-! ## The CM torus at a represented modular special point -/

namespace ModularCurveSpecialCentralizer

open ModularCurveShimura

/-- The witness matrix at a special point is not a scalar matrix. -/
theorem witnessMatrix_nonscalar (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    witnessMatrix J hJ 0 1 ≠ 0 ∨ witnessMatrix J hJ 1 0 ≠ 0 ∨
      witnessMatrix J hJ 0 0 ≠ witnessMatrix J hJ 1 1 :=
  RationalMatrixCentralizer.nonscalar_of_notMem_center
    (specialWitness_noncentral J hJ)

/-- **Structure of the CM torus at a special point.**  Over every commutative
`ℚ`-algebra `B`, the `B`-points of the group constructed at a represented
modular special point are exactly the invertible `B`-linear combinations of `1`
and the witness matrix. -/
theorem mem_points_iff_mem_span (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    {B : Type*} [CommRing B] [Algebra ℚ B]
    (g : RationalMatrixCentralizer.ambientGroup.Points B) :
    g ∈ (closedSubgroup J hJ).points B ↔
      ∃ u v : B,
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
            Matrix (Fin 2) (Fin 2) B)
          = u • (1 : Matrix (Fin 2) (Fin 2) B) +
            v • (witnessMatrix J hJ).map (algebraMap ℚ B) := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  exact RationalMatrixCentralizer.commute_iff_mem_span _ (witnessMatrix_nonscalar J hJ) _

/-- **The group constructed at a represented modular special point is
commutative**, over every commutative `ℚ`-algebra.  This is the first genuine
torus property of `rationalTorus`. -/
theorem points_mul_comm (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    {B : Type*} [CommRing B] [Algebra ℚ B]
    {g h : RationalMatrixCentralizer.ambientGroup.Points B}
    (hg : g ∈ (closedSubgroup J hJ).points B)
    (hh : h ∈ (closedSubgroup J hJ).points B) :
    g * h = h * g :=
  RationalMatrixCentralizer.points_mul_comm _ (witnessMatrix_nonscalar J hJ) hg hh

/-- **Rank two.**  `1` and the witness matrix are linearly independent over
every commutative `ℚ`-algebra, so the algebra underlying the CM torus at a
special point is free of rank two. -/
theorem span_linearIndependent (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    {B : Type*} [CommRing B] [Algebra ℚ B] (u v : B)
    (h : u • (1 : Matrix (Fin 2) (Fin 2) B) +
        v • (witnessMatrix J hJ).map (algebraMap ℚ B) = 0) :
    u = 0 ∧ v = 0 :=
  RationalMatrixCentralizer.span_linearIndependent _ (witnessMatrix_nonscalar J hJ) u v h

/-! ### The CM field acts, with the centralizer as its image -/

section QuadraticField

open scoped Polynomial

variable (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)

/-- A polynomial evaluated at `Q` commutes with `Q`. -/
theorem aeval_commute_self {A : Type*} [Ring A] [Algebra ℚ A] (Q : A) (g : ℚ[X]) :
    Commute ((Polynomial.aeval Q) g) Q := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => simpa using! hp.add_left hq
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact (Algebra.commute_algebraMap_left a Q).mul_left ((Commute.refl Q).pow_left n)

/-- The characteristic quadratic of the witness matrix is its Cayley–Hamilton
polynomial. -/
theorem specialWitnessPolynomial_eq_charpoly :
    specialWitnessPolynomial (specialWitness J hJ) = (witnessMatrix J hJ).charpoly := by
  rw [Matrix.charpoly_fin_two, specialWitnessPolynomial]
  simp only [witnessMatrix, RationalMatrixCentralizer.witnessMatrix, map_neg,
    Polynomial.C_1, one_mul]
  ring

/-- The witness matrix annihilates its characteristic quadratic. -/
theorem aeval_witnessMatrix_specialWitnessPolynomial :
    (Polynomial.aeval (witnessMatrix J hJ))
        (specialWitnessPolynomial (specialWitness J hJ)) = 0 := by
  rw [specialWitnessPolynomial_eq_charpoly]
  exact Matrix.aeval_self_charpoly _

/-- **The CM field of a special point acts on the standard rational plane**: the
`ℚ`-algebra map from the quadratic field of the point to `M₂(ℚ)` sending the
canonical root to the witness matrix. -/
noncomputable def specialQuadraticFieldAlgHom :
    SpecialQuadraticField J hJ →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  Ideal.Quotient.liftₐ _ (Polynomial.aeval (witnessMatrix J hJ)) (by
    intro a ha
    rcases Ideal.mem_span_singleton.mp ha with ⟨c, rfl⟩
    simp [aeval_witnessMatrix_specialWitnessPolynomial J hJ])

@[simp]
theorem specialQuadraticFieldAlgHom_mk (g : ℚ[X]) :
    specialQuadraticFieldAlgHom J hJ (AdjoinRoot.mk _ g) =
      Polynomial.aeval (witnessMatrix J hJ) g := rfl

/-- The action of the CM field is faithful. -/
theorem specialQuadraticFieldAlgHom_injective :
    Function.Injective (specialQuadraticFieldAlgHom J hJ) :=
  (specialQuadraticFieldAlgHom J hJ).toRingHom.injective

/-- **The image of the CM field is exactly the commutant of the witness.**  So
the group constructed at the special point is the unit group of the image of
its own CM field. -/
theorem specialQuadraticFieldAlgHom_range :
    Set.range (specialQuadraticFieldAlgHom J hJ) =
      {M : Matrix (Fin 2) (Fin 2) ℚ | M * witnessMatrix J hJ = witnessMatrix J hJ * M} := by
  have hmap : (witnessMatrix J hJ).map (algebraMap ℚ ℚ) = witnessMatrix J hJ := by
    ext i j; simp
  ext M
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := specialWitnessPolynomial
      (specialWitness J hJ)) x
    rw [specialQuadraticFieldAlgHom_mk]
    exact aeval_commute_self _ g
  · intro hM
    have hspan := (RationalMatrixCentralizer.commute_iff_mem_span _
      (witnessMatrix_nonscalar J hJ) M).mp (by rw [hmap]; exact hM)
    obtain ⟨u, v, huv⟩ := hspan
    refine ⟨AdjoinRoot.mk _ (Polynomial.C u + Polynomial.C v * Polynomial.X), ?_⟩
    rw [specialQuadraticFieldAlgHom_mk, huv, hmap, map_add, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

end QuadraticField

end ModularCurveSpecialCentralizer

end VasiuICM
