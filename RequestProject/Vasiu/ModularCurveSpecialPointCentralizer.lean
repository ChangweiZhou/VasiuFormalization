import RequestProject.Vasiu.ModularCurveSpecialPointQuadraticField
import RequestProject.Concrete.AffineClosedSubgroup

set_option backward.isDefEq.respectTransparency false

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

namespace VasiuICM
namespace RationalMatrixCentralizer

open scoped TensorProduct

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable abbrev A := GeneralLinearCoordinate.Coordinate (Fin 2) ℚ

noncomputable abbrev x (i j : Fin 2) : A :=
  GeneralLinearCoordinate.entry (Fin 2) ℚ i j

noncomputable def witnessMatrix (q : ModularCurveShimura.RationalGL2) :
    Matrix (Fin 2) (Fin 2) ℚ :=
  GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q

noncomputable def relation (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) : A :=
  ∑ l, x i l * algebraMap ℚ A (Q l j) -
    ∑ l, algebraMap ℚ A (Q i l) * x l j

noncomputable def centralizerIdeal (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Ideal A :=
  Ideal.span (Set.range fun ij : Fin 2 × Fin 2 => relation Q ij.1 ij.2)

theorem relation_mem (Q : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    relation Q i j ∈ centralizerIdeal Q := by
  apply Ideal.subset_span
  exact ⟨(i, j), rfl⟩

theorem comul_entry_mul_scalar (i j : Fin 2) (c : ℚ) :
    GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
        (x i j * algebraMap ℚ A c) =
      ∑ m, x i m ⊗ₜ[ℚ] (x m j * algebraMap ℚ A c) := by
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
      (x i j * algebraMap ℚ A c) = _
  rw [map_mul, GeneralLinearCoordinate.comulAlgHom_entry,
    AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply']
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem comul_scalar_mul_entry (i j : Fin 2) (c : ℚ) :
    GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
        (algebraMap ℚ A c * x i j) =
      ∑ m, (algebraMap ℚ A c * x i m) ⊗ₜ[ℚ] x m j := by
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
      (algebraMap ℚ A c * x i j) = _
  rw [map_mul, GeneralLinearCoordinate.comulAlgHom_entry,
    AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem mul_scalar_tmul (a b : A) (c : ℚ) :
    (a * algebraMap ℚ A c) ⊗ₜ[ℚ] b =
      a ⊗ₜ[ℚ] (algebraMap ℚ A c * b) := by
  rw [mul_comm a, ← Algebra.smul_def, ← Algebra.smul_def,
    TensorProduct.smul_tmul]

theorem comul_relation (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    Coalgebra.comul (R := ℚ) (relation Q i j) =
      (∑ m, x i m ⊗ₜ[ℚ] relation Q m j) +
      (∑ m, relation Q i m ⊗ₜ[ℚ] x m j) := by
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
      (relation Q i j) = _
  rw [relation, map_sub, map_sum, map_sum]
  simp_rw [comul_entry_mul_scalar, comul_scalar_mul_entry]
  simp only [relation, Fin.sum_univ_two,
    TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.add_tmul, TensorProduct.sub_tmul]
  simp_rw [mul_scalar_tmul]
  abel

theorem comul_relation_mem (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    Coalgebra.comul (R := ℚ) (relation Q i j) ∈
      idealTensorSum ℚ (centralizerIdeal Q) := by
  rw [comul_relation]
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro m _
    exact tmul_mem_idealTensorSum_right (x i m) (relation_mem Q m j)
  · apply Submodule.sum_mem
    intro m _
    exact tmul_mem_idealTensorSum_left (relation_mem Q i m) (x m j)

theorem centralizerIdeal_comul_mem (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {a : A} (ha : a ∈ centralizerIdeal Q) :
    Coalgebra.comul (R := ℚ) a ∈
      idealTensorSum ℚ (centralizerIdeal Q) := by
  have hle : centralizerIdeal Q ≤
      HopfIdeal.comulPreimageIdeal ℚ (centralizerIdeal Q) := by
    rw [centralizerIdeal, Ideal.span_le]
    rintro r ⟨⟨i, j⟩, rfl⟩
    exact comul_relation_mem Q i j
  exact hle ha

theorem counit_relation (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    Coalgebra.counit (R := ℚ) (relation Q i j) = 0 := by
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ
      (relation Q i j) = 0
  fin_cases i <;> fin_cases j <;>
    simp only [relation, map_sub, map_sum, map_mul,
      GeneralLinearCoordinate.counitAlgHom_entry,
      AlgHom.commutes, Fin.sum_univ_two, if_pos, if_neg] <;>
    norm_num

theorem centralizerIdeal_counit_zero (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {a : A} (ha : a ∈ centralizerIdeal Q) :
    Coalgebra.counit (R := ℚ) a = 0 := by
  have hle : centralizerIdeal Q ≤ HopfIdeal.augmentationIdeal ℚ A := by
    rw [centralizerIdeal, Ideal.span_le]
    rintro r ⟨⟨i, j⟩, rfl⟩
    exact counit_relation Q i j
  exact hle ha

noncomputable abbrev universalMatrix : Matrix (Fin 2) (Fin 2) A :=
  GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ

noncomputable abbrev inverseEntry (i j : Fin 2) : A :=
  (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ i j

noncomputable def scalarMatrix (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Matrix (Fin 2) (Fin 2) A :=
  Q.map (algebraMap ℚ A)

theorem relation_eq_matrix_apply (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    relation Q i j =
      (universalMatrix * scalarMatrix Q -
        scalarMatrix Q * universalMatrix) i j := by
  rfl

theorem antipode_relation_eq_inverse_commutator
    (Q : Matrix (Fin 2) (Fin 2) ℚ) (i j : Fin 2) :
    HopfAlgebra.antipode ℚ (relation Q i j) =
      (((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
          Matrix (Fin 2) (Fin 2) A) * scalarMatrix Q -
        scalarMatrix Q *
          ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
            Matrix (Fin 2) (Fin 2) A)) i j := by
  change GeneralLinearCoordinate.antipodeAlgHom (Fin 2) ℚ
      (relation Q i j) = _
  simp only [relation, map_sub, map_sum, map_mul,
    GeneralLinearCoordinate.antipodeAlgHom_entry, AlgHom.commutes,
    Matrix.sub_apply, Matrix.mul_apply, scalarMatrix, Matrix.map_apply]
  rfl

theorem inverse_commutator_matrix_identity
    (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    (((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
        Matrix (Fin 2) (Fin 2) A) * scalarMatrix Q -
      scalarMatrix Q *
        ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
          Matrix (Fin 2) (Fin 2) A)) =
      -(((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
          Matrix (Fin 2) (Fin 2) A) *
        (universalMatrix * scalarMatrix Q -
          scalarMatrix Q * universalMatrix) *
        ((GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)⁻¹ :
          Matrix (Fin 2) (Fin 2) A)) := by
  let U := GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ
  let M : Matrix (Fin 2) (Fin 2) A := U
  let N : Matrix (Fin 2) (Fin 2) A := U⁻¹
  have hMN : M * N = 1 := by
    simpa [M, N, Matrix.GeneralLinearGroup.coe_mul] using!
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) A =>
        (g : Matrix (Fin 2) (Fin 2) A)) (mul_inv_cancel U)
  have hNM : N * M = 1 := by
    simpa [M, N, Matrix.GeneralLinearGroup.coe_mul] using!
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) A =>
        (g : Matrix (Fin 2) (Fin 2) A)) (inv_mul_cancel U)
  change N * scalarMatrix Q - scalarMatrix Q * N =
    -(N * (M * scalarMatrix Q - scalarMatrix Q * M) * N)
  calc
    N * scalarMatrix Q - scalarMatrix Q * N =
        N * scalarMatrix Q * (M * N) -
          (N * M) * scalarMatrix Q * N := by rw [hMN, hNM, mul_one, one_mul]
    _ = -(N * (M * scalarMatrix Q - scalarMatrix Q * M) * N) := by
      noncomm_ring

theorem antipode_relation (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    HopfAlgebra.antipode ℚ (relation Q i j) =
      -∑ b, (∑ a, inverseEntry i a * relation Q a b) * inverseEntry b j := by
  rw [antipode_relation_eq_inverse_commutator]
  have h := congrArg (fun Z : Matrix (Fin 2) (Fin 2) A => Z i j)
    (inverse_commutator_matrix_identity Q)
  simpa only [Matrix.neg_apply, Matrix.mul_apply,
    ← relation_eq_matrix_apply] using! h

theorem antipode_relation_mem (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (i j : Fin 2) :
    HopfAlgebra.antipode ℚ (relation Q i j) ∈ centralizerIdeal Q := by
  rw [antipode_relation]
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro b _
  apply (centralizerIdeal Q).mul_mem_right
  apply Submodule.sum_mem
  intro a _
  exact (centralizerIdeal Q).mul_mem_left _ (relation_mem Q a b)

theorem centralizerIdeal_antipode_mem (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {a : A} (ha : a ∈ centralizerIdeal Q) :
    HopfAlgebra.antipode ℚ a ∈ centralizerIdeal Q := by
  let S : A →ₐ[ℚ] A := AffineGroupPoints.antipodeAlgHom ℚ A
  have hle : centralizerIdeal Q ≤ Ideal.comap S.toRingHom
      (centralizerIdeal Q) := by
    rw [centralizerIdeal, Ideal.span_le]
    rintro r ⟨⟨i, j⟩, rfl⟩
    exact antipode_relation_mem Q i j
  exact hle ha

noncomputable def centralizerHopfIdeal
    (Q : Matrix (Fin 2) (Fin 2) ℚ) : HopfIdeal ℚ A where
  toIdeal := centralizerIdeal Q
  comul_mem := fun _ ha => centralizerIdeal_comul_mem Q ha
  counit_zero := fun _ ha => centralizerIdeal_counit_zero Q ha
  antipode_mem := fun _ ha => centralizerIdeal_antipode_mem Q ha

noncomputable abbrev ambientGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℚ

noncomputable def closedSubgroup (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    ambientGroup.ClosedSubgroup :=
  ⟨centralizerHopfIdeal Q⟩

noncomputable abbrev affineGroup (Q : Matrix (Fin 2) (Fin 2) ℚ) :=
  (closedSubgroup Q).toAffineGroup

noncomputable def inclusion (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    AffineGroupHopf.Hom (affineGroup Q) ambientGroup :=
  (closedSubgroup Q).inclusion

theorem mem_closedSubgroup_points_iff_relations
    (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {B : Type*} [CommRing B] [Algebra ℚ B]
    (g : ambientGroup.Points B) :
    g ∈ (closedSubgroup Q).points B ↔
      ∀ i j, g (relation Q i j) = 0 := by
  rw [AffineGroupHopf.ClosedSubgroup.mem_points_iff]
  constructor
  · intro h i j
    exact h (relation Q i j) (relation_mem Q i j)
  · intro h a ha
    have hle : centralizerIdeal Q ≤
        RingHom.ker (AffineGroupHopf.Points.toAlgHom g).toRingHom := by
      rw [centralizerIdeal, Ideal.span_le]
      rintro r ⟨⟨i, j⟩, rfl⟩
      exact h i j
    exact hle ha

theorem point_relation
    (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {B : Type*} [CommRing B] [Algebra ℚ B]
    (g : ambientGroup.Points B) (i j : Fin 2) :
    g (relation Q i j) =
      ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
          Matrix (Fin 2) (Fin 2) B) * Q.map (algebraMap ℚ B) -
        Q.map (algebraMap ℚ B) *
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
            Matrix (Fin 2) (Fin 2) B)) i j := by
  change AffineGroupHopf.Points.toAlgHom g (relation Q i j) = _
  rw [relation, map_sub, map_sum, map_sum]
  simp only [map_mul,
    Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
  have hscalar (c : ℚ) :
      AffineGroupHopf.Points.toAlgHom g (algebraMap ℚ A c) =
        algebraMap ℚ B c := by
    change AffineGroupHopf.Points.toAlgHom g
        (algebraMap ℚ ambientGroup.Coord c) = algebraMap ℚ B c
    exact (AffineGroupHopf.Points.toAlgHom g).commutes c
  apply congrArg₂ (fun u v : B => u - v)
  · apply Finset.sum_congr rfl
    intro l _
    rw [hscalar]
    rfl
  · apply Finset.sum_congr rfl
    intro l _
    rw [hscalar]
    rfl

theorem mem_closedSubgroup_points_iff_commutes
    (Q : Matrix (Fin 2) (Fin 2) ℚ)
    {B : Type*} [CommRing B] [Algebra ℚ B]
    (g : ambientGroup.Points B) :
    g ∈ (closedSubgroup Q).points B ↔
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
          Matrix (Fin 2) (Fin 2) B) * Q.map (algebraMap ℚ B) =
        Q.map (algebraMap ℚ B) *
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
            Matrix (Fin 2) (Fin 2) B) := by
  rw [mem_closedSubgroup_points_iff_relations]
  constructor
  · intro h
    ext i j
    have hij := h i j
    rw [point_relation, Matrix.sub_apply] at hij
    exact sub_eq_zero.mp hij
  · intro h i j
    rw [point_relation, Matrix.sub_apply, sub_eq_zero]
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) B => M i j) h

set_option maxHeartbeats 800000 in
/-- Every matrix commuting with a non-scalar rational `2 × 2` matrix is a
linear combination of the identity and that matrix. -/
theorem exists_eq_scalar_add_smul_of_commutes_of_not_scalar
    (Q X : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q ∉ Set.range (Matrix.scalar (Fin 2)))
    (hX : X * Q = Q * X) :
    ∃ a b : ℚ, X = a • (1 : Matrix (Fin 2) (Fin 2) ℚ) + b • Q := by
  have hx00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hX
  have hx01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hX
  have hx10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hX
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hx00 hx01 hx10
  by_cases hb : Q 0 1 = 0
  · by_cases hc : Q 1 0 = 0
    · have had : Q 0 0 ≠ Q 1 1 := by
        intro had
        apply hQ
        refine ⟨Q 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
      have hx01z : X 0 1 = 0 := by
        have hz : X 0 1 * (Q 1 1 - Q 0 0) = 0 := by
          rw [hb] at hx01
          nlinarith [hx01]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had.symm)
      have hx10z : X 1 0 = 0 := by
        have hz : X 1 0 * (Q 0 0 - Q 1 1) = 0 := by
          rw [hc] at hx10
          nlinarith [hx10]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had)
      let b := (X 0 0 - X 1 1) / (Q 0 0 - Q 1 1)
      let a := X 0 0 - b * Q 0 0
      have hbmul : b * (Q 0 0 - Q 1 1) = X 0 0 - X 1 1 := by
        simpa [b] using!
          div_mul_cancel₀ (X 0 0 - X 1 1) (sub_ne_zero.mpr had)
      refine ⟨a, b, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [a, b]
      · simp [a, b, hb, hx01z]
      · simp [a, b, hc, hx10z]
      · simp [a]
        nlinarith [hbmul]
    · let b := X 1 0 / Q 1 0
      let a := X 0 0 - b * Q 0 0
      have hx01z : X 0 1 = 0 := by
        have hz : X 0 1 * Q 1 0 = 0 := by
          rw [hb] at hx00
          nlinarith [hx00]
        exact (mul_eq_zero.mp hz).resolve_right hc
      refine ⟨a, b, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · simp [a, b]
      · simp [a, b, hb, hx01z]
      · simpa [b] using! (div_mul_cancel₀ (X 1 0) hc).symm
      · simp [a, b]
        field_simp [hc]
        nlinarith [hx10]
  · let b := X 0 1 / Q 0 1
    let a := X 0 0 - b * Q 0 0
    refine ⟨a, b, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp [a, b]
    · simp [b]
      field_simp [hb]
    · simp [a, b]
      field_simp [hb]
      nlinarith [hx00]
    · simp [a, b]
      field_simp [hb]
      nlinarith [hx01]

set_option maxHeartbeats 800000 in
/-- Over `ℚ`, the matrix centralizer of a non-scalar `2 × 2` matrix is
commutative.  More precisely, in either off-diagonal case every commuting
matrix is a linear combination of `1` and `Q`; in the remaining case `Q` has
distinct diagonal entries and every commuting matrix is diagonal. -/
theorem commute_of_commutes_of_not_scalar
    (Q X Y : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q ∉ Set.range (Matrix.scalar (Fin 2)))
    (hX : X * Q = Q * X) (hY : Y * Q = Q * Y) :
    X * Y = Y * X := by
  have hx00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hX
  have hx01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hX
  have hx10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hX
  have hy00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 0) hY
  have hy01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 0 1) hY
  have hy10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hY
  simp [Matrix.mul_apply, Fin.sum_univ_two] at hx00 hx01 hx10 hy00 hy01 hy10
  by_cases hb : Q 0 1 = 0
  · by_cases hc : Q 1 0 = 0
    · have had : Q 0 0 ≠ Q 1 1 := by
        intro had
        apply hQ
        refine ⟨Q 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hc, had]
      have hx01z : X 0 1 = 0 := by
        have hz : X 0 1 * (Q 1 1 - Q 0 0) = 0 := by
          rw [hb] at hx01
          nlinarith [hx01]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had.symm)
      have hx10z : X 1 0 = 0 := by
        have hz : X 1 0 * (Q 0 0 - Q 1 1) = 0 := by
          rw [hc] at hx10
          nlinarith [hx10]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had)
      have hy01z : Y 0 1 = 0 := by
        have hz : Y 0 1 * (Q 1 1 - Q 0 0) = 0 := by
          rw [hb] at hy01
          nlinarith [hy01]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had.symm)
      have hy10z : Y 1 0 = 0 := by
        have hz : Y 1 0 * (Q 0 0 - Q 1 1) = 0 := by
          rw [hc] at hy10
          nlinarith [hy10]
        exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr had)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hx01z, hx10z, hy01z, hy10z] <;>
        ring
    · let βX := X 1 0 / Q 1 0
      let αX := X 0 0 - βX * Q 0 0
      have hx01z : X 0 1 = 0 := by
        have hz : X 0 1 * Q 1 0 = 0 := by
          rw [hb] at hx00
          nlinarith [hx00]
        exact (mul_eq_zero.mp hz).resolve_right hc
      have hxrep : X = αX • (1 : Matrix (Fin 2) (Fin 2) ℚ) + βX • Q := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [αX, βX]
        · simp [αX, βX, hb, hx01z]
        · simpa [βX] using! (div_mul_cancel₀ (X 1 0) hc).symm
        · simp [αX, βX]
          field_simp [hc]
          nlinarith [hx10]
      let βY := Y 1 0 / Q 1 0
      let αY := Y 0 0 - βY * Q 0 0
      have hy01z : Y 0 1 = 0 := by
        have hz : Y 0 1 * Q 1 0 = 0 := by
          rw [hb] at hy00
          nlinarith [hy00]
        exact (mul_eq_zero.mp hz).resolve_right hc
      have hyrep : Y = αY • (1 : Matrix (Fin 2) (Fin 2) ℚ) + βY • Q := by
        ext i j
        fin_cases i <;> fin_cases j
        · simp [αY, βY]
        · simp [αY, βY, hb, hy01z]
        · simpa [βY] using! (div_mul_cancel₀ (Y 1 0) hc).symm
        · simp [αY, βY]
          field_simp [hc]
          nlinarith [hy10]
      rw [hxrep, hyrep]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · let βX := X 0 1 / Q 0 1
    let αX := X 0 0 - βX * Q 0 0
    have hxrep : X = αX • (1 : Matrix (Fin 2) (Fin 2) ℚ) + βX • Q := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [αX, βX]
      · simp [βX]
        field_simp [hb]
      · simp [αX, βX]
        field_simp [hb]
        nlinarith [hx00]
      · simp [αX, βX]
        field_simp [hb]
        nlinarith [hx01]
    let βY := Y 0 1 / Q 0 1
    let αY := Y 0 0 - βY * Q 0 0
    have hyrep : Y = αY • (1 : Matrix (Fin 2) (Fin 2) ℚ) + βY • Q := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [αY, βY]
      · simp [βY]
        field_simp [hb]
      · simp [αY, βY]
        field_simp [hb]
        nlinarith [hy00]
      · simp [αY, βY]
        field_simp [hb]
        nlinarith [hy01]
    rw [hxrep, hyrep]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The rational matrix algebra commuting with `Q`.  For a non-scalar
`2 × 2` matrix this is the commutative quadratic algebra generated by `Q`;
the commutative structure is supplied separately from the non-scalarity
hypothesis. -/
noncomputable def commutantAlgebra
    (Q : Matrix (Fin 2) (Fin 2) ℚ) :
    Subalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) where
  carrier := {X | X * Q = Q * X}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY
    simpa [Matrix.add_mul, Matrix.mul_add] using! congrArg₂ (.+.) hX hY
  mul_mem' := by
    intro X Y hX hY
    calc
      (X * Y) * Q = X * (Y * Q) := Matrix.mul_assoc _ _ _
      _ = X * (Q * Y) := by rw [hY]
      _ = (X * Q) * Y := (Matrix.mul_assoc _ _ _).symm
      _ = (Q * X) * Y := by rw [hX]
      _ = Q * (X * Y) := Matrix.mul_assoc _ _ _
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    simp

/-- The distinguished element of the matrix commutant. -/
noncomputable def commutantGenerator
    (Q : Matrix (Fin 2) (Fin 2) ℚ) : commutantAlgebra Q :=
  ⟨Q, rfl⟩

/-- A non-scalar rational `2 × 2` matrix has a commutative matrix
commutant. -/
-- Lean 4.31: instance-valued definitions must be reducible to unfold during instance checks.
@[reducible] noncomputable def commutantCommRing
    (Q : Matrix (Fin 2) (Fin 2) ℚ)
    (hQ : Q ∉ Set.range (Matrix.scalar (Fin 2))) :
    CommRing (commutantAlgebra Q) :=
  { (inferInstance : Ring (commutantAlgebra Q)) with
    mul_comm := fun X Y => Subtype.ext
      (commute_of_commutes_of_not_scalar Q X Y hQ X.2 Y.2) }

end RationalMatrixCentralizer

namespace ModularCurveSpecialCentralizer

open ModularCurveShimura

noncomputable abbrev witnessMatrix (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) : Matrix (Fin 2) (Fin 2) ℚ :=
  RationalMatrixCentralizer.witnessMatrix (specialWitness J hJ)

noncomputable abbrev closedSubgroup (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :=
  RationalMatrixCentralizer.closedSubgroup (witnessMatrix J hJ)

noncomputable abbrev rationalTorus (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :=
  (closedSubgroup J hJ).toAffineGroup

noncomputable abbrev rationalInclusion (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :=
  RationalMatrixCentralizer.inclusion (witnessMatrix J hJ)

theorem rationalInclusion_isClosedImmersion (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    (rationalInclusion J hJ).IsClosedImmersion :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion
    (closedSubgroup J hJ)

/-- The exact centralizer torus of a modular special point after scalar
extension from `ℚ` to `ℝ`.  This is the real target through which the
represented Hodge morphism at the special point must factor. -/
noncomputable abbrev realTorus (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :=
  (rationalTorus J hJ).baseChange ℝ

/-- The real scalar extension of the exact centralizer inclusion into
`GL₂`. -/
noncomputable abbrev realInclusion (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :=
  (rationalInclusion J hJ).baseChange ℝ

/-- Scalar extension preserves the closed immersion of the exact special
centralizer torus into `GL₂`. -/
theorem realInclusion_isClosedImmersion (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    (realInclusion J hJ).IsClosedImmersion :=
  (rationalInclusion_isClosedImmersion J hJ).baseChange ℝ

/-- On represented matrices, scalar extension of a rational `GL₂` point to
`ℝ` is entrywise scalar extension. -/
theorem rationalToRealGL2_eq_matrixMap (q : RationalGL2) :
    (rationalToRealGL2 q : Matrix (Fin 2) (Fin 2) ℝ) =
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q :
        Matrix (Fin 2) (Fin 2) ℚ).map (algebraMap ℚ ℝ) := by
  ext i j
  simp [rationalToRealGL2,
    GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv,
    AffineGroupHopf.pointsBaseChangeEquiv, AffineGroupHopf.Points.mapAlg]
  rfl

/-- The represented Hodge complex structure at `J`, regarded as an
`ℝ`-point of the ambient rational `GL₂`. -/
noncomputable def hodgeRealPoint (J : HodgeDomain) :
    RationalMatrixCentralizer.ambientGroup.Points ℝ :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm J.1

/-- At an arbitrary special Hodge point, the represented complex structure
itself lies in the exact rational centralizer evaluated on `ℝ`.  This is the
pointwise generator condition for factoring its full Deligne morphism through
the real base change of the centralizer torus. -/
theorem hodgeRealPoint_mem_centralizer (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    hodgeRealPoint J ∈ (closedSubgroup J hJ).points ℝ := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  simp only [hodgeRealPoint, MulEquiv.apply_symm_apply]
  change J.1 * (witnessMatrix J hJ).map (algebraMap ℚ ℝ) =
    (witnessMatrix J hJ).map (algebraMap ℚ ℝ) * J.1
  simp only [witnessMatrix, RationalMatrixCentralizer.witnessMatrix]
  rw [← rationalToRealGL2_eq_matrixMap]
  exact congrArg (fun M : RealGL2 => (M : Matrix (Fin 2) (Fin 2) ℝ))
    (specialWitness_commutes J hJ).symm

/-- Every represented element `aI + bJ` of the Hodge image at an arbitrary
special point commutes with the exact rational witness after base change.
This is the generator-level calculation needed to factor the full Hodge
morphism through `realTorus J hJ`. -/
theorem hodgeLinearCombination_commutes (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) (a b : ℝ) :
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • J.1) *
        (witnessMatrix J hJ).map (algebraMap ℚ ℝ) =
      (witnessMatrix J hJ).map (algebraMap ℚ ℝ) *
        (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • J.1) := by
  have hJQ :
      J.1 * (witnessMatrix J hJ).map (algebraMap ℚ ℝ) =
        (witnessMatrix J hJ).map (algebraMap ℚ ℝ) * J.1 := by
    simpa only [hodgeRealPoint, MulEquiv.apply_symm_apply] using!
      (RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes
        (witnessMatrix J hJ) (hodgeRealPoint J)).mp
          (hodgeRealPoint_mem_centralizer J hJ)
  calc
    (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • J.1) *
          (witnessMatrix J hJ).map (algebraMap ℚ ℝ) =
        a • (witnessMatrix J hJ).map (algebraMap ℚ ℝ) +
          b • (J.1 * (witnessMatrix J hJ).map (algebraMap ℚ ℝ)) := by
            simp [add_mul, smul_mul_assoc]
    _ = a • (witnessMatrix J hJ).map (algebraMap ℚ ℝ) +
          b • ((witnessMatrix J hJ).map (algebraMap ℚ ℝ) * J.1) := by
            rw [hJQ]
    _ = (witnessMatrix J hJ).map (algebraMap ℚ ℝ) *
          (a • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b • J.1) := by
            simp [mul_add, mul_smul_comm]

/-- Complex multiplication on the represented real plane with complex
structure `J`.  This is the exact matrix formula that the arbitrary-special-
point Deligne morphism must realize on real points. -/
def hodgeMatrix (J : HodgeDomain) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) + z.im • J.1

/-- At a special point, the full Hodge matrix is the conjugate of standard
complex multiplication by the witness realizing that point.  This is the
matrix identity from which the algebraic conjugation morphism into the exact
centralizer will be constructed. -/
theorem hodgeMatrix_eq_conjugation (J : HodgeDomain) (z : ℂ) :
    hodgeMatrix J z =
      (hodgeConjugator J.1 J.2 : Matrix (Fin 2) (Fin 2) ℝ) *
        complexMultiplicationMatrix z *
          ((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) := by
  let g := hodgeConjugator J.1 J.2
  have hJ : J.1 = g * hImaginaryMatrix * g⁻¹ :=
    hodgeConjugator_spec J.1 J.2
  have hJ_matrix :
      (J.1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using! congrArg (fun u : RealGL2 =>
      (u : Matrix (Fin 2) (Fin 2) ℝ)) hJ
  rw [hodgeMatrix, hJ_matrix]
  have hconj :
      z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          z.im • ((g : Matrix (Fin 2) (Fin 2) ℝ) *
            (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) *
            (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) =
        (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            z.im • (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ)) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [Matrix.mul_assoc, mul_add, add_mul]
  rw [hconj]
  congr 2
  rw [hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexUnitsToGL2, complexImaginaryUnit,
      complexMultiplicationMatrix]

@[simp] theorem hodgeMatrix_one (J : HodgeDomain) :
    hodgeMatrix J 1 = 1 := by
  simp [hodgeMatrix]

/-- The arbitrary-`J` Hodge matrix respects complex multiplication.  This is
the group-law prerequisite for the algebraic Deligne-torus morphism into the
exact real centralizer torus. -/
theorem hodgeMatrix_mul (J : HodgeDomain) (z w : ℂ) :
    hodgeMatrix J (z * w) = hodgeMatrix J z * hodgeMatrix J w := by
  have hJ_sq : J.1 * J.1 = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    exact StandardModularHodgePeriod.hodgeMatrix_sq J
  simp only [hodgeMatrix, Complex.mul_re, Complex.mul_im, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [hJ_sq]
  module

/-- The arbitrary-special-point Hodge action is an algebraic real
representation of the Deligne algebra `ℂ`.  This packages the additive,
scalar, unit, and multiplicative identities for `aI + bJ` in the exact form
needed to construct the corresponding morphism of represented unit groups. -/
noncomputable def hodgeAlgebraHom (J : HodgeDomain) :
    ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := hodgeMatrix J
  map_zero' := by
    simp [hodgeMatrix]
  map_one' := hodgeMatrix_one J
  map_add' z w := by
    simp only [hodgeMatrix, Complex.add_re, Complex.add_im]
    module
  map_mul' := hodgeMatrix_mul J
  commutes' r := by
    simpa [hodgeMatrix] using!
      (Algebra.algebraMap_eq_smul_one r :
        algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r = r • 1).symm

/-- The algebra representation sends the Deligne imaginary generator to the
actual complex structure represented by the Hodge point.  This is the
generator equation needed to identify the represented unit-group morphism at
the distinguished imaginary point. -/
@[simp] theorem hodgeAlgebraHom_I (J : HodgeDomain) :
    hodgeAlgebraHom J Complex.I = J.1 := by
  simp [hodgeAlgebraHom, hodgeMatrix]

noncomputable local instance : HopfAlgebra ℝ DeligneTorus.A :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

/-- The universal Deligne-torus matrix, conjugated by the change of basis
representing `J`.  Unlike `hodgeUnitsToRealGL2`, this is an invertible matrix
over the actual Deligne coordinate ring and therefore determines the
coordinate-algebra map of the eventual represented Hodge morphism. -/
noncomputable def hodgeUniversalRealGL2 (J : HodgeDomain) :
    Matrix.GeneralLinearGroup (Fin 2) DeligneTorus.affineGroup.Coord :=
  let g := Matrix.GeneralLinearGroup.map
    (algebraMap ℝ DeligneTorus.affineGroup.Coord)
    (hodgeConjugator J.1 J.2)
  let u := GeneralLinearCoordinate.affineGroupPointsMulEquiv
    (Fin 2) ℝ
      (DeligneTorus.inclusion :
        DeligneTorus.ambientGroup.Coord →ₐ[ℝ]
          DeligneTorus.affineGroup.Coord)
  g * u * g⁻¹

/-- Entry formula for the conjugated universal Deligne matrix.  It exposes
the candidate represented Hodge pullback as the expected fixed-basis
conjugation of the universal complex-multiplication matrix. -/
theorem hodgeUniversalRealGL2_apply (J : HodgeDomain) (i j : Fin 2) :
    hodgeUniversalRealGL2 J i j =
      ∑ a, ∑ b,
        algebraMap ℝ DeligneTorus.affineGroup.Coord
            ((hodgeConjugator J.1 J.2 : Matrix (Fin 2) (Fin 2) ℝ) i a) *
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ a b) *
          algebraMap ℝ DeligneTorus.affineGroup.Coord
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) b j) := by
  have hmapInv (b j : Fin 2) :
      (((hodgeConjugator J.1 J.2 : Matrix (Fin 2) (Fin 2) ℝ).map
          (algebraMap ℝ DeligneTorus.affineGroup.Coord))⁻¹) b j =
        algebraMap ℝ DeligneTorus.affineGroup.Coord
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) b j) := by
    let f := algebraMap ℝ DeligneTorus.affineGroup.Coord
    let g := hodgeConjugator J.1 J.2
    calc
      ((g : Matrix (Fin 2) (Fin 2) ℝ).map f)⁻¹ b j =
          ((↑((Matrix.GeneralLinearGroup.map f g)⁻¹) :
            Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord) b j) := by
        rw [Matrix.GeneralLinearGroup.coe_inv]
        apply congrArg (fun M : Matrix (Fin 2) (Fin 2)
          DeligneTorus.affineGroup.Coord => M⁻¹ b j)
        ext x y
        rfl
      _ = ((↑(Matrix.GeneralLinearGroup.map f g⁻¹) :
            Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord) b j) := by
        rw [Matrix.GeneralLinearGroup.map_inv]
      _ = f (((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) b j) := rfl
      _ = algebraMap ℝ DeligneTorus.affineGroup.Coord
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) b j) := by
        dsimp [f, g]
        rw [Matrix.GeneralLinearGroup.coe_inv]
  change ((Matrix.GeneralLinearGroup.map
      (algebraMap ℝ DeligneTorus.affineGroup.Coord)
      (hodgeConjugator J.1 J.2) :
        Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord) *
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℝ
          (DeligneTorus.inclusion :
            DeligneTorus.ambientGroup.Coord →ₐ[ℝ]
              DeligneTorus.affineGroup.Coord) :
          Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord) *
      (Matrix.GeneralLinearGroup.map
        (algebraMap ℝ DeligneTorus.affineGroup.Coord)
        (hodgeConjugator J.1 J.2)⁻¹ :
          Matrix (Fin 2) (Fin 2) DeligneTorus.affineGroup.Coord)) i j = _
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  simp [GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv, mul_assoc]
  congr 2
  try exact hmapInv b j

/-- The coordinate-algebra pullback candidate for the arbitrary-`J`
represented Hodge morphism into direct real `GL₂`.  Its remaining upgrade to
a Hopf morphism is exactly the counit/comultiplication compatibility of the
conjugated universal matrix. -/
noncomputable def hodgeUniversalAmbientPullback (J : HodgeDomain) :
    DeligneTorus.ambientGroup.Coord →ₐ[ℝ]
      DeligneTorus.affineGroup.Coord :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 2) ℝ
    (hodgeUniversalRealGL2 J)

@[simp] theorem hodgeUniversalAmbientPullback_entry
    (J : HodgeDomain) (i j : Fin 2) :
    hodgeUniversalAmbientPullback J
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) =
      hodgeUniversalRealGL2 J i j := by
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 2) ℝ
    (hodgeUniversalRealGL2 J) i j

/-- The candidate universal Hodge pullback preserves the Hopf counit on the
matrix-coordinate generators.  This is the generator calculation needed for
the counit field of the represented Deligne-to-`GL₂` morphism. -/
theorem hodgeUniversalAmbientPullback_counit_entry
    (J : HodgeDomain) (i j : Fin 2) :
    Coalgebra.counit (R := ℝ)
        (hodgeUniversalAmbientPullback J
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) ℝ
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j) := by
  rw [hodgeUniversalAmbientPullback_entry, hodgeUniversalRealGL2_apply]
  rw [GeneralLinearCoordinate.counitAlgHom_entry]
  have hlift :
      (∑ a, ∑ b,
        algebraMap ℝ DeligneTorus.affineGroup.Coord
            ((hodgeConjugator J.1 J.2 :
              Matrix (Fin 2) (Fin 2) ℝ) i a) *
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ a b) *
          algebraMap ℝ DeligneTorus.affineGroup.Coord
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) b j)) =
        DeligneTorus.shapeHopfIdeal.mkAlgHom
          (∑ a, ∑ b,
            algebraMap ℝ DeligneTorus.A
                ((hodgeConjugator J.1 J.2 :
                  Matrix (Fin 2) (Fin 2) ℝ) i a) *
              GeneralLinearCoordinate.entry (Fin 2) ℝ a b *
              algebraMap ℝ DeligneTorus.A
                (((hodgeConjugator J.1 J.2)⁻¹ :
                  Matrix (Fin 2) (Fin 2) ℝ) b j)) := by
    simp only [map_sum, map_mul, AlgHom.commutes]
    rfl
  rw [hlift]
  change DeligneTorus.shapeHopfIdeal.counitQuot
      (DeligneTorus.shapeHopfIdeal.mkAlgHom _) = _
  rw [HopfIdeal.counitQuot_mk]
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) ℝ _ = _
  simp only [map_sum, map_mul, AlgHom.commutes,
    GeneralLinearCoordinate.counitAlgHom_entry]
  calc
    (∑ a, ∑ b,
        ((hodgeConjugator J.1 J.2 : Matrix (Fin 2) (Fin 2) ℝ) i a) *
          (if a = b then 1 else 0) *
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) b j)) =
        ∑ a, ((hodgeConjugator J.1 J.2 :
          Matrix (Fin 2) (Fin 2) ℝ) i a) *
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) a j) := by
          apply Finset.sum_congr rfl
          intro a _
          simp
    _ = (((hodgeConjugator J.1 J.2 :
          Matrix.GeneralLinearGroup (Fin 2) ℝ) :
            Matrix (Fin 2) (Fin 2) ℝ) *
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix.GeneralLinearGroup (Fin 2) ℝ) :
              Matrix (Fin 2) (Fin 2) ℝ)) i j := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro a _
        rw [Matrix.GeneralLinearGroup.coe_inv]
    _ = if i = j then 1 else 0 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul]
        simp [Matrix.one_apply]

/-- Comultiplication of one scalar-conjugated Deligne matrix entry.  This is
the termwise coalgebra calculation used when expanding the arbitrary-`J`
Hodge pullback; the remaining generator proof contracts the two finite sums
through the inverse conjugator. -/
theorem comul_scalar_mul_inclusion_mul_scalar
    (c d : ℝ) (a b : Fin 2) :
    Coalgebra.comul (R := ℝ)
        (algebraMap ℝ DeligneTorus.affineGroup.Coord c *
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ a b) *
          algebraMap ℝ DeligneTorus.affineGroup.Coord d) =
      ∑ r,
        (algebraMap ℝ DeligneTorus.affineGroup.Coord c *
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ a r) *
          algebraMap ℝ DeligneTorus.affineGroup.Coord d) ⊗ₜ[ℝ]
        DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r b) := by
  have hlift :
      algebraMap ℝ DeligneTorus.affineGroup.Coord c *
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ a b) *
          algebraMap ℝ DeligneTorus.affineGroup.Coord d =
        DeligneTorus.shapeHopfIdeal.mkAlgHom
          (algebraMap ℝ DeligneTorus.A c *
            GeneralLinearCoordinate.entry (Fin 2) ℝ a b *
            algebraMap ℝ DeligneTorus.A d) := by
    simp only [map_mul, AlgHom.commutes]
    rfl
  rw [hlift]
  change DeligneTorus.shapeHopfIdeal.comulQuot
      (DeligneTorus.shapeHopfIdeal.mkAlgHom _) = _
  rw [HopfIdeal.comulQuot_mk]
  have hsource :
      GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
          (algebraMap ℝ DeligneTorus.A c *
            GeneralLinearCoordinate.entry (Fin 2) ℝ a b *
            algebraMap ℝ DeligneTorus.A d) =
        ∑ r,
          (algebraMap ℝ DeligneTorus.A c *
            GeneralLinearCoordinate.entry (Fin 2) ℝ a r *
            algebraMap ℝ DeligneTorus.A d) ⊗ₜ[ℝ]
          GeneralLinearCoordinate.entry (Fin 2) ℝ r b := by
    rw [map_mul, map_mul, AlgHom.commutes,
      GeneralLinearCoordinate.comulAlgHom_entry, AlgHom.commutes]
    simp only [Algebra.TensorProduct.algebraMap_apply, Finset.mul_sum,
      Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  change TensorProduct.map DeligneTorus.shapeHopfIdeal.mkLin
      DeligneTorus.shapeHopfIdeal.mkLin
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
        (algebraMap ℝ DeligneTorus.A c *
          GeneralLinearCoordinate.entry (Fin 2) ℝ a b *
          algebraMap ℝ DeligneTorus.A d)) = _
  rw [hsource]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rfl

/-- Entrywise contraction of the inverse Hodge conjugator with the Hodge
conjugator. This is the exact middle-sum identity used in the
comultiplication law for hodgeUniversalAmbientPullback. -/
theorem hodgeConjugator_inv_mul_apply
    (J : HodgeDomain) (r p : Fin 2) :
    (∑ k,
      (((hodgeConjugator J.1 J.2)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℝ) r k) *
        ((hodgeConjugator J.1 J.2 :
          Matrix (Fin 2) (Fin 2) ℝ) k p)) =
      if r = p then 1 else 0 := by
  rw [← Matrix.mul_apply]
  rw [← Matrix.GeneralLinearGroup.coe_inv]
  rw [← Matrix.GeneralLinearGroup.coe_mul]
  simp [Matrix.one_apply]

/-- Tensor-level contraction of the inverse Hodge conjugator with the Hodge
conjugator.  This moves the two scalar factors across the balanced tensor
product before applying `hodgeConjugator_inv_mul_apply`, avoiding an expansion
in a tensor basis in the comultiplication calculation. -/
theorem hodgeConjugator_tensor_contraction
    (J : HodgeDomain) (u v : DeligneTorus.affineGroup.Coord)
    (r k : Fin 2) :
    (∑ p,
      (u * algebraMap ℝ DeligneTorus.affineGroup.Coord
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) r p)) ⊗ₜ[ℝ]
        (algebraMap ℝ DeligneTorus.affineGroup.Coord
            ((hodgeConjugator J.1 J.2 :
              Matrix (Fin 2) (Fin 2) ℝ) p k) * v)) =
      if r = k then u ⊗ₜ[ℝ] v else 0 := by
  simp_rw [mul_comm u]
  simp_rw [← Algebra.smul_def]
  simp_rw [TensorProduct.smul_tmul_smul]
  rw [← Finset.sum_smul]
  rw [hodgeConjugator_inv_mul_apply]
  split <;> simp_all

/-- Reassociate the five finite sums in the conjugated universal matrix
comultiplication and contract the middle conjugator index.  This is the
finite-sum identity needed to compare the two sides of the entry-generator
comultiplication law without expanding the `Fin 2` coordinates. -/
theorem hodgeConjugator_five_sum_contraction
    (J : HodgeDomain)
    (U V : Fin 2 → Fin 2 → DeligneTorus.affineGroup.Coord) :
    (∑ k, ∑ a, ∑ r, ∑ p, ∑ b,
      (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) r k)) ⊗ₜ[ℝ]
        (algebraMap ℝ DeligneTorus.affineGroup.Coord
            ((hodgeConjugator J.1 J.2 :
              Matrix (Fin 2) (Fin 2) ℝ) k p) * V p b)) =
      ∑ a, ∑ r, ∑ b, U a r ⊗ₜ[ℝ] V r b := by
  have hreorder :
      (∑ k, ∑ a, ∑ r, ∑ p, ∑ b,
        (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) r k)) ⊗ₜ[ℝ]
          (algebraMap ℝ DeligneTorus.affineGroup.Coord
              ((hodgeConjugator J.1 J.2 :
                Matrix (Fin 2) (Fin 2) ℝ) k p) * V p b)) =
        ∑ a, ∑ r, ∑ p, ∑ b, ∑ k,
          (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
              (((hodgeConjugator J.1 J.2)⁻¹ :
                Matrix (Fin 2) (Fin 2) ℝ) r k)) ⊗ₜ[ℝ]
            (algebraMap ℝ DeligneTorus.affineGroup.Coord
                ((hodgeConjugator J.1 J.2 :
                  Matrix (Fin 2) (Fin 2) ℝ) k p) * V p b) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_comm]
  rw [hreorder]
  have hcollapse :
      (∑ a, ∑ r, ∑ p, ∑ b, ∑ k,
        (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) r k)) ⊗ₜ[ℝ]
          (algebraMap ℝ DeligneTorus.affineGroup.Coord
              ((hodgeConjugator J.1 J.2 :
                Matrix (Fin 2) (Fin 2) ℝ) k p) * V p b)) =
        ∑ a, ∑ r, ∑ p, ∑ b,
          if r = p then U a r ⊗ₜ[ℝ] V p b else 0 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro b _
    exact hodgeConjugator_tensor_contraction J (U a r) (V p b) r p
  rw [hcollapse]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  simp

/-- The arbitrary-Hodge pullback preserves comultiplication on every ambient
`GL₂` matrix-coordinate generator.  This is the exact generator law needed to
upgrade the conjugated universal matrix from an algebra map to a represented
Deligne-to-`GL₂` morphism. -/
theorem hodgeUniversalAmbientPullback_comul_entry
    (J : HodgeDomain) (i j : Fin 2) :
    Coalgebra.comul (R := ℝ)
        (hodgeUniversalAmbientPullback J
          (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
      ∑ k,
        hodgeUniversalAmbientPullback J
            (GeneralLinearCoordinate.entry (Fin 2) ℝ i k) ⊗ₜ[ℝ]
          hodgeUniversalAmbientPullback J
            (GeneralLinearCoordinate.entry (Fin 2) ℝ k j) := by
  rw [hodgeUniversalAmbientPullback_entry, hodgeUniversalRealGL2_apply]
  simp only [map_sum]
  simp_rw [comul_scalar_mul_inclusion_mul_scalar]
  simp_rw [hodgeUniversalAmbientPullback_entry,
    hodgeUniversalRealGL2_apply]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
  let U : Fin 2 → Fin 2 → DeligneTorus.affineGroup.Coord := fun a r ↦
    algebraMap ℝ DeligneTorus.affineGroup.Coord
        ((hodgeConjugator J.1 J.2 : Matrix (Fin 2) (Fin 2) ℝ) i a) *
      DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ a r)
  let V : Fin 2 → Fin 2 → DeligneTorus.affineGroup.Coord := fun r b ↦
    DeligneTorus.inclusion
        (GeneralLinearCoordinate.entry (Fin 2) ℝ r b) *
      algebraMap ℝ DeligneTorus.affineGroup.Coord
        (((hodgeConjugator J.1 J.2)⁻¹ :
          Matrix (Fin 2) (Fin 2) ℝ) b j)
  have hleft :
      (∑ a, ∑ b, ∑ r,
        (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
            (((hodgeConjugator J.1 J.2)⁻¹ :
              Matrix (Fin 2) (Fin 2) ℝ) b j)) ⊗ₜ[ℝ]
          DeligneTorus.inclusion
            (GeneralLinearCoordinate.entry (Fin 2) ℝ r b)) =
        ∑ a, ∑ r, ∑ b, U a r ⊗ₜ[ℝ] V r b := by
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    rw [mul_comm (U a r)]
    rw [← Algebra.smul_def]
    rw [TensorProduct.smul_tmul]
    simp [V, Algebra.smul_def, mul_comm]
  change (∑ a, ∑ b, ∑ r,
      (U a r * algebraMap ℝ DeligneTorus.affineGroup.Coord
          (((hodgeConjugator J.1 J.2)⁻¹ :
            Matrix (Fin 2) (Fin 2) ℝ) b j)) ⊗ₜ[ℝ]
        DeligneTorus.inclusion
          (GeneralLinearCoordinate.entry (Fin 2) ℝ r b)) = _
  rw [hleft, ← hodgeConjugator_five_sum_contraction J U V]
  simp only [U, V, mul_assoc, Fin.sum_univ_two]
  abel

/-- The universal Hodge pullback preserves the counit as an equality of
algebra maps.  This is the packaging form required by a represented affine
group morphism, obtained from the generator calculation above. -/
theorem hodgeUniversalAmbientPullback_counit
    (J : HodgeDomain) :
    DeligneTorus.shapeHopfIdeal.counitQuot.comp
        (hodgeUniversalAmbientPullback J) =
      GeneralLinearCoordinate.counitAlgHom (Fin 2) ℝ := by
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℝ
  intro i j
  exact hodgeUniversalAmbientPullback_counit_entry J i j

/-- The universal Hodge pullback preserves comultiplication as an equality of
algebra maps.  This upgrades the generator calculation to the second Hopf law
required by the represented Deligne-to-`GL₂` morphism. -/
theorem hodgeUniversalAmbientPullback_comul
    (J : HodgeDomain) :
    DeligneTorus.shapeHopfIdeal.comulQuot.comp
        (hodgeUniversalAmbientPullback J) =
      (Algebra.TensorProduct.map (hodgeUniversalAmbientPullback J)
          (hodgeUniversalAmbientPullback J)).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ) := by
  apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℝ
  intro i j
  change Coalgebra.comul (R := ℝ)
      (hodgeUniversalAmbientPullback J
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j)) =
    (Algebra.TensorProduct.map (hodgeUniversalAmbientPullback J)
      (hodgeUniversalAmbientPullback J))
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
        (GeneralLinearCoordinate.entry (Fin 2) ℝ i j))
  rw [GeneralLinearCoordinate.comulAlgHom_entry, map_sum]
  simp_rw [Algebra.TensorProduct.map_tmul]
  exact hodgeUniversalAmbientPullback_comul_entry J i j

/-- The represented algebraic Hodge morphism attached to an arbitrary complex
structure `J`: the universal Deligne-torus matrix, conjugated into the direct
real `GL₂` determined by `J`. -/
noncomputable def hodgeUniversalHom (J : HodgeDomain) :
    AffineGroupHopf.Hom DeligneTorus.affineGroup
      DeligneTorus.ambientGroup where
  toFun := hodgeUniversalAmbientPullback J
  map_add' := map_add (hodgeUniversalAmbientPullback J)
  map_smul' := map_smul (hodgeUniversalAmbientPullback J)
  counit_comp := by
    ext x
    exact DFunLike.congr_fun (hodgeUniversalAmbientPullback_counit J) x
  map_comp_comul := by
    ext x
    exact (DFunLike.congr_fun (hodgeUniversalAmbientPullback_comul J) x).symm
  map_one' := map_one (hodgeUniversalAmbientPullback J)
  map_mul' := map_mul (hodgeUniversalAmbientPullback J)

/-- The determinant of the arbitrary-`J` Hodge matrix is the complex norm.
In particular, a nonzero complex number acts by an invertible represented
matrix.  This is the exact invertibility prerequisite for packaging
`hodgeMatrix_mul` as the real-point map of the arbitrary-special-point
Deligne morphism. -/
theorem hodgeMatrix_det (J : HodgeDomain) (z : ℂ) :
    Matrix.det (hodgeMatrix J z) = z.re ^ 2 + z.im ^ 2 := by
  let g := hodgeConjugator J.1 J.2
  have hJ : J.1 = g * hImaginaryMatrix * g⁻¹ :=
    hodgeConjugator_spec J.1 J.2
  have hJ_matrix :
      (J.1 : Matrix (Fin 2) (Fin 2) ℝ) =
        (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    simpa using! congrArg (fun u : RealGL2 =>
      (u : Matrix (Fin 2) (Fin 2) ℝ)) hJ
  rw [hodgeMatrix, hJ_matrix]
  have hconj :
      z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          z.im • ((g : Matrix (Fin 2) (Fin 2) ℝ) *
            (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ) *
            (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) =
        (g : Matrix (Fin 2) (Fin 2) ℝ) *
          (z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
            z.im • (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ)) *
          (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [Matrix.mul_assoc, mul_add, add_mul]
  rw [hconj, Matrix.det_mul, Matrix.det_mul]
  have hcancel :
      Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.det (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.det_mul]
    simp
  calc
    (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
          Matrix.det
            (z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
              z.im • (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ))) *
          Matrix.det (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.det
            (z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
              z.im • (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ)) *
          (Matrix.det (g : Matrix (Fin 2) (Fin 2) ℝ) *
            Matrix.det (g⁻¹ : Matrix (Fin 2) (Fin 2) ℝ)) := by
          ring
    _ = Matrix.det
        (z.re • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          z.im • (hImaginaryMatrix : Matrix (Fin 2) (Fin 2) ℝ)) := by
      rw [hcancel, mul_one]
    _ = z.re ^ 2 + z.im ^ 2 := by
      rw [hImaginaryMatrix_eq_complexMultiplication]
      simp [complexUnitsToGL2, complexImaginaryUnit,
        complexMultiplicationMatrix, Matrix.det_fin_two]
      ring

/-- The matrix representing multiplication by a complex unit at an arbitrary
Hodge point has nonzero determinant.  This is the exact certificate needed to
package `hodgeMatrix_mul` as a morphism into represented `GL₂(ℝ)`. -/
theorem hodgeMatrix_det_ne_zero (J : HodgeDomain) (z : ℂˣ) :
    Matrix.det (hodgeMatrix J (z : ℂ)) ≠ 0 := by
  rw [hodgeMatrix_det]
  intro hzero
  have hre : ((z : ℂ).re) = 0 := by
    nlinarith [sq_nonneg ((z : ℂ).re), sq_nonneg ((z : ℂ).im)]
  have him : ((z : ℂ).im) = 0 := by
    nlinarith [sq_nonneg ((z : ℂ).re), sq_nonneg ((z : ℂ).im)]
  apply z.ne_zero
  apply Complex.ext
  · simpa using! hre
  · simpa using! him

/-- Complex units act through the arbitrary Hodge complex structure `J` by
actual invertible real matrices.  Unlike the standard imaginary-point map,
this construction works at the exact represented special point. -/
noncomputable def hodgeUnitsToRealGL2 (J : HodgeDomain) :
    ℂˣ →* Matrix.GeneralLinearGroup (Fin 2) ℝ where
  toFun z := Matrix.GeneralLinearGroup.mk'' (hodgeMatrix J z)
    (isUnit_iff_ne_zero.mpr (hodgeMatrix_det_ne_zero J z))
  map_one' := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change hodgeMatrix J 1 i j =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    rw [hodgeMatrix_one]
  map_mul' z w := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change hodgeMatrix J ((z * w : ℂˣ) : ℂ) i j =
      (hodgeMatrix J (z : ℂ) * hodgeMatrix J (w : ℂ)) i j
    rw [Units.val_mul, hodgeMatrix_mul]

/-- The arbitrary-`J` Hodge action as points of the actual represented
ambient group `GL₂/ℚ`.  This is the point map that the algebraic morphism
through `realTorus J hJ` must lift. -/
noncomputable def hodgeUnitsToAmbientPoints (J : HodgeDomain) :
    ℂˣ →* RationalMatrixCentralizer.ambientGroup.Points ℝ :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).symm.toMonoidHom.comp (hodgeUnitsToRealGL2 J)

@[simp] theorem hodgeUnitsToAmbientPoints_matrix (J : HodgeDomain)
    (z : ℂˣ) :
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (hodgeUnitsToAmbientPoints J z) : Matrix (Fin 2) (Fin 2) ℝ) =
        hodgeMatrix J (z : ℂ) := by
  simp [hodgeUnitsToAmbientPoints, hodgeUnitsToRealGL2]

/-- Every complex unit in the arbitrary-`J` Hodge image lies in the exact
rational centralizer evaluated on `ℝ`.  This is the pointwise factorization
premise for constructing the algebraic Deligne-torus morphism through
`realTorus J hJ`. -/
theorem hodgeUnitsToAmbientPoints_mem_centralizer (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) (z : ℂˣ) :
    hodgeUnitsToAmbientPoints J z ∈ (closedSubgroup J hJ).points ℝ := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  simpa only [hodgeUnitsToAmbientPoints_matrix, hodgeMatrix] using!
    hodgeLinearCombination_commutes J hJ (z : ℂ).re (z : ℂ).im

/-- The full arbitrary-`J` Hodge action lifted multiplicatively from ambient
points to points of its exact rational centralizer torus. -/
noncomputable def hodgeUnitsToRationalTorusPoints (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    ℂˣ →* (rationalTorus J hJ).Points ℝ where
  toFun z := Classical.choose
    (hodgeUnitsToAmbientPoints_mem_centralizer J hJ z)
  map_one' := by
    apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
      (closedSubgroup J hJ) ℝ
    simpa using! Classical.choose_spec
      (hodgeUnitsToAmbientPoints_mem_centralizer J hJ 1)
  map_mul' z w := by
    apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
      (closedSubgroup J hJ) ℝ
    calc
      _ = hodgeUnitsToAmbientPoints J (z * w) :=
        Classical.choose_spec
          (hodgeUnitsToAmbientPoints_mem_centralizer J hJ (z * w))
      _ = hodgeUnitsToAmbientPoints J z *
          hodgeUnitsToAmbientPoints J w := map_mul _ z w
      _ = _ := by
        rw [map_mul,
          Classical.choose_spec
          (hodgeUnitsToAmbientPoints_mem_centralizer J hJ z),
          Classical.choose_spec
            (hodgeUnitsToAmbientPoints_mem_centralizer J hJ w)]

/-- The exact-centralizer lift after scalar extension to the represented real
torus. -/
noncomputable def hodgeUnitsToRealTorus (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    ℂˣ →* (realTorus J hJ).Points ℝ :=
  (AffineGroupHopf.pointsBaseChangeEquiv
      (rationalTorus J hJ) ℝ ℝ).symm.toMonoidHom.comp
    (hodgeUnitsToRationalTorusPoints J hJ)

/-- The lifted Hodge action composes with the exact centralizer inclusion to
the scalar extension of the represented ambient Hodge action. -/
theorem realInclusion_hodgeUnitsToRealTorus (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) (z : ℂˣ) :
    AffineGroupHopf.Hom.pointsMap (realInclusion J hJ)
      (hodgeUnitsToRealTorus J hJ z) =
        (AffineGroupHopf.pointsBaseChangeEquiv
          RationalMatrixCentralizer.ambientGroup ℝ ℝ).symm
            (hodgeUnitsToAmbientPoints J z) := by
  apply (AffineGroupHopf.pointsBaseChangeEquiv
    RationalMatrixCentralizer.ambientGroup ℝ ℝ).injective
  rw [AffineGroupHopf.pointsBaseChangeEquiv_naturality]
  simpa [hodgeUnitsToRealTorus, hodgeUnitsToRationalTorusPoints] using!
    Classical.choose_spec
      (hodgeUnitsToAmbientPoints_mem_centralizer J hJ z)

/-- The Hodge complex structure at an arbitrary special point, now as an
actual point of the real base change of its exact rational centralizer torus.
This is the required image of the Deligne imaginary point in the eventual
factorization of the full Hodge morphism. -/
noncomputable def hodgeTorusPoint (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    (realTorus J hJ).Points ℝ :=
  (AffineGroupHopf.pointsBaseChangeEquiv
    (rationalTorus J hJ) ℝ ℝ).symm
      (Classical.choose (hodgeRealPoint_mem_centralizer J hJ))

/-- The represented torus point above `J` maps to the base-changed ambient
`GL₂` point defined by the Hodge complex structure. -/
theorem realInclusion_hodgeTorusPoint (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    AffineGroupHopf.Hom.pointsMap (realInclusion J hJ)
      (hodgeTorusPoint J hJ) =
        (AffineGroupHopf.pointsBaseChangeEquiv
          RationalMatrixCentralizer.ambientGroup ℝ ℝ).symm
            (hodgeRealPoint J) := by
  apply (AffineGroupHopf.pointsBaseChangeEquiv
    RationalMatrixCentralizer.ambientGroup ℝ ℝ).injective
  rw [AffineGroupHopf.pointsBaseChangeEquiv_naturality]
  simpa [hodgeTorusPoint, realInclusion] using!
    (Classical.choose_spec (hodgeRealPoint_mem_centralizer J hJ))

/-- The full lifted Hodge action sends the Deligne imaginary unit to the
distinguished point represented by the special complex structure `J`.  This
is the exact point condition that the eventual algebraic factorization through
`realTorus J hJ` must satisfy. -/
theorem hodgeUnitsToRealTorus_imaginary (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    hodgeUnitsToRealTorus J hJ complexImaginaryUnit =
      hodgeTorusPoint J hJ := by
  apply (AffineGroupHopf.pointsBaseChangeEquiv
    (rationalTorus J hJ) ℝ ℝ).injective
  apply AffineGroupHopf.ClosedSubgroup.inclusion_pointsMap_injective
    (closedSubgroup J hJ) ℝ
  have hleft :
      (AffineGroupHopf.pointsBaseChangeEquiv
        (rationalTorus J hJ) ℝ ℝ)
          (hodgeUnitsToRealTorus J hJ complexImaginaryUnit) =
        hodgeUnitsToRationalTorusPoints J hJ complexImaginaryUnit := by
    simpa only [hodgeUnitsToRealTorus, MonoidHom.coe_comp,
      Function.comp_apply] using!
        (AffineGroupHopf.pointsBaseChangeEquiv
          (rationalTorus J hJ) ℝ ℝ).apply_symm_apply
            (hodgeUnitsToRationalTorusPoints J hJ complexImaginaryUnit)
  have hright :
      (AffineGroupHopf.pointsBaseChangeEquiv
        (rationalTorus J hJ) ℝ ℝ) (hodgeTorusPoint J hJ) =
        Classical.choose (hodgeRealPoint_mem_centralizer J hJ) := by
    simpa only [hodgeTorusPoint] using!
      (AffineGroupHopf.pointsBaseChangeEquiv
        (rationalTorus J hJ) ℝ ℝ).apply_symm_apply
          (Classical.choose (hodgeRealPoint_mem_centralizer J hJ))
  rw [hleft, hright]
  calc
    _ = hodgeUnitsToAmbientPoints J complexImaginaryUnit :=
      Classical.choose_spec
        (hodgeUnitsToAmbientPoints_mem_centralizer J hJ
          complexImaginaryUnit)
    _ = hodgeRealPoint J := by
      apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℚ).injective
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      rw [show
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
            (hodgeUnitsToAmbientPoints J complexImaginaryUnit) :
              Matrix (Fin 2) (Fin 2) ℝ) =
            hodgeMatrix J (complexImaginaryUnit : ℂ) from
          hodgeUnitsToAmbientPoints_matrix J complexImaginaryUnit]
      simp [hodgeRealPoint, hodgeMatrix, complexImaginaryUnit]
    _ = _ :=
      (Classical.choose_spec (hodgeRealPoint_mem_centralizer J hJ)).symm

/-- The matrix selected from a special Hodge point is genuinely non-scalar.
This is the rank-two input needed to identify its represented centralizer with
the units of a quadratic commutative algebra, rather than with all of `GL₂`. -/
theorem witnessMatrix_not_scalar (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    witnessMatrix J hJ ∉ Set.range (Matrix.scalar (Fin 2)) := by
  intro hscalar
  apply (Classical.choose_spec hJ).2
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  change RationalMatrixCentralizer.witnessMatrix (Classical.choose hJ) ∈ _
  exact hscalar

/-- The represented rational points of the special witness centralizer commute
as matrices.  This consumes witness non-scalarity at the actual centralizer
selected by the special Hodge point. -/
theorem rationalPointMatrices_commute (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J)
    (g k : RationalMatrixCentralizer.ambientGroup.Points ℚ)
    (hg : g ∈ (closedSubgroup J hJ).points ℚ)
    (hk : k ∈ (closedSubgroup J hJ).points ℚ) :
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        Matrix (Fin 2) (Fin 2) ℚ) *
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ k :
        Matrix (Fin 2) (Fin 2) ℚ) =
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ k :
        Matrix (Fin 2) (Fin 2) ℚ) *
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g :
        Matrix (Fin 2) (Fin 2) ℚ) := by
  apply RationalMatrixCentralizer.commute_of_commutes_of_not_scalar
    (witnessMatrix J hJ)
  · exact witnessMatrix_not_scalar J hJ
  · exact (RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes
      (witnessMatrix J hJ) g).mp hg
  · exact (RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes
      (witnessMatrix J hJ) k).mp hk

/-- The quadratic field cut out by a special witness embeds in its exact
rational matrix commutant, with the adjoined root represented by the witness
matrix itself. -/
noncomputable def specialQuadraticFieldToCommutant
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    SpecialQuadraticField J hJ →ₐ[ℚ]
      RationalMatrixCentralizer.commutantAlgebra (witnessMatrix J hJ) := by
  let Q := witnessMatrix J hJ
  let hQ := witnessMatrix_not_scalar J hJ
  letI : CommRing (RationalMatrixCentralizer.commutantAlgebra Q) :=
    RationalMatrixCentralizer.commutantCommRing Q hQ
  apply AdjoinRoot.liftAlgHom _ (Algebra.ofId ℚ _)
    (RationalMatrixCentralizer.commutantGenerator Q)
  apply Subtype.ext
  simpa [Q, RationalMatrixCentralizer.commutantGenerator,
    RationalMatrixCentralizer.witnessMatrix, witnessMatrix,
    specialWitnessPolynomial, Matrix.charpoly_fin_two,
    sub_eq_add_neg] using Matrix.aeval_self_charpoly Q

/-- The adjoined quadratic generator is realized by the selected rational
special-point witness. -/
theorem specialQuadraticFieldToCommutant_root
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    specialQuadraticFieldToCommutant J hJ
        (AdjoinRoot.root
          (specialWitnessPolynomial (specialWitness J hJ))) =
      RationalMatrixCentralizer.commutantGenerator
        (witnessMatrix J hJ) := by
  let Q := witnessMatrix J hJ
  let hQ := witnessMatrix_not_scalar J hJ
  letI : CommRing (RationalMatrixCentralizer.commutantAlgebra Q) :=
    RationalMatrixCentralizer.commutantCommRing Q hQ
  change specialQuadraticFieldToCommutant J hJ
      (AdjoinRoot.root
        (specialWitnessPolynomial (specialWitness J hJ))) =
    RationalMatrixCentralizer.commutantGenerator Q
  unfold specialQuadraticFieldToCommutant
  apply AdjoinRoot.liftAlgHom_root

/-- The quadratic field is faithfully represented in the witness
commutant. -/
theorem specialQuadraticFieldToCommutant_injective
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    Function.Injective (specialQuadraticFieldToCommutant J hJ) :=
  (specialQuadraticFieldToCommutant J hJ).injective

/-- Every rational matrix commuting with the special witness is represented
by an element of its quadratic field. -/
theorem specialQuadraticFieldToCommutant_surjective
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    Function.Surjective (specialQuadraticFieldToCommutant J hJ) := by
  intro X
  obtain ⟨a, b, hX⟩ :=
    RationalMatrixCentralizer.exists_eq_scalar_add_smul_of_commutes_of_not_scalar
      (witnessMatrix J hJ) X.1 (witnessMatrix_not_scalar J hJ) X.2
  refine ⟨algebraMap ℚ (SpecialQuadraticField J hJ) a +
      b • AdjoinRoot.root
        (specialWitnessPolynomial (specialWitness J hJ)), ?_⟩
  apply Subtype.ext
  rw [map_add, map_smul, specialQuadraticFieldToCommutant_root,
    AlgHom.commutes]
  simpa [RationalMatrixCentralizer.commutantGenerator,
    Algebra.algebraMap_eq_smul_one] using hX.symm

/-- The quadratic field of an arbitrary modular special Hodge point is the
exact rational matrix algebra commuting with its selected noncentral witness.
This is the algebra-level identification whose unit group supplies the
rational points of the corresponding CM torus. -/
noncomputable def specialQuadraticFieldEquivCommutant
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    SpecialQuadraticField J hJ ≃ₐ[ℚ]
      RationalMatrixCentralizer.commutantAlgebra (witnessMatrix J hJ) :=
  AlgEquiv.ofBijective (specialQuadraticFieldToCommutant J hJ)
    ⟨specialQuadraticFieldToCommutant_injective J hJ,
      specialQuadraticFieldToCommutant_surjective J hJ⟩

theorem specialQuadraticFieldEquivCommutant_apply
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    (x : SpecialQuadraticField J hJ) :
    specialQuadraticFieldEquivCommutant J hJ x =
      specialQuadraticFieldToCommutant J hJ x :=
  rfl

/-- Under the exact algebra equivalence, the adjoined quadratic generator is
the selected rational witness matrix. -/
theorem specialQuadraticFieldEquivCommutant_root
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    specialQuadraticFieldEquivCommutant J hJ
        (AdjoinRoot.root
          (specialWitnessPolynomial (specialWitness J hJ))) =
      RationalMatrixCentralizer.commutantGenerator
        (witnessMatrix J hJ) :=
  specialQuadraticFieldToCommutant_root J hJ

/-- A unit of the special quadratic field gives its exact represented
invertible matrix in the ambient rational `GL₂`. -/
noncomputable def specialQuadraticFieldUnitsToAmbient
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (SpecialQuadraticField J hJ)ˣ →*
      RationalMatrixCentralizer.ambientGroup.Points ℚ :=
  (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm.toMonoidHom.comp
    ((Units.map
      (RationalMatrixCentralizer.commutantAlgebra
        (witnessMatrix J hJ)).val.toMonoidHom).comp
      (Units.map
        (specialQuadraticFieldEquivCommutant J hJ).toMonoidHom))

theorem specialQuadraticFieldUnitsToAmbient_mem
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    (u : (SpecialQuadraticField J hJ)ˣ) :
    specialQuadraticFieldUnitsToAmbient J hJ u ∈
      (closedSubgroup J hJ).points ℚ := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  let U : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    Units.map
      (RationalMatrixCentralizer.commutantAlgebra
        (witnessMatrix J hJ)).val.toMonoidHom
      (Units.map
        (specialQuadraticFieldEquivCommutant J hJ).toMonoidHom u)
  have hU : GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (specialQuadraticFieldUnitsToAmbient J hJ u) = U :=
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv
      (Fin 2) ℚ).apply_symm_apply U
  rw [hU]
  have hc :
      ((specialQuadraticFieldEquivCommutant J hJ (u :
          SpecialQuadraticField J hJ) :
        RationalMatrixCentralizer.commutantAlgebra (witnessMatrix J hJ)) :
          Matrix (Fin 2) (Fin 2) ℚ) * witnessMatrix J hJ =
        witnessMatrix J hJ *
          (specialQuadraticFieldEquivCommutant J hJ (u :
            SpecialQuadraticField J hJ) :
              RationalMatrixCentralizer.commutantAlgebra
                (witnessMatrix J hJ)) :=
    (specialQuadraticFieldEquivCommutant J hJ (u :
      SpecialQuadraticField J hJ)).2
  simpa only [U, Units.coe_map] using! hc

/-- The represented rational points of the special centralizer are obtained
from quadratic-field units. -/
noncomputable def specialQuadraticFieldUnitsToRationalPoints
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (SpecialQuadraticField J hJ)ˣ →*
      (closedSubgroup J hJ).points ℚ :=
  MonoidHom.codRestrict
    (specialQuadraticFieldUnitsToAmbient J hJ)
    ((closedSubgroup J hJ).points ℚ)
    (specialQuadraticFieldUnitsToAmbient_mem J hJ)

theorem specialQuadraticFieldUnitsToRationalPoints_injective
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    Function.Injective (specialQuadraticFieldUnitsToRationalPoints J hJ) := by
  intro u v huv
  apply Units.ext
  apply (specialQuadraticFieldEquivCommutant J hJ).injective
  apply Subtype.ext
  have hpoints := congrArg
    (fun g : (closedSubgroup J hJ).points ℚ =>
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g.1) huv
  simpa [specialQuadraticFieldUnitsToRationalPoints,
    specialQuadraticFieldUnitsToAmbient] using congrArg Units.val hpoints

theorem specialQuadraticFieldUnitsToRationalPoints_surjective
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    Function.Surjective (specialQuadraticFieldUnitsToRationalPoints J hJ) := by
  intro g
  let M : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g.1
  have hM : (M : Matrix (Fin 2) (Fin 2) ℚ) * witnessMatrix J hJ =
      witnessMatrix J hJ * M :=
    (RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes
      (witnessMatrix J hJ) g.1).mp g.2
  have hMinv : (↑(M⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) * witnessMatrix J hJ =
      witnessMatrix J hJ * (↑(M⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) := by
    calc
      (↑(M⁻¹) : Matrix (Fin 2) (Fin 2) ℚ) * witnessMatrix J hJ =
          ↑(M⁻¹) * (witnessMatrix J hJ * ↑M) * ↑(M⁻¹) := by
            simp [mul_assoc]
      _ = ↑(M⁻¹) * (↑M * witnessMatrix J hJ) * ↑(M⁻¹) := by rw [hM]
      _ = witnessMatrix J hJ * ↑(M⁻¹) := by simp [mul_assoc]
  let c : (RationalMatrixCentralizer.commutantAlgebra
      (witnessMatrix J hJ))ˣ :=
    { val := ⟨M, hM⟩
      inv := ⟨↑(M⁻¹), hMinv⟩
      val_inv := by ext i j; exact congrArg (fun X => X i j) M.val_inv
      inv_val := by ext i j; exact congrArg (fun X => X i j) M.inv_val }
  let u : (SpecialQuadraticField J hJ)ˣ :=
    { val := (specialQuadraticFieldEquivCommutant J hJ).symm c
      inv := (specialQuadraticFieldEquivCommutant J hJ).symm c.inv
      val_inv := by
        calc
          (specialQuadraticFieldEquivCommutant J hJ).symm (c :
              RationalMatrixCentralizer.commutantAlgebra
                (witnessMatrix J hJ)) *
              (specialQuadraticFieldEquivCommutant J hJ).symm c.inv =
            (specialQuadraticFieldEquivCommutant J hJ).symm
              ((c : RationalMatrixCentralizer.commutantAlgebra
                (witnessMatrix J hJ)) * c.inv) :=
              ((specialQuadraticFieldEquivCommutant J hJ).symm.map_mul _ _).symm
          _ = 1 := by rw [Units.val_inv, map_one]
      inv_val := by
        calc
          (specialQuadraticFieldEquivCommutant J hJ).symm c.inv *
              (specialQuadraticFieldEquivCommutant J hJ).symm (c :
                RationalMatrixCentralizer.commutantAlgebra
                  (witnessMatrix J hJ)) =
            (specialQuadraticFieldEquivCommutant J hJ).symm
              (c.inv * (c :
                  RationalMatrixCentralizer.commutantAlgebra
                    (witnessMatrix J hJ))) :=
              ((specialQuadraticFieldEquivCommutant J hJ).symm.map_mul _ _).symm
          _ = 1 := by rw [Units.inv_val, map_one] }
  refine ⟨u, ?_⟩
  apply Subtype.ext
  change specialQuadraticFieldUnitsToAmbient J hJ u = g.1
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  apply Units.ext
  simpa [specialQuadraticFieldUnitsToAmbient, u, c, M]

/-- The units of the quadratic field attached to an arbitrary special Hodge
point are exactly the represented rational points of its centralizer torus. -/
noncomputable def specialQuadraticFieldUnitsEquivRationalPoints
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J) :
    (SpecialQuadraticField J hJ)ˣ ≃*
      (closedSubgroup J hJ).points ℚ :=
  MulEquiv.ofBijective (specialQuadraticFieldUnitsToRationalPoints J hJ)
    ⟨specialQuadraticFieldUnitsToRationalPoints_injective J hJ,
      specialQuadraticFieldUnitsToRationalPoints_surjective J hJ⟩

/-- Under the unit-group equivalence, the ambient rational matrix is exactly
the matrix supplied by the quadratic-field algebra representation. -/
theorem specialQuadraticFieldUnitsEquivRationalPoints_ambientMatrix
    (J : HodgeDomain) (hJ : IsSpecialHodgePoint J)
    (u : (SpecialQuadraticField J hJ)ˣ) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (specialQuadraticFieldUnitsEquivRationalPoints J hJ u).1 =
      Units.map
        (RationalMatrixCentralizer.commutantAlgebra
          (witnessMatrix J hJ)).val.toMonoidHom
        (Units.map
          (specialQuadraticFieldEquivCommutant J hJ).toMonoidHom u) := by
  change GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
      (specialQuadraticFieldUnitsToAmbient J hJ u) = _
  exact (GeneralLinearCoordinate.affineGroupPointsMulEquiv
    (Fin 2) ℚ).apply_symm_apply _

theorem specialWitness_mem_centralizer (J : HodgeDomain)
    (hJ : IsSpecialHodgePoint J) :
    specialWitness J hJ ∈ (closedSubgroup J hJ).points ℚ := by
  rw [RationalMatrixCentralizer.mem_closedSubgroup_points_iff_commutes]
  change witnessMatrix J hJ *
      (witnessMatrix J hJ).map (algebraMap ℚ ℚ) =
    (witnessMatrix J hJ).map (algebraMap ℚ ℚ) *
      witnessMatrix J hJ
  simp

end ModularCurveSpecialCentralizer
end VasiuICM
