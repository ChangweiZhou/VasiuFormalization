import RequestProject.Vasiu.ModularCurveSpecialPointQuadraticField
import RequestProject.Concrete.AffineClosedSubgroup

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
    simpa [M, N, Matrix.GeneralLinearGroup.coe_mul] using
      congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) A =>
        (g : Matrix (Fin 2) (Fin 2) A)) (mul_inv_cancel U)
  have hNM : N * M = 1 := by
    simpa [M, N, Matrix.GeneralLinearGroup.coe_mul] using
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
    ← relation_eq_matrix_apply] using h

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
        RingHom.ker (AffineGroupHopf.Points.toAlgHom g) := by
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
