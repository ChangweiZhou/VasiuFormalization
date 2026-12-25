import RequestProject.Concrete.AffineClosedSubgroup
import RequestProject.Concrete.GeneralLinearHopf
import RequestProject.Vasiu.DeligneTorusMatrix

set_option backward.isDefEq.respectTransparency false

/-!
# The Deligne torus as a closed subgroup of `GL_2/R`

The equations `x_00 = x_11` and `x_01 = -x_10` cut out the matrices of
complex multiplication.  This file proves that their ideal is a Hopf ideal,
packages the quotient as a represented affine closed subgroup, and identifies
its real points exactly with the faithful image of `C^x`.
-/

namespace VasiuICM

open scoped TensorProduct

namespace DeligneTorus

noncomputable local instance : HopfAlgebra ℝ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℝ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

abbrev A := GeneralLinearCoordinate.Coordinate (Fin 2) ℝ

noncomputable def diagonalRelation : A :=
  GeneralLinearCoordinate.entry (Fin 2) ℝ 0 0 -
    GeneralLinearCoordinate.entry (Fin 2) ℝ 1 1

noncomputable def offDiagonalRelation : A :=
  GeneralLinearCoordinate.entry (Fin 2) ℝ 0 1 +
    GeneralLinearCoordinate.entry (Fin 2) ℝ 1 0

noncomputable def shapeIdeal : Ideal A :=
  Ideal.span {diagonalRelation, offDiagonalRelation}

theorem diagonalRelation_mem : diagonalRelation ∈ shapeIdeal := by
  apply Ideal.subset_span
  simp

theorem offDiagonalRelation_mem : offDiagonalRelation ∈ shapeIdeal := by
  apply Ideal.subset_span
  simp

noncomputable abbrev x (i j : Fin 2) : A :=
  GeneralLinearCoordinate.entry (Fin 2) ℝ i j

theorem comul_diagonalRelation :
    Coalgebra.comul (R := ℝ) diagonalRelation =
      diagonalRelation ⊗ₜ[ℝ] (x 0 0) +
        (x 1 1) ⊗ₜ[ℝ] diagonalRelation +
        offDiagonalRelation ⊗ₜ[ℝ] (x 1 0) -
        (x 1 0) ⊗ₜ[ℝ] offDiagonalRelation := by
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
      (x 0 0 - x 1 1) = _
  rw [map_sub, GeneralLinearCoordinate.comulAlgHom_entry,
    GeneralLinearCoordinate.comulAlgHom_entry]
  simp only [Fin.sum_univ_two]
  simp only [diagonalRelation, offDiagonalRelation,
    TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

theorem comul_offDiagonalRelation :
    Coalgebra.comul (R := ℝ) offDiagonalRelation =
      diagonalRelation ⊗ₜ[ℝ] (x 0 1) +
        (x 1 1) ⊗ₜ[ℝ] offDiagonalRelation -
        (x 0 1) ⊗ₜ[ℝ] diagonalRelation +
        offDiagonalRelation ⊗ₜ[ℝ] (x 0 0) := by
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℝ
      (x 0 1 + x 1 0) = _
  rw [map_add, GeneralLinearCoordinate.comulAlgHom_entry,
    GeneralLinearCoordinate.comulAlgHom_entry]
  simp only [Fin.sum_univ_two]
  simp only [diagonalRelation, offDiagonalRelation,
    TensorProduct.add_tmul, TensorProduct.sub_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_sub]
  abel

theorem comul_diagonalRelation_mem :
    Coalgebra.comul (R := ℝ) diagonalRelation ∈
      idealTensorSum ℝ shapeIdeal := by
  rw [comul_diagonalRelation]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (tmul_mem_idealTensorSum_left diagonalRelation_mem (x 0 0))
        (tmul_mem_idealTensorSum_right (x 1 1) diagonalRelation_mem))
      (tmul_mem_idealTensorSum_left offDiagonalRelation_mem (x 1 0)))
    (Submodule.neg_mem _
      (tmul_mem_idealTensorSum_right (x 1 0) offDiagonalRelation_mem))

theorem comul_offDiagonalRelation_mem :
    Coalgebra.comul (R := ℝ) offDiagonalRelation ∈
      idealTensorSum ℝ shapeIdeal := by
  rw [comul_offDiagonalRelation]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _
        (tmul_mem_idealTensorSum_left diagonalRelation_mem (x 0 1))
        (tmul_mem_idealTensorSum_right (x 1 1) offDiagonalRelation_mem))
      (Submodule.neg_mem _
        (tmul_mem_idealTensorSum_right (x 0 1) diagonalRelation_mem)))
    (tmul_mem_idealTensorSum_left offDiagonalRelation_mem (x 0 0))

theorem shapeIdeal_comul_mem {a : A} (ha : a ∈ shapeIdeal) :
    Coalgebra.comul (R := ℝ) a ∈ idealTensorSum ℝ shapeIdeal := by
  have hle : shapeIdeal ≤ HopfIdeal.comulPreimageIdeal ℝ shapeIdeal := by
    rw [shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact comul_diagonalRelation_mem
    · exact comul_offDiagonalRelation_mem
  exact hle ha

theorem counit_diagonalRelation :
    Coalgebra.counit (R := ℝ) diagonalRelation = 0 := by
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) ℝ
      (x 0 0 - x 1 1) = 0
  simp

theorem counit_offDiagonalRelation :
    Coalgebra.counit (R := ℝ) offDiagonalRelation = 0 := by
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) ℝ
      (x 0 1 + x 1 0) = 0
  simp

theorem shapeIdeal_counit_zero {a : A} (ha : a ∈ shapeIdeal) :
    Coalgebra.counit (R := ℝ) a = 0 := by
  have hle : shapeIdeal ≤ HopfIdeal.augmentationIdeal ℝ A := by
    rw [shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact counit_diagonalRelation
    · exact counit_offDiagonalRelation
  exact hle ha

theorem antipode_diagonalRelation_mem :
    HopfAlgebra.antipode ℝ diagonalRelation ∈ shapeIdeal := by
  let M := GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℝ
  let N : Matrix (Fin 2) (Fin 2) A := M
  let hdet : IsUnit N.det := (Matrix.GeneralLinearGroup.det M).isUnit
  let d : A := (hdet.unit⁻¹ : Aˣ)
  have hformula : HopfAlgebra.antipode ℝ diagonalRelation =
      -d * diagonalRelation := by
    change GeneralLinearCoordinate.antipodeAlgHom (Fin 2) ℝ
        (x 0 0 - x 1 1) = _
    rw [map_sub, GeneralLinearCoordinate.antipodeAlgHom_entry,
      GeneralLinearCoordinate.antipodeAlgHom_entry]
    rw [Matrix.GeneralLinearGroup.coe_inv]
    change N⁻¹ 0 0 - N⁻¹ 1 1 = _
    rw [Matrix.nonsing_inv_apply N hdet]
    simp only [Matrix.smul_apply, Matrix.adjugate_fin_two]
    change d * x 1 1 - d * x 0 0 = -d * (x 0 0 - x 1 1)
    ring
  rw [hformula]
  exact shapeIdeal.mul_mem_left (-d) diagonalRelation_mem

theorem antipode_offDiagonalRelation_mem :
    HopfAlgebra.antipode ℝ offDiagonalRelation ∈ shapeIdeal := by
  let M := GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℝ
  let N : Matrix (Fin 2) (Fin 2) A := M
  let hdet : IsUnit N.det := (Matrix.GeneralLinearGroup.det M).isUnit
  let d : A := (hdet.unit⁻¹ : Aˣ)
  have hformula : HopfAlgebra.antipode ℝ offDiagonalRelation =
      -d * offDiagonalRelation := by
    change GeneralLinearCoordinate.antipodeAlgHom (Fin 2) ℝ
        (x 0 1 + x 1 0) = _
    rw [map_add, GeneralLinearCoordinate.antipodeAlgHom_entry,
      GeneralLinearCoordinate.antipodeAlgHom_entry]
    rw [Matrix.GeneralLinearGroup.coe_inv]
    change N⁻¹ 0 1 + N⁻¹ 1 0 = _
    rw [Matrix.nonsing_inv_apply N hdet]
    simp only [Matrix.smul_apply, Matrix.adjugate_fin_two, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_neg, mul_neg]
    change -(d * x 0 1) + -(d * x 1 0) = -d * (x 0 1 + x 1 0)
    ring
  rw [hformula]
  exact shapeIdeal.mul_mem_left (-d) offDiagonalRelation_mem

theorem shapeIdeal_antipode_mem {a : A} (ha : a ∈ shapeIdeal) :
    HopfAlgebra.antipode ℝ a ∈ shapeIdeal := by
  let S : A →ₐ[ℝ] A := AffineGroupPoints.antipodeAlgHom ℝ A
  have hle : shapeIdeal ≤ Ideal.comap S.toRingHom shapeIdeal := by
    rw [shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact antipode_diagonalRelation_mem
    · exact antipode_offDiagonalRelation_mem
  exact hle ha

noncomputable def shapeHopfIdeal : HopfIdeal ℝ A where
  toIdeal := shapeIdeal
  comul_mem := fun _ ha => shapeIdeal_comul_mem ha
  counit_zero := fun _ ha => shapeIdeal_counit_zero ha
  antipode_mem := fun _ ha => shapeIdeal_antipode_mem ha

noncomputable abbrev ambientGroup :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℝ

/-- The closed subgroup of `GL_2/R` defined by the complex-multiplication
matrix shape. -/
noncomputable def closedSubgroup : ambientGroup.ClosedSubgroup :=
  ⟨shapeHopfIdeal⟩

/-- The represented affine group underlying the closed subgroup. -/
noncomputable abbrev affineGroup : AffineGroupHopf ℝ :=
  closedSubgroup.toAffineGroup

/-- The represented inclusion of the matrix-shape subgroup into `GL_2/R`. -/
noncomputable def inclusion : AffineGroupHopf.Hom affineGroup ambientGroup :=
  closedSubgroup.inclusion

theorem mem_closedSubgroup_points_iff_relations
    {B : Type*} [CommRing B] [Algebra ℝ B]
    (g : ambientGroup.Points B) :
    g ∈ closedSubgroup.points B ↔
      g diagonalRelation = 0 ∧ g offDiagonalRelation = 0 := by
  rw [AffineGroupHopf.ClosedSubgroup.mem_points_iff]
  constructor
  · intro h
    exact ⟨h diagonalRelation diagonalRelation_mem,
      h offDiagonalRelation offDiagonalRelation_mem⟩
  · rintro ⟨hdiag, hoff⟩ a ha
    have hle : shapeIdeal ≤ RingHom.ker (AffineGroupHopf.Points.toAlgHom g).toRingHom := by
      rw [shapeIdeal, Ideal.span_le]
      intro r hr
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact hdiag
      · exact hoff
    exact hle ha

/-- On every real algebra, the subgroup points are exactly the invertible
matrices with the complex-multiplication shape. -/
theorem mem_closedSubgroup_points_iff_matrix_shape
    {B : Type*} [CommRing B] [Algebra ℝ B]
    (g : ambientGroup.Points B) :
    g ∈ closedSubgroup.points B ↔
      let M := GeneralLinearCoordinate.affineGroupPointsMulEquiv
        (Fin 2) ℝ g
      M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  rw [mem_closedSubgroup_points_iff_relations]
  change (AffineGroupHopf.Points.toAlgHom g diagonalRelation = 0 ∧
    AffineGroupHopf.Points.toAlgHom g offDiagonalRelation = 0) ↔ _
  rw [diagonalRelation, offDiagonalRelation, map_sub, map_add]
  change (g (x 0 0) - g (x 1 1) = 0 ∧
    g (x 0 1) + g (x 1 0) = 0) ↔ _
  simp only [sub_eq_zero, add_eq_zero_iff_eq_neg]
  rfl

/-- The real points of the represented closed subgroup are exactly the
faithful complex-unit image. -/
theorem mem_closedSubgroup_real_points_iff_complex_unit_image
    (g : ambientGroup.Points ℝ) :
    g ∈ closedSubgroup.points ℝ ↔
      g ∈ Set.range complexUnitsToRepresentedGL2RealPoints := by
  exact (mem_closedSubgroup_points_iff_matrix_shape g).trans
    (mem_range_complexUnitsToRepresentedGL2RealPoints_iff_matrix_shape g).symm

theorem closedSubgroup_real_points_eq_complex_unit_range :
    (closedSubgroup.points ℝ : Set (ambientGroup.Points ℝ)) =
      Set.range complexUnitsToRepresentedGL2RealPoints := by
  ext g
  exact mem_closedSubgroup_real_points_iff_complex_unit_image g

theorem exists_imaginary_real_point :
    ∃ q : affineGroup.Points ℝ,
      AffineGroupHopf.Hom.pointsMap inclusion q =
        complexUnitsToRepresentedGL2RealPoints complexImaginaryUnit := by
  exact (mem_closedSubgroup_real_points_iff_complex_unit_image
    (complexUnitsToRepresentedGL2RealPoints complexImaginaryUnit)).mpr
      ⟨complexImaginaryUnit, rfl⟩

/-- The represented Deligne torus point induced by multiplication by `i`. -/
noncomputable def imaginaryRealPoint : affineGroup.Points ℝ :=
  Classical.choose exists_imaginary_real_point

theorem inclusion_imaginaryRealPoint :
    AffineGroupHopf.Hom.pointsMap inclusion imaginaryRealPoint =
      complexUnitsToRepresentedGL2RealPoints complexImaginaryUnit :=
  Classical.choose_spec exists_imaginary_real_point

/-- The represented Deligne torus is nontrivial on real points. -/
theorem imaginaryRealPoint_ne_one : imaginaryRealPoint ≠ 1 := by
  intro h
  have hmapped := congrArg
    (AffineGroupHopf.Hom.pointsMap (A := ℝ) inclusion) h
  rw [inclusion_imaginaryRealPoint, map_one] at hmapped
  exact representedGL2RealPoints_contains_nontrivial_complexUnit hmapped

end DeligneTorus

end VasiuICM
