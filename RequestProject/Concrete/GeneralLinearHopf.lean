import RequestProject.Concrete.GeneralLinearCoordinate
import RequestProject.Concrete.AffineGroupPoints

/-!
# Hopf maps on the coordinate algebra of `GL_n`

This file constructs the multiplication, identity, and inversion maps on
`k[GL_n]` from the representing universal property proved in
`GeneralLinearCoordinate.lean`.  The construction is Yoneda-style: the two
universal matrices over `k[GL_n] ⊗ k[GL_n]` are multiplied, the identity matrix
defines the counit, and the inverse of the universal matrix defines the
antipode.
-/

namespace VasiuICM

universe uι uκ uk uA

namespace GeneralLinearCoordinate

open scoped TensorProduct

-- The localized multivariate coordinate algebra carries a large reducible
-- typeclass expression.  The explicit annotations below keep the definitions
-- transparent, while this local budget lets elaboration normalize that
-- expression once when the module is compiled.
set_option maxHeartbeats 200000

variable (n : Type uι) [Fintype n] [DecidableEq n]
variable (k : Type uk) [CommRing k]

local notation "C" => Coordinate n k

section TensorMatrices

variable {A : Type uA} [CommRing A] [Algebra k A]

/-- Map an invertible matrix into the left tensor factor.  Keeping this helper
generic prevents elaboration from repeatedly unfolding the determinant
localization used later for `A = k[GL_n]`. -/
noncomputable def mapMatrixToLeftTensor (g : Matrix.GeneralLinearGroup n A) :
    Matrix.GeneralLinearGroup n (A ⊗[k] A) :=
  Matrix.GeneralLinearGroup.map
    (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A).toRingHom g

/-- Map an invertible matrix into the right tensor factor. -/
noncomputable def mapMatrixToRightTensor (g : Matrix.GeneralLinearGroup n A) :
    Matrix.GeneralLinearGroup n (A ⊗[k] A) :=
  Matrix.GeneralLinearGroup.map
    (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A).toRingHom g

end TensorMatrices

/-- Algebra homomorphisms out of `k[GL_n]` are determined by the matrix
coordinate functions. -/
theorem algHom_ext_entry {A : Type uA} [CommRing A] [Algebra k A]
    {f g : C →ₐ[k] A} (h : ∀ i j, f (entry n k i j) = g (entry n k i j)) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers (universalDeterminant n k))
  apply MvPolynomial.algHom_ext
  intro ij
  exact h ij.1 ij.2

/-- The left universal point of `GL_n` over `C ⊗ C`. -/
noncomputable def leftUniversalPoint : C →ₐ[k] C ⊗[k] C :=
  Algebra.TensorProduct.includeLeft

/-- The right universal point of `GL_n` over `C ⊗ C`. -/
noncomputable def rightUniversalPoint : C →ₐ[k] C ⊗[k] C :=
  Algebra.TensorProduct.includeRight

/-- The universal invertible matrix over its own coordinate algebra. -/
noncomputable def universalMatrixUnit : Matrix.GeneralLinearGroup n C :=
  matrixUnitOfPoint n k (AlgHom.id k C)

@[simp]
theorem universalMatrixUnit_apply (i j : n) :
    universalMatrixUnit n k i j = entry n k i j := by
  rfl

/-- The product of the left and right universal matrices over `C ⊗ C`. -/
noncomputable def leftUniversalMatrix :
    Matrix.GeneralLinearGroup n (C ⊗[k] C) :=
  mapMatrixToLeftTensor n k (universalMatrixUnit n k)

/-- The right copy of the universal matrix over `C ⊗ C`. -/
noncomputable def rightUniversalMatrix :
    Matrix.GeneralLinearGroup n (C ⊗[k] C) :=
  mapMatrixToRightTensor n k (universalMatrixUnit n k)

/-- The product of the left and right universal matrices over `C ⊗ C`. -/
noncomputable def productUniversalMatrix :
    Matrix.GeneralLinearGroup n (C ⊗[k] C) :=
  leftUniversalMatrix n k * rightUniversalMatrix n k

/-- Comultiplication on `k[GL_n]`, obtained by evaluating at the product of
the two universal matrices. -/
noncomputable def comulAlgHom : C →ₐ[k] C ⊗[k] C :=
  pointOfMatrix n k (productUniversalMatrix n k)

/-- Counit on `k[GL_n]`, obtained by evaluating at the identity matrix. -/
noncomputable def counitAlgHom : C →ₐ[k] k :=
  pointOfMatrix n k (1 : Matrix.GeneralLinearGroup n k)

/-- Inversion on `k[GL_n]`, obtained by evaluating at the inverse of the
universal matrix. -/
noncomputable def antipodeAlgHom : C →ₐ[k] C :=
  pointOfMatrix n k (universalMatrixUnit n k)⁻¹

@[simp]
theorem leftUniversalPoint_entry (i j : n) :
    leftUniversalPoint n k (entry n k i j) = entry n k i j ⊗ₜ[k] 1 := by
  rfl

@[simp]
theorem rightUniversalPoint_entry (i j : n) :
    rightUniversalPoint n k (entry n k i j) = 1 ⊗ₜ[k] entry n k i j := by
  rfl

/-- The standard matrix-coordinate formula
`Δ(x_ij) = ∑_r x_ir ⊗ x_rj`. -/
@[simp]
theorem comulAlgHom_entry (i j : n) :
    comulAlgHom n k (entry n k i j) =
      ∑ r, entry n k i r ⊗ₜ[k] entry n k r j := by
  rw [comulAlgHom, pointOfMatrix_entry]
  change ((leftUniversalMatrix n k * rightUniversalMatrix n k :
      Matrix.GeneralLinearGroup n (C ⊗[k] C)) : Matrix n n (C ⊗[k] C)) i j = _
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [leftUniversalMatrix, rightUniversalMatrix,
    mapMatrixToLeftTensor, mapMatrixToRightTensor,
    Matrix.GeneralLinearGroup.map_apply, Matrix.GeneralLinearGroup.map_apply,
    universalMatrixUnit_apply]
  change (entry n k i r ⊗ₜ[k] 1) * (1 ⊗ₜ[k] entry n k r j) = _
  simp

/-- The counit sends the universal matrix to the identity matrix. -/
@[simp]
theorem counitAlgHom_entry (i j : n) :
    counitAlgHom n k (entry n k i j) = if i = j then 1 else 0 := by
  rw [counitAlgHom, pointOfMatrix_entry]
  rfl

/-- The antipode sends the universal matrix to its inverse. -/
@[simp]
theorem antipodeAlgHom_entry (i j : n) :
    antipodeAlgHom n k (entry n k i j) = (universalMatrixUnit n k)⁻¹ i j := by
  rw [antipodeAlgHom, pointOfMatrix_entry]

/-- The comultiplication recovers multiplication of matrices on points. -/
theorem matrixUnitOfPoint_comul :
    matrixUnitOfPoint n k (comulAlgHom n k) = productUniversalMatrix n k := by
  exact matrixUnitOfPoint_pointOfMatrix n k (productUniversalMatrix n k)

/-- The counit recovers the identity matrix on points. -/
theorem matrixUnitOfPoint_counit :
    matrixUnitOfPoint n k (counitAlgHom n k) = 1 := by
  exact matrixUnitOfPoint_pointOfMatrix n k 1

/-- The antipode recovers inversion of the universal matrix on points. -/
theorem matrixUnitOfPoint_antipode :
    matrixUnitOfPoint n k (antipodeAlgHom n k) = (universalMatrixUnit n k)⁻¹ := by
  exact matrixUnitOfPoint_pointOfMatrix n k (universalMatrixUnit n k)⁻¹

/-! ### The bialgebra identities -/

/-- Coassociativity of matrix multiplication, expressed on the representing
coordinate algebra. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc k k k C C C).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulAlgHom n k) (AlgHom.id k C)).comp
          (comulAlgHom n k)) =
      (Algebra.TensorProduct.map (AlgHom.id k C) (comulAlgHom n k)).comp
        (comulAlgHom n k) := by
  apply algHom_ext_entry n k
  intro i j
  simp only [AlgHom.comp_apply, comulAlgHom_entry, map_sum,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rfl

/-- The identity matrix is a left identity for matrix multiplication, expressed
as the right-tensor counit law. -/
theorem comul_counit_left :
    (Algebra.TensorProduct.map (counitAlgHom n k) (AlgHom.id k C)).comp
        (comulAlgHom n k) =
      (Algebra.TensorProduct.lid k C).symm := by
  apply algHom_ext_entry n k
  intro i j
  simp only [AlgHom.comp_apply, comulAlgHom_entry, map_sum,
    Algebra.TensorProduct.map_tmul, counitAlgHom_entry]
  simp only [TensorProduct.ite_tmul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, AlgHom.id_apply]
  rfl

/-- The identity matrix is a right identity for matrix multiplication,
expressed as the left-tensor counit law. -/
theorem comul_counit_right :
    (Algebra.TensorProduct.map (AlgHom.id k C) (counitAlgHom n k)).comp
        (comulAlgHom n k) =
      (Algebra.TensorProduct.rid k k C).symm := by
  apply algHom_ext_entry n k
  intro i j
  simp only [AlgHom.comp_apply, comulAlgHom_entry, map_sum,
    Algebra.TensorProduct.map_tmul, counitAlgHom_entry]
  simp only [TensorProduct.tmul_ite, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, AlgHom.id_apply]
  rfl

/-- The coordinate algebra of `GL_n` as a bialgebra. -/
noncomputable def bialgebra : Bialgebra k C :=
  Bialgebra.ofAlgHom (comulAlgHom n k) (counitAlgHom n k)
    (comul_coassoc n k) (comul_counit_left n k) (comul_counit_right n k)

/-! ### The antipode identities -/

/-- The convolution of inversion with the identity. -/
noncomputable def antipodeMulIdentityAlgHom : C →ₐ[k] C :=
  (Algebra.TensorProduct.lmul' k).comp
    ((Algebra.TensorProduct.map (antipodeAlgHom n k) (AlgHom.id k C)).comp
      (comulAlgHom n k))

/-- The convolution of the identity with inversion. -/
noncomputable def identityMulAntipodeAlgHom : C →ₐ[k] C :=
  (Algebra.TensorProduct.lmul' k).comp
    ((Algebra.TensorProduct.map (AlgHom.id k C) (antipodeAlgHom n k)).comp
      (comulAlgHom n k))

/-- The unit followed by the counit. -/
noncomputable def unitCounitAlgHom : C →ₐ[k] C :=
  (Algebra.algHom k k C).comp (counitAlgHom n k)

/-- `g⁻¹g = 1` for the universal invertible matrix, in coordinate-algebra
form. -/
theorem antipode_mul_identity :
    antipodeMulIdentityAlgHom n k = unitCounitAlgHom n k := by
  apply algHom_ext_entry n k
  intro i j
  simp only [antipodeMulIdentityAlgHom, unitCounitAlgHom, AlgHom.comp_apply,
    comulAlgHom_entry, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, antipodeAlgHom_entry,
    AlgHom.id_apply, counitAlgHom_entry]
  have hmat := Matrix.nonsing_inv_mul
    (A := (universalMatrixUnit n k : Matrix n n C))
    (Matrix.GeneralLinearGroup.det (universalMatrixUnit n k)).isUnit
  have h := congrArg (fun M : Matrix n n C => M i j) hmat
  simpa [Matrix.mul_apply, universalMatrixUnit_apply, Matrix.one_apply] using! h

/-- `gg⁻¹ = 1` for the universal invertible matrix, in coordinate-algebra
form. -/
theorem identity_mul_antipode :
    identityMulAntipodeAlgHom n k = unitCounitAlgHom n k := by
  apply algHom_ext_entry n k
  intro i j
  simp only [identityMulAntipodeAlgHom, unitCounitAlgHom, AlgHom.comp_apply,
    comulAlgHom_entry, map_sum, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.lmul'_apply_tmul, antipodeAlgHom_entry,
    AlgHom.id_apply, counitAlgHom_entry]
  have hmat := Matrix.mul_nonsing_inv
    (A := (universalMatrixUnit n k : Matrix n n C))
    (Matrix.GeneralLinearGroup.det (universalMatrixUnit n k)).isUnit
  have h := congrArg (fun M : Matrix n n C => M i j) hmat
  simpa [Matrix.mul_apply, universalMatrixUnit_apply, Matrix.one_apply] using! h

/-- **The coordinate Hopf algebra of `GL_n`.** -/
noncomputable def hopfAlgebra : HopfAlgebra k C := by
  letI : Bialgebra k C := bialgebra n k
  exact
    { antipode := (antipodeAlgHom n k).toLinearMap
      mul_antipode_rTensor_comul := by
        change (antipodeMulIdentityAlgHom n k).toLinearMap =
          (unitCounitAlgHom n k).toLinearMap
        exact congrArg AlgHom.toLinearMap (antipode_mul_identity n k)
      mul_antipode_lTensor_comul := by
        change (identityMulAntipodeAlgHom n k).toLinearMap =
          (unitCounitAlgHom n k).toLinearMap
        exact congrArg AlgHom.toLinearMap (identity_mul_antipode n k) }

/-- The represented finite-type affine group `GL_n` over `k`. -/
noncomputable def affineGroup : AffineGroupHopf.{uk, max uι uk} k where
  Coord := C
  hopfCoord := hopfAlgebra n k
  finiteTypeCoord := coordinate_finiteType n k

/-- The points of the represented affine group are the usual invertible
matrices. -/
noncomputable def affineGroupPointsEquiv {A : Type uA} [CommRing A] [Algebra k A] :
    (affineGroup n k).Points A ≃ Matrix.GeneralLinearGroup n A :=
  pointsEquiv n k

/-- Convolution of points for the constructed Hopf algebra is ordinary matrix
multiplication under the representing equivalence. -/
theorem affineGroupPointsEquiv_map_mul {A : Type uA} [CommRing A] [Algebra k A]
    (f g : (affineGroup n k).Points A) :
    affineGroupPointsEquiv n k (f * g) =
      affineGroupPointsEquiv n k f * affineGroupPointsEquiv n k g := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (f * g) (entry n k i j) =
    ∑ r, f (entry n k i r) * g (entry n k r j)
  rw [AffineGroupHopf.Points.mul_apply]
  change (LinearMap.mul' k A)
    (TensorProduct.map
      (AffineGroupHopf.Points.coordLinearMap f)
      (AffineGroupHopf.Points.coordLinearMap g)
      (comulAlgHom n k (entry n k i j))) = _
  rw [comulAlgHom_entry, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [TensorProduct.map_tmul]
  rfl

/-- **The group-valued functor represented by the constructed Hopf algebra is
the usual general linear group.** -/
noncomputable def affineGroupPointsMulEquiv {A : Type uA} [CommRing A] [Algebra k A] :
    (affineGroup n k).Points A ≃* Matrix.GeneralLinearGroup n A where
  toEquiv := affineGroupPointsEquiv n k
  map_mul' := affineGroupPointsEquiv_map_mul n k

/-! ### Invariance under a change of finite coordinate index

The Hodge and AE.3 constructions choose bases independently.  Their linear
ambient groups therefore arrive as `GL` indexed by two merely equivalent
finite types.  The following construction records the elementary coordinate
mathematics that changing the names of basis vectors does not change the
represented general linear group. -/

section Reindex

variable (m : Type uκ) [Fintype m] [DecidableEq m]

noncomputable local instance reindexHopfN :
    HopfAlgebra k (Coordinate n k) :=
  hopfAlgebra n k

noncomputable local instance reindexHopfM :
    HopfAlgebra k (Coordinate m k) :=
  hopfAlgebra m k

/-- Reindex an invertible matrix along an equivalence of its row and column
indices. -/
noncomputable def reindexMatrixUnit (e : m ≃ n) {A : Type uA} [CommRing A]
    (g : Matrix.GeneralLinearGroup m A) : Matrix.GeneralLinearGroup n A :=
  Matrix.GeneralLinearGroup.mk''
    (Matrix.reindexAlgEquiv A A e (g : Matrix m m A)) <| by
      rw [Matrix.det_reindexAlgEquiv]
      exact (Matrix.GeneralLinearGroup.det g).isUnit

@[simp]
theorem reindexMatrixUnit_apply (e : m ≃ n) {A : Type uA} [CommRing A]
    (g : Matrix.GeneralLinearGroup m A) (i j : n) :
    reindexMatrixUnit n m e g i j = g (e.symm i) (e.symm j) :=
  rfl

/-- The pullback on coordinate rings induced by reindexing invertible
matrices.  Its direction is contravariant: `GL_m → GL_n` gives
`k[GL_n] → k[GL_m]`. -/
noncomputable def coordinateReindex (e : m ≃ n) :
    Coordinate n k →ₐ[k] Coordinate m k :=
  pointOfMatrix n k (reindexMatrixUnit n m e (universalMatrixUnit m k))

@[simp]
theorem coordinateReindex_entry (e : m ≃ n) (i j : n) :
    coordinateReindex n k m e (entry n k i j) =
      entry m k (e.symm i) (e.symm j) := by
  rw [coordinateReindex, pointOfMatrix_entry, reindexMatrixUnit_apply,
    universalMatrixUnit_apply]

/-- Reindexing the finite basis gives an algebra isomorphism between the two
coordinate rings of the represented general linear group. -/
noncomputable def coordinateReindexEquiv (e : m ≃ n) :
    Coordinate n k ≃ₐ[k] Coordinate m k := by
  apply AlgEquiv.ofAlgHom (coordinateReindex n k m e)
    (coordinateReindex m k n e.symm)
  · apply algHom_ext_entry m k
    intro i j
    simp
  · apply algHom_ext_entry n k
    intro i j
    simp

@[simp]
theorem coordinateReindexEquiv_entry (e : m ≃ n) (i j : n) :
    coordinateReindexEquiv n k m e (entry n k i j) =
      entry m k (e.symm i) (e.symm j) :=
  coordinateReindex_entry n k m e i j

/-- Reindexing preserves the counit of the coordinate Hopf algebra. -/
theorem coordinateReindexEquiv_counit (e : m ≃ n) :
    (Bialgebra.counitAlgHom k (Coordinate m k)).comp
        (coordinateReindexEquiv n k m e).toAlgHom =
      Bialgebra.counitAlgHom k (Coordinate n k) := by
  apply algHom_ext_entry n k
  intro i j
  change counitAlgHom m k
      (coordinateReindex n k m e (entry n k i j)) =
    counitAlgHom n k (entry n k i j)
  rw [coordinateReindex_entry, counitAlgHom_entry, counitAlgHom_entry]
  simp

/-- Reindexing preserves matrix multiplication, hence the comultiplication of
the coordinate Hopf algebra. -/
theorem coordinateReindexEquiv_comul (e : m ≃ n) :
    (Algebra.TensorProduct.map (coordinateReindexEquiv n k m e).toAlgHom
        (coordinateReindexEquiv n k m e).toAlgHom).comp
        (Bialgebra.comulAlgHom k (Coordinate n k)) =
      (Bialgebra.comulAlgHom k (Coordinate m k)).comp
        (coordinateReindexEquiv n k m e).toAlgHom := by
  apply algHom_ext_entry n k
  intro i j
  change
    (Algebra.TensorProduct.map (coordinateReindex n k m e)
      (coordinateReindex n k m e))
        (comulAlgHom n k (entry n k i j)) =
      comulAlgHom m k (coordinateReindex n k m e (entry n k i j))
  simp only [comulAlgHom_entry, map_sum, Algebra.TensorProduct.map_tmul,
    coordinateReindex_entry]
  exact Fintype.sum_equiv e.symm _ _ (fun r => by simp)

/-- **The represented general linear group is independent of the names of a
finite basis.** -/
noncomputable def coordinateReindexBialgEquiv (e : m ≃ n) :
    Coordinate n k ≃ₐc[k] Coordinate m k :=
  BialgEquiv.ofAlgEquiv (coordinateReindexEquiv n k m e)
    (coordinateReindexEquiv_counit n k m e)
    (coordinateReindexEquiv_comul n k m e)

end Reindex

end GeneralLinearCoordinate

end VasiuICM
