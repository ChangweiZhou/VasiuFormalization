import RequestProject.Concrete.GeneralLinearHopf
import RequestProject.Concrete.AffineGroupBaseChange

/-!
# Base change for the represented general linear group

The determinant-localized coordinate algebra constructed in
`GeneralLinearCoordinate.lean` commutes with extension of scalars.  This file
constructs the comparison maps directly from the representing universal
property, avoiding any abstract representability assumption.
-/

namespace VasiuICM

universe uι uR uS uB

open TensorProduct

namespace GeneralLinearCoordinate

variable (n : Type uι) [Fintype n] [DecidableEq n]
variable (R : Type uR) [CommRing R]
variable (S : Type uS) [CommRing S] [Algebra R S]

noncomputable local instance (priority := 100) coordinateRestrictAlgebra :
    Algebra R (Coordinate n S) :=
  ((algebraMap S (Coordinate n S)).comp (algebraMap R S)).toAlgebra

local instance coordinateRestrictScalarTower :
    IsScalarTower R S (Coordinate n S) :=
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

noncomputable local instance coordinateHopfR :
    HopfAlgebra R (Coordinate n R) :=
  hopfAlgebra n R

noncomputable local instance coordinateHopfS :
    HopfAlgebra S (Coordinate n S) :=
  hopfAlgebra n S

/-- The universal invertible matrix over `S ⊗_R R[GL_n]`. -/
noncomputable def baseChangedUniversalMatrix :
    Matrix.GeneralLinearGroup n (S ⊗[R] Coordinate n R) :=
  matrixUnitOfPoint n R
    (Algebra.TensorProduct.includeRight :
      Coordinate n R →ₐ[R] S ⊗[R] Coordinate n R)

/-- Evaluation of `S[GL_n]` on the base-changed universal matrix. -/
noncomputable def fromScalarExtension :
    Coordinate n S →ₐ[S] S ⊗[R] Coordinate n R :=
  pointOfMatrix n S (baseChangedUniversalMatrix n R S)

@[simp]
theorem fromScalarExtension_entry (i j : n) :
    fromScalarExtension n R S (entry n S i j) =
      (1 : S) ⊗ₜ[R] entry n R i j := by
  rw [fromScalarExtension, pointOfMatrix_entry]
  rfl

/-- Change the coefficient ring in the coordinate algebra from `R` to `S`. -/
noncomputable def coordinateMap : Coordinate n R →ₐ[R] Coordinate n S :=
  pointOfMatrix n R
    (matrixUnitOfPoint n S (AlgHom.id S (Coordinate n S)))

@[simp]
theorem coordinateMap_entry (i j : n) :
    coordinateMap n R S (entry n R i j) = entry n S i j := by
  rw [coordinateMap, pointOfMatrix_entry]
  rfl

/-- The tensor-product map induced by coefficient change. -/
noncomputable def toScalarExtension :
    S ⊗[R] Coordinate n R →ₐ[S] Coordinate n S :=
  Algebra.TensorProduct.lift
      (Algebra.ofId S (Coordinate n S))
      (coordinateMap n R S)
      (fun _ _ ↦ Commute.all _ _)

@[simp]
theorem toScalarExtension_tmul (s : S) (x : Coordinate n R) :
    toScalarExtension n R S (s ⊗ₜ[R] x) =
      algebraMap S (Coordinate n S) s * coordinateMap n R S x := by
  rw [toScalarExtension, Algebra.TensorProduct.lift_tmul]
  rfl

/-- **Coordinate algebras for `GL_n` commute with base change.** -/
noncomputable def coordinateBaseChangeEquiv :
    S ⊗[R] Coordinate n R ≃ₐ[S] Coordinate n S := by
  apply AlgEquiv.ofAlgHom (toScalarExtension n R S) (fromScalarExtension n R S)
  · apply algHom_ext_entry n S
    intro i j
    change toScalarExtension n R S
        (fromScalarExtension n R S (entry n S i j)) = entry n S i j
    rw [fromScalarExtension_entry, toScalarExtension_tmul, coordinateMap_entry]
    simp
  · apply Algebra.TensorProduct.ext'
    intro s a
    rw [AlgHom.coe_comp, Function.comp_apply, toScalarExtension_tmul,
      map_mul, AlgHom.commutes]
    change algebraMap S (S ⊗[R] Coordinate n R) s *
        fromScalarExtension n R S (coordinateMap n R S a) = s ⊗ₜ[R] a
    have hcoord :
        ((fromScalarExtension n R S).restrictScalars R).comp (coordinateMap n R S) =
          (Algebra.TensorProduct.includeRight :
            Coordinate n R →ₐ[R] S ⊗[R] Coordinate n R) := by
      apply algHom_ext_entry n R
      intro i j
      simp
    have hcoord_a := AlgHom.congr_fun hcoord a
    change fromScalarExtension n R S (coordinateMap n R S a) =
      (1 : S) ⊗ₜ[R] a at hcoord_a
    rw [hcoord_a]
    simp [Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul]
@[simp]
theorem coordinateBaseChangeEquiv_tmul (s : S) (x : Coordinate n R) :
    coordinateBaseChangeEquiv n R S (s ⊗ₜ[R] x) =
      algebraMap S (Coordinate n S) s * coordinateMap n R S x :=
  toScalarExtension_tmul n R S s x

@[simp]
theorem coordinateBaseChangeEquiv_symm_entry (i j : n) :
    (coordinateBaseChangeEquiv n R S).symm (entry n S i j) =
      (1 : S) ⊗ₜ[R] entry n R i j :=
  fromScalarExtension_entry n R S i j

/-! ### Compatibility with the represented group structure -/

/-- The scalar-extension equivalence preserves the counit of the represented
general linear group. -/
theorem coordinateBaseChangeEquiv_counit :
    (Bialgebra.counitAlgHom S (Coordinate n S)).comp
        (coordinateBaseChangeEquiv n R S).toAlgHom =
      Bialgebra.counitAlgHom S (S ⊗[R] Coordinate n R) := by
  apply Algebra.TensorProduct.ext'
  intro s a
  have hcoord :
      ((Bialgebra.counitAlgHom S (Coordinate n S)).restrictScalars R).comp
          (coordinateMap n R S) =
        (Algebra.ofId R S).comp
          (Bialgebra.counitAlgHom R (Coordinate n R)) := by
    apply algHom_ext_entry n R
    intro i j
    change counitAlgHom n S (coordinateMap n R S (entry n R i j)) =
      algebraMap R S (counitAlgHom n R (entry n R i j))
    rw [coordinateMap_entry, counitAlgHom_entry, counitAlgHom_entry]
    split <;> simp
  have ha := AlgHom.congr_fun hcoord a
  have ha' :
      counitAlgHom n S (coordinateMap n R S a) =
        algebraMap R S (counitAlgHom n R a) := ha
  have hcounit_a :
      Coalgebra.counit (R := R) a = counitAlgHom n R a := rfl
  simp only [AlgHom.comp_apply] at ha ⊢
  change counitAlgHom n S
      (coordinateBaseChangeEquiv n R S (s ⊗ₜ[R] a)) =
    Coalgebra.counit (R := S) (s ⊗ₜ[R] a)
  rw [coordinateBaseChangeEquiv_tmul, map_mul, AlgHom.commutes,
    TensorProduct.counit_tmul, hcounit_a, ha']
  simp [Algebra.smul_def, mul_comm]

/-- The scalar-extension equivalence preserves comultiplication. -/
theorem coordinateBaseChangeEquiv_comul :
    (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
        (coordinateBaseChangeEquiv n R S).toAlgHom).comp
        (Bialgebra.comulAlgHom S (S ⊗[R] Coordinate n R)) =
      (Bialgebra.comulAlgHom S (Coordinate n S)).comp
        (coordinateBaseChangeEquiv n R S).toAlgHom := by
  apply Algebra.TensorProduct.ext'
  intro s a
  have hcoord :
      (((Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
          (coordinateBaseChangeEquiv n R S).toAlgHom).comp
          (Bialgebra.comulAlgHom S (S ⊗[R] Coordinate n R))).restrictScalars R).comp
          (Algebra.TensorProduct.includeRight :
            Coordinate n R →ₐ[R] S ⊗[R] Coordinate n R) =
        (((Bialgebra.comulAlgHom S (Coordinate n S)).comp
          (coordinateBaseChangeEquiv n R S).toAlgHom).restrictScalars R).comp
          (Algebra.TensorProduct.includeRight :
            Coordinate n R →ₐ[R] S ⊗[R] Coordinate n R) := by
    apply algHom_ext_entry n R
    intro i j
    simp only [AlgHom.comp_apply]
    change
      (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
          (coordinateBaseChangeEquiv n R S).toAlgHom)
          (Coalgebra.comul (R := S)
            ((1 : S) ⊗ₜ[R] entry n R i j)) =
        Coalgebra.comul (R := S)
          (coordinateBaseChangeEquiv n R S
            ((1 : S) ⊗ₜ[R] entry n R i j))
    rw [TensorProduct.comul_tmul, coordinateBaseChangeEquiv_tmul,
      coordinateMap_entry]
    simp only [map_one, one_mul]
    change
      (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
          (coordinateBaseChangeEquiv n R S).toAlgHom)
          ((AlgebraTensorModule.tensorTensorTensorComm R S R S S S
            (Coordinate n R) (Coordinate n R))
            (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
              comulAlgHom n R (entry n R i j))) =
        comulAlgHom n S (entry n S i j)
    rw [comulAlgHom_entry, comulAlgHom_entry, tmul_sum]
    change
      (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
          (coordinateBaseChangeEquiv n R S).toAlgHom).toLinearMap
          ((AlgebraTensorModule.tensorTensorTensorComm R S R S S S
            (Coordinate n R) (Coordinate n R)).toLinearMap
            (∑ r, ((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
              (entry n R i r ⊗ₜ[R] entry n R r j))) =
        ∑ r, entry n S i r ⊗ₜ[S] entry n S r j
    rw [
      map_sum
        (AlgebraTensorModule.tensorTensorTensorComm R S R S S S
          (Coordinate n R) (Coordinate n R)).toLinearMap
        (fun r : n ↦ ((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
          (entry n R i r ⊗ₜ[R] entry n R r j)) Finset.univ,
      map_sum
        (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
          (coordinateBaseChangeEquiv n R S).toAlgHom).toLinearMap
        (fun r : n ↦
          (AlgebraTensorModule.tensorTensorTensorComm R S R S S S
            (Coordinate n R) (Coordinate n R)).toLinearMap
            (((1 : S) ⊗ₜ[S] (1 : S)) ⊗ₜ[R]
              (entry n R i r ⊗ₜ[R] entry n R r j))) Finset.univ]
    apply Finset.sum_congr rfl
    intro r _
    simp [coordinateBaseChangeEquiv_tmul, coordinateMap_entry]
  have ha := AlgHom.congr_fun hcoord a
  let f : S ⊗[R] Coordinate n R →ₐ[S]
      Coordinate n S ⊗[S] Coordinate n S :=
    (Algebra.TensorProduct.map (coordinateBaseChangeEquiv n R S).toAlgHom
      (coordinateBaseChangeEquiv n R S).toAlgHom).comp
      (Bialgebra.comulAlgHom S (S ⊗[R] Coordinate n R))
  let g : S ⊗[R] Coordinate n R →ₐ[S]
      Coordinate n S ⊗[S] Coordinate n S :=
    (Bialgebra.comulAlgHom S (Coordinate n S)).comp
      (coordinateBaseChangeEquiv n R S).toAlgHom
  have ha' : f ((1 : S) ⊗ₜ[R] a) = g ((1 : S) ⊗ₜ[R] a) := ha
  simp only [AlgHom.comp_apply] at ha ⊢
  change f (s ⊗ₜ[R] a) = g (s ⊗ₜ[R] a)
  rw [show (s ⊗ₜ[R] a : S ⊗[R] Coordinate n R) =
      algebraMap S (S ⊗[R] Coordinate n R) s * ((1 : S) ⊗ₜ[R] a) by
        simp [Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul],
    map_mul, map_mul, AlgHom.commutes, AlgHom.commutes]
  exact congrArg
    (fun x : Coordinate n S ⊗[S] Coordinate n S ↦
      algebraMap S (Coordinate n S ⊗[S] Coordinate n S) s * x) ha'

/-- **The represented general linear group commutes with scalar extension as
an affine group**, not merely as an affine scheme. -/
noncomputable def coordinateBaseChangeBialgEquiv :
    S ⊗[R] Coordinate n R ≃ₐc[S] Coordinate n S :=
  BialgEquiv.ofAlgEquiv (coordinateBaseChangeEquiv n R S)
    (coordinateBaseChangeEquiv_counit n R S)
    (coordinateBaseChangeEquiv_comul n R S)

@[simp]
theorem coordinateBaseChangeBialgEquiv_tmul (s : S) (x : Coordinate n R) :
    coordinateBaseChangeBialgEquiv n R S (s ⊗ₜ[R] x) =
      algebraMap S (Coordinate n S) s * coordinateMap n R S x :=
  coordinateBaseChangeEquiv_tmul n R S s x

section Points

variable (B : Type uB) [CommRing B] [Algebra S B] [Algebra R B]
variable [IsScalarTower R S B]

/-- **The two base-change models of the point group agree naturally.**

Both the abstract Hopf base change of the represented `GL_n/R` and the direct
construction `GL_n/S` have `B`-points canonically equal to invertible matrices
over `B`; composing those identifications gives the required group
equivalence. -/
noncomputable def affineGroupBaseChangePointsMulEquiv :
    ((affineGroup n R).baseChange S).Points B ≃*
      (affineGroup n S).Points B :=
  (AffineGroupHopf.pointsBaseChangeEquiv (affineGroup n R) S B).trans
    ((affineGroupPointsMulEquiv n R).trans
      (affineGroupPointsMulEquiv n S).symm)

end Points

end GeneralLinearCoordinate

end VasiuICM
