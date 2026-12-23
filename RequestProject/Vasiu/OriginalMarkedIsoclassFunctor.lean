import RequestProject.Vasiu.OriginalMarkedIsoclassBaseChange
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.CategoryTheory.Types.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The literal original marked-family quotient functor is represented by the
actual integral coordinate algebra. Its source stays in Type 1; only the native
representable Hom sets are lifted. No equation-presentation moduli are substituted. -/
noncomputable section
open CategoryTheory Opposite
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0]

def isoclassFunctor : CommAlgCat.{0} R0 ⥤ Type 1 where
  obj T := Isoclass T
  -- Mathlib v4.31: morphisms in `Type` are a structure, not bare functions.
  map f := TypeCat.ofHom (isoclassMap R0 f.hom)
  map_id T := by
    ext q
    exact isoclassMap_id R0 q
  map_comp f g := by
    ext q
    exact isoclassMap_comp R0 f.hom g.hom q

def coordinateAlgebraObject : CommAlgCat.{0} R0 := CommAlgCat.of R0 (CoordinateRing R0)

def liftedCoordinateFunctor : CommAlgCat.{0} R0 ⥤ Type 1 :=
  coyoneda.obj (op (coordinateAlgebraObject R0)) ⋙ uliftFunctor.{1,0}

def isoclassRepresentableEquiv (T : CommAlgCat.{0} R0) :
    Isoclass T ≃ ULift.{1} ((coordinateAlgebraObject R0) ⟶ T) where
  toFun q := ⟨CommAlgCat.ofHom (isoclassEquiv R0 q)⟩
  invFun f := (isoclassEquiv R0).symm f.down.hom
  left_inv q := (isoclassEquiv R0).symm_apply_apply q
  right_inv f := by
    apply ULift.ext
    apply CommAlgCat.hom_ext
    exact (isoclassEquiv R0).apply_symm_apply f.down.hom

def isoclassFunctorRepresentable : isoclassFunctor R0 ≅ liftedCoordinateFunctor R0 :=
  NatIso.ofComponents (fun T => (isoclassRepresentableEquiv R0 T).toIso) (by
    intro T U f
    ext q
    apply ULift.ext
    apply CommAlgCat.hom_ext
    exact isoclassEquiv_natural R0 f.hom q)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.isoclassFunctor
#print axioms VasiuICM.OriginalMarkedFamily.isoclassFunctorRepresentable
