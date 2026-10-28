import RequestProject.Vasiu.CoefficientCompletionCochainFunctor
import RequestProject.Vasiu.CoefficientAdicCochainFunctor
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Canonical coordinate evaluation of actual completed complexes, with
native restriction from completed scalars to the ORIGINAL coefficient ring.
This constructs comparison maps, not a cohomology-completion isomorphism. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable (R : Type u) [CommRing R] (I : Ideal R)

abbrev coefficientCompletionUnderlyingFunctor : ModuleCat.{u} R ⥤ ModuleCat.{u} R :=
  coefficientCompletionFunctor R I ⋙
    ModuleCat.restrictScalars (algebraMap R (AdicCompletion I R))

instance coefficientCompletionUnderlyingFunctor_preservesZero :
    (coefficientCompletionUnderlyingFunctor R I).PreservesZeroMorphisms where
  map_zero M V := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact DFunLike.congr_fun (AdicCompletion.map_zero I) x

def coefficientCompletionEvaluation (a : ℕ) :
    coefficientCompletionUnderlyingFunctor R I ⟶ coefficientAdicQuotientFunctor R I a where
  app M := ModuleCat.ofHom
    (X := (coefficientCompletionUnderlyingFunctor R I).obj M)
    (Y := (coefficientAdicQuotientFunctor R I a).obj M)
    { toFun := fun x => x.val a
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r x
        change (AdicCompletion.eval I M a)
          ((algebraMap R (AdicCompletion I R) r) • (show AdicCompletion I M from x)) =
            r • (AdicCompletion.eval I M a x)
        rw [algebraMap_smul, map_smul] }
  naturality {M V} g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl

def coefficientCompletedUnderlyingCochainComplex (C : CochainComplex (ModuleCat.{u} R) ℕ) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  ((coefficientCompletionUnderlyingFunctor R I).mapHomologicalComplex (ComplexShape.up ℕ)).obj C

def coefficientCompletedCochainEvaluation
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (a : ℕ) :
    coefficientCompletedUnderlyingCochainComplex R I C ⟶ coefficientAdicCochainQuotient R I C a :=
  ((coefficientCompletionEvaluation R I a).mapHomologicalComplex (ComplexShape.up ℕ)).app C

@[simp] theorem coefficientCompletedCochainEvaluation_apply
    (C : CochainComplex (ModuleCat.{u} R) ℕ) (a q : ℕ)
    (x : (coefficientCompletedUnderlyingCochainComplex R I C).X q) :
    (coefficientCompletedCochainEvaluation R I C a).f q x = x.val a := rfl

theorem coefficientCompletedCochainEvaluation_transition
    (C : CochainComplex (ModuleCat.{u} R) ℕ) {a b : ℕ} (hab : a ≤ b) :
    coefficientCompletedCochainEvaluation R I C b ≫ coefficientAdicCochainTransition R I C hab =
      coefficientCompletedCochainEvaluation R I C a := by
  ext q x
  exact x.property hab

end VasiuICM
#print axioms VasiuICM.coefficientCompletionEvaluation
#print axioms VasiuICM.coefficientCompletedCochainEvaluation_transition
