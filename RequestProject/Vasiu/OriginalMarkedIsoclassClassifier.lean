import RequestProject.Vasiu.OriginalMarkedFamilyIsoclass
import RequestProject.Vasiu.OriginalGroundClassifierMarkedIso
import RequestProject.Vasiu.SpecOverNativeAlgebraMap
import Mathlib.Logic.Small.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A classifier on the actual Type 1 marked-isomorphism quotient. Smallness
is a theorem from its injective map into native scalar-preserving AlgHom. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]

def classifierAlgHom (A : OriginalMarkedFamily T) : CoordinateRing R0 →ₐ[R0] T :=
  specOverNativeAlgHom
    (originalMarkedGroundClassifier R0 A.family A.first A.second A.basis A.three_isUnit)
    (originalMarkedGroundClassifier_spec R0 A.family A.first A.second A.basis A.three_isUnit).1

theorem classifierAlgHom_spec (A : OriginalMarkedFamily T) :
    Spec.map (CommRingCat.ofHom (classifierAlgHom R0 A).toRingHom) =
      originalMarkedGroundClassifier R0 A.family A.first A.second A.basis A.three_isUnit :=
  specOverNativeAlgHom_spec _ _

theorem classifierAlgHom_eq_iff (A B : OriginalMarkedFamily T) :
    classifierAlgHom R0 A = classifierAlgHom R0 B ↔ IsIsomorphic A B := by
  constructor
  · intro h
    have hs := congrArg (fun f : CoordinateRing R0 →ₐ[R0] T =>
      Spec.map (CommRingCat.ofHom f.toRingHom)) h
    try dsimp only at hs
    rw [classifierAlgHom_spec,classifierAlgHom_spec] at hs
    obtain ⟨e,he,_⟩ := existsUnique_markedIso_of_originalMarkedGroundClassifier_eq R0
      A.family B.family A.first A.second B.first B.second A.basis B.basis A.three_isUnit hs
    exact ⟨e,he⟩
  · rintro ⟨e,he⟩
    apply algHom_eq_of_spec_eq
    rw [classifierAlgHom_spec,classifierAlgHom_spec]
    exact originalMarkedGroundClassifier_eq_of_markedIso R0
      A.family B.family A.first A.second B.first B.second A.basis B.basis A.three_isUnit e he

def isoclassClassifier : Isoclass T → (CoordinateRing R0 →ₐ[R0] T) :=
  Quotient.lift (classifierAlgHom R0) (fun A B h => (classifierAlgHom_eq_iff R0 A B).2 h)

@[simp] theorem isoclassClassifier_mk (A : OriginalMarkedFamily T) :
    isoclassClassifier R0 A.toIsoclass = classifierAlgHom R0 A := rfl

theorem isoclassClassifier_injective : Function.Injective (isoclassClassifier R0 (T := T)) := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro A B h
  exact Quotient.sound ((classifierAlgHom_eq_iff R0 A B).1 h)

include R0 in
/-- Smallness is derived, not built into the original carrier quotient. -/
theorem isoclass_small : Small.{0} (Isoclass T) :=
  small_of_injective (isoclassClassifier_injective R0 (T := T))

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_eq_iff
#print axioms VasiuICM.OriginalMarkedFamily.isoclassClassifier_injective
#print axioms VasiuICM.OriginalMarkedFamily.isoclass_small
