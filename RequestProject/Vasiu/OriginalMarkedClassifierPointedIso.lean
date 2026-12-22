import RequestProject.Vasiu.OriginalMarkedIsoclassClassifier
import RequestProject.Vasiu.UniversalMarkedPullbackClassifier
import RequestProject.Vasiu.OriginalPointedDrinfeldBasisTransport

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The original literal classifier supplies a SAME pointed marked isomorphism
and transports every higher intrinsic basis through it. The coefficient map is
the produced R0-algebra map, not the previous coefficient action on T. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0] {T : Type} [CommRing T] [Algebra R0 T]
variable (M : OriginalMarkedFamily T)

theorem existsUnique_classifierPullbackIso :
    ∃! e : M.family.carrier ≅ (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).carrier,
      OriginalMarkedCarrierComparison M.family
        (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)) M.first M.second
        (universalMarkedPullbackFirst R0 (classifierAlgHom R0 M))
        (universalMarkedPullbackSecond R0 (classifierAlgHom R0 M)) e := by
  apply existsUnique_markedIso_of_originalMarkedGroundClassifier_eq R0 M.family
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M))
    M.first M.second
    (universalMarkedPullbackFirst R0 (classifierAlgHom R0 M))
    (universalMarkedPullbackSecond R0 (classifierAlgHom R0 M))
    M.basis (universalMarkedPullback_isDrinfeldBasis R0 (classifierAlgHom R0 M)) M.three_isUnit
  exact (classifierAlgHom_spec R0 M).symm.trans
    (universalMarkedPullback_classifier R0 (classifierAlgHom R0 M)).symm

def classifierPullbackIso :
    M.family.carrier ≅ (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).carrier :=
  (existsUnique_classifierPullbackIso R0 M).choose

theorem classifierPullbackIso_spec :
    OriginalMarkedCarrierComparison M.family
      (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)) M.first M.second
      (universalMarkedPullbackFirst R0 (classifierAlgHom R0 M))
      (universalMarkedPullbackSecond R0 (classifierAlgHom R0 M)) (classifierPullbackIso R0 M) :=
  (existsUnique_classifierPullbackIso R0 M).choose_spec.1

def classifierTransportSection
    (U : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    SchemeHomOver (𝟙 (Spec (.of T)))
      (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).hom :=
  ⟨U.val ≫ (classifierPullbackIso R0 M).hom, by
    rw [Category.assoc,(classifierPullbackIso_spec R0 M).1,U.property]⟩

theorem classifierTransport_isDrinfeldBasis_iff (n : ℕ)
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom) :
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver.IsDrinfeldBasisOver
      n (𝟙 _) (classifierTransportSection R0 M U) (classifierTransportSection R0 M V) ↔
      M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver n (𝟙 _) U V := by
  exact M.family.isDrinfeldBasisOver_pointedIso_iff
    (universalMarkedPullbackObject R0 (classifierAlgHom R0 M)).toCommGroupSchemeOver
    (classifierPullbackIso R0 M) (classifierPullbackIso_spec R0 M).1
    (classifierPullbackIso_spec R0 M).2.1 n (𝟙 _) U V

@[simp] theorem classifierTransport_first :
    classifierTransportSection R0 M M.first =
      universalMarkedPullbackFirst R0 (classifierAlgHom R0 M) := by
  apply Subtype.ext
  exact (classifierPullbackIso_spec R0 M).2.2.1

@[simp] theorem classifierTransport_second :
    classifierTransportSection R0 M M.second =
      universalMarkedPullbackSecond R0 (classifierAlgHom R0 M) := by
  apply Subtype.ext
  exact (classifierPullbackIso_spec R0 M).2.2.2

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.existsUnique_classifierPullbackIso
#print axioms VasiuICM.OriginalMarkedFamily.classifierTransport_isDrinfeldBasis_iff
