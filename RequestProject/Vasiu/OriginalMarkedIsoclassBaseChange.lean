import RequestProject.Vasiu.OriginalMarkedFamilyBaseChange
import RequestProject.Vasiu.OriginalMarkedIsoclassEquiv

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! The actual isomorphism-class functor and natural affine classification.
The quotient action is induced by geometric family pullback, not defined by
transporting an action along its classifier. -/
noncomputable section
namespace VasiuICM.OriginalMarkedFamily
open StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0]
variable {T U V : Type} [CommRing T] [CommRing U] [CommRing V]
    [Algebra R0 T] [Algebra R0 U] [Algebra R0 V]

def isoclassMap (phi : T →ₐ[R0] U) : Isoclass T → Isoclass U :=
  Quotient.map (fun A => A.baseChange phi.toRingHom)
    (fun _ _ h => isIsomorphic_baseChange R0 h phi)

@[simp] theorem isoclassMap_mk (phi : T →ₐ[R0] U) (A : OriginalMarkedFamily T) :
    isoclassMap R0 phi A.toIsoclass = (A.baseChange phi.toRingHom).toIsoclass := rfl

theorem isoclassClassifier_map (phi : T →ₐ[R0] U) (q : Isoclass T) :
    isoclassClassifier R0 (isoclassMap R0 phi q) = phi.comp (isoclassClassifier R0 q) := by
  refine Quotient.inductionOn q ?_
  intro A
  exact classifierAlgHom_baseChange R0 A phi

theorem isoclassMap_id (q : Isoclass T) : isoclassMap R0 (AlgHom.id R0 T) q = q := by
  apply isoclassClassifier_injective R0
  rw [isoclassClassifier_map,AlgHom.id_comp]

theorem isoclassMap_comp (phi : T →ₐ[R0] U) (psi : U →ₐ[R0] V) (q : Isoclass T) :
    isoclassMap R0 (psi.comp phi) q = isoclassMap R0 psi (isoclassMap R0 phi q) := by
  apply isoclassClassifier_injective R0
  simp only [isoclassClassifier_map,AlgHom.comp_assoc]

theorem isoclassEquiv_natural (phi : T →ₐ[R0] U) (q : Isoclass T) :
    isoclassEquiv R0 (isoclassMap R0 phi q) = phi.comp (isoclassEquiv R0 q) :=
  isoclassClassifier_map R0 phi q

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.isoclassMap_id
#print axioms VasiuICM.OriginalMarkedFamily.isoclassMap_comp
#print axioms VasiuICM.OriginalMarkedFamily.isoclassEquiv_natural
