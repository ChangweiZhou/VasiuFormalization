import RequestProject.Vasiu.GenericExtensionOpenReadback
import Mathlib.RingTheory.Nilpotent.Lemmas

/-! Actual generic evaluation of an affine open is injective when its
coordinate ring is reduced. The map is Spec.preimage of the constructed
native generic lift, not a supplied embedding into an unrelated field. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension
variable {X : Scheme.{u}} [IsIntegral X]
  {A : Type u} [CommRing A] [_root_.IsReduced A]
  (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
  [Nonempty (Spec (CommRingCat.of A))]

def genericAffineOpenEvaluation : A →+* X.functionField :=
  (Spec.preimage (genericPointLiftToNonemptyOpen j)).hom

theorem genericAffineOpenEvaluation_spec :
    Spec.map (CommRingCat.ofHom (genericAffineOpenEvaluation j)) =
      genericPointLiftToNonemptyOpen j := Spec.map_preimage _

theorem genericAffineOpenEvaluation_injective :
    Function.Injective (genericAffineOpenEvaluation j) := by
  letI := genericPointLiftToNonemptyOpen_isDominant j
  have hd : DenseRange (PrimeSpectrum.comap (genericAffineOpenEvaluation j)) := by
    change DenseRange (Spec.map (CommRingCat.ofHom (genericAffineOpenEvaluation j)))
    rw [genericAffineOpenEvaluation_spec]
    exact (genericPointLiftToNonemptyOpen j).denseRange
  have hk := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
    (genericAffineOpenEvaluation j)).mp hd
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  apply le_antisymm _ bot_le
  simpa only [nilradical_eq_zero, Ideal.zero_eq_bot] using! hk

end VasiuICM.RationalExtension
#print axioms VasiuICM.RationalExtension.genericAffineOpenEvaluation_spec
#print axioms VasiuICM.RationalExtension.genericAffineOpenEvaluation_injective
