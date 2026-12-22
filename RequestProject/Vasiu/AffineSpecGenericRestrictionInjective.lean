import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.FractionRing

/-! Equality of maps from a domain's spectrum to an affine target is detected
on its ACTUAL fraction field. The proof is native ring-map injectivity, not a
claim that generic points detect arbitrary nonreduced-source morphisms. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
namespace VasiuICM
variable (R K : Type u) [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {A : Type u} [CommRing A]

theorem affineSpecMorphism_eq_of_fractionRestriction
    (s t : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of A))
    (h : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ t) : s = t := by
  have hc : Spec.preimage s ≫ CommRingCat.ofHom (algebraMap R K) =
      Spec.preimage t ≫ CommRingCat.ofHom (algebraMap R K) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp,Spec.map_preimage] using! h
  have hp : Spec.preimage s = Spec.preimage t := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply IsFractionRing.injective R K
    exact congrArg (fun f : CommRingCat.of A ⟶ CommRingCat.of K => f.hom a) hc
  calc s = Spec.map (Spec.preimage s) := (Spec.map_preimage s).symm
       _ = Spec.map (Spec.preimage t) := congrArg Spec.map hp
       _ = t := Spec.map_preimage t

end VasiuICM
#print axioms VasiuICM.affineSpecMorphism_eq_of_fractionRestriction
