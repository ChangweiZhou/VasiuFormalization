import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import RequestProject.Crystalline.AbelianSchemeCore

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A section over a field gives an actual split augmentation of its original
stalk, for the original structural K action. No parameter or chart is chosen. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.RationalExtension

theorem exists_sectionStalkAugmentation
    (K : Type u) [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K))
    (e : Spec (CommRingCat.of K) ⟶ X) (he : e ≫ p = 𝟙 _)
    (s : Spec (CommRingCat.of K)) :
    letI : Algebra K (X.presheaf.stalk (e s)) :=
      (Spec.preimage (X.fromSpecStalk (e s) ≫ p)).hom.toAlgebra
    ∃ σ : X.presheaf.stalk (e s) →ₐ[K] K,
      RingHom.ker σ.toRingHom = IsLocalRing.maximalIdeal (X.presheaf.stalk (e s)) := by
  have hs : s = IsLocalRing.closedPoint (CommRingCat.of K) := Subsingleton.elim _ _
  subst s
  letI : Algebra K (X.presheaf.stalk (e (IsLocalRing.closedPoint (CommRingCat.of K)))) :=
    (Spec.preimage (X.fromSpecStalk (e (IsLocalRing.closedPoint (CommRingCat.of K))) ≫ p)).hom.toAlgebra
  let τ := Scheme.stalkClosedPointTo e
  have hsplit :
      Spec.preimage (X.fromSpecStalk (e (IsLocalRing.closedPoint (CommRingCat.of K))) ≫ p) ≫ τ =
        𝟙 (CommRingCat.of K) := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    dsimp only [τ]
    rw [← Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, he]
  let σ : X.presheaf.stalk (e (IsLocalRing.closedPoint (CommRingCat.of K))) →ₐ[K] K :=
    { τ.hom with
      commutes' := by
        intro a
        change (Spec.preimage
          (X.fromSpecStalk (e (IsLocalRing.closedPoint (CommRingCat.of K))) ≫ p) ≫ τ).hom a = a
        exact congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K => f.hom a) hsplit }
  refine ⟨σ, IsLocalRing.ker_eq_maximalIdeal σ.toRingHom ?_⟩
  intro a
  refine ⟨algebraMap K _ a, ?_⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using! σ.commutes a

end VasiuICM.RationalExtension

namespace VasiuICM.AbelianSchemeCore

theorem exists_identityStalkAugmentation
    (K : Type u) [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    (s : Spec (CommRingCat.of K)) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    ∃ σ : A.carrier.presheaf.stalk (A.one s) →ₐ[K] K,
      RingHom.ker σ.toRingHom =
        IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) :=
  RationalExtension.exists_sectionStalkAugmentation K A.hom A.one
    A.toCommGroupSchemeOver.one_hom s

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.RationalExtension.exists_sectionStalkAugmentation
#print axioms VasiuICM.AbelianSchemeCore.exists_identityStalkAugmentation
