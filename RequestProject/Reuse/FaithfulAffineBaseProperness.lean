import RequestProject.Crystalline.AbelianSchemeCore
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! Universal closedness, then properness, of the SAME structural morphism
from a literal faithful affine base change. Separatedness is supplied by its
independent pair-diagonal producer, never inferred merely from an isomorphism. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  [Module.FaithfullyFlat D R]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of D))
  (A : AbelianSchemeCore (Spec (.of R)))
  (e : pullback f (Spec.map (CommRingCat.ofHom (algebraMap D R))) ≅ A.carrier)
  (he : e.inv ≫ pullback.snd _ _ = A.hom)

include A e he
/-- Reflect universal closedness along the actual fpqc ground projection. -/
theorem universallyClosed_of_faithful_affine_abelian_baseChange : UniversallyClosed f := by
  have hp : Flat (Spec.map (CommRingCat.ofHom (algebraMap D R))) ∧
      Surjective (Spec.map (CommRingCat.ofHom (algebraMap D R))) :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap D R))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  have hcomp : UniversallyClosed (e.inv ≫ pullback.snd _ _) := by
    rw [he]
    infer_instance
  have hpb : UniversallyClosed
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap D R)))) :=
    (MorphismProperty.cancel_left_of_respectsIso (P := @UniversallyClosed) e.inv _).mp hcomp
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @UniversallyClosed) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (IsPullback.of_hasPullback f (Spec.map (CommRingCat.ofHom (algebraMap D R)))).flip
    ⟨⟨hp.2,hp.1⟩,inferInstance⟩ hpb

/-- No new stage or model is chosen. -/
theorem proper_of_faithful_affine_abelian_baseChange
    [IsSeparated f] [LocallyOfFiniteType f] : IsProper f := by
  letI : UniversallyClosed f := universallyClosed_of_faithful_affine_abelian_baseChange f A e he
  exact ⟨⟩

end VasiuICM
#print axioms VasiuICM.universallyClosed_of_faithful_affine_abelian_baseChange
#print axioms VasiuICM.proper_of_faithful_affine_abelian_baseChange
