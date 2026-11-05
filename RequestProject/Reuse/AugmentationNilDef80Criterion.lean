import RequestProject.Reuse.SquareZeroModuleNilEmbedding
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Finiteness.Projective
noncomputable section
open CategoryTheory DirectSum
namespace VasiuICM
universe uA uG
variable (A : Type uA) [CommRing A]
  (G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{uG})
/-- Tangent values use the genuine square-zero embedding and the original additive groups. -/
abbrev augmentationNilTangent (M : ModuleCat.{uA} A) : Type uG :=
  (squareZeroModuleNilFunctor A ⋙ G).obj M
/-- These are the original functor maps, not transported substitutes. -/
def augmentationNilTangentMap (M N : ModuleCat.{uA} A) (f : M ⟶ N) :
    augmentationNilTangent A G M →+ augmentationNilTangent A G N :=
  ((squareZeroModuleNilFunctor A ⋙ G).map f).hom
/-- The canonical comparison is assembled from the functor applied to the actual inclusions. -/
def augmentationNilTangentDirectSumMap (ι : Type uA) [DecidableEq ι]
    (M : ι → ModuleCat.{uA} A) :
    (⨁ i, augmentationNilTangent A G (M i)) →+
      augmentationNilTangent A G (ModuleCat.of A (⨁ i, M i)) :=
  DirectSum.toAddMonoid (fun i => augmentationNilTangentMap A G (M i)
    (ModuleCat.of A (⨁ i, M i)) (ModuleCat.ofHom (DirectSum.lof A ι (fun i => M i) i)))
theorem augmentationNilTangentDirectSumMap_summand (ι : Type uA) [DecidableEq ι]
    (M : ι → ModuleCat.{uA} A) (i : ι) (z : augmentationNilTangent A G (M i)) :
    augmentationNilTangentDirectSumMap A G ι M
      (DirectSum.of (fun i => augmentationNilTangent A G (M i)) i z) =
    augmentationNilTangentMap A G (M i) (ModuleCat.of A (⨁ i, M i))
      (ModuleCat.ofHom (DirectSum.lof A ι (fun i => M i) i)) z := by
  exact DirectSum.toAddMonoid_of (fun j => augmentationNilTangentMap A G (M j)
    (ModuleCat.of A (⨁ i, M i)) (ModuleCat.ofHom (DirectSum.lof A ι (fun i => M i) j))) i z
/-- A universe-relative functorial Definition 80 criterion (Zink, section 3.1).
This records no formal-scheme realization and no comparison with full-Witt display inputs.
The source objects retain actual nonunital multiplication; their nilpotence predicate is the
nilpotence of the Unitization augmentation ideal. All module and index carriers here lie in
one common universe containing A; no independent larger-universe base-lift is asserted. -/
structure AugmentationNilDef80Criterion where
  zero : ∀ (X : AugmentationNilAlgebra.{uA,uA} A) [Subsingleton X], Subsingleton (G.obj X)
  exact_row : ∀ (Z X Y : AugmentationNilAlgebra.{uA,uA} A)
    (i : Z ⟶ X) (q : X ⟶ Y), Function.Injective i → Function.Surjective q →
    Set.range i = {x | q x = 0} →
    Function.Injective (G.map i).hom ∧
      (G.map i).hom.range = (G.map q).hom.ker ∧ Function.Surjective (G.map q).hom
  tangent_module : ∀ (M : ModuleCat.{uA} A), Module A (augmentationNilTangent A G M)
  tangent_scalar : ∀ (M : ModuleCat.{uA} A),
    letI := tangent_module M;
    ∀ (a : A) (z : augmentationNilTangent A G M),
      a • z = augmentationNilTangentMap A G M M
        (ModuleCat.ofHom (a • (LinearMap.id : M →ₗ[A] M))) z
  tangent_directSum : ∀ (ι : Type uA) [DecidableEq ι] (M : ι → ModuleCat.{uA} A),
    Function.Bijective (augmentationNilTangentDirectSumMap A G ι M)
  tangent_base_finite_projective :
    letI := tangent_module (ModuleCat.of A A);
    Module.Finite A (augmentationNilTangent A G (ModuleCat.of A A)) ∧
      Module.Projective A (augmentationNilTangent A G (ModuleCat.of A A))
end VasiuICM
