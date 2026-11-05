import RequestProject.Reuse.AugmentationNilDef80Criterion
noncomputable section
open CategoryTheory DirectSum
open VasiuICM
namespace AugmentationNilDef80CriterionOriginalConsumer
universe uA uG
variable (A : Type uA) [CommRing A]
  (G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{uG})
abbrev tangentOriginalType (M : ModuleCat.{uA} A) : Type uG :=
  VasiuICM.augmentationNilTangent A G M

def tangentMapOriginalType (M N : ModuleCat.{uA} A) (f : M ⟶ N) :
    augmentationNilTangent A G M →+ augmentationNilTangent A G N :=
  VasiuICM.augmentationNilTangentMap A G M N f

def directSumOriginalType (ι : Type uA) [DecidableEq ι]
    (M : ι → ModuleCat.{uA} A) :
    (⨁ i, augmentationNilTangent A G (M i)) →+
      augmentationNilTangent A G (ModuleCat.of A (⨁ i, M i)) :=
  VasiuICM.augmentationNilTangentDirectSumMap A G ι M

theorem summandOriginalType (ι : Type uA) [DecidableEq ι]
    (M : ι → ModuleCat.{uA} A) (i : ι) (z : augmentationNilTangent A G (M i)) :
    augmentationNilTangentDirectSumMap A G ι M
      (DirectSum.of (fun i => augmentationNilTangent A G (M i)) i z) =
    augmentationNilTangentMap A G (M i) (ModuleCat.of A (⨁ i, M i))
      (ModuleCat.ofHom (DirectSum.lof A ι (fun i => M i) i)) z := by
  exact VasiuICM.augmentationNilTangentDirectSumMap_summand A G ι M i z

structure CriterionShape where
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
def criterionOriginalType (h : CriterionShape A G) : VasiuICM.AugmentationNilDef80Criterion A G where
  zero := h.zero
  exact_row := h.exact_row
  tangent_module := h.tangent_module
  tangent_scalar := h.tangent_scalar
  tangent_directSum := h.tangent_directSum
  tangent_base_finite_projective := h.tangent_base_finite_projective

def criterionFullReadback (h : VasiuICM.AugmentationNilDef80Criterion A G) : CriterionShape A G where
  zero := h.zero
  exact_row := h.exact_row
  tangent_module := h.tangent_module
  tangent_scalar := h.tangent_scalar
  tangent_directSum := h.tangent_directSum
  tangent_base_finite_projective := h.tangent_base_finite_projective
end AugmentationNilDef80CriterionOriginalConsumer
