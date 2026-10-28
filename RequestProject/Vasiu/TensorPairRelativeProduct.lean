import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Spec of the literal tensor-lift map, with exact relative-product legs.
Surjectivity yields a closed immersion of THIS map, not an unrelated iso. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (D B C E : Type u) [CommRing D] [CommRing B] [CommRing C] [CommRing E]
  [Algebra D B] [Algebra D C] [Algebra D E]

def tensorPairToRelativeProduct (l : B →ₐ[D] E) (r : C →ₐ[D] E) :
    Spec (.of E) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap D B)))
      (Spec.map (CommRingCat.ofHom (algebraMap D C))) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom) ≫
    (pullbackSpecIso D B C).inv

@[reassoc] theorem tensorPairToRelativeProduct_fst (l : B →ₐ[D] E) (r : C →ₐ[D] E) :
    tensorPairToRelativeProduct D B C E l r ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom l.toRingHom) := by
  simp only [tensorPairToRelativeProduct,Category.assoc,pullbackSpecIso_inv_fst]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro b
  change l b * r 1 = l b
  rw [map_one,mul_one]

@[reassoc] theorem tensorPairToRelativeProduct_snd (l : B →ₐ[D] E) (r : C →ₐ[D] E) :
    tensorPairToRelativeProduct D B C E l r ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom r.toRingHom) := by
  simp only [tensorPairToRelativeProduct,Category.assoc,pullbackSpecIso_inv_snd]
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  change l 1 * r c = r c
  rw [map_one,one_mul]

theorem tensorPairToRelativeProduct_isClosedImmersion
    (l : B →ₐ[D] E) (r : C →ₐ[D] E)
    (hs : Function.Surjective (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _))) :
    IsClosedImmersion (tensorPairToRelativeProduct D B C E l r) := by
  letI := IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom) hs
  unfold tensorPairToRelativeProduct
  infer_instance

end VasiuICM
#print axioms VasiuICM.tensorPairToRelativeProduct_fst
#print axioms VasiuICM.tensorPairToRelativeProduct_snd
#print axioms VasiuICM.tensorPairToRelativeProduct_isClosedImmersion
