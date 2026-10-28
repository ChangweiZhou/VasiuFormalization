import Mathlib.AlgebraicGeometry.Pullbacks

/-! Naturality of the native affine tensor/pullback isomorphism for the
literal maps on both algebra factors, with both projection readbacks. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (R : Type u) [CommRing R]
variable {A B A' B' : Type u} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']

theorem specAlgHom_structure (l : A →ₐ[R] A') :
    Spec.map (CommRingCat.ofHom l.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R A)) =
    Spec.map (CommRingCat.ofHom (algebraMap R A')) ≫ 𝟙 (Spec (.of R)) := by
  rw [Category.comp_id,← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact l.comp_algebraMap

def specAlgebraTensorPullbackMap (l : A →ₐ[R] A') (r : B →ₐ[R] B') :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A')))
      (Spec.map (CommRingCat.ofHom (algebraMap R B'))) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
  pullback.map _ _ _ _ (Spec.map (CommRingCat.ofHom l.toRingHom))
    (Spec.map (CommRingCat.ofHom r.toRingHom)) (𝟙 _)
    (specAlgHom_structure R l).symm (specAlgHom_structure R r).symm

@[reassoc] theorem specAlgebraTensorPullbackMap_fst
    (l : A →ₐ[R] A') (r : B →ₐ[R] B') :
    specAlgebraTensorPullbackMap R l r ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom l.toRingHom) := by
  unfold specAlgebraTensorPullbackMap pullback.map
  exact pullback.lift_fst _ _ _

@[reassoc] theorem specAlgebraTensorPullbackMap_snd
    (l : A →ₐ[R] A') (r : B →ₐ[R] B') :
    specAlgebraTensorPullbackMap R l r ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom r.toRingHom) := by
  unfold specAlgebraTensorPullbackMap pullback.map
  exact pullback.lift_snd _ _ _

theorem pullbackSpecIso_inv_tensorMap_naturality
    (l : A →ₐ[R] A') (r : B →ₐ[R] B') :
    Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map l r).toRingHom) ≫
      (pullbackSpecIso R A B).inv =
    (pullbackSpecIso R A' B').inv ≫ specAlgebraTensorPullbackMap R l r := by
  apply pullback.hom_ext
  · simp only [Category.assoc,pullbackSpecIso_inv_fst,
      specAlgebraTensorPullbackMap_fst]
    rw [← Category.assoc,pullbackSpecIso_inv_fst,← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Algebra.TensorProduct.map l r (a ⊗ₜ[R] (1 : B)) = l a ⊗ₜ[R] (1 : B')
    simp only [Algebra.TensorProduct.map_tmul,map_one]
  · simp only [Category.assoc,pullbackSpecIso_inv_snd,
      specAlgebraTensorPullbackMap_snd]
    rw [← Category.assoc,pullbackSpecIso_inv_snd,← Spec.map_comp,← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change Algebra.TensorProduct.map l r ((1 : A) ⊗ₜ[R] b) = (1 : A') ⊗ₜ[R] r b
    simp only [Algebra.TensorProduct.map_tmul,map_one]

end VasiuICM
#print axioms VasiuICM.pullbackSpecIso_inv_tensorMap_naturality
