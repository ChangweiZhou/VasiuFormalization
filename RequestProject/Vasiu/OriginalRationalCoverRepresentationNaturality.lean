import RequestProject.Vasiu.OriginalRationalCoverRepresentation
import RequestProject.Vasiu.OriginalMarkedIsoclassBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Naturality of the rational cover representation under literal affine
base change. The source action is actual pullback of original marked families. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.OriginalMarkedFamily
variable {T U : Type} [CommRing T] [CommRing U] [Algebra ℚ T] [Algebra ℚ U]

/-- The actual affine test morphism over Spec Q. -/
def rationalAffineTestMap (phi : T →ₐ[ℚ] U) :
    rationalAffineTest (T := U) ⟶ rationalAffineTest (T := T) :=
  Over.homMk (Spec.map (CommRingCat.ofHom phi.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℚ T)) =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ U))
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact phi.comp_algebraMap)

@[simp] theorem rationalAffineTestMap_left (phi : T →ₐ[ℚ] U) :
    (rationalAffineTestMap phi).left = Spec.map (CommRingCat.ofHom phi.toRingHom) := rfl

/-- Geometric family pullback is represented by precomposition with the
literal affine test morphism, preserving the original rational scalar actions. -/
theorem rationalCoverRepresentation_natural (phi : T →ₐ[ℚ] U) (q : Isoclass T) :
    rationalCoverRepresentation (isoclassMap ℚ phi q) =
      rationalAffineTestMap phi ≫ rationalCoverRepresentation q := by
  apply Over.OverMorphism.ext
  change (rationalCoverRepresentation (isoclassMap ℚ phi q)).left =
    Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ (rationalCoverRepresentation q).left
  rw [rationalCoverRepresentation_left,rationalCoverRepresentation_left,isoclassClassifier_map]
  exact nativeAlgHomSpec_comp ℚ phi (isoclassClassifier ℚ q)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.rationalCoverRepresentation_natural
