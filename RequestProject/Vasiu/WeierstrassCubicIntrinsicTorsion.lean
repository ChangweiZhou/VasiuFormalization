import RequestProject.Vasiu.WeierstrassCubicCommGroupScheme
import RequestProject.Crystalline.TorsionScheme

/-! # Intrinsic torsion of the constructed projective elliptic group scheme

This uses the existing actual multiplication-by-n and pullback-kernel APIs.
It does not identify the kernel with a chosen split algebra or assert its
finite-flat rank; those geometric statements require separate proofs.
-/
noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

def projectiveMultiplicationBy (n : ℕ) : projectiveScheme W ⟶ projectiveScheme W :=
  (projectiveCommGroupScheme W).mulByN n

def projectiveTorsionScheme (n : ℕ) : CommGroupSchemeOver (Spec (CommRingCat.of A)) :=
  (projectiveCommGroupScheme W).torsion n

theorem projectiveTorsionScheme_carrier (n : ℕ) :
    (projectiveTorsionScheme W n).carrier =
      pullback (projectiveMultiplicationBy W n) (yOriginSection W) := rfl

def projectiveTorsionInclusion (n : ℕ) :
    (projectiveTorsionScheme W n).carrier ⟶ projectiveScheme W :=
  (projectiveCommGroupScheme W).torsionIncl n

@[reassoc] theorem projectiveTorsionInclusion_multiplication (n : ℕ) :
    projectiveTorsionInclusion W n ≫ projectiveMultiplicationBy W n =
      (projectiveTorsionScheme W n).hom ≫ yOriginSection W :=
  (projectiveCommGroupScheme W).torsionIncl_comp_mulByN n

instance projectiveTorsionInclusion_isClosedImmersion (n : ℕ) :
    IsClosedImmersion (projectiveTorsionInclusion W n) := by
  letI : IsSeparated (projectiveCommGroupScheme W).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  exact (projectiveCommGroupScheme W).isClosedImmersion_torsionIncl n

end VasiuICM.WeierstrassCubic
