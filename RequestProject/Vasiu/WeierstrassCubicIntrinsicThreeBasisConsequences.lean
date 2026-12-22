import RequestProject.Vasiu.WeierstrassCubicAffinePointSections
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Actual double/inverse equations forced by an intrinsic three-basis

The literal graph-product basis condition kills both original sections.
The existing represented group law gives their double/inverse equations,
without a coordinate division-polynomial hypothesis.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of A)

/-- Three-torsion in the represented section group gives an equality of
morphisms for the original projective addition and inverse. -/
theorem section_double_eq_inverse_of_cube_eq_one
    (P : SchemeHomOver (𝟙 S) (G).hom)
    (hP : (schemeHomOverToOverHom P) ^ 3 = 1) :
    pullback.lift P.1 P.1 (P.2.trans P.2.symm) ≫ projectiveAddition W =
      P.1 ≫ projectiveNegation W := by
  have hh : schemeHomOverToOverHom P * schemeHomOverToOverHom P =
      (schemeHomOverToOverHom P)⁻¹ := by
    apply eq_inv_iff_mul_eq_one.mpr
    simpa only [pow_succ, pow_zero, one_mul] using! hP
  exact congrArg (fun q : Over.mk (𝟙 S) ⟶ (G).overObj => q.left) hh

/-- Both actual generators of an intrinsic three-basis satisfy the
projective double/inverse equation. -/
theorem intrinsicThreeBasis_double_eq_inverse [IsSeparated (G).hom]
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    (pullback.lift P.1 P.1 (P.2.trans P.2.symm) ≫ projectiveAddition W =
      P.1 ≫ projectiveNegation W) ∧
    (pullback.lift Q.1 Q.1 (Q.2.trans Q.2.symm) ≫ projectiveAddition W =
      Q.1 ≫ projectiveNegation W) := by
  obtain ⟨hP, hQ⟩ := h.generators_pow_eq_one (G) (𝟙 S) (by decide : 2 ≤ 3)
  exact ⟨section_double_eq_inverse_of_cube_eq_one W P hP,
    section_double_eq_inverse_of_cube_eq_one W Q hQ⟩

/-- The actual affine section, with its original group-scheme structure map
normalized once at construction. -/
def affineGroupSection (f : AffineCoordinateRing W →ₐ[A] A) :
    SchemeHomOver (𝟙 S) (G).hom := by
  change SchemeHomOver (𝟙 S) (structureMorphism W)
  exact ⟨affineAlgSection W f, affineAlgSection_over W f⟩

@[simp] theorem affineGroupSection_val (f : AffineCoordinateRing W →ₐ[A] A) :
    (affineGroupSection W f).1 = affineAlgSection W f := rfl

/-- The same equations at actual affine coordinate sections, in the form
consumed by the all-ring tangent converse. -/
theorem affineIntrinsicThreeBasis_double_eq_inverse [IsSeparated (G).hom]
    (f g : AffineCoordinateRing W →ₐ[A] A)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S)
      (affineGroupSection W f) (affineGroupSection W g)) :
    (affineAlgSectionPair W f f ≫ projectiveAddition W =
      affineAlgSection W f ≫ projectiveNegation W) ∧
    (affineAlgSectionPair W g g ≫ projectiveAddition W =
      affineAlgSection W g ≫ projectiveNegation W) :=
  intrinsicThreeBasis_double_eq_inverse W (affineGroupSection W f) (affineGroupSection W g) h

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.affineIntrinsicThreeBasis_double_eq_inverse
