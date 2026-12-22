import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeAffineMarking
import RequestProject.Vasiu.WeierstrassCubicOriginComplement

/-! # Arbitrary original intrinsic three-bases have genuine coordinate markings

Neither affine factorizations nor coordinate-level equations are inputs.
Disjointness from the original origin constructs the two global affine
sections; the proved affine theorem supplies the full coordinate predicate.
The input curve is globally presented. No local-presentation or descent
statement for arbitrary elliptic schemes is asserted.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open VasiuFLT.ModularCurve

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]
local notation "G" => projectiveCommGroupScheme W
local notation "S" => Spec (CommRingCat.of A)

private theorem intrinsicThreeBasis_first_disjoint_origin
    [IsSeparated (G).hom] [SmoothOfRelativeDimension 1 (G).hom]
    [Etale ((G).torsion 3).hom]
    (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    Disjoint (Set.range P.1) (Set.range (yOriginSection W)) := by
  have hh := h.section_ranges_disjoint (G) (show (3 : Fin 9) ≠ 0 by decide)
  have hfirst : (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q
      (3 : Fin 9) = P.1 := by
    change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 1 0).1 = P.1
    simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_one_apply,
      RelativeGroupLaw.nsmul_zero, RelativeGroupLaw.mul_one]
  have hzero : (G).toAnthropicRelativeGroupLaw.basisTupleOver 3 (𝟙 S) P Q
      (0 : Fin 9) = yOriginSection W := by
    change ((G).toAnthropicRelativeGroupLaw.linCombOver (𝟙 S) P Q 0 0).1 = _
    simp only [RelativeGroupLaw.linCombOver, RelativeGroupLaw.nsmul_zero,
      RelativeGroupLaw.one_mul, CommGroupSchemeOver.toAnthropicRelativeGroupLaw_one]
    rfl
  simpa only [hfirst, hzero] using! hh

/-- An arbitrary intrinsic three-basis on the original globally presented
elliptic cubic yields actual affine coordinates, with exact section equalities
and the full six-field coordinate marking predicate. -/
theorem exists_affineCoordinates_of_intrinsicThreeBasis
    (h3 : IsUnit (3 : A)) (P Q : SchemeHomOver (𝟙 S) (G).hom)
    (h : (G).IsDrinfeldBasisOver 3 (𝟙 S) P Q) :
    ∃ f g : AffineCoordinateRing W →ₐ[A] A,
      affineGroupSection W f = P ∧ affineGroupSection W g = Q ∧
        IsLevelPStructure W 3 (affineCoordinateMarking W f g) := by
  letI : IsSeparated (G).hom := by
    change IsSeparated (structureMorphism W)
    dsimp only [structureMorphism]
    infer_instance
  letI : SmoothOfRelativeDimension 1 (G).hom :=
    projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Etale ((G).torsion 3).hom := projectiveCommGroupScheme_torsion_etale W 3 h3
  have hp := intrinsicThreeBasis_first_disjoint_origin W P Q h
  have hq := intrinsicThreeBasis_first_disjoint_origin W Q P (h.swap (G))
  obtain ⟨f, hf⟩ := exists_affineAlgSection_of_disjoint_origin W P hp
  obtain ⟨g, hg⟩ := exists_affineAlgSection_of_disjoint_origin W Q hq
  have hf' : affineGroupSection W f = P := Subtype.ext hf
  have hg' : affineGroupSection W g = Q := Subtype.ext hg
  refine ⟨f, g, hf', hg', ?_⟩
  apply isLevelPStructure_of_affineIntrinsicThreeBasis W h3 f g
  rwa [hf', hg']

end VasiuICM.WeierstrassCubic

#check VasiuICM.WeierstrassCubic.exists_affineCoordinates_of_intrinsicThreeBasis
