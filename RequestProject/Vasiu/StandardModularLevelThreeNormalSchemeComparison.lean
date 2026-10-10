import RequestProject.Vasiu.StandardModularLevelThreeNormalAlgebraComparison

/-! # The scheme isomorphism of the two independent level-three presentations

The comparison is induced by the constructed algebra isomorphism, is over the
original base, and preserves the actual marked normalized family. The right
side is the independently defined A,D presentation, not a renamed copy of the
original B,C spectrum. Canonical Shimura and arbitrary-family descent
identifications remain separate.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory

namespace VasiuICM.StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def normalCoordinateSchemeIso :
    Spec (CommRingCat.of (CoordinateRing R)) ≅
      Spec (CommRingCat.of (NormalCoordinateRing R)) :=
  Scheme.Spec.mapIso (normalCoordinateAlgebraEquiv R).toRingEquiv.toCommRingCatIso.op

@[simp] theorem normalCoordinateSchemeIso_hom :
    (normalCoordinateSchemeIso R).hom =
      Spec.map (CommRingCat.ofHom (normalToOriginal R).toRingHom) := rfl

@[simp] theorem normalCoordinateSchemeIso_inv :
    (normalCoordinateSchemeIso R).inv =
      Spec.map (CommRingCat.ofHom (originalToNormal R).toRingHom) := rfl

/-- The actual comparison preserves the base structure map. -/
theorem normalCoordinateSchemeIso_over :
    (normalCoordinateSchemeIso R).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (NormalCoordinateRing R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) := by
  rw [normalCoordinateSchemeIso_hom, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext r
  exact (normalToOriginal R).commutes r

/-- On algebra-valued points the scheme comparison is the constructed
normalized classifying evaluation. -/
theorem normalCoordinateSchemeIso_classifying
    {T : Type} [CommRing T] [Algebra R T]
    (p : StandardModularLevelThreeNormalInverse.Parameters T) :
    Spec.map (CommRingCat.ofHom (normalParameterEval R p).toRingHom) ≫
      (normalCoordinateSchemeIso R).hom =
      Spec.map (CommRingCat.ofHom (normalAlgebraEval R p).toRingHom) := by
  rw [normalCoordinateSchemeIso_hom, ← Spec.map_comp]
  have h := normalAlgebraEval_comparison R p
  rw [h]
  rfl

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.normalCoordinateSchemeIso
#print axioms VasiuICM.StandardModularIntegralLevelThree.normalCoordinateSchemeIso_over
