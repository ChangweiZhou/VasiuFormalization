import RequestProject.Vasiu.StandardModularLevelThreeLocalClassifyingGluing
import RequestProject.Vasiu.WeierstrassCubicOriginIsoNeighborhoodMarked

/-! # Gluing from original marked projective overlap isomorphisms

Actual origin-, base-, and marking-preserving isomorphisms between the
restricted original projective curves produce the coordinate equivalence
required by the existing classifier gluing theorem. Local equations and
the actual affine overlap covers remain inputs. Admissible variable changes
and equality of restricted classifiers are derived, not supplied.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open VasiuICM.WeierstrassCubic
namespace VasiuICM.StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
variable {X : Scheme.{0}} (𝒰 : X.AffineOpenCover)
variable [∀ i, Algebra R (𝒰.X i)]
variable (P : ∀ i, MarkedPresentation (𝒰.X i))
variable (𝒱 : ∀ i j, (pullback (𝒰.f i) (𝒰.f j)).AffineOpenCover)
variable [∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), Algebra R ((𝒱 i j).X k)]
variable (l : ∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), 𝒰.X i →ₐ[R] (𝒱 i j).X k)
variable (r : ∀ (i j : 𝒰.I₀) (k : (𝒱 i j).I₀), 𝒰.X j →ₐ[R] (𝒱 i j).X k)
variable (hl : ∀ i j k,
  Spec.map (CommRingCat.ofHom (l i j k).toRingHom) =
    (𝒱 i j).f k ≫ pullback.fst (𝒰.f i) (𝒰.f j))
variable (hr : ∀ i j k,
  Spec.map (CommRingCat.ofHom (r i j k).toRingHom) =
    (𝒱 i j).f k ≫ pullback.snd (𝒰.f i) (𝒰.f j))
variable (e : ∀ i j k,
  projectiveScheme ((P j).map (r i j k).toRingHom).curve ≅
    projectiveScheme ((P i).map (l i j k).toRingHom).curve)
variable (hO : ∀ i j k,
  yOriginSection ((P j).map (r i j k).toRingHom).curve ≫ (e i j k).hom =
    yOriginSection ((P i).map (l i j k).toRingHom).curve)
variable (he : ∀ i j k,
  (e i j k).hom ≫ structureMorphism ((P i).map (l i j k).toRingHom).curve =
    structureMorphism ((P j).map (r i j k).toRingHom).curve)
variable (hfirst : ∀ i j k,
  ((P j).map (r i j k).toRingHom).firstSection ≫ (e i j k).hom =
    ((P i).map (l i j k).toRingHom).firstSection)
variable (hsecond : ∀ i j k,
  ((P j).map (r i j k).toRingHom).secondSection ≫ (e i j k).hom =
    ((P i).map (l i j k).toRingHom).secondSection)

include 𝒱 l r hl hr e hO he hfirst hsecond

/-- The original marked overlap maps produce the unique global classifier.
No coordinate changes or classifier compatibility are assumed. -/
theorem existsUnique_localMarkedClassifier_of_projective_overlaps :
    ∃! F : X ⟶ Spec (CommRingCat.of (CoordinateRing R)),
      ∀ i, 𝒰.f i ≫ F = markedClassifierMorphism R (P i) := by
  apply existsUnique_localMarkedClassifier R 𝒰 P 𝒱 l r hl hr
  intro i j k
  exact MarkedPresentation.isEquivalent_of_marked_projectiveIso
    ((P i).map (l i j k).toRingHom) ((P j).map (r i j k).toRingHom)
    (e i j k) (hO i j k) (he i j k) (hfirst i j k) (hsecond i j k)

/-- The same classifier respects the given original base morphism. -/
theorem existsUnique_localMarkedClassifier_over_of_projective_overlaps
    (s : X ⟶ Spec (CommRingCat.of R))
    (hs : ∀ i, 𝒰.f i ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i)))) :
    ∃! F : X ⟶ Spec (CommRingCat.of (CoordinateRing R)),
      (∀ i, 𝒰.f i ≫ F = markedClassifierMorphism R (P i)) ∧
      F ≫ Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = s := by
  have hP : ∀ i j k, MarkedPresentation.IsEquivalent
      ((P i).map (l i j k).toRingHom) ((P j).map (r i j k).toRingHom) := by
    intro i j k
    exact MarkedPresentation.isEquivalent_of_marked_projectiveIso
      ((P i).map (l i j k).toRingHom) ((P j).map (r i j k).toRingHom)
      (e i j k) (hO i j k) (he i j k) (hfirst i j k) (hsecond i j k)
  refine ⟨localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP, ⟨?_, ?_⟩, ?_⟩
  · exact localMarkedClassifier_restrict R 𝒰 P 𝒱 l r hl hr hP
  · exact localMarkedClassifier_over R 𝒰 P 𝒱 l r hl hr hP s hs
  · intro F hF
    apply 𝒰.openCover.hom_ext
    intro i
    exact (hF.1 i).trans (localMarkedClassifier_restrict R 𝒰 P 𝒱 l r hl hr hP i).symm

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_localMarkedClassifier_of_projective_overlaps
#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_localMarkedClassifier_over_of_projective_overlaps
