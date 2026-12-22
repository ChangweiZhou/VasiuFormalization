import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationBaseChange
import Mathlib.AlgebraicGeometry.Gluing

/-! # Gluing the actual classifier from local marked equations

Source-only next theorem, not yet compiler-checked.  The input is an affine
open cover with genuine marked equations, affine covers of the actual pairwise
pullbacks, and admissible coordinate equivalence after the actual restriction
maps.  Neither a global moduli equivalence nor equality of the local classifiers
is assumed.  No triple-overlap cocycle is needed to glue this morphism.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace VasiuICM.StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

/-- The scheme morphism obtained from the actual original-ring classifier. -/
def markedClassifierMorphism {A : Type} [CommRing A] [Algebra R A]
    (P : MarkedPresentation A) :
    Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  Spec.map (CommRingCat.ofHom
    (markedClassifyingMap R P.curve P.unit_condition P.marking P.isLevel).toRingHom)

/-- Actual admissible equivalence after restriction forces equality of the
two restricted scheme classifiers. -/
theorem markedClassifierMorphism_compare
    {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C]
    (P : MarkedPresentation A) (Q : MarkedPresentation B)
    (l : A →ₐ[R] C) (r : B →ₐ[R] C)
    (h : MarkedPresentation.IsEquivalent (P.map l.toRingHom) (Q.map r.toRingHom)) :
    Spec.map (CommRingCat.ofHom l.toRingHom) ≫ markedClassifierMorphism R P =
      Spec.map (CommRingCat.ofHom r.toRingHom) ≫ markedClassifierMorphism R Q := by
  have hp := MarkedPresentation.parameters_eq_of_isEquivalent h
  rw [MarkedPresentation.parameters_map, MarkedPresentation.parameters_map] at hp
  have hf := congrArg (normalParameterEval R) hp
  rw [normalParameterEval_map, normalParameterEval_map] at hf
  unfold markedClassifierMorphism
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom hf

section Gluing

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
variable (hP : ∀ i j k, MarkedPresentation.IsEquivalent
  ((P i).map (l i j k).toRingHom) ((P j).map (r i j k).toRingHom))

include 𝒱 l r hl hr hP

/-- Compatibility is deduced on each actual overlap from coordinate equivalence
on an affine cover; pairwise overlaps need not themselves be affine. -/
theorem localMarkedClassifier_compatible :
    ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ markedClassifierMorphism R (P i) =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ markedClassifierMorphism R (P j) := by
  intro i j
  apply (𝒱 i j).openCover.hom_ext
  intro k
  have h := markedClassifierMorphism_compare R (P i) (P j) (l i j k) (r i j k) (hP i j k)
  rw [hl i j k, hr i j k] at h
  simpa only [Category.assoc] using! h

/-- The classifier glued from genuine local marked Weierstrass presentations. -/
def localMarkedClassifier : X ⟶ Spec (CommRingCat.of (CoordinateRing R)) :=
  𝒰.openCover.glueMorphisms (fun i => markedClassifierMorphism R (P i))
    (localMarkedClassifier_compatible R 𝒰 P 𝒱 l r hl hr hP)

@[reassoc (attr := simp)]
theorem localMarkedClassifier_restrict (i : 𝒰.I₀) :
    𝒰.f i ≫ localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP =
      markedClassifierMorphism R (P i) :=
  𝒰.openCover.ι_glueMorphisms (fun i => markedClassifierMorphism R (P i))
    (localMarkedClassifier_compatible R 𝒰 P 𝒱 l r hl hr hP) i

/-- A precise local-to-global classification-map theorem.  Its only
compatibility input is actual marked coordinate equivalence on overlaps. -/
theorem existsUnique_localMarkedClassifier :
    ∃! F : X ⟶ Spec (CommRingCat.of (CoordinateRing R)),
      ∀ i, 𝒰.f i ≫ F = markedClassifierMorphism R (P i) := by
  refine ⟨localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP,
    localMarkedClassifier_restrict R 𝒰 P 𝒱 l r hl hr hP, ?_⟩
  intro F hF
  apply 𝒰.openCover.hom_ext
  intro i
  change 𝒰.f i ≫ F = 𝒰.f i ≫ localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP
  rw [hF i, localMarkedClassifier_restrict]

/-- If the local algebra structures come from the given structure morphism,
the glued classifier is over that same base. -/
theorem localMarkedClassifier_over (s : X ⟶ Spec (CommRingCat.of R))
    (hs : ∀ i, 𝒰.f i ≫ s =
      Spec.map (CommRingCat.ofHom (algebraMap R (𝒰.X i)))) :
    localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R))) = s := by
  apply 𝒰.openCover.hom_ext
  intro i
  change 𝒰.f i ≫ (localMarkedClassifier R 𝒰 P 𝒱 l r hl hr hP ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) = 𝒰.f i ≫ s
  rw [← Category.assoc, localMarkedClassifier_restrict, hs i]
  unfold markedClassifierMorphism
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  exact (markedClassifyingMap R (P i).curve (P i).unit_condition
    (P i).marking (P i).isLevel).commutes a

end Gluing
end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.existsUnique_localMarkedClassifier
#print axioms VasiuICM.StandardModularIntegralLevelThree.localMarkedClassifier_over
