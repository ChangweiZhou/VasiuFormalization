import RequestProject.Vasiu.OriginalTripleBaseChangeComparison
import RequestProject.Vasiu.OperationTripleMapNaturality
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The genuine flat-cover epimorphisms needed to reflect all six operation
words. Arbitrary base schemes, original carrier comparison, no group laws. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- A genuine flat-surjective base-change square gives an epimorphism.
Quasi-compactness is not needed for this particular conclusion. -/
theorem baseChangeWord_epi_of_isPullback
    {Y X S T : Scheme.{u}} {q : Y ⟶ X} {a : Y ⟶ S}
    {p : X ⟶ T} {b : S ⟶ T} (h : IsPullback q a p b)
    [Flat b] [Surjective b] : Epi q := by
  letI : Flat q := MorphismProperty.of_isPullback (P := @Flat) h.flip inferInstance
  letI : Surjective q := MorphismProperty.of_isPullback (P := @Surjective) h.flip inferInstance
  exact Flat.epi_of_flat_of_surjective q

variable {X Y S T : Scheme.{u}} (p : X ⟶ T) (b : S ⟶ T) (a : Y ⟶ S)
  (e : pullback p b ≅ Y) (he : e.inv ≫ pullback.snd p b = a)

abbrev baseChangeWordMap : Y ⟶ X := e.inv ≫ pullback.fst p b

include he in
theorem baseChangeWordMap_over : baseChangeWordMap p b e ≫ p = a ≫ b := by
  rw [baseChangeWordMap,Category.assoc,pullback.condition,← Category.assoc,he]

def baseChangeWordPair : pullback a a ⟶ pullback p p :=
  pullback.map a a p p (baseChangeWordMap p b e) (baseChangeWordMap p b e) b
    (baseChangeWordMap_over p b a e he).symm (baseChangeWordMap_over p b a e he).symm

/-- Both legs are the original q, not an arbitrary product comparison. -/
theorem baseChangeWordPair_comparison :
    (originalProductBaseChangeComparison p b a e he).hom ≫
      baseChangeWordPair p b a e he = pullback.fst (pullback.fst p p ≫ p) b := by
  apply pullback.hom_ext
  · simp only [baseChangeWordPair,pullback.map,pullback.lift_fst,Category.assoc,
      originalProductBaseChangeComparison_hom_fst_assoc,baseChangeWordMap,
      Iso.hom_inv_id_assoc]
    simp [relativeProductBaseChangeLeft]
  · simp only [baseChangeWordPair,pullback.map,pullback.lift_snd,Category.assoc,
      originalProductBaseChangeComparison_hom_snd_assoc,baseChangeWordMap,
      Iso.hom_inv_id_assoc]
    simp [relativeProductBaseChangeRight]

/-- The canonical triple word has the same literal three q legs. -/
theorem baseChangeWordTriple_comparison :
    (originalTripleBaseChangeComparison p b a e he).hom ≫
      operationTripleMap a p b (baseChangeWordMap p b e)
        (baseChangeWordMap_over p b a e he) =
    pullback.fst (pullback.fst (pullback.fst p p ≫ p) p ≫
      (pullback.fst p p ≫ p)) b := by
  apply pullback.hom_ext
  · simp only [operationTripleMap,pullback.map,pullback.lift_fst,Category.assoc,
      originalTripleBaseChangeComparison_hom_fst_assoc]
    change relativeFiberProductBaseChangeLeft (pullback.fst p p ≫ p) p b ≫
      (originalProductBaseChangeComparison p b a e he).hom ≫
        baseChangeWordPair p b a e he = _
    rw [baseChangeWordPair_comparison]
    simp [relativeFiberProductBaseChangeLeft]
  · simp only [operationTripleMap,pullback.map,pullback.lift_snd,Category.assoc,
      originalTripleBaseChangeComparison_hom_snd_assoc,baseChangeWordMap,
      Iso.hom_inv_id_assoc]
    simp [relativeFiberProductBaseChangeRight]

variable [Flat b] [Surjective b]

theorem baseChangeWordMap_epi : Epi (baseChangeWordMap p b e) := by
  letI : Epi (pullback.fst p b) := Flat.epi_of_flat_of_surjective _
  change Epi (e.inv ≫ pullback.fst p b)
  infer_instance

theorem baseChangeWordPair_epi : Epi (baseChangeWordPair p b a e he) := by
  letI : Epi (pullback.fst (pullback.fst p p ≫ p) b) :=
    Flat.epi_of_flat_of_surjective _
  haveI : Epi ((originalProductBaseChangeComparison p b a e he).hom ≫
      baseChangeWordPair p b a e he) := by
    rw [baseChangeWordPair_comparison]
    infer_instance
  exact epi_of_epi (originalProductBaseChangeComparison p b a e he).hom _

theorem baseChangeWordTriple_epi :
    Epi (operationTripleMap a p b (baseChangeWordMap p b e)
      (baseChangeWordMap_over p b a e he)) := by
  letI : Epi (pullback.fst (pullback.fst (pullback.fst p p ≫ p) p ≫
      (pullback.fst p p ≫ p)) b) := Flat.epi_of_flat_of_surjective _
  haveI : Epi ((originalTripleBaseChangeComparison p b a e he).hom ≫
      operationTripleMap a p b (baseChangeWordMap p b e)
        (baseChangeWordMap_over p b a e he)) := by
    rw [baseChangeWordTriple_comparison]
    infer_instance
  exact epi_of_epi (originalTripleBaseChangeComparison p b a e he).hom _

end VasiuICM
#print axioms VasiuICM.baseChangeWord_epi_of_isPullback
#print axioms VasiuICM.baseChangeWordPair_comparison
#print axioms VasiuICM.baseChangeWordTriple_comparison
#print axioms VasiuICM.baseChangeWordMap_epi
#print axioms VasiuICM.baseChangeWordPair_epi
#print axioms VasiuICM.baseChangeWordTriple_epi
