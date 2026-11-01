import RequestProject.Reuse.ActualStageAtlasRingDiagram
import RequestProject.Vasiu.ActualLocalizedFiniteFamily
import RequestProject.Vasiu.AbelianArbitraryDimensionFiniteAtlas

/-! Produced finite chart OBJECTS over one canonical localized
original stage. No localized-stage to unlocalized-full
ring map is used, and no scheme gluing theorem is claimed. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualStageAtlas
open StandardModularUniversalProjectiveCurve

structure ProducedLocalizedObjectModels (R : Type) [CommRing R]
    (i : ThreeDivisibleUnitDrinfeldLevel R) (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    {ι : Type} (U : ι → A.carrier.affineOpens) where
  stage : Under i
  rings : ι → Type
  ring : ∀ z, CommRing (rings z)
  algebra : ∀ z, letI := ring z;
    Algebra (actualLocalizedStageRing R i s stage) (rings z)
  finitePresentation : ∀ z, letI := ring z; letI := algebra z;
    Algebra.FinitePresentation (actualLocalizedStageRing R i s stage) (rings z)
  tensorComparison :
    letI := ring
    letI := algebra
    letI localizedObjectGround := (actualLocalizedStageToFull R i s stage).toAlgebra
    ∀ z, letI := A.hom.sectionsAlgebra (U z).1
      actualLocalizedFullRing R i s ⊗[actualLocalizedStageRing R i s stage] rings z
        ≃ₐ[actualLocalizedFullRing R i s] Γ(A.carrier,(U z).1)

/-- Finite-family production on one principal patch. Actual sections of A are
retained as the comparison targets. No ring-diagram coherence is assumed. -/
theorem finite_actualLocalizedAtlas_objectModels
    (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
    (s : actualStageRing R i)
    (A : AbelianSchemeCore (Spec (.of (actualLocalizedFullRing R i s))))
    (n : ℕ) (U : Fin n → A.carrier.affineOpens) :
    Nonempty (ProducedLocalizedObjectModels R i s A U) := by
  classical
  let S (z : Fin n) : Type := Γ(A.carrier,(U z).1)
  letI localizedAtlasSectionsAlgebra : ∀ z, Algebra (actualLocalizedFullRing R i s) (S z) :=
    fun z => A.hom.sectionsAlgebra (U z).1
  letI localizedAtlasSectionsFP : ∀ z, Algebra.FinitePresentation (actualLocalizedFullRing R i s) (S z) :=
    fun z => A.affineAtlas_sections_finitePresentation (U z)
  obtain ⟨j,n0,m0,p0,hmodel⟩ :=
    actualLocalized_exists_actualStage_finiteFamily_models R i s n S
  letI localizedAtlasModelGround := (actualLocalizedStageToFull R i s j).toAlgebra
  let B (z : Fin n) := MvPolynomial (Fin (n0 z)) (actualLocalizedStageRing R i s j) ⧸
    Ideal.span (Set.range (p0 z))
  letI localizedAtlasModelFP : ∀ z, Algebra.FinitePresentation (actualLocalizedStageRing R i s j) (B z) :=
    fun z => (hmodel z).1
  exact ⟨{
    stage := j
    rings := B
    ring := fun _ => inferInstance
    algebra := fun _ => inferInstance
    finitePresentation := fun _ => inferInstance
    tensorComparison := fun z => Classical.choice (hmodel z).2 }⟩

end VasiuICM.ActualStageAtlas
#print axioms VasiuICM.ActualStageAtlas.finite_actualLocalizedAtlas_objectModels
