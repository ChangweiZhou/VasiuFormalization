import RequestProject.Vasiu.OriginalDivisorFiniteFlatCechCover
import RequestProject.Reuse.AnthropicKaehlerModule
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual finite-presentation affine atlas of the original family over an
arbitrary ring. These are original carrier section rings with the existing
structural R-algebra. No descended family or noetherian model is assumed. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- Exact existing scalar action: ΓSpec is transported by its native iso,
not identified definitionally with R. -/
theorem affineAtlas_sectionsAlgebra_map (U : A.carrier.Opens) :
    letI := A.hom.sectionsAlgebra U
    algebraMap R Γ(A.carrier,U) =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ A.hom.appLE ⊤ U (by simp)).hom := rfl

/-- Every genuine affine open of the original smooth family has a finitely
presented R-algebra of sections, including affine overlaps. -/
theorem affineAtlas_sections_finitePresentation (U : A.carrier.affineOpens) :
    letI := A.hom.sectionsAlgebra U.1
    Algebra.FinitePresentation R Γ(A.carrier,U.1) := by
  change (((Scheme.ΓSpecIso (.of R)).inv ≫ A.hom.appLE ⊤ U.1 (by simp)).hom).FinitePresentation
  exact (A.hom.finitePresentation_appLE (isAffineOpen_top (Spec (.of R))) U.2 (by simp)).comp
    (RingHom.FinitePresentation.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv))

/-- Original restrictions are genuine R-algebra maps for those exact scalar
actions. This retains the overlap morphisms for later finite-data descent. -/
def affineAtlasRestriction (U V : A.carrier.Opens) (hVU : V ≤ U) :
    letI := A.hom.sectionsAlgebra U
    letI := A.hom.sectionsAlgebra V
    Γ(A.carrier,U) →ₐ[R] Γ(A.carrier,V) := by
  letI := A.hom.sectionsAlgebra U
  letI := A.hom.sectionsAlgebra V
  refine
    { (A.carrier.presheaf.map (homOfLE hVU).op).hom with
      commutes' := ?_ }
  intro r
  have hn := (A.hom.constToPresheaf.naturality (homOfLE hVU).op).symm
  simp only [Functor.const_obj_map,Category.id_comp] at hn
  exact ConcreteCategory.congr_hom hn r

/-- A finite actual affine cover, with affine overlaps and finite presentation
of ALL these section rings over the original R. Finite means finite indexing
here, not finite R-module; smooth chart rings need not be finite modules. -/
theorem exists_finitePresentation_affine_atlas [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) ∧
      (∀ i,
        letI := A.hom.sectionsAlgebra (U i).1
        Algebra.FinitePresentation R Γ(A.carrier,(U i).1)) ∧
      (∀ i j,
        letI := A.hom.sectionsAlgebra ((U i).1 ⊓ (U j).1)
        Algebra.FinitePresentation R Γ(A.carrier,(U i).1 ⊓ (U j).1)) := by
  obtain ⟨s,U,η,hcover,hη,haff,hflat⟩ :=
    A.exists_identityDivisor_finite_affine_framed_cover 0
  exact ⟨s,U,hcover,haff,
    fun i => A.affineAtlas_sections_finitePresentation (U i),
    fun i j => A.affineAtlas_sections_finitePresentation ⟨_,haff i j⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_sections_finitePresentation
#print axioms VasiuICM.AbelianSchemeCore.affineAtlasRestriction
#print axioms VasiuICM.AbelianSchemeCore.exists_finitePresentation_affine_atlas
