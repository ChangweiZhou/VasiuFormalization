import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas
import RequestProject.Vasiu.FinitePresentationFamilyNoetherianModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! ONE common finitely generated integer coefficient ring for the actual
original affine atlas and every pair overlap. Only algebra models are asserted;
restriction maps, cocycles, and a descended scheme remain separate obligations. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- Actual opens in the finite atlas family, not independent model opens. -/
def affineAtlasChartOrOverlap {s : Finset A.carrier} (U : s → A.carrier.affineOpens) :
    s ⊕ (s × s) → A.carrier.Opens :=
  Sum.elim (fun i => (U i).1) (fun ij => (U ij.1).1 ⊓ (U ij.2).1)

/-- A single explicit quotient model; packaging keeps actual atlas declarations small. -/
def HasPolynomialNoetherianModel (R0 : Subalgebra ℤ R)
    (B : Type u) [CommRing B] [Algebra R B] : Prop :=
  ∃ (n m : ℕ) (p0 : Fin m → MvPolynomial (Fin n) R0),
    Algebra.FinitePresentation R0
      (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ∧
    Nonempty (R ⊗[R0] (MvPolynomial (Fin n) R0 ⧸ Ideal.span (Set.range p0)) ≃ₐ[R] B)

/-- Every chart and pair overlap uses the SAME coefficient subalgebra. -/
def AffineAtlasHasCommonNoetherianModels {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens) (R0 : Subalgebra ℤ R) : Prop :=
  ∀ i : s ⊕ (s × s),
    let V := A.affineAtlasChartOrOverlap U i
    letI := A.hom.sectionsAlgebra V
    HasPolynomialNoetherianModel R0 Γ(A.carrier,V)

/-- Exact structural algebra, exposed separately to avoid dependent-instance search. -/
def affineAtlasFamilyAlgebra {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens) (i : s ⊕ (s × s)) :
    Algebra R Γ(A.carrier,A.affineAtlasChartOrOverlap U i) :=
  A.hom.sectionsAlgebra (A.affineAtlasChartOrOverlap U i)

theorem affineAtlasFamily_finitePresentation {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (i : s ⊕ (s × s)) :
    letI := A.affineAtlasFamilyAlgebra U i
    Algebra.FinitePresentation R Γ(A.carrier,A.affineAtlasChartOrOverlap U i) := by
  rcases i with i | ⟨i,j⟩
  · exact A.affineAtlas_sections_finitePresentation (U i)
  · exact A.affineAtlas_sections_finitePresentation ⟨_,haff i j⟩

/-- Given the actual finite atlas, construct its common coefficient ring. -/
theorem affineAtlas_common_noetherian_algebra_models
    (s : Finset A.carrier) (U : s → A.carrier.affineOpens)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) :
    ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
      A.AffineAtlasHasCommonNoetherianModels (s := s) U R0 := by
  classical
  have hmodels := @exists_finitePresentation_family_common_noetherian_model
    R inferInstance (s ⊕ (s × s)) inferInstance
    (fun i => Γ(A.carrier,A.affineAtlasChartOrOverlap U i))
    (fun i => inferInstance)
    (fun i => A.affineAtlasFamilyAlgebra U i)
    (fun i => A.affineAtlasFamily_finitePresentation U haff i)
  obtain ⟨R0,hR0,hnoeth,hmodels⟩ := hmodels
  refine ⟨R0,hR0,hnoeth,?_⟩
  intro i
  exact hmodels i

theorem exists_affineAtlas_common_noetherian_algebra_models
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) ∧
      ∃ R0 : Subalgebra ℤ R, R0.FG ∧ IsNoetherianRing R0 ∧
        A.AffineAtlasHasCommonNoetherianModels (s := s) U R0 := by
  classical
  obtain ⟨s,U,hcover,haff,hfpU,hfpUV⟩ := A.exists_finitePresentation_affine_atlas
  obtain ⟨R0,hR0,hnoeth,hmodels⟩ := A.affineAtlas_common_noetherian_algebra_models s U haff
  exact ⟨s,U,hcover,haff,R0,hR0,hnoeth,hmodels⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.affineAtlas_common_noetherian_algebra_models
#print axioms VasiuICM.AbelianSchemeCore.exists_affineAtlas_common_noetherian_algebra_models
