import RequestProject.Vasiu.OriginalFinitePresentationAffineAtlas

/-! A finite actual affine atlas for any abelian scheme over an affine base,
without a relative-dimension-one or identity-divisor framing assumption.
Charts, overlaps and triple overlaps retain their original sections algebra. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_arbitraryDimension_finitePresentation_affine_atlas :
    ∃ (𝒰 : Scheme.OpenCover.{u,u} A.carrier) (U : 𝒰.I₀ → A.carrier.affineOpens),
      Finite 𝒰.I₀ ∧
      (∀ i, (U i).1 = (𝒰.f i).opensRange) ∧
      (⨆ i, (U i).1) = ⊤ ∧
      (∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1)) ∧
      (∀ i j k, IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1)) ∧
      (∀ i,
        letI := A.hom.sectionsAlgebra (U i).1
        Algebra.FinitePresentation R Γ(A.carrier,(U i).1)) ∧
      (∀ i j,
        letI := A.hom.sectionsAlgebra ((U i).1 ⊓ (U j).1)
        Algebra.FinitePresentation R Γ(A.carrier,(U i).1 ⊓ (U j).1)) ∧
      (∀ i j k,
        letI := A.hom.sectionsAlgebra (((U i).1 ⊓ (U j).1) ⊓ (U k).1)
        Algebra.FinitePresentation R Γ(A.carrier,((U i).1 ⊓ (U j).1) ⊓ (U k).1)) := by
  classical
  letI : CompactSpace A.carrier := QuasiCompact.compactSpace_of_compactSpace A.hom
  let 𝒰 := A.carrier.affineCover.finiteSubcover
  let U : 𝒰.I₀ → A.carrier.affineOpens := fun i =>
    ⟨(𝒰.f i).opensRange,isAffineOpen_opensRange (𝒰.f i)⟩
  have hpair (i j : 𝒰.I₀) : IsAffineOpen ((U i).1 ⊓ (U j).1) :=
    A.identityDivisor_affine_intersection (U i) (U j)
  have htriple (i j k : 𝒰.I₀) : IsAffineOpen (((U i).1 ⊓ (U j).1) ⊓ (U k).1) :=
    A.identityDivisor_affine_intersection ⟨_,hpair i j⟩ (U k)
  refine ⟨𝒰,U,inferInstance,fun _ => rfl,𝒰.iSup_opensRange,hpair,htriple,?_,?_,?_⟩
  · intro i
    exact A.affineAtlas_sections_finitePresentation (U i)
  · intro i j
    exact A.affineAtlas_sections_finitePresentation ⟨_,hpair i j⟩
  · intro i j k
    exact A.affineAtlas_sections_finitePresentation ⟨_,htriple i j k⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_arbitraryDimension_finitePresentation_affine_atlas
