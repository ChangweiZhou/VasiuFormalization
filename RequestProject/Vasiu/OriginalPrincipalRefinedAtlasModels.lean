import RequestProject.Vasiu.OriginalFiniteAffineFamilyNoetherianModels
import RequestProject.Vasiu.OriginalFinitePrincipalOverlap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! A finite actual principal refinement of the original affine atlas,
with ONE common coefficient ring for all charts, pair overlaps, and pieces.
No descent of restrictions, localization isomorphisms, or cocycles is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

/-- Finite common principal pieces with both actual restriction-localization structures. -/
structure AffinePrincipalOverlapData {X : Scheme.{u}} (U V : X.affineOpens) where
  points : Finset ↥(U.1 ⊓ V.1)
  left : points → Γ(X,U.1)
  right : points → Γ(X,V.1)
  sameOpen : ∀ i, X.basicOpen (left i) = X.basicOpen (right i)
  cover : (⨆ i, X.basicOpen (left i)) = U.1 ⊓ V.1
  localizationLeft : ∀ i,
    letI := (X.presheaf.map (homOfLE (X.basicOpen_le (left i))).op).hom.toAlgebra
    IsLocalization.Away (left i) Γ(X,X.basicOpen (left i))
  localizationRight : ∀ i,
    letI := (X.presheaf.map
      (homOfLE ((sameOpen i).le.trans (X.basicOpen_le (right i)))).op).hom.toAlgebra
    IsLocalization.Away (right i) Γ(X,X.basicOpen (left i))

theorem nonempty_affinePrincipalOverlapData {X : Scheme.{u}} (U V : X.affineOpens)
    (hUV : IsAffineOpen (U.1 ⊓ V.1)) : Nonempty (AffinePrincipalOverlapData U V) := by
  obtain ⟨s,f,g,heq,hcover,hleft,hright⟩ := exists_finite_common_principal_overlap U V hUV
  exact ⟨⟨s,f,g,heq,hcover,hleft,hright⟩⟩

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

/-- Indices retain original charts, complete pair overlaps, and every chosen principal piece. -/
abbrev PrincipalRefinedAtlasIndex {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) :=
  s ⊕ ((s × s) ⊕ (Σ ij : s × s, (D ij).points))

def principalRefinedAtlasFamily {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) :
    A.PrincipalRefinedAtlasIndex U D → A.carrier.affineOpens :=
  Sum.elim U (Sum.elim
    (fun ij => ⟨(U ij.1).1 ⊓ (U ij.2).1,A.identityDivisor_affine_intersection (U ij.1) (U ij.2)⟩)
    (fun z => ⟨A.carrier.basicOpen ((D z.1).left z.2),
      (U z.1.1).2.basicOpen ((D z.1).left z.2)⟩))

def PrincipalRefinedAtlasHasCommonModels {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
    (R0 : Subalgebra ℤ R) : Prop :=
  A.FiniteAffineFamilyHasCommonNoetherianModels (A.principalRefinedAtlasFamily U D) R0

/-- Given an actual finite atlas, include all finitely many common principal
pieces in the SAME coefficient model family; the data retains both localization maps. -/
theorem principalRefinedAtlas_common_models
    (s : Finset A.carrier) (U : s → A.carrier.affineOpens) :
    ∃ (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
      (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
      A.PrincipalRefinedAtlasHasCommonModels U D R0 := by
  classical
  let D (ij : s × s) : AffinePrincipalOverlapData (U ij.1) (U ij.2) :=
    Classical.choice (nonempty_affinePrincipalOverlapData (U ij.1) (U ij.2)
      (A.identityDivisor_affine_intersection (U ij.1) (U ij.2)))
  obtain ⟨R0,hfg,hn,hm⟩ :=
    A.finiteAffineFamily_common_noetherian_models (A.principalRefinedAtlasFamily U D)
  exact ⟨D,R0,hfg,hn,hm⟩

def HasPrincipalRefinedAtlasCommonModels : Prop :=
  ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
    (⨆ i, (U i).1) = ⊤ ∧
    ∃ (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
      (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
      A.PrincipalRefinedAtlasHasCommonModels U D R0

theorem exists_principalRefinedAtlas_common_models [SmoothOfRelativeDimension 1 A.hom] :
    A.HasPrincipalRefinedAtlasCommonModels := by
  obtain ⟨s,U,hcover,haff,hfp,hfpUV⟩ := A.exists_finitePresentation_affine_atlas
  obtain ⟨D,R0,hfg,hn,hm⟩ := A.principalRefinedAtlas_common_models s U
  exact ⟨s,U,hcover,D,R0,hfg,hn,hm⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.nonempty_affinePrincipalOverlapData
#print axioms VasiuICM.AbelianSchemeCore.principalRefinedAtlas_common_models
#print axioms VasiuICM.AbelianSchemeCore.exists_principalRefinedAtlas_common_models
