import RequestProject.Vasiu.OriginalPrincipalRefinedAtlasModels
import RequestProject.Vasiu.OriginalTripleOverlapAlgebra

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Explicit finite triple labels added to the ACTUAL principal-refined atlas.
The old family did not contain these labels. One common coefficient model is
produced afresh for this enlarged family; no descended scheme is asserted. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

abbrev TripleRefinedAtlasIndex {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) :=
  A.PrincipalRefinedAtlasIndex U D ⊕ (s × s × s)

def tripleRefinedAtlasFamily {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) :
    A.TripleRefinedAtlasIndex U D → A.carrier.affineOpens :=
  Sum.elim (A.principalRefinedAtlasFamily U D) fun ijk =>
    let UV : A.carrier.affineOpens := ⟨(U ijk.1).1 ⊓ (U ijk.2.1).1,
      A.identityDivisor_affine_intersection (U ijk.1) (U ijk.2.1)⟩
    let UW : A.carrier.affineOpens := ⟨(U ijk.1).1 ⊓ (U ijk.2.2).1,
      A.identityDivisor_affine_intersection (U ijk.1) (U ijk.2.2)⟩
    ⟨UV.1 ⊓ UW.1,A.identityDivisor_affine_intersection UV UW⟩

@[simp] theorem tripleRefinedAtlasFamily_chart {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) (i : s) :
    A.tripleRefinedAtlasFamily U D (.inl (.inl i)) = U i := rfl

@[simp] theorem tripleRefinedAtlasFamily_pair {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) (i j : s) :
    (A.tripleRefinedAtlasFamily U D (.inl (.inr (.inl (i,j))))).1 =
      (U i).1 ⊓ (U j).1 := rfl

@[simp] theorem tripleRefinedAtlasFamily_triple {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2)) (i j k : s) :
    (A.tripleRefinedAtlasFamily U D (.inr (i,j,k))).1 =
      A.affineAtlasTripleOpen (U i).1 (U j).1 (U k).1 := rfl

/-- The principal-piece comparison arrows are genuine inclusions between
indices of this SAME family, not added later as independent modeled rings. -/
theorem tripleRefinedAtlasFamily_piece_le_pair {s : Finset A.carrier}
    (U : s → A.carrier.affineOpens)
    (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
    (ij : s × s) (a : (D ij).points) :
    (A.tripleRefinedAtlasFamily U D (.inl (.inr (.inr ⟨ij,a⟩)))).1 ≤
      (A.tripleRefinedAtlasFamily U D (.inl (.inr (.inl ij)))).1 :=
  le_inf (A.carrier.basicOpen_le ((D ij).left a))
    (((D ij).sameOpen a).le.trans (A.carrier.basicOpen_le ((D ij).right a)))

/-- A supplied actual finite chart family produces all principal certificates
and ONE common ring for charts, pairs, principal pieces, and ordered triples. -/
theorem tripleRefinedAtlas_common_models
    (s : Finset A.carrier) (U : s → A.carrier.affineOpens) :
    ∃ (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
      (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
      A.FiniteAffineFamilyHasCommonNoetherianModels (A.tripleRefinedAtlasFamily U D) R0 := by
  classical
  let D (ij : s × s) : AffinePrincipalOverlapData (U ij.1) (U ij.2) :=
    Classical.choice (nonempty_affinePrincipalOverlapData (U ij.1) (U ij.2)
      (A.identityDivisor_affine_intersection (U ij.1) (U ij.2)))
  obtain ⟨R0,hfg,hn,hm⟩ :=
    A.finiteAffineFamily_common_noetherian_models (A.tripleRefinedAtlasFamily U D)
  exact ⟨D,R0,hfg,hn,hm⟩

theorem exists_tripleRefinedAtlas_common_models [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      ∃ (D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2))
        (R0 : Subalgebra ℤ R), R0.FG ∧ IsNoetherianRing R0 ∧
        A.FiniteAffineFamilyHasCommonNoetherianModels (A.tripleRefinedAtlasFamily U D) R0 := by
  obtain ⟨s,U,hcover,haff,hfp,hfpUV⟩ := A.exists_finitePresentation_affine_atlas
  obtain ⟨D,R0,hfg,hn,hm⟩ := A.tripleRefinedAtlas_common_models s U
  exact ⟨s,U,hcover,D,R0,hfg,hn,hm⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_tripleRefinedAtlas_common_models
