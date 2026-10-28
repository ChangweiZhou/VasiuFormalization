import RequestProject.Vasiu.OriginalMixedRestrictionModelProducer
import RequestProject.Vasiu.OriginalTripleRefinedAtlasModels

/-! Genuine original finite atlas, pairs, principal overlap pieces, triples,
and standard-relative-one pieces share ONE coefficient-model restriction
functor. Cover/localization descent and actual scheme gluing remain separate. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {R : Type u} [CommRing R] (A : AbelianSchemeCore (Spec (.of R)))

theorem exists_tripleRefinedAtlas_mixed_restriction_models
    [SmoothOfRelativeDimension 1 A.hom] :
    ∃ (s : Finset A.carrier) (U : s → A.carrier.affineOpens),
      (⨆ i, (U i).1) = ⊤ ∧
      ∃ D : ∀ ij : s × s, AffinePrincipalOverlapData (U ij.1) (U ij.2),
        A.FiniteAffineFamilyHasMixedRelOneRestrictionModels
          (A.tripleRefinedAtlasFamily U D) := by
  classical
  obtain ⟨s,U,hcover,haff,hfp,hfpUV⟩ := A.exists_finitePresentation_affine_atlas
  let D (ij : s × s) : AffinePrincipalOverlapData (U ij.1) (U ij.2) :=
    Classical.choice (nonempty_affinePrincipalOverlapData (U ij.1) (U ij.2)
      (A.identityDivisor_affine_intersection (U ij.1) (U ij.2)))
  exact ⟨s,U,hcover,D,A.finiteAffineFamily_exists_mixed_relOne_restriction_models
    (A.tripleRefinedAtlasFamily U D)⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_tripleRefinedAtlas_mixed_restriction_models
