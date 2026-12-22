import RequestProject.Vasiu.OriginalAffinePointedCubicFromScalarBaseChange
import RequestProject.Vasiu.OriginalLocallyNoetherianDirectPointedCubicModel
import RequestProject.Vasiu.OriginalPointedEllipticCubicModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! CONDITIONAL global assembly: affine cubic scalar base change remains
an explicit premise. No source noetherianity is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}}
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- An actual open neighborhood through every base point carries the original
iterated base-changed family with an actual cubic model over that neighborhood. -/
theorem exists_iterated_local_pointed_cubic_of_scalar_baseChange
    (hBC : ∀ {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
      (C : AbelianSchemeCore S) (g : T ⟶ S),
      HasPointedHomogeneousFilteredCubicModel C →
      HasPointedHomogeneousFilteredCubicModel (C.baseChange g)) (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedHomogeneousFilteredCubicModel
          ((A.baseChange U.2.fromSpec).baseChange V.1.ι) := by
  classical
  obtain ⟨U,hU,hs,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ (⊤ : S.Opens) from trivial)
  let k := hU.fromSpec
  let B := A.baseChange k
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom k inferInstance
  have hsrange : s ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hs
  obtain ⟨x,hx⟩ := hsrange
  obtain ⟨V,hxV,hmodel⟩ := exists_original_affine_local_pointed_cubic_of_scalar_baseChange hBC B x
  refine ⟨⟨U,hU⟩,V,?_,inferInstance, ?_⟩
  · refine ⟨⟨x,hxV⟩,?_⟩
    change hU.fromSpec x = s
    exact hx
  · exact hmodel

/-- Conditional direct original elliptic model; the sole unresolved producer
is still the explicit affine scalar-base-change premise. -/
theorem exists_local_pointed_elliptic_model_of_scalar_baseChange
    (hBC : ∀ {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
      (C : AbelianSchemeCore S) (g : T ⟶ S),
      HasPointedHomogeneousFilteredCubicModel C →
      HasPointedHomogeneousFilteredCubicModel (C.baseChange g)) (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedEllipticCubicModel (A.baseChange (V.1.ι ≫ U.2.fromSpec)) := by
  obtain ⟨U,V,hs,hopen,hmodel⟩ :=
    A.exists_iterated_local_pointed_cubic_of_scalar_baseChange hBC s
  refine ⟨U,V,hs,hopen,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  let k := V.1.ι ≫ U.2.fromSpec
  let B := A.baseChange k
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom k inferInstance
  exact B.pointedEllipticCubicModel_of_pointed_model
    (A.pointedHomogeneousFilteredCubicModel_of_iterated U.2.fromSpec V.1.ι hmodel)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_iterated_local_pointed_cubic_of_scalar_baseChange

#print axioms VasiuICM.AbelianSchemeCore.exists_local_pointed_elliptic_model_of_scalar_baseChange
