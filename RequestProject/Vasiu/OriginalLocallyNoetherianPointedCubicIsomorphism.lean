import RequestProject.Vasiu.LocalizedPointedCubicModelPayload
import Mathlib.AlgebraicGeometry.Noetherian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual cubic models near points of a locally noetherian base. The family is
explicitly the iterated base change through a spectral affine chart; no
identification with the pullback along the composite is implicit. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsLocallyNoetherian S]
  (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

/-- An actual open neighborhood through every base point carries the original
iterated base-changed family with an actual cubic model over that neighborhood. -/
theorem exists_iterated_local_pointed_cubic_isomorphism_of_locallyNoetherian (s : S) :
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
  letI : IsNoetherianRing Γ(S,U) :=
    IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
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
  obtain ⟨V,hxV,hmodel⟩ := B.exists_localized_pointed_cubic_model_payload x
  refine ⟨⟨U,hU⟩,V,?_,inferInstance, ?_⟩
  · refine ⟨⟨x,hxV⟩,?_⟩
    change hU.fromSpec x = s
    exact hx
  · exact hmodel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_iterated_local_pointed_cubic_isomorphism_of_locallyNoetherian
