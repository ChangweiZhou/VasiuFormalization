import RequestProject.Vasiu.OriginalArbitraryAffineLocalTrivialization
import RequestProject.Vasiu.FiniteFreeTrivializationOpenImage

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual positive identity-divisor pushforward has local free rank n+1
on ANY base scheme, by the original spectral affine charts and exact open
pushforward/divisor comparison. No noetherian source hypothesis remains. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

theorem exists_identityDivisor_positive_local_trivialization_arbitrary_scheme
    {S : Scheme.{u}} (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]
    (s : S) (n : ℕ) :
    ∃ W : S.Opens, s ∈ W ∧
      Nonempty ((((pushforward A.hom).obj (A.identityDivisorModule (n+1))).restrict W.ι) ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin (n+1)))) := by
  classical
  obtain ⟨U,hU,hs,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ (⊤ : S.Opens) from trivial)
  let k := hU.fromSpec
  let B := A.baseChange k
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom k inferInstance
  have hsrange : s ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hs
  obtain ⟨x,hx⟩ := hsrange
  obtain ⟨W,hxW,⟨eW⟩⟩ :=
    B.exists_identityDivisor_positive_original_local_trivialization_arbitrary_ring x n
  let F := (pushforward A.hom).obj (A.identityDivisorModule (n+1))
  let G := (pushforward B.hom).obj (B.identityDivisorModule (n+1))
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso k (n+1)
  let E : F.restrict k ≅ G :=
    openPushforwardPullbackIso A.hom B.hom (pullback.fst A.hom k) k
      (IsPullback.of_hasPullback A.hom k).flip (A.identityDivisorModule (n+1)) ≪≫
      (pushforward B.hom).mapIso J
  exact ⟨k ''ᵁ W,⟨x,hxW,hx⟩,
    ⟨restrictionImageTrivialization k F G E W _ eW⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_local_trivialization_arbitrary_scheme
