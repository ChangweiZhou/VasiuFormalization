import RequestProject.Vasiu.OriginalDivisorLocalTrivialization
import Mathlib.AlgebraicGeometry.Noetherian

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!  Actual original positive-divisor pushforward has
local free rank n+1 over ANY locally noetherian base, by spectral affine charts. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_positive_local_basis_of_locallyNoetherian
    (s : S) (n : ℕ) :
    ∃ W : S.Opens, IsAffineOpen W ∧ s ∈ W ∧
      Nonempty (Module.Basis (Fin (n+1)) Γ(S,W)
        Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),W)) := by
  classical
  obtain ⟨U,hU,hs,hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show s ∈ (⊤ : S.Opens) from trivial)
  let k := hU.fromSpec
  let B := A.baseChange k
  letI : IsNoetherianRing Γ(S,U) := IsLocallyNoetherian.component_noetherian ⟨U,hU⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom k inferInstance
  have hsrange : s ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hs
  obtain ⟨x,hx⟩ := hsrange
  obtain ⟨W,hW,hxW,⟨b⟩⟩ := B.exists_identityDivisor_positive_original_local_basis x n
  let F := (pushforward A.hom).obj (A.identityDivisorModule (n+1))
  let G := (pushforward B.hom).obj (B.identityDivisorModule (n+1))
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso k (n+1)
  let E : F.restrict k ≅ G :=
    openPushforwardPullbackIso A.hom B.hom (pullback.fst A.hom k) k
      (IsPullback.of_hasPullback A.hom k).flip (A.identityDivisorModule (n+1)) ≪≫
      (pushforward B.hom).mapIso J
  refine ⟨k ''ᵁ W,?_,?_,⟨restrictionImageBasis k F G E W b⟩⟩
  · exact (k.isAffineOpen_iff_of_isOpenImmersion).mpr hW
  · exact ⟨x,hxW,hx⟩

/-- Explicit finite-free sheaf trivialization, rather than an unimplemented
local-freeness predicate. The finite index has exactly n+1 elements. -/
theorem exists_identityDivisor_positive_local_trivialization_of_locallyNoetherian
    (s : S) (n : ℕ) :
    ∃ W : S.Opens, IsAffineOpen W ∧ s ∈ W ∧
      Nonempty ((((pushforward A.hom).obj (A.identityDivisorModule (n+1))).restrict W.ι) ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin (n+1)))) := by
  obtain ⟨W,hW,hs,⟨b⟩⟩ := A.exists_identityDivisor_positive_local_basis_of_locallyNoetherian s n
  let F := (pushforward A.hom).obj (A.identityDivisorModule (n+1))
  letI : F.IsQuasicoherent := A.identityDivisor_pushforward_isQuasicoherent (n+1)
  exact ⟨W,hW,hs,⟨affineChartBasisIsoFree F hW (b.reindex Equiv.ulift.symm)⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_local_basis_of_locallyNoetherian
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_local_trivialization_of_locallyNoetherian
