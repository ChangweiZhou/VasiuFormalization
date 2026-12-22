import RequestProject.Vasiu.LocalizedPositiveFiniteProjectiveRank
import RequestProject.Vasiu.OriginalDivisorBasicOpenBasis
import RequestProject.Vasiu.OriginalDivisorOpenSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Rank-exact local bases of ORIGINAL pushforward
sections, with the open restriction coefficient isomorphism kept explicit. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
open Scheme.Modules

/-- Transfer an actual section basis through native restriction on any open,
not merely top. The final basis uses the ORIGINAL coefficient action. -/
def restrictionImageBasis {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j]
    (F : Y.Modules) (G : X.Modules) (E : F.restrict j ≅ G)
    (W : X.Opens) {ι : Type v} (b : Module.Basis ι Γ(X,W) Γ(G,W)) :
    Module.Basis ι Γ(Y,j ''ᵁ W) Γ(F,j ''ᵁ W) := by
  let ρ := (j.appIso W).symm.commRingCatIsoToRingEquiv
  letI : Module Γ(X,W) Γ(F,j ''ᵁ W) := Module.compHom _ ρ.toRingHom
  let e : Γ(G,W) ≃ₗ[Γ(X,W)] Γ(F,j ''ᵁ W) :=
    { toFun := fun x => (F.restrictAppIso j W).hom (Hom.app E.inv W x)
      invFun := fun x => Hom.app E.hom W ((F.restrictAppIso j W).inv x)
      left_inv := fun x => by
        dsimp only
        rw [Iso.hom_inv_id_apply]
        exact AnthropicModuleFramePullback.iso_inv_hom_app_apply E.symm W x
      right_inv := fun x => by
        dsimp only
        rw [AnthropicModuleFramePullback.iso_inv_hom_app_apply, Iso.inv_hom_id_apply]
      map_add' := fun x y => by simp only [map_add]
      map_smul' := fun r x => by
        rw [Hom.app_smul,smul_restrictAppIso_hom_apply]
        rfl }
  exact (b.map e).mapCoeffs ρ (by
    intro r x
    rfl)

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_positive_original_local_basis
    (s : Spec (.of R)) (n : ℕ) :
    ∃ W : (Spec (.of R)).Opens, IsAffineOpen W ∧ s ∈ W ∧
      Nonempty (Module.Basis (Fin (n+1)) Γ(Spec (.of R),W)
        Γ((pushforward A.hom).obj (A.identityDivisorModule (n+1)),W)) := by
  classical
  obtain ⟨V,hs,hall⟩ := A.exists_localized_positive_nativeTop_finite_projective_rank s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  obtain ⟨hfin,hfp,hproj,hrank⟩ := hall n
  letI := hfin
  letI := hproj
  let sv : V.1.toScheme := ⟨s,hs⟩
  obtain ⟨r,hr,⟨b⟩⟩ := B.exists_identityDivisor_basicOpen_basis_of_native_rank
    (n+1) (n+1) sv (hrank _)
  let W := V.1.toScheme.basicOpen r
  let F := (pushforward A.hom).obj (A.identityDivisorModule (n+1))
  let G := (pushforward B.hom).obj (B.identityDivisorModule (n+1))
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso V.1.ι (n+1)
  let E : F.restrict V.1.ι ≅ G :=
    openPushforwardPullbackIso A.hom B.hom
      (CategoryTheory.Limits.pullback.fst A.hom V.1.ι) V.1.ι
      (IsPullback.of_hasPullback A.hom V.1.ι).flip (A.identityDivisorModule (n+1)) ≪≫
      (pushforward B.hom).mapIso J
  refine ⟨V.1.ι ''ᵁ W,?_,?_,⟨restrictionImageBasis V.1.ι F G E W b⟩⟩
  · exact (V.1.ι.isAffineOpen_iff_of_isOpenImmersion).mpr
      ((isAffineOpen_top V.1.toScheme).basicOpen r)
  · exact ⟨sv,hr,rfl⟩

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.restrictionImageBasis
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_original_local_basis
