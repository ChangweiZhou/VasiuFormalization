import RequestProject.Vasiu.OriginalNoetherianPointedAbelianSchemeModel
import RequestProject.Vasiu.OriginalNoetherianBaseChangeLocalTrivialization
import RequestProject.Vasiu.PointedIsoIdentityDivisorPushforward

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original positive identity-divisor pushforward is locally free of the
expected rank over an ARBITRARY affine base ring. The noetherian model,
pointed comparison, divisor transport and free trivialization are all produced.
No noetherianity, flatness or reducedness of the original ring is assumed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

theorem exists_identityDivisor_positive_original_local_trivialization_arbitrary_ring
    {R : Type u} [CommRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (.of R)) (n : ℕ) :
    ∃ W : (Spec (.of R)).Opens, s ∈ W ∧
      Nonempty ((((pushforward A.hom).obj (A.identityDivisorModule (n+1))).restrict W.ι) ≅
        SheafOfModules.free (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin (n+1)))) := by
  obtain ⟨B,hBR,hBN,A0,hsm,e,he,hpoint⟩ :=
    A.exists_noetherian_pointed_abelianScheme_relativeOne_model
  letI := hBR
  letI := hBN
  letI := hsm
  let q := Spec.map (CommRingCat.ofHom (algebraMap B R))
  let C := A0.baseChange q
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 C.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A0.hom q)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A0.hom q inferInstance
  have hover : e.hom ≫ A.hom = C.hom := by
    rw [← he]
    exact e.hom_inv_id_assoc _
  have hone : C.one = (pullback.lift (q ≫ A0.one) (𝟙 _)
      (by simp [Category.assoc,A0.one_hom] <;> exact Category.comp_id _)) := by
    apply pullback.hom_ext
    · exact (A0.baseChange_one_comp_fst q).trans (pullback.lift_fst _ _ _).symm
    · exact (A0.baseChange_one_comp_snd q).trans (pullback.lift_snd _ _ _).symm
  have hp : C.one ≫ e.hom = A.one := by
    rw [hone]
    exact hpoint
  obtain ⟨J⟩ := A.exists_identityDivisor_pointedIso_pushforward_iso C e hover hp (n+1)
  obtain ⟨W,hs,⟨eW⟩⟩ :=
    A0.exists_identityDivisor_positive_baseChange_local_trivialization q s n
  exact ⟨W,hs,⟨(restrictFunctor W.ι).mapIso J ≪≫ eW⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_positive_original_local_trivialization_arbitrary_ring
