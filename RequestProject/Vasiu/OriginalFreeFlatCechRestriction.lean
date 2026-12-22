import RequestProject.Vasiu.FramedCechFlatBaseChange
import RequestProject.Vasiu.OriginalDivisorLocalTrivialization

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!  Restrict actual flat-Cech data to a produced free
pushforward chart, keeping the actual base-changed family explicit. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identityDivisor_free_flatCech_restriction (n k : ℕ)
    [Module.Finite Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)]
    [Module.Projective Γ(S,⊤) Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤)]
    (s : S) (hrank : Module.rankAtStalk
      Γ((pushforward A.hom).obj (A.identityDivisorModule n),⊤) (S.toSpecΓ.base s) = k)
    {ι : Type u} [Fintype ι] (U : ι → A.carrier.affineOpens)
    (hcover : (⨆ i, (U i).1) = ⊤)
    (η : ∀ i, Γ(A.identityDivisorModule n,(U i).1))
    (hη : ∀ i, IsFrameOn (η i) (U i).1)
    [Module.Flat Γ(S,⊤) (C1 A.hom (A.identityDivisorModule n) (fun i => (U i).1))]
    [Module.Flat Γ(S,⊤) (firstCokernel A.hom (A.identityDivisorModule n) (fun i => (U i).1))] :
    ∃ W : S.affineOpens, s ∈ W.1 ∧
      let B := A.baseChange W.1.ι
      ∃ (V : ι → B.carrier.affineOpens)
        (ξ : ∀ i, Γ(B.identityDivisorModule n,(V i).1)),
        (⨆ i, (V i).1) = ⊤ ∧ (∀ i, IsFrameOn (ξ i) (V i).1) ∧
        Module.Flat Γ(W.1,⊤) (C1 B.hom (B.identityDivisorModule n) (fun i => (V i).1)) ∧
        Module.Flat Γ(W.1,⊤) (firstCokernel B.hom (B.identityDivisorModule n) (fun i => (V i).1)) ∧
        Nonempty ((pushforward B.hom).obj (B.identityDivisorModule n) ≅
          SheafOfModules.free (R := W.1.toScheme.ringCatSheaf) (ULift.{u} (Fin k))) := by
  classical
  obtain ⟨r,hs,⟨b⟩⟩ := A.exists_identityDivisor_basicOpen_basis_of_native_rank n k s hrank
  let W : S.affineOpens := ⟨S.basicOpen r,(isAffineOpen_top S).basicOpen r⟩
  let B := A.baseChange W.1.ι
  let f := CategoryTheory.Limits.pullback.fst A.hom W.1.ι
  letI : IsAffine W.1.toScheme := W.2
  letI : IsAffineHom W.1.ι := inferInstance
  letI : IsAffineHom f := MorphismProperty.pullback_fst A.hom W.1.ι inferInstance
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso W.1.ι n
  let V : ι → B.carrier.affineOpens := fun i => ⟨f ⁻¹ᵁ (U i).1,(U i).2.preimage f⟩
  let ξ : ∀ i, Γ(B.identityDivisorModule n,(V i).1) := fun i =>
    Hom.app J.hom (V i).1 (pullbackLocalSection f (η i))
  have hξ (i : ι) : IsFrameOn (ξ i) (V i).1 :=
    ((hη i).pullbackLocalSection f).map_iso J
  have hf := A.identityDivisor_C1_firstCokernel_flat_baseChange W.1.ι n U η hη
  let F := (pushforward A.hom).obj (A.identityDivisorModule n)
  let G := (pushforward B.hom).obj (B.identityDivisorModule n)
  letI : F.IsQuasicoherent := A.identityDivisor_pushforward_isQuasicoherent n
  let e : F.restrict W.1.ι ≅ G :=
    openPushforwardPullbackIso A.hom B.hom f W.1.ι
      (IsPullback.of_hasPullback A.hom W.1.ι).flip (A.identityDivisorModule n) ≪≫
      (pushforward B.hom).mapIso J
  let eFree := affineChartBasisIsoFree F W.2 (b.reindex Equiv.ulift.symm)
  exact ⟨W,hs,V,ξ,f.iSup_preimage_eq_top hcover,hξ,hf.1,hf.2,⟨e.symm ≪≫ eFree⟩⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_free_flatCech_restriction
