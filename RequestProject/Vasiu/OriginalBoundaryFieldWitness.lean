import RequestProject.Vasiu.OriginalPrincipalPartsPullbackWitness
import RequestProject.Vasiu.LocalizedPrincipalPartsGenerator
import RequestProject.Vasiu.OriginalFieldBoundaryEndpoints

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Isolated actual geometric field witness. Matched
E/J and the nonvanishing proof are produced internally; the target witness
retains the literal pullbacks of THIS source overlap cocycle. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem PrincipalPartsCechWitness.exists_actual_field_boundary_witness
    (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
    (η : Γ(A.identityDivisorModule 1,O.1)) (hη : IsFrameOn η O.1)
    (z : Γ(A.identityPrincipalPartsModule 1,⊤))
    (hz : (A.identityPrincipalPartsModule 1).presheaf.map (homOfLE le_top).op z =
      Hom.app (A.identityPrincipalPartsProjection 1) O.1 η)
    {ι : Type u} (U : ι → A.carrier.Opens) (hcover : iSup U = ⊤)
    (w : A.PrincipalPartsCechWitness 1 ⊤ U (fun _ => le_top) z)
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) :
    let f := CategoryTheory.Limits.pullback.fst A.hom g
    let B := A.baseChange g
    let Vi := fun i => f ⁻¹ᵁ U i
    let N : B.carrier.Modules := SheafOfModules.unit B.carrier.ringCatSheaf
    ∃ (z' : Γ(B.identityPrincipalPartsModule 1,⊤))
      (w' : B.PrincipalPartsCechWitness 1 ⊤ Vi (fun _ => le_top) z'),
      (∀ i j, w'.overlap i j = (f.app (U i ⊓ U j)).hom (w.overlap i j)) ∧
      PrincipalPartsCechWitness.boundaryClass B w' ≠ 0 ∧
      LinearMap.ker (firstCokernelDifferential B.hom N Vi) ≤
        LinearMap.range (PrincipalPartsCechWitness.boundaryLine B w') := by
  classical
  dsimp only
  let f := CategoryTheory.Limits.pullback.fst A.hom g
  let B := A.baseChange g
  let Vi := fun i => f ⁻¹ᵁ U i
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  obtain ⟨E,J,hunit,hproj⟩ := A.exists_identityPrincipalParts_matched_pullback_iso g 1
  have hz' := A.global_principalPart_pullback_ne_zero_of_frame_readback O hpre η hη z hz
    g E J hproj
  obtain ⟨w',hlift,hover⟩ :=
    PrincipalPartsCechWitness.exists_matched_pullback A g 1 U z w E J hunit hproj
  have hcover' : iSup Vi = ⊤ := f.iSup_preimage_eq_top hcover
  exact ⟨_,w',hover,
    PrincipalPartsCechWitness.field_orderOne_boundaryClass_ne_zero B hcover' w' hz',
    PrincipalPartsCechWitness.field_orderOne_firstCokernel_kernel_le_line B hcover' w' hz'⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.exists_actual_field_boundary_witness
