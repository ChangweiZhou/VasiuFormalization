import RequestProject.Vasiu.ActualCechH1Exact
import RequestProject.Vasiu.CechH1IsoTransport
import RequestProject.Vasiu.OriginalPositiveDivisorFieldCechH1
import RequestProject.Vasiu.OriginalIdentityDivisorPullbackIso

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-!  Exact original field-fibre Cech H1:
the sheaf is the actual pullback of the ORIGINAL positive identity divisor,
and the cover is the inverse image of the ORIGINAL requested source cover.
The original divisor comparison is produced, not assumed. Arbitrary fields
are allowed. No finite-complex or relative H1 finiteness conclusion. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open ArithCoh.Curves ArithCoh.SheafCoh
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]

theorem fieldFibre_identityDivisorPullback_cechH1Trivial
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) (n : ℕ)
    {ι : Type u} (W : ι → A.carrier.Opens) (hW : iSup W = ⊤) :
    let f := pullback.fst A.hom g
    CechH1Trivial
      (modAb ((Scheme.Modules.pullback f).obj (A.identityDivisorModule (n+1))))
      (fun i => f ⁻¹ᵁ W i) := by
  classical
  let f := pullback.fst A.hom g
  let B := A.baseChange g
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom g inferInstance
  obtain ⟨J,hJ⟩ := A.exists_identityDivisor_pullback_iso g (n+1)
  let e := (SheafOfModules.toSheaf.{u} B.carrier.ringCatSheaf).mapIso J
  apply cechH1Trivial_of_iso e (fun i => f ⁻¹ᵁ W i)
  exact B.identityDivisorModule_field_cechH1Trivial n (fun i => f ⁻¹ᵁ W i)
    (f.iSup_preimage_eq_top hW)

/-- The literal base-linear target Cech complex is exact at C1 on the
inverse-image source cover. This is not surjectivity onto all C1. -/
theorem fieldFibre_identityDivisorPullback_cech_exact
    {K : Type u} [Field K] (g : Spec (.of K) ⟶ S) (n : ℕ)
    {ι : Type u} (W : ι → A.carrier.Opens) (hW : iSup W = ⊤) :
    let f := pullback.fst A.hom g
    let q := pullback.snd A.hom g
    let P := (Scheme.Modules.pullback f).obj (A.identityDivisorModule (n+1))
    Function.Exact
      (ActualCech.differential q P (fun i => f ⁻¹ᵁ W i))
      (ActualCech.differentialOne q P (fun i => f ⁻¹ᵁ W i)) := by
  exact ActualCech.differential_exact_of_cechH1Trivial _ _ _
    (A.fieldFibre_identityDivisorPullback_cechH1Trivial g n W hW)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_identityDivisorPullback_cechH1Trivial

#print axioms VasiuICM.AbelianSchemeCore.fieldFibre_identityDivisorPullback_cech_exact
