import RequestProject.Reuse.LocalizationModuleCoherence
import RequestProject.Reuse.FlatRegularPair
noncomputable section
namespace VasiuICM

/-- Whole regularity proposition across the two existing canonical dictionary paths. -/
theorem localization_quotientRegularity_coherence (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] (x y : OreLocalization S A) :
    (letI : CommRing (OreLocalization S A) := OreLocalization.instCommRing (R := A) (S := S)
     letI : AddCommGroup (OreLocalization S A) := OreLocalization.instAddCommGroup (R := A) (X := A) (S := S)
     letI : Module (OreLocalization S A) (OreLocalization S A) := OreLocalization.instModule (R := A) (X := A) (S := S)
     IsSMulRegular (QuotSMulTop x (OreLocalization S A)) y) ↔
    (letI : CommRing (OreLocalization S A) := OreLocalization.instCommRing (R := A) (S := S)
     letI : AddCommGroup (OreLocalization S A) := (OreLocalization.instRing (R := A) (S := S)).toAddCommGroup
     letI : Module (OreLocalization S A) (OreLocalization S A) := @Semiring.toModule (OreLocalization S A) (OreLocalization.instSemiring (R := A) (S := S))
     IsSMulRegular (QuotSMulTop x (OreLocalization S A)) y) := by
  rfl
end VasiuICM
#print axioms VasiuICM.localization_quotientRegularity_coherence
