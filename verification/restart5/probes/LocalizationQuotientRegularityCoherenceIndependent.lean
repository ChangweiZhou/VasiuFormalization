import RequestProject.Reuse.LocalizationQuotientRegularityCoherence
example (A : Type*) [CommRing A]
    (S : Submonoid A) [OreLocalization.OreSet S] (x y : OreLocalization S A) :
    (letI : CommRing (OreLocalization S A) := OreLocalization.instCommRing (R := A) (S := S)
     letI : AddCommGroup (OreLocalization S A) := OreLocalization.instAddCommGroup (R := A) (X := A) (S := S)
     letI : Module (OreLocalization S A) (OreLocalization S A) := OreLocalization.instModule (R := A) (X := A) (S := S)
     IsSMulRegular (QuotSMulTop x (OreLocalization S A)) y) ↔
    (letI : CommRing (OreLocalization S A) := OreLocalization.instCommRing (R := A) (S := S)
     letI : AddCommGroup (OreLocalization S A) := (OreLocalization.instRing (R := A) (S := S)).toAddCommGroup
     letI : Module (OreLocalization S A) (OreLocalization S A) := @Semiring.toModule (OreLocalization S A) (OreLocalization.instSemiring (R := A) (S := S))
     IsSMulRegular (QuotSMulTop x (OreLocalization S A)) y) :=
  VasiuICM.localization_quotientRegularity_coherence A S x y
#print axioms VasiuICM.localization_quotientRegularity_coherence
