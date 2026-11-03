import RequestProject.Reuse.PrincipalNormalFrobeniusRelations
import RequestProject.Reuse.WittFinTwoDividedFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k
local instance wittNormalDomain : IsDomain S := wittFinTwo_isDomain p k
variable (L T : Type*) [AddCommGroup L]
  [Module (MvPowerSeries (Fin 2) (WittVector p k)) L]
  [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k)) T]
  [Module.Flat (MvPowerSeries (Fin 2) (WittVector p k)) T]

theorem wittPrincipalNormal_regular : IsSMulRegular T E :=
  Module.Flat.isSMulRegular_of_isRegular (IsRegular.of_ne_zero (wittFinTwoRelation_ne_zero p k))

def wittPrincipalNormalCoordinateEquiv :
    (L × T) ≃ₗ[S] LinearMap.range (principalNormalMap S L T E) :=
  principalNormalCoordinateEquiv S L T E (wittPrincipalNormal_regular p k T)

theorem wittPrincipalNormalDividedMap_ideal_smul
    (Ψ : (L × T) →ₛₗ[σ] (L × T)) (b : S) (z : L × T) :
    principalNormalDividedMap S L T E (wittPrincipalNormal_regular p k T) σ Ψ
      (principalNormalIdealSMul S L T E b z) =
      wittFinTwoDividedFrobenius p k
        (principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k) b) •
      principalNormalFrobenius S L T E σ Ψ z := by
  rw [wittFinTwoDividedFrobenius_coordinate]
  exact principalNormalDividedMap_ideal_smul S L T E
    (wittPrincipalNormal_regular p k T) σ Ψ b z

end VasiuICM
