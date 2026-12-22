import RequestProject.Reuse.WittPrincipalNormalFrobenius

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k
local instance wittNormalIdealDomain : IsDomain S := wittFinTwo_isDomain p k
variable (L T : Type*) [AddCommGroup L]
  [Module (MvPowerSeries (Fin 2) (WittVector p k)) L]
  [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k)) T]
  [Module.Flat (MvPowerSeries (Fin 2) (WittVector p k)) T]

def wittPrincipalNormalIdealAction (a : Ideal.span {E}) (z : L × T) :
    LinearMap.range (principalNormalMap S L T E) :=
  principalNormalIdealSMul S L T E
    ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm a) z

theorem wittPrincipalNormalIdealAction_val (a : Ideal.span {E}) (z : L × T) :
    (wittPrincipalNormalIdealAction p k L T a z : L × T) = (a:S) • z := by
  change (E * (principalIdealCoordinateEquiv S E
    (wittFinTwoRelation_ne_zero p k)).symm a) • z = (a:S) • z
  rw [mul_comm E, principalIdealCoordinateEquiv_symm_mul]

theorem wittPrincipalNormalDividedMap_ideal_action
    (Ψ : (L × T) →ₛₗ[σ] (L × T)) (a : Ideal.span {E}) (z : L × T) :
    principalNormalDividedMap S L T E (wittPrincipalNormal_regular p k T) σ Ψ
      (wittPrincipalNormalIdealAction p k L T a z) =
      wittFinTwoDividedFrobenius p k a • principalNormalFrobenius S L T E σ Ψ z := by
  have h := wittPrincipalNormalDividedMap_ideal_smul p k L T Ψ
    ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm a) z
  simpa only [LinearEquiv.apply_symm_apply] using! h

end VasiuICM
