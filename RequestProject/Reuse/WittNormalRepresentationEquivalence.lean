import RequestProject.Reuse.NormalRepresentationEquivalence
import RequestProject.Reuse.WittPrincipalNormalIdealAction
import RequestProject.Reuse.PrincipalNormalQuotientBasis
import Mathlib.LinearAlgebra.Basis.Prod

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
local notation "S" => MvPowerSeries (Fin 2) (WittVector p k)
local notation "E" => ((p : S) - MvPowerSeries.X (0 : Fin 2))
local notation "σ" => wittPowerSeriesFrobenius 2 p k
local instance wittRepresentationDomain : IsDomain S := wittFinTwo_isDomain p k
variable (L T : Type*) [AddCommGroup L]
  [Module (MvPowerSeries (Fin 2) (WittVector p k)) L]
  [AddCommGroup T] [Module (MvPowerSeries (Fin 2) (WittVector p k)) T]
  {ι κ : Type*}
  (bL : Module.Basis ι (MvPowerSeries (Fin 2) (WittVector p k)) L)
  (bT : Module.Basis κ (MvPowerSeries (Fin 2) (WittVector p k)) T)
  [Finite ι] [Finite κ]

def wittNormalOperatorsEquivLinearizations :
    letI := ringHomTensorAddCommGroup S S σ (L × T)
    letI := ringHomTensorTargetModule S S σ (L × T)
    PrincipalNormalOperators S L T E σ ≃
      (ringHomTensorCarrier S S σ (L × T) ≃ₗ[S] (L × T)) := by
  letI : Module.Free S T := Module.Free.of_basis bT
  exact principalNormalOperatorsEquivLinearizations S L T E σ
    (wittPrincipalNormal_regular p k T) (bL.prod bT)

include bL bT in
theorem wittNormalRepresentation_source_finite_free :
    Module.Finite S (L × T) ∧ Module.Free S (L × T) :=
  ⟨Module.Finite.of_basis (bL.prod bT), Module.Free.of_basis (bL.prod bT)⟩

include bT in
theorem wittNormalRepresentation_quotient_finite_free :
    letI := principalNormalQuotientModule S L T E
    Module.Finite (S ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap S L T E)) ∧
    Module.Free (S ⧸ Ideal.span {E})
      ((L × T) ⧸ LinearMap.range (principalNormalMap S L T E)) :=
  principalNormalQuotient_finite_free S L T E bT

theorem wittNormalOperators_ideal_action (O : PrincipalNormalOperators S L T E σ)
    (a : Ideal.span {E}) (z : L × T) :
    O.divided (wittPrincipalNormalIdealAction p k L T a z) =
      wittFinTwoDividedFrobenius p k a • O.frobenius z := by
  have h := O.ideal_action
    ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm a) z
  have hn := wittFinTwoDividedFrobenius_coordinate p k
    ((principalIdealCoordinateEquiv S E (wittFinTwoRelation_ne_zero p k)).symm a)
  rw [LinearEquiv.apply_symm_apply] at hn
  change O.divided (wittPrincipalNormalIdealAction p k L T a z) = _ at h
  rw [← hn] at h
  exact h

end VasiuICM
