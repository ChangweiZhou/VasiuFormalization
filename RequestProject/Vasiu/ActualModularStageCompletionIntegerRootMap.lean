import RequestProject.Vasiu.ActualModularStageCompletionHenselian
import RequestProject.Vasiu.ActualModularStageSpecialResidueFinite
import RequestProject.Reuse.HenselianFiniteFreeRootMap

noncomputable section
namespace VasiuICM.StandardModularIntegralComponentBase
open ModularCurveLiteralSemantics IsLocalRing StandardModularIntegralLevelThree
open StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
variable (i : ThreeDivisibleUnitDrinfeldLevel (basePrime p hp).localRing)
variable (Q : Ideal (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier)
variable [Q.IsPrime]
local notation "L" => Localization.AtPrime Q
local notation "m" => maximalIdeal L
local notation "C" => AdicCompletion m L
local notation "J" => Ideal.map (algebraMap L C) m

include h5 in
theorem actualModularStageCompletion_finiteFreeIntegerRootMap
    (hpQ : (p : (originalPrescribedDrinfeldAlgebra (basePrime p hp).localRing i.val i.property).carrier) ∈ Q)
    (hd : 2 ≤ ringKrullDim L) :
    letI := actualModularStageCompletion_localRing p hp h5 i Q
    letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
    letI : Fact p.Prime := ⟨hp⟩
    letI : Algebra (ZMod p) (ResidueField C) := ZMod.algebra (ResidueField C) p
    ∃ α : ResidueField C, ∃ F : Polynomial ℤ, ∃ a : C,
    ∃ ha : (F.map (Int.castRingHom C)).IsRoot a,
      IntermediateField.adjoin (ZMod p) {α} = ⊤ ∧
      F.map (Int.castRingHom (ZMod p)) = minpoly (ZMod p) α ∧ F.Monic ∧
      residue C a = α ∧ IsUnit ((F.map (Int.castRingHom C)).derivative.eval a) ∧
      Module.Finite ℤ (AdjoinRoot F) ∧ Module.Free ℤ (AdjoinRoot F) ∧
      monicIntegerRootMap C F a ha (AdjoinRoot.root F) = a ∧
      (monicIntegerRootMap C F a ha).comp (AdjoinRoot.of F) = Int.castRingHom C := by
  letI := actualModularStageCompletion_localRing p hp h5 i Q
  letI := actualModularStageCompletion_residue_charP p hp h5 i Q hpQ
  letI : Fact p.Prime := ⟨hp⟩
  letI := actualModularStageCompletion_specialDimTwo_residue_finite p hp h5 i Q hpQ hd
  letI := actualModularStageCompletion_henselian p hp h5 i Q
  exact henselianFiniteResidue_finiteFreeRootMap C p
end VasiuICM.StandardModularIntegralComponentBase
#print axioms VasiuICM.StandardModularIntegralComponentBase.actualModularStageCompletion_finiteFreeIntegerRootMap
