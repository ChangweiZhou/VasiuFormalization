import RequestProject.Vasiu.SelectedFactorAugmentation
import RequestProject.Vasiu.PolynomialJetDerivation
import Mathlib.RingTheory.Ideal.Over

/-! Original K-action on the actual selected finite-jet augmentation. -/
noncomputable section
namespace VasiuICM.PolynomialJet
variable (K : Type*) {B : Type*} [CommRing K] [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]

theorem actualJetAlgebra_scalarTower (N : ℕ) :
    IsScalarTower K (Polynomial K ⧸ xPowerIdeal K (N + 1))
      (B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) := by
  constructor
  intro k r x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ((k • p) • b) =
    Ideal.Quotient.mk
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) (k • (p • b))
  exact congrArg (Ideal.Quotient.mk _) (smul_assoc k p b)

def selectedJetAugmentation (N : ℕ)
    (ε : B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    (F : ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-ε}) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N + 1)]
        (Polynomial K ⧸ xPowerIdeal K (N + 1))) :
    B →ₐ[K] Polynomial K ⧸ xPowerIdeal K (N + 1) := by
  letI := actualJetAlgebra_scalarTower K (B := B) N
  exact ((selectedFactorAugmentation ε F).restrictScalars K).comp
    (Ideal.Quotient.mkₐ K
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)))

@[simp] theorem selectedJetAugmentation_apply (N : ℕ)
    (ε : B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    (F : ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-ε}) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N + 1)]
        (Polynomial K ⧸ xPowerIdeal K (N + 1))) (b : B) :
    selectedJetAugmentation K N ε F b =
      selectedFactorAugmentation ε F (Ideal.Quotient.mk _ b) := rfl

end VasiuICM.PolynomialJet
#print axioms VasiuICM.PolynomialJet.actualJetAlgebra_scalarTower
#print axioms VasiuICM.PolynomialJet.selectedJetAugmentation

