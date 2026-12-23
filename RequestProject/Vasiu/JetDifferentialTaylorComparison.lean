import RequestProject.Vasiu.PowerSeriesJetDerivative
import RequestProject.Vasiu.PrincipalAugmentationTaylorDifferential
import RequestProject.Vasiu.KaehlerScalarGeneratorExtension
import RequestProject.Vasiu.ActualJetMatrixDifferentialTrace

/-! Universal original-form comparison of the actual jet derivation with
finite Taylor differential truncation. The augmentation formula is an
intermediate equality supplied by the actual inverse-germ jet producer.
No completion, differential basis, or parameter invariance is used. -/
noncomputable section
namespace VasiuICM
open PolynomialJet

theorem jetDifferential_eq_taylorDifferential_of_augmentation
    (K B S : Type*) [CommRing K] [CommRing B] [CommRing S]
    [Algebra K B] [Algebra K S] [Algebra B S] [IsScalarTower K B S]
    (σ : S →ₐ[K] K) (t : S) (ht : t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ)
    (α : B →ₐ[K] (Polynomial K ⧸ xPowerIdeal K (N + 1)))
    (hα : ∀ b : B, α b =
      powerSeriesJet K (N + 1)
        (principalAugmentationTaylor σ ht hI (algebraMap B S b))) :
    letI : Algebra S (PowerSeries K) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    letI := (jetReduction K N).toRingHom.toAlgebra
    letI := jetReduction_scalarTower K N
    letI : Module B (Polynomial K ⧸ xPowerIdeal K N) :=
      Module.compHom _ α.toRingHom
    letI := derivationAlongAlgHom_scalarTower
      (M := Polynomial K ⧸ xPowerIdeal K N) α
    ∀ w : Ω[B⁄K],
      (derivationAlongAlgHom α (jetDerivative K N)).liftKaehlerDifferential w =
        powerSeriesJet K N
          (principalAugmentationTaylorDifferential σ ht hI
            (KaehlerDifferential.map K K B S w)) := by
  letI : Algebra S (PowerSeries K) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  letI := (jetReduction K N).toRingHom.toAlgebra
  letI := jetReduction_scalarTower K N
  letI : Module B (Polynomial K ⧸ xPowerIdeal K N) :=
    Module.compHom _ α.toRingHom
  letI := derivationAlongAlgHom_scalarTower
    (M := Polynomial K ⧸ xPowerIdeal K N) α
  let f : Ω[B⁄K] →+ (Polynomial K ⧸ xPowerIdeal K N) :=
    (powerSeriesJet K N).toAddMonoidHom.comp
      ((principalAugmentationTaylorDifferential σ ht hI).toAddMonoidHom.comp
        (KaehlerDifferential.map K K B S).toAddMonoidHom)
  intro w
  apply Eq.symm
  apply additive_kaehler_eq_of_smul_D (derivationAlongAlgHom α (jetDerivative K N)) f
  intro c d
  change powerSeriesJet K N
      (principalAugmentationTaylorDifferential σ ht hI
        (KaehlerDifferential.map K K B S (c • KaehlerDifferential.D K B d))) = _
  rw [map_smul, KaehlerDifferential.map_D]
  rw [← IsScalarTower.algebraMap_smul S c,
    map_smul, principalAugmentationTaylorDifferential_D]
  change powerSeriesJet K N
      (principalAugmentationTaylor σ ht hI (algebraMap B S c) *
        (PowerSeries.derivative (R := K))
          (principalAugmentationTaylor σ ht hI (algebraMap B S d))) =
    jetReduction K N (α c) * jetDerivative K N (α d)
  rw [map_mul, hα c, hα d, jetReduction_powerSeriesJet, jetDerivative_powerSeriesJet]

end VasiuICM
#print axioms VasiuICM.jetDifferential_eq_taylorDifferential_of_augmentation
