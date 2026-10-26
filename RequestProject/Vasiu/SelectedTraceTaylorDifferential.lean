import RequestProject.Vasiu.SelectedJetTaylorAugmentation
import RequestProject.Vasiu.SelectedJetDifferentialAllForms
import RequestProject.Vasiu.JetDifferentialTaylorComparison

/-! The regular selected trace on EVERY original form is the literal finite
Taylor differential of the original germ. All augmentation comparison is
derived from the retained factor data and actual polynomial/germ square. -/
noncomputable section
universe u v w z
namespace VasiuICM.MatrixDifferentialTrace
open PolynomialJet

theorem polynomialCoefficient_selectedTrace_eq_taylorDifferential
    (K : Type u) (B : Type v) (S : Type w)
    [Field K] [CommRing B] [CommRing S] [Algebra K B] [Algebra K S]
    [Algebra B S] [IsScalarTower K B S]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    {ι : Type z} [Fintype ι] [DecidableEq ι]
    (basis : Module.Basis ι (Polynomial K) B)
    (σ : S →ₐ[K] K) (t : S) (ht : t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ)
    (e : B ⧸ (xPowerIdeal K (N+1)).map (algebraMap (Polynomial K) B))
    (he : IsIdempotentElem e)
    (E : ((B ⧸ (xPowerIdeal K (N+1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-e}) ≃+* (S ⧸ Ideal.span {t ^ (N+1)}))
    (G : (Polynomial K ⧸ xPowerIdeal K (N+1)) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N+1)]
      ((B ⧸ (xPowerIdeal K (N+1)).map (algebraMap (Polynomial K) B)) ⧸
        Ideal.span {1-e}))
    (hE : ∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (algebraMap B S b))
    (hpoly : ∀ p : Polynomial K,
      algebraMap B S (algebraMap (Polynomial K) B p) = Polynomial.aeval t p)
    (lift : B)
    (hlift : Ideal.Quotient.mk
      ((xPowerIdeal K (N+1)).map (algebraMap (Polynomial K) B)) lift = e) :
    letI : Algebra S (PowerSeries K) :=
      (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
    ∀ w : Ω[B⁄K],
      Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K
          (differentialTrace K basis (lift • w))) =
        powerSeriesJet K N
          (principalAugmentationTaylorDifferential σ ht hI
            (KaehlerDifferential.map K K B S w)) := by
  letI : Algebra S (PowerSeries K) :=
    (principalAugmentationTaylor σ ht hI).toRingHom.toAlgebra
  let α := selectedJetAugmentation K N e G.symm
  have hα : ∀ b : B, α b = powerSeriesJet K (N+1)
      (principalAugmentationTaylor σ ht hI (algebraMap B S b)) := by
    intro b
    exact selectedJetAugmentation_eq_powerSeriesJet_germ K B S
      (IsScalarTower.toAlgHom K B S) σ t ht hI N e E G hE hpoly b
  intro w
  exact (polynomialCoefficient_differentialTrace_selectedJet_allForms K N basis e he
    G.symm lift hlift w).trans
      (jetDifferential_eq_taylorDifferential_of_augmentation K B S σ t ht hI N α hα w)

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_selectedTrace_eq_taylorDifferential
