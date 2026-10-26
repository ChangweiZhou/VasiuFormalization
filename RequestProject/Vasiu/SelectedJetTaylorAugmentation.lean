import RequestProject.Vasiu.SelectedFactorGermAugmentation
import RequestProject.Vasiu.SelectedJetAugmentation
import RequestProject.Vasiu.JetAlgebraEquivTaylorTruncation

/-! The actual selected augmentation is forced to be the finite Taylor map
of the SAME germ. The retained factor equivalence G need not have been built
from this particular augmentation σ: canonical base linearity forces agreement. -/
noncomputable section
universe u v w
namespace VasiuICM
open PolynomialJet

theorem selectedJetAugmentation_eq_powerSeriesJet_germ
    (K : Type u) (B : Type v) (S : Type w)
    [Field K] [CommRing B] [CommRing S] [Algebra K B] [Algebra K S]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    (γ : B →ₐ[K] S) (σ : S →ₐ[K] K) (t : S)
    (ht : t ∈ nonZeroDivisors S)
    (hI : RingHom.ker σ.toRingHom = Ideal.span {t}) (N : ℕ)
    (e : B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    (E : ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-e}) ≃+* (S ⧸ Ideal.span {t ^ (N+1)}))
    (G : (Polynomial K ⧸ xPowerIdeal K (N + 1)) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N + 1)]
      ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
        Ideal.span {1-e}))
    (hE : ∀ b : B, E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (γ b))
    (hpoly : ∀ p : Polynomial K, γ (algebraMap (Polynomial K) B p) =
      Polynomial.aeval t p)
    (b : B) :
    selectedJetAugmentation K N e G.symm b =
      powerSeriesJet K (N+1) (principalAugmentationTaylor σ ht hI (γ b)) := by
  have hpow : (RingHom.ker σ.toRingHom) ^ (N+1) = Ideal.span {t ^ (N+1)} := by
    rw [hI, Ideal.span_singleton_pow]
  let Eker := E.trans (Ideal.quotEquivOfEq hpow.symm)
  have hEker : ∀ b : B,
      Eker (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ b)) =
        Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (N+1)) (γ b) := by
    intro c
    change Ideal.quotEquivOfEq hpow.symm
      (E (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ c))) = _
    rw [hE, Ideal.quotEquivOfEq_mk]
  obtain ⟨F0,hF0⟩ := exists_principalAugmentationJetAlgebraEquiv K S σ t ht hI (N+1)
  have hF : ∀ p : Polynomial K,
      F0.toRingEquiv (Ideal.Quotient.mk (xPowerIdeal K (N+1)) p) =
        Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (N+1))
          (γ (algebraMap (Polynomial K) B p)) := by
    intro p
    change F0 (Ideal.Quotient.mk _ p) = _
    rw [hF0, hpoly]
  change selectedFactorAugmentation e G.symm (Ideal.Quotient.mk _ b) = _
  rw [selectedFactorAugmentation_eq_inverse_germ (Polynomial K) B S
    (xPowerIdeal K (N+1)) ((RingHom.ker σ.toRingHom) ^ (N+1))
    γ.toRingHom e Eker G F0.toRingEquiv hEker hF b]
  exact jetAlgebraEquiv_symm_eq_powerSeriesJet K S σ t ht hI (N+1) F0 hF0 (γ b)

end VasiuICM
#print axioms VasiuICM.selectedJetAugmentation_eq_powerSeriesJet_germ
