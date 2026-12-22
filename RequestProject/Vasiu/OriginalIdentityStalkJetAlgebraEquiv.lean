import RequestProject.Vasiu.OriginalIdentityStalkAugmentation
import RequestProject.Vasiu.PrincipalAugmentationJetAlgebraEquiv
import RequestProject.Vasiu.AbelianCurveIntegral

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Truncated polynomial coordinates on the ORIGINAL identity stalk using the
SAME supplied parameter. The original structural K action is retained; the
augmentation is produced once before all truncation orders. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem identityStalk_exists_jetAlgebraEquiv
    (K : Type u) [Field K] (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
    [SmoothOfRelativeDimension 1 A.hom]
    (s : Spec (CommRingCat.of K))
    (t : A.carrier.presheaf.stalk (A.one s))
    (ht : t ≠ 0)
    (hmax : IsLocalRing.maximalIdeal (A.carrier.presheaf.stalk (A.one s)) =
      Ideal.span {t}) :
    letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
      (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
    ∀ N : ℕ,
      ∃ E : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) ≃ₐ[K]
          ((A.carrier.presheaf.stalk (A.one s)) ⧸ (Ideal.span {t}) ^ N),
        ∀ p : Polynomial K,
          E (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N}) p) =
            Ideal.Quotient.mk ((Ideal.span {t}) ^ N) (Polynomial.aeval t p) := by
  letI : Algebra K (A.carrier.presheaf.stalk (A.one s)) :=
    (Spec.preimage (A.carrier.fromSpecStalk (A.one s) ≫ A.hom)).hom.toAlgebra
  letI : IsIntegral A.carrier :=
    A.carrier_isIntegral_of_field_of_relativeDimensionOne
  have htreg : t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ht
  obtain ⟨σ, hσ⟩ := A.exists_identityStalkAugmentation K s
  have hI : RingHom.ker σ.toRingHom = Ideal.span {t} := hσ.trans hmax
  intro N
  let P : Ideal (A.carrier.presheaf.stalk (A.one s)) → Prop := fun J =>
    ∃ E : (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ N}) ≃ₐ[K]
        ((A.carrier.presheaf.stalk (A.one s)) ⧸ J ^ N),
      ∀ p : Polynomial K,
        E (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial K) ^ N}) p) =
          Ideal.Quotient.mk (J ^ N) (Polynomial.aeval t p)
  have hp : P (RingHom.ker σ.toRingHom) :=
    VasiuICM.exists_principalAugmentationJetAlgebraEquiv K
      (A.carrier.presheaf.stalk (A.one s)) σ t htreg hI N
  exact Eq.mp (congrArg P hI) hp

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityStalk_exists_jetAlgebraEquiv
