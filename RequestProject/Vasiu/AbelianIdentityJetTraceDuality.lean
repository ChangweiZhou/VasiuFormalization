import RequestProject.Vasiu.PrincipalAugmentationJetTraceDuality
import RequestProject.Vasiu.AbelianIdentityFramedCartierChart
import RequestProject.Vasiu.IdentityChartAugmentation

/-! # Actual perfect product traces on the original identity thickenings

One produced original affine identity chart supplies, for every positive
thickening length, a perfect pairing on its actual ideal-power quotient.
The pairing is the literal product followed by the top-parameter coefficient.
This is local duality of the original finite thickening, with no global
residue, Serre-duality, or H1-rank conclusion.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {R : Type u} [CommRing R]
  (A : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The original identity chart has perfect product traces on all actual jet quotients. -/
theorem exists_identity_jet_perfect_product_trace (s : Spec (CommRingCat.of R)) :
    ∃ (V : (Spec (CommRingCat.of R)).affineOpens) (U : A.carrier.affineOpens)
      (hUV : U.1 ≤ A.hom ⁻¹ᵁ V.1) (hpre : A.one ⁻¹ᵁ U.1 = V.1),
      s ∈ V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        letI := IdentityChart.coefficientAlgebra A.hom U V hUV
        ∀ n : ℕ,
          ∃ E : (Γ(A.carrier, U.1) ⧸ (A.one.ker.ideal U) ^ (n + 1))
              ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
              ((Γ(A.carrier, U.1) ⧸ (A.one.ker.ideal U) ^ (n + 1))
                →ₗ[Γ(Spec (CommRingCat.of R), V.1)] Γ(Spec (CommRingCat.of R), V.1)),
            ∃ τ : (Γ(A.carrier, U.1) ⧸ (A.one.ker.ideal U) ^ (n + 1))
                →ₗ[Γ(Spec (CommRingCat.of R), V.1)] Γ(Spec (CommRingCat.of R), V.1),
              (∀ x y, E x y = τ (x * y)) ∧
              ∀ i j : ℕ,
                E (Ideal.Quotient.mk ((A.one.ker.ideal U) ^ (n + 1)) (t ^ i))
                  (Ideal.Quotient.mk ((A.one.ker.ideal U) ^ (n + 1)) (t ^ j)) =
                  if i + j = n then 1 else 0 := by
  obtain ⟨V, U, hs, hUV, hpre, ⟨t, ht, hI⟩, η, hη⟩ :=
    A.exists_identity_framed_cartier_affineChart s
  refine ⟨V, U, hUV, hpre, hs, t, ht, hI, ?_⟩
  letI : IsClosedImmersion (A.one ≫ A.hom) := by
    rw [A.toCommGroupSchemeOver.one_hom]
    infer_instance
  letI : IsClosedImmersion A.one := IsClosedImmersion.of_comp A.one A.hom
  letI := IdentityChart.coefficientAlgebra A.hom U V hUV
  let σ := IdentityChart.augmentation A.hom A.one
    A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hker : RingHom.ker σ.toRingHom = A.one.ker.ideal U :=
    IdentityChart.augmentation_ker A.hom A.one
      A.toCommGroupSchemeOver.one_hom U V hUV hpre
  have hprincipal : RingHom.ker σ.toRingHom = Ideal.span {t} := hker.trans hI
  intro n
  let P (I : Ideal Γ(A.carrier, U.1)) : Prop :=
    ∃ E : (Γ(A.carrier, U.1) ⧸ I ^ (n + 1))
      ≃ₗ[Γ(Spec (CommRingCat.of R), V.1)]
      ((Γ(A.carrier, U.1) ⧸ I ^ (n + 1))
        →ₗ[Γ(Spec (CommRingCat.of R), V.1)] Γ(Spec (CommRingCat.of R), V.1)),
      ∃ τ : (Γ(A.carrier, U.1) ⧸ I ^ (n + 1))
        →ₗ[Γ(Spec (CommRingCat.of R), V.1)] Γ(Spec (CommRingCat.of R), V.1),
        (∀ x y, E x y = τ (x * y)) ∧
        ∀ i j : ℕ,
          E (Ideal.Quotient.mk (I ^ (n + 1)) (t ^ i))
            (Ideal.Quotient.mk (I ^ (n + 1)) (t ^ j)) =
            if i + j = n then 1 else 0
  change P (A.one.ker.ideal U)
  have h : P (RingHom.ker σ.toRingHom) := by
    refine ⟨principalAugmentationJetPerfectEquiv σ ht hprincipal n,
      principalAugmentationJetTopCoefficient σ ht hprincipal n, ?_, ?_⟩
    · intro x y
      exact (congrArg (fun f => f x y)
        (principalAugmentationJetTracePairing_eq_perfect σ ht hprincipal n)).symm
    · intro i j
      exact (congrArg
        (fun f => f
          (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ i))
          (Ideal.Quotient.mk ((RingHom.ker σ.toRingHom) ^ (n + 1)) (t ^ j)))
        (principalAugmentationJetTracePairing_eq_perfect σ ht hprincipal n)).symm.trans
          (principalAugmentationJetTracePairing_monomials σ ht hprincipal n i j)
  exact (congrArg P hker).mp h

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_jet_perfect_product_trace
