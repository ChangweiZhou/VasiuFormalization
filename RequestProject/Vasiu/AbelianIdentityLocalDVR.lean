import RequestProject.Vasiu.RegularPrincipalPrimeLocalization
import RequestProject.Vasiu.AbelianIdentityFramedCartierChart
import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-! # The original identity-chart local ring is a DVR

The actual augmentation ideal is prime over the original field. The produced
regular equation and actual Noetherian chart then prove that its literal
localization is a domain and a DVR. No global integrality, Serre theorem or
rank conclusion is assumed.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- A produced original identity chart has an actual discrete valuation local ring. -/
theorem exists_identity_chart_discrete_valuation_ring
    (s : Spec (CommRingCat.of K)) :
    ∃ (V : (Spec (CommRingCat.of K)).affineOpens) (U : A.carrier.affineOpens),
      s ∈ V.1 ∧ U.1 ≤ A.hom ⁻¹ᵁ V.1 ∧ A.one ⁻¹ᵁ U.1 = V.1 ∧
      ∃ t ∈ nonZeroDivisors Γ(A.carrier, U.1),
        A.one.ker.ideal U = Ideal.span {t} ∧
        ∃ hprime : (A.one.ker.ideal U).IsPrime,
          letI := hprime
          ∃ hdomain : IsDomain (Localization.AtPrime (A.one.ker.ideal U)),
            letI := hdomain
            IsDiscreteValuationRing (Localization.AtPrime (A.one.ker.ideal U)) := by
  obtain ⟨V, U, hs, hUV, hpre, ⟨t, ht, hI⟩, η, hη⟩ :=
    A.exists_identity_framed_cartier_affineChart s
  refine ⟨V, U, hs, hUV, hpre, t, ht, hI, ?_⟩
  letI : Nonempty V.1 := ⟨⟨s, hs⟩⟩
  letI : IsDomain Γ(Spec (CommRingCat.of K), V.1) := inferInstance
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  letI : IsNoetherianRing Γ(A.carrier, U.1) := IsLocallyNoetherian.component_noetherian U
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
  have hprime : (A.one.ker.ideal U).IsPrime := by
    rw [← hker]
    exact RingHom.ker_isPrime σ.toRingHom
  letI := hprime
  refine ⟨hprime, regularPrincipalPrimeLocalization_isDomain _ ht hI, ?_⟩
  exact regularPrincipalPrimeLocalization_isDiscreteValuationRing _ ht hI

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_chart_discrete_valuation_ring
