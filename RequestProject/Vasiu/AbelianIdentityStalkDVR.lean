import RequestProject.Vasiu.AbelianIdentityLocalDVR
import RequestProject.Vasiu.FieldSectionPointPrime

/-! # The literal original identity stalk is a DVR

The affine augmentation prime is identified with the actual identity point.
The germ of the produced chart equation generates the maximal ideal of its
original stalk and remains a non-zero-divisor. Local Krull intersection then
proves the stalk domain and DVR assertions without assuming global integrality.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry IsLocalRing nonZeroDivisors

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

theorem exists_identity_stalk_regular_uniformizer (s : Spec (CommRingCat.of K)) :
    ∃ t ∈ nonZeroDivisors (A.carrier.presheaf.stalk (A.one s)),
      maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = Ideal.span {t} := by
  obtain ⟨V, U, hs, hUV, hpre, t, ht, hI, hprime, hdomain, hdvr⟩ :=
    A.exists_identity_chart_discrete_valuation_ring s
  have hx : A.one s ∈ U.1 := by
    change s ∈ A.one ⁻¹ᵁ U.1
    rw [hpre]
    exact hs
  letI := A.carrier.presheaf.algebra_section_stalk ⟨A.one s, hx⟩
  let P := (U.2.primeIdealOf ⟨A.one s, hx⟩).asIdeal
  letI : P.IsPrime := (U.2.primeIdealOf ⟨A.one s, hx⟩).isPrime
  letI := U.2.isLocalization_stalk ⟨A.one s, hx⟩
  have hP : P = A.one.ker.ideal U :=
    (IdentityChart.sectionIdeal_eq_primeIdealOf A.one U V hpre s hs).symm
  let f := algebraMap Γ(A.carrier, U.1) (A.carrier.presheaf.stalk (A.one s))
  refine ⟨f t, IsLocalization.nonZeroDivisors_le_comap P.primeCompl _ ht, ?_⟩
  calc
    maximalIdeal (A.carrier.presheaf.stalk (A.one s)) = P.map f :=
      (IsLocalization.AtPrime.map_eq_maximalIdeal P _).symm
    _ = (Ideal.span {t}).map f := congrArg (fun I => I.map f) (hP.trans hI)
    _ = Ideal.span {f t} := by rw [Ideal.map_span, Set.image_singleton]

/-- The original identity stalk is proved to be a domain. -/
theorem identity_stalk_isDomain (s : Spec (CommRingCat.of K)) :
    IsDomain (A.carrier.presheaf.stalk (A.one s)) := by
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨t, ht, hmax⟩ := A.exists_identity_stalk_regular_uniformizer s
  exact isDomain_of_regular_principal_maximal ht hmax

/-- The actual original identity stalk, with its proved domain structure, is a DVR. -/
theorem identity_stalk_isDiscreteValuationRing (s : Spec (CommRingCat.of K)) :
    letI := A.identity_stalk_isDomain s
    IsDiscreteValuationRing (A.carrier.presheaf.stalk (A.one s)) := by
  letI := A.identity_stalk_isDomain s
  letI : IsLocallyNoetherian A.carrier := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨t, ht, hmax⟩ := A.exists_identity_stalk_regular_uniformizer s
  exact isDiscreteValuationRing_of_regular_principal_maximal ht hmax

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.exists_identity_stalk_regular_uniformizer
#print axioms VasiuICM.AbelianSchemeCore.identity_stalk_isDomain
#print axioms VasiuICM.AbelianSchemeCore.identity_stalk_isDiscreteValuationRing
