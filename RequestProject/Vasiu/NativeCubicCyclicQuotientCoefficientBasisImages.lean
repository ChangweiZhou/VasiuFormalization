import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientGroupSections
import RequestProject.Vasiu.IntrinsicDrinfeldBasisTestNaturality
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientSeparated

/-! Full intrinsic graph bases of the ORIGINAL quotient-image markings persist
on the SAME coefficient-changed cyclic quotient. The old basis is the input
being transported; no basis, geometric property, or comparison of the new
quotient is supplied. No flatness or Noetherian coefficient hypothesis is used. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R S : Type} [CommRing R] [CommRing S]
variable (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S)
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

local notation "Pₛ" => cyclicCoefficientSection W f P
local notation "Qₛ" => cyclicCoefficientSection W f Q
local notation "hbₛ" => cyclicCoefficientSection_basis W f P Q n hb
local notation "huₛ" => cyclicCoefficient_level_unit f n hu
local notation "q₀" => nativeCyclicGluedQuotientProjection W n hu P Q hn hb
local notation "r₀" => nativeCyclicGluedQuotientStructure W n hu P Q hn hb
local notation "qₛ" => nativeCyclicGluedQuotientProjection (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "rₛ" => nativeCyclicGluedQuotientStructure (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "b" => Spec.map (CommRingCat.ofHom f)




local notation "H₀" => nativeCyclicQuotientCommGroup W n hu P Q hn hb
local notation "Hₛ" => nativeCyclicQuotientCommGroup (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "E" => nativeCyclicQuotientCoefficientGroupIso W f n hu P Q hn hb

variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

theorem nativeCyclicQuotientCoefficient_basisImages (m : ℕ)
    (hAB : (H₀).IsDrinfeldBasisOver m (𝟙 _)
      (nativeCyclicQuotientSectionImage W n hu P Q hn hb A)
      (nativeCyclicQuotientSectionImage W n hu P Q hn hb B)) :
    (Hₛ).IsDrinfeldBasisOver m (𝟙 _)
      (nativeCyclicQuotientSectionImage (W.map f) n huₛ Pₛ Qₛ hn hbₛ
        (cyclicCoefficientSection W f A))
      (nativeCyclicQuotientSectionImage (W.map f) n huₛ Pₛ Qₛ hn hbₛ
        (cyclicCoefficientSection W f B)) := by
  letI : IsSeparated (H₀).hom :=
    nativeCyclicGluedQuotientStructure_isSeparated W n hu P Q hn hb
  letI : IsSeparated ((H₀).baseChange b).hom := by
    change IsSeparated (pullback.snd (H₀).hom b)
    infer_instance
  apply ((Hₛ).isDrinfeldBasisOver_groupObjectIso_iff ((H₀).baseChange b) E m (𝟙 _) _ _).mp
  rw [nativeCyclicQuotientCoefficientGroupIso_sectionImage,
    nativeCyclicQuotientCoefficientGroupIso_sectionImage]
  have ht := hAB.test_natural (H₀) (𝟙 _) b b (Category.comp_id b) m
    (nativeCyclicQuotientSectionImage W n hu P Q hn hb A)
    (nativeCyclicQuotientSectionImage W n hu P Q hn hb B)
  exact ht.actualBaseChange (H₀) b m _ _

#print axioms nativeCyclicQuotientCoefficient_basisImages
end VasiuICM.WeierstrassCubic
