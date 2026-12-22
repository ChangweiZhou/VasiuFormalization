import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientGroupIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientSections
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

/-! The actual native group isomorphism carries each coefficient-changed
quotient-image marking to the literal base change of its original image. -/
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
variable (A : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

theorem nativeCyclicQuotientCoefficientGroupIso_sectionImage :
    (Hₛ).groupObjectIsoSection ((H₀).baseChange b) E (𝟙 _)
      (nativeCyclicQuotientSectionImage (W.map f) n huₛ Pₛ Qₛ hn hbₛ
        (cyclicCoefficientSection W f A)) =
    (H₀).baseChangeLiftSection b (schemeHomOverComp b (Category.comp_id b)
      (nativeCyclicQuotientSectionImage W n hu P Q hn hb A)) := by
  apply Subtype.ext
  rw [CommGroupSchemeOver.groupObjectIsoSection_val]
  have he : ((Hₛ).groupObjectIsoCarrier ((H₀).baseChange b) E).hom =
      (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom :=
    nativeCyclicQuotientCoefficientGroupIso_hom_left W f n hu P Q hn hb
  rw [he]
  change ((cyclicCoefficientSection W f A).val ≫ qₛ) ≫
      (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom = _
  simpa only [Category.assoc] using!
    nativeCyclicQuotientCoefficientIso_sectionImage W f n hu P Q hn hb A

#print axioms nativeCyclicQuotientCoefficientGroupIso_sectionImage
end VasiuICM.WeierstrassCubic
