import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Vasiu.IntrinsicDrinfeldBasisBaseChangeLift

/-! Every ORIGINAL section has the exact coefficient-compatible quotient
image. The right side is the native baseChangeLiftSection of the literal old
quotient image, so this retains arbitrary markings, not just the cyclic generators. -/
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



variable (A : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)

def nativeCyclicQuotientSectionImage :
    SchemeHomOver (𝟙 (Spec (.of R))) (nativeCyclicQuotientCommGroup W n hu P Q hn hb).hom :=
  ⟨A.val ≫ q₀, by
    change (A.val ≫ q₀) ≫ r₀ = 𝟙 _
    rw [Category.assoc,nativeCyclicGluedQuotientProjection_over]
    exact A.property⟩

theorem nativeCyclicQuotientCoefficientIso_sectionImage :
    (cyclicCoefficientSection W f A).val ≫ qₛ ≫
      (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom =
    ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).baseChangeLiftSection b
      (schemeHomOverComp b (Category.comp_id b)
        (nativeCyclicQuotientSectionImage W n hu P Q hn hb A))).val := by
  have hover : (b ≫ (A.val ≫ q₀)) ≫ r₀ = b := by
    rw [Category.assoc,Category.assoc,nativeCyclicGluedQuotientProjection_over]
    have hA : A.val ≫ structureMorphism W = 𝟙 _ := A.property
    rw [hA,Category.comp_id]
  apply pullback.hom_ext
  · change ((cyclicCoefficientSection W f A).val ≫ qₛ ≫
        (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom) ≫ pullback.fst r₀ b =
      graphOver r₀ (b ≫ (A.val ≫ q₀)) hover ≫ pullback.fst r₀ b
    simp only [Category.assoc,nativeCyclicQuotientCoefficientIso_coefficient,
      graphOver_fst,cyclicCoefficientSection_coefficientMap_assoc]
  · change ((cyclicCoefficientSection W f A).val ≫ qₛ ≫
        (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom) ≫ pullback.snd r₀ b =
      graphOver r₀ (b ≫ (A.val ≫ q₀)) hover ≫ pullback.snd r₀ b
    simp only [Category.assoc,nativeCyclicQuotientCoefficientIso_over,
      nativeCyclicGluedQuotientProjection_over,graphOver_snd]
    exact (cyclicCoefficientSection W f A).property

#print axioms nativeCyclicQuotientSectionImage
#print axioms nativeCyclicQuotientCoefficientIso_sectionImage
end VasiuICM.WeierstrassCubic
