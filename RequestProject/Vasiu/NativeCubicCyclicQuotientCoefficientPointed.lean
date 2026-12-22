import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientIso
import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Crystalline.MultiplicationByN

/-! The canonical coefficient comparison preserves the actual descended zero
section. The target is the native base-changed group over Spec S, not the
original group incorrectly regarded as a group over the new base. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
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



theorem nativeCyclicQuotientCoefficientIso_one :
    (nativeCyclicQuotientCommGroup (W.map f) n huₛ Pₛ Qₛ hn hbₛ).one ≫
      (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom =
    ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).baseChange b).one := by
  apply pullback.hom_ext
  · have hf : ((nativeCyclicQuotientCommGroup W n hu P Q hn hb).baseChange b).one ≫
        pullback.fst r₀ b = b ≫ (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one :=
      (nativeCyclicQuotientCommGroup W n hu P Q hn hb).baseChange_one_comp_fst b
    rw [hf]
    change (yOriginSection (W.map f) ≫ qₛ) ≫
        (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom ≫ pullback.fst r₀ b =
      b ≫ (yOriginSection W ≫ q₀)
    simp only [Category.assoc,nativeCyclicQuotientCoefficientIso_coefficient,
      yOriginSection_projectiveCoefficientMap_assoc]
  · rw [Category.assoc,nativeCyclicQuotientCoefficientIso_over]
    exact (nativeCyclicQuotientCommGroup (W.map f) n huₛ Pₛ Qₛ hn hbₛ).one_hom.trans
      (((nativeCyclicQuotientCommGroup W n hu P Q hn hb).baseChange b).one_hom).symm

#print axioms nativeCyclicQuotientCoefficientIso_one
end VasiuICM.WeierstrassCubic
