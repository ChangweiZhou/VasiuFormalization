import RequestProject.Vasiu.NativeCubicCyclicQuotientCoefficientComparison

/-! Canonical chosen coefficient comparison for the SAME produced quotient,
with literal quotient and structural readbacks. No additional geometry or
comparison morphism is supplied. -/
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


def nativeCyclicQuotientCoefficientIso :
    nativeCyclicGluedQuotient (W.map f) n huₛ Pₛ Qₛ hn hbₛ ≅ pullback r₀ b :=
  Classical.choose (nativeCyclicQuotientCoefficient_exists_iso W f n hu P Q hn hb)

@[reassoc] theorem nativeCyclicQuotientCoefficientIso_projection :
    qₛ ≫ (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom =
      (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom ≫
        pullback.snd q₀ (pullback.fst r₀ b) :=
  (Classical.choose_spec (nativeCyclicQuotientCoefficient_exists_iso W f n hu P Q hn hb)).1

@[reassoc] theorem nativeCyclicQuotientCoefficientIso_over :
    (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom ≫ pullback.snd r₀ b = rₛ := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective
    (W.map f) n huₛ Pₛ Qₛ hn hbₛ
  letI : IsFinite qₛ := hq.1
  letI : Etale qₛ := hq.2.1
  letI : Surjective qₛ := hq.2.2
  letI : Epi qₛ := Flat.epi_of_flat_of_surjective qₛ
  apply (cancel_epi qₛ).mp
  rw [← Category.assoc,nativeCyclicQuotientCoefficientIso_projection,
    Category.assoc,nativeCyclicCoefficientSourceIso_snd_snd,
    nativeCyclicGluedQuotientProjection_over]

@[reassoc] theorem nativeCyclicQuotientCoefficientIso_coefficient :
    qₛ ≫ (nativeCyclicQuotientCoefficientIso W f n hu P Q hn hb).hom ≫
      pullback.fst r₀ b = projectiveCoefficientMap W f ≫ q₀ := by
  rw [← Category.assoc,nativeCyclicQuotientCoefficientIso_projection,
    Category.assoc,← pullback.condition,← Category.assoc,
    nativeCyclicCoefficientSourceIso_fst]

#print axioms nativeCyclicQuotientCoefficientIso
#print axioms nativeCyclicQuotientCoefficientIso_over
#print axioms nativeCyclicQuotientCoefficientIso_coefficient
end VasiuICM.WeierstrassCubic
