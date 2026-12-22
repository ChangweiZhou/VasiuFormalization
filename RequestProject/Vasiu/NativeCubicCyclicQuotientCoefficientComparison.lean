import RequestProject.Vasiu.NativeCubicCyclicCoefficientSourceIso
import RequestProject.Vasiu.NativeCubicCyclicGluedQuotientGraphIso
import RequestProject.Vasiu.KernelGraphBaseChangeComparison

/-! Actual coefficient base change of the SAME constructed cyclic quotient.
The new markings, full basis, source comparison, both graph decompositions,
and quotient universal properties are produced. In fact no flatness assumption
on the coefficient map is needed for this torsor comparison. -/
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

include f hu in
theorem cyclicCoefficient_level_unit : IsUnit (n : S) := by
  have h := hu.map f
  rwa [map_natCast] at h

local notation "Pₛ" => cyclicCoefficientSection W f P
local notation "Qₛ" => cyclicCoefficientSection W f Q
local notation "hbₛ" => cyclicCoefficientSection_basis W f P Q n hb
local notation "huₛ" => cyclicCoefficient_level_unit f n hu
local notation "q₀" => nativeCyclicGluedQuotientProjection W n hu P Q hn hb
local notation "r₀" => nativeCyclicGluedQuotientStructure W n hu P Q hn hb
local notation "qₛ" => nativeCyclicGluedQuotientProjection (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "rₛ" => nativeCyclicGluedQuotientStructure (W.map f) n huₛ Pₛ Qₛ hn hbₛ
local notation "b" => Spec.map (CommRingCat.ofHom f)

theorem nativeCyclicQuotientCoefficient_exists_iso :
    ∃ e : nativeCyclicGluedQuotient (W.map f) n huₛ Pₛ Qₛ hn hbₛ ≅ pullback r₀ b,
      qₛ ≫ e.hom = (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).hom ≫
        pullback.snd q₀ (pullback.fst r₀ b) ∧
      pullback.snd q₀ (pullback.fst r₀ b) ≫ e.inv =
        (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb).inv ≫ qₛ := by
  have h₀ := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  have hₛ := nativeCyclicGluedQuotientProjection_finiteEtale_surjective
    (W.map f) n huₛ Pₛ Qₛ hn hbₛ
  letI : IsFinite q₀ := h₀.1
  letI : Etale q₀ := h₀.2.1
  letI : Surjective q₀ := h₀.2.2
  letI : IsFinite qₛ := hₛ.1
  letI : Etale qₛ := hₛ.2.1
  letI : Surjective qₛ := hₛ.2.2
  letI : IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) :=
    nativeCyclicGluedQuotientGraphs_isIso W n hu P Q hn hb
  letI : IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph (W.map f) n huₛ Pₛ Qₛ hn hbₛ)) :=
    nativeCyclicGluedQuotientGraphs_isIso (W.map f) n huₛ Pₛ Qₛ hn hbₛ
  exact kernelGraphBaseChange_exists_iso q₀ (pullback.fst r₀ b) qₛ
    (fun c => nativeCyclicAmbientTranslation W n P Q hn hb c⁻¹)
    (fun c => nativeCyclicGluedQuotientProjection_invariant W n hu P Q hn hb c⁻¹)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_snd W n hu P Q hn hb)
    (fun c => nativeCyclicAmbientTranslation (W.map f) n Pₛ Qₛ hn hbₛ c⁻¹)
    (fun c => nativeCyclicGluedQuotientProjection_invariant (W.map f) n huₛ Pₛ Qₛ hn hbₛ c⁻¹)
    (nativeCyclicGluedQuotientGraph (W.map f) n huₛ Pₛ Qₛ hn hbₛ)
    (nativeCyclicGluedQuotientGraph_fst (W.map f) n huₛ Pₛ Qₛ hn hbₛ)
    (nativeCyclicGluedQuotientGraph_snd (W.map f) n huₛ Pₛ Qₛ hn hbₛ)
    (nativeCyclicCoefficientSourceIso W f n hu P Q hn hb)
    (nativeCyclicCoefficientSourceIso_equivariant W f n hu P Q hn hb)

#print axioms cyclicCoefficient_level_unit
#print axioms nativeCyclicQuotientCoefficient_exists_iso
end VasiuICM.WeierstrassCubic
