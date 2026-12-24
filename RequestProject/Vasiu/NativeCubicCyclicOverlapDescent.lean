import RequestProject.Vasiu.NativeCubicCyclicOverlapRestriction
import RequestProject.Vasiu.SaturatedOpenQuotientDescent
import RequestProject.Vasiu.SigmaGraphIsoDisjoint
import RequestProject.Vasiu.AffineAutInvariantQuotientGraphIso

/-! Universe-0 actual overlap quotient property, deduced from the original
native family, full basis, unit level and proved graph isomorphism. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicOverlapProjection_descent (b d : ZMod n) {Z : Scheme}
    (f : (nativeCyclicChartOverlap W n hu P Q b d).toScheme ⟶ Z)
    (hf : ∀ c : Multiplicative (ZMod n),
      nativeCyclicOverlapActionMap W n hu P Q hn hb b d c ≫ f = f) :
    ∃! g : (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ⟶ Z,
      nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫ g = f := by
  let p := nativeCyclicChartStructure W n hu P Q b
  let ρ := nativeCyclicChartAction W n hu P Q hn hb b
  let q := affineAutInvariantQuotientProjection p ρ
  let U := nativeCyclicChartOverlap W n hu P Q b d
  let V := nativeCyclicQuotientOverlap W n hu P Q hn hb b d
  have hUV : q ⁻¹ᵁ V = U := nativeCyclicQuotientOverlap_preimage W n hu P Q hn hb b d
  have hq := nativeCyclicChartQuotientProjection_finiteEtale_surjective W n hu P Q hn hb b
  letI : IsFinite q := hq.1
  letI : Etale q := hq.2.1
  letI : Surjective q := hq.2.2
  let l := affineAutInvariantQuotientGraph p ρ
  letI : IsIso (Sigma.desc l) := affineAutInvariantQuotientGraphs_isIso p ρ
    (nativeCyclicChartGraph W n hu P Q hn hb b)
    (nativeCyclicChartGraph_fst W n hu P Q hn hb b)
    (nativeCyclicChartGraph_snd W n hu P Q hn hb b)
    (nativeCyclicChartGraphs_disjoint W n hu P Q hn hb b)
  letI : Surjective (Sigma.desc l) := ⟨(Sigma.desc l).homeomorph.surjective⟩
  have hdesc := saturatedOpenRestriction_descent q U V hUV
    (fun c : Multiplicative (ZMod n) => (ρ c⁻¹).asIso.hom.left)
    (fun c => affineAutInvariantQuotientProjection_invariant p ρ c⁻¹)
    (fun c => nativeCyclicChartOverlap_stable W n hu P Q hn hb b d c⁻¹)
    l (affineAutInvariantQuotientGraph_fst p ρ)
    (affineAutInvariantQuotientGraph_snd p ρ)
    (sigmaDesc_ranges_pairwise_disjoint_of_isIso l) f hf
  exact hdesc

#print axioms nativeCyclicOverlapProjection_descent
end VasiuICM.WeierstrassCubic
