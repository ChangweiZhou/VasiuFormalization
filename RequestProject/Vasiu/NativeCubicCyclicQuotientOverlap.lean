import RequestProject.Vasiu.NativeCubicCyclicChartQuotient
import RequestProject.Vasiu.NativeCubicCyclicChartOverlap
import RequestProject.Vasiu.EtaleGraphStableOpenSaturation
import RequestProject.Vasiu.AffineAutInvariantQuotientGraphIso

/-! Universe-0 actual open images of stable overlaps under the native local
cyclic quotient. Their preimages are EXACTLY the original overlaps, using
proved scheme graph coverage, not an assumed orbit relation. -/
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

def nativeCyclicQuotientOverlap (b d : ZMod n) :
    (nativeCyclicChartQuotient W n hu P Q hn hb b).Opens := by
  letI : Etale (nativeCyclicChartQuotientProjection W n hu P Q hn hb b) :=
    (nativeCyclicChartQuotientProjection_finiteEtale_surjective W n hu P Q hn hb b).2.1
  exact etaleOpenImage (nativeCyclicChartQuotientProjection W n hu P Q hn hb b)
    (nativeCyclicChartOverlap W n hu P Q b d)

theorem nativeCyclicQuotientOverlap_preimage (b d : ZMod n) :
    nativeCyclicChartQuotientProjection W n hu P Q hn hb b ⁻¹ᵁ
      nativeCyclicQuotientOverlap W n hu P Q hn hb b d =
        nativeCyclicChartOverlap W n hu P Q b d := by
  let p := nativeCyclicChartStructure W n hu P Q b
  let ρ := nativeCyclicChartAction W n hu P Q hn hb b
  let q := affineAutInvariantQuotientProjection p ρ
  letI : Etale q :=
    (nativeCyclicChartQuotientProjection_finiteEtale_surjective W n hu P Q hn hb b).2.1
  letI : IsIso (Sigma.desc (affineAutInvariantQuotientGraph p ρ)) :=
    affineAutInvariantQuotientGraphs_isIso p ρ
      (nativeCyclicChartGraph W n hu P Q hn hb b)
      (nativeCyclicChartGraph_fst W n hu P Q hn hb b)
      (nativeCyclicChartGraph_snd W n hu P Q hn hb b)
      (nativeCyclicChartGraphs_disjoint W n hu P Q hn hb b)
  let hsurj : Surjective (Sigma.desc (affineAutInvariantQuotientGraph p ρ)) :=
    ⟨(Sigma.desc (affineAutInvariantQuotientGraph p ρ)).homeomorph.surjective⟩
  exact @graphStableOpen_preimage_openImage _ _ q (Multiplicative (ZMod n))
    (fun c => (ρ c⁻¹).asIso.hom.left)
    (affineAutInvariantQuotientGraph p ρ)
    (affineAutInvariantQuotientGraph_fst p ρ)
    (affineAutInvariantQuotientGraph_snd p ρ)
    (inferInstance : Etale q) hsurj
    (nativeCyclicChartOverlap W n hu P Q b d)
    (fun c => nativeCyclicChartOverlap_stable W n hu P Q hn hb b d c⁻¹)

#print axioms nativeCyclicQuotientOverlap
#print axioms nativeCyclicQuotientOverlap_preimage
end VasiuICM.WeierstrassCubic
