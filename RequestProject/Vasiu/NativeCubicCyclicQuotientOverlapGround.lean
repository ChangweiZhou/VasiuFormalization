import RequestProject.Vasiu.NativeCubicCyclicQuotientOverlapEmbeddings

/-! Original-ground compatibility of the actual two overlap embeddings.
Equality is reflected by the proved descent universal property, not merely
by surjectivity on topological points. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

theorem nativeCyclicOverlapProjection_hom_ext (b d : ZMod n) {Z : Scheme}
    (f g : (nativeCyclicQuotientOverlap W n hu P Q hn hb b d).toScheme ⟶ Z)
    (hfg : nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫ f =
      nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫ g) : f = g := by
  obtain ⟨k, hk, huniq⟩ := nativeCyclicOverlapProjection_descent W n hu P Q hn hb b d
    (nativeCyclicOverlapProjection W n hu P Q hn hb b d ≫ f) (fun c => by
      rw [nativeCyclicOverlapProjection_invariant_assoc])
  exact (huniq f rfl).trans (huniq g hfg.symm).symm

theorem nativeCyclicQuotientOverlapEmbeddings_ground (b d : ZMod n) :
    nativeCyclicQuotientOverlapLeft W n hu P Q hn hb b d ≫
      nativeCyclicChartQuotientStructure W n hu P Q hn hb b =
    nativeCyclicQuotientOverlapRight W n hu P Q hn hb b d ≫
      nativeCyclicChartQuotientStructure W n hu P Q hn hb d := by
  apply nativeCyclicOverlapProjection_hom_ext W n hu P Q hn hb b d
  rw [nativeCyclicQuotientOverlapLeft_source_assoc,
    nativeCyclicQuotientOverlapRight_source_assoc,
    nativeCyclicChartQuotientProjection_over,
    nativeCyclicChartQuotientProjection_over]
  change (nativeCyclicChartOverlap W n hu P Q b d).ι ≫
      (nativeCyclicChartOpen W n hu P Q b).ι ≫ structureMorphism W =
    (nativeCyclicOverlapSwap W n hu P Q b d).hom ≫
      (nativeCyclicChartOverlap W n hu P Q d b).ι ≫
        (nativeCyclicChartOpen W n hu P Q d).ι ≫ structureMorphism W
  rw [nativeCyclicOverlapSwap_over_assoc]

#print axioms nativeCyclicOverlapProjection_hom_ext
#print axioms nativeCyclicQuotientOverlapEmbeddings_ground
end VasiuICM.WeierstrassCubic
