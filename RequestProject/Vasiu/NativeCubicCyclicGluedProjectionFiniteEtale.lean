import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionPullbacks

/-! Global finite étale surjectivity of the literal cyclic quotient projection,
using its produced actual chart pullback squares and native locality at target.
Neither cartesianness nor any global morphism property is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

def nativeCyclicGluedQuotientOpenCover :
    (nativeCyclicGluedQuotient W n hu P Q hn hb).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 2)
    (nativeCyclicQuotientChartPair W n hu P Q hn hb)
    (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb)
    (nativeCyclicGluedQuotientInclusion_jointly_surjective W n hu P Q hn hb)
    (fun _ => inferInstance)

theorem nativeCyclicGluedQuotientProjection_finiteEtale_surjective :
    IsFinite (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) ∧
    Etale (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) ∧
    Surjective (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := by
  have hloc (T : MorphismProperty Scheme) [IsZariskiLocalAtTarget T]
      (hT : ∀ b : Fin 2, T (nativeCyclicLocalQuotientProjection W n hu P Q hn hb b)) :
      T (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) := by
    apply IsZariskiLocalAtTarget.of_openCover
      (nativeCyclicGluedQuotientOpenCover W n hu P Q hn hb)
    intro b
    change T (pullback.snd (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb b))
    have hpb := (nativeCyclicGluedQuotientProjection_isPullback W n hu P Q hn hb b).flip
    rw [← T.cancel_left_of_respectsIso hpb.isoPullback.hom, hpb.isoPullback_hom_snd]
    exact hT b
  exact ⟨hloc _ (fun b => (nativeCyclicLocalQuotientProjection_finiteEtale_surjective
    W n hu P Q hn hb b).1),
    hloc _ (fun b => (nativeCyclicLocalQuotientProjection_finiteEtale_surjective
      W n hu P Q hn hb b).2.1),
    hloc _ (fun b => (nativeCyclicLocalQuotientProjection_finiteEtale_surjective
      W n hu P Q hn hb b).2.2)⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicGluedQuotientProjection_finiteEtale_surjective
