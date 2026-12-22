import RequestProject.Vasiu.NativeCubicCyclicFibreGraphComparison
import RequestProject.Vasiu.NativeCubicCyclicGluedProjectionFiniteEtale
import RequestProject.Vasiu.OpenChartFibreGraphsIso
import RequestProject.Vasiu.SigmaGraphIsoDisjoint

/-! The literal global cyclic quotient fibre relation is the coproduct of
its original inverse-labelled translation graphs. Every local graph, chart,
cover and finite étale property is produced from the native full basis. -/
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

theorem nativeCyclicGluedQuotientGraphs_isIso :
    IsIso (Sigma.desc (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)) := by
  have hq := nativeCyclicGluedQuotientProjection_finiteEtale_surjective W n hu P Q hn hb
  letI := hq.1
  letI := hq.2.1
  letI : ∀ b : Fin 2, IsIso (Sigma.desc (nativeCyclicLocalFibreGraph W n hu P Q hn hb b)) :=
    nativeCyclicLocalFibreGraphs_isIso W n hu P Q hn hb
  letI : ∀ b : Fin 2, Surjective (Sigma.desc (nativeCyclicLocalFibreGraph W n hu P Q hn hb b)) :=
    fun b => ⟨(Sigma.desc (nativeCyclicLocalFibreGraph W n hu P Q hn hb b)).homeomorph.surjective⟩
  have hcover : ∀ x : projectiveScheme W, ∃ b : Fin 2,
      x ∈ nativeCyclicChartOpen W n hu P Q (b.val : ZMod n) := by
    intro x
    have hx : x ∈ (⨆ d : Fin 2, nativeCyclicChartOpen W n hu P Q (d.val : ZMod n)) := by
      rw [nativeCyclicChartOpen_iSup W n hu P Q hn hb]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp hx
  exact openChartFibreGraphs_isIso
    (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (fun b : Fin 2 => nativeCyclicChartOpen W n hu P Q (b.val : ZMod n))
    (fun b : Fin 2 => nativeCyclicChartQuotient W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicGluedNativeChartInclusion W n hu P Q hn hb)
    (fun b : Fin 2 => nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n))
    (nativeCyclicGluedNativeChartInclusion_projection W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph W n hu P Q hn hb)
    (nativeCyclicLocalFibreGraph W n hu P Q hn hb)
    (nativeCyclicLocalFibreGraph_into_global W n hu P Q hn hb)
    (nativeCyclicGluedQuotientGraph_fst W n hu P Q hn hb)
    (nativeCyclicGluedNativeChartInclusion_preimage W n hu P Q hn hb)
    hcover (fun b => sigmaDesc_ranges_pairwise_disjoint_of_isIso
      (nativeCyclicLocalFibreGraph W n hu P Q hn hb b))

#print axioms nativeCyclicGluedQuotientGraphs_isIso
end VasiuICM.WeierstrassCubic
