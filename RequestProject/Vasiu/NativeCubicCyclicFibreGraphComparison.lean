import RequestProject.Vasiu.NativeCubicCyclicGluedFibreGraphs

/-! The original local inverse-labelled fibre graphs map to the actual
same global fibre graphs, with literal native chart inclusions. -/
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

def nativeCyclicFibreProductChartMap (b : Fin 2) :
    pullback (nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n))
      (nativeCyclicChartQuotientProjection W n hu P Q hn hb (b.val : ZMod n)) ⟶
    pullback (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
      (nativeCyclicGluedQuotientProjection W n hu P Q hn hb) :=
  openChartFibreProductMap (nativeCyclicGluedQuotientProjection W n hu P Q hn hb)
    (fun d : Fin 2 => nativeCyclicChartOpen W n hu P Q (d.val : ZMod n))
    (fun d : Fin 2 => nativeCyclicChartQuotient W n hu P Q hn hb (d.val : ZMod n))
    (nativeCyclicGluedNativeChartInclusion W n hu P Q hn hb)
    (fun d : Fin 2 => nativeCyclicChartQuotientProjection W n hu P Q hn hb (d.val : ZMod n))
    (nativeCyclicGluedNativeChartInclusion_projection W n hu P Q hn hb) b

@[reassoc] theorem nativeCyclicFibreProductChartMap_fst (b : Fin 2) :
    nativeCyclicFibreProductChartMap W n hu P Q hn hb b ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι := by
  simp only [nativeCyclicFibreProductChartMap, openChartFibreProductMap,
    pullback.map, pullback.lift_fst]

@[reassoc] theorem nativeCyclicFibreProductChartMap_snd (b : Fin 2) :
    nativeCyclicFibreProductChartMap W n hu P Q hn hb b ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι := by
  simp only [nativeCyclicFibreProductChartMap, openChartFibreProductMap,
    pullback.map, pullback.lift_snd]

@[reassoc] theorem nativeCyclicLocalFibreGraph_into_global (b : Fin 2)
    (c : Multiplicative (ZMod n)) :
    nativeCyclicLocalFibreGraph W n hu P Q hn hb b c ≫
      nativeCyclicFibreProductChartMap W n hu P Q hn hb b =
    (nativeCyclicChartOpen W n hu P Q (b.val : ZMod n)).ι ≫
      nativeCyclicGluedQuotientGraph W n hu P Q hn hb c := by
  apply pullback.hom_ext
  · simp only [Category.assoc, nativeCyclicFibreProductChartMap_fst,
      nativeCyclicLocalFibreGraph_fst_assoc, nativeCyclicGluedQuotientGraph_fst,
      Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, nativeCyclicFibreProductChartMap_snd,
      nativeCyclicLocalFibreGraph_snd_assoc, nativeCyclicGluedQuotientGraph_snd]
    exact nativeCyclicChartAction_ambient W n hu P Q hn hb (b.val : ZMod n) c⁻¹

#print axioms nativeCyclicLocalFibreGraph_into_global
end VasiuICM.WeierstrassCubic
