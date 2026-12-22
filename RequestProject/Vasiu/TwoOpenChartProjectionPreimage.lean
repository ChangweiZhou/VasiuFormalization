import RequestProject.Vasiu.TwoOpenChartGluingIntersection

/-! The source chart is the actual preimage of its glued target chart when
the two local preimages of the common overlap have been proved. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u
variable {X Q01 : Scheme.{u}} {Q : Fin 2 → Scheme.{u}}
variable (e : ∀ b, Q01 ⟶ Q b) [∀ b, IsOpenImmersion (e b)]
variable (U : Fin 2 → X.Opens) (q : X ⟶ twoOpenChartGlue e)
variable (ql : ∀ b, (U b).toScheme ⟶ Q b)
variable (hql : ∀ b, (U b).ι ≫ q = ql b ≫ twoOpenChartInclusion e b)
variable (hcover : ∀ x : X, ∃ b, x ∈ U b)
variable (hov : ∀ b d, b ≠ d → ql b ⁻¹ᵁ (e b).opensRange = (U b).ι ⁻¹ᵁ U d)

include hql hcover hov in
theorem twoOpenChartProjection_preimage (b : Fin 2) :
    q ⁻¹ᵁ (twoOpenChartInclusion e b).opensRange = U b := by
  ext x
  obtain ⟨d, hd⟩ := hcover x
  let y : (U d).toScheme := ⟨x, hd⟩
  have heq : q x = twoOpenChartInclusion e d (ql d y) :=
    congrArg (fun f : (U d).toScheme ⟶ twoOpenChartGlue e => f y) (hql d)
  change q x ∈ Set.range (twoOpenChartInclusion e b) ↔ x ∈ U b
  by_cases hdb : d = b
  · subst b
    constructor
    · intro _; exact hd
    · intro _; exact ⟨ql d y, heq.symm⟩
  · rw [heq, twoOpenChartInclusion_mem_range_iff e hdb]
    exact Iff.of_eq (congrArg (fun V : (U d).toScheme.Opens => y ∈ V) (hov d b hdb))

include hql hcover hov in
theorem twoOpenChartProjection_isPullback (b : Fin 2) :
    IsPullback (ql b) (U b).ι (twoOpenChartInclusion e b) q := by
  apply IsOpenImmersion.isPullback _ _ _ _ (hql b)
  simpa only [Scheme.Opens.opensRange_ι] using!
    twoOpenChartProjection_preimage e U q ql hql hcover hov b

#print axioms twoOpenChartProjection_preimage
#print axioms twoOpenChartProjection_isPullback
end VasiuICM
