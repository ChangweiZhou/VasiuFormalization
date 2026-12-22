import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Actual fibre-product chart coverage from open chart preimage identities.
The native range-of-pullback-map theorem retains the scheme fibre-product
points, not just their pairs of projections. Universe 0. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace VasiuICM
variable {X Y : Scheme} (q : X ⟶ Y) {B : Type}
variable (U : B → X.Opens) (V : B → Scheme)
variable (j : ∀ b, V b ⟶ Y) [∀ b, IsOpenImmersion (j b)]
variable (ql : ∀ b, (U b).toScheme ⟶ V b)
variable (hc : ∀ b, ql b ≫ j b = (U b).ι ≫ q)

def openChartFibreProductMap (b : B) :
    pullback (ql b) (ql b) ⟶ pullback q q :=
  pullback.map _ _ _ _ (U b).ι (U b).ι (j b) (hc b) (hc b)

instance openChartFibreProductMap_isOpenImmersion (b : B) :
    IsOpenImmersion (openChartFibreProductMap q U V j ql hc b) := by
  unfold openChartFibreProductMap
  infer_instance

include hc in
theorem openChartFibreProductMap_cover
    (hpre : ∀ b, q ⁻¹ᵁ (j b).opensRange = U b)
    (hcover : ∀ x : X, ∃ b, x ∈ U b) (t : (pullback q q : Scheme)) :
    ∃ b, ∃ z : (pullback (ql b) (ql b) : Scheme),
      openChartFibreProductMap q U V j ql hc b z = t := by
  obtain ⟨b, hb⟩ := hcover (pullback.fst q q t)
  have ht : q (pullback.fst q q t) = q (pullback.snd q q t) :=
    congrArg (fun f : pullback q q ⟶ Y => f t) (pullback.condition (f := q) (g := q))
  have hb' : pullback.snd q q t ∈ U b := by
    rw [← hpre b] at hb ⊢
    change q (pullback.fst q q t) ∈ (j b).opensRange at hb
    change q (pullback.snd q q t) ∈ (j b).opensRange
    rwa [← ht]
  have hr : t ∈ Set.range (openChartFibreProductMap q U V j ql hc b) := by
    change t ∈ Set.range (pullback.map (ql b) (ql b) q q
      (U b).ι (U b).ι (j b) (hc b) (hc b))
    rw [Scheme.Pullback.range_map]
    exact ⟨⟨⟨pullback.fst q q t, hb⟩, rfl⟩,
      ⟨⟨pullback.snd q q t, hb'⟩, rfl⟩⟩
  obtain ⟨z, hz⟩ := hr
  exact ⟨b, z, hz⟩

#print axioms openChartFibreProductMap_cover
end VasiuICM
