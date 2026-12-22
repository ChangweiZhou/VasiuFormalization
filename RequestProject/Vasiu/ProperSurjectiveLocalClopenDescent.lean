import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! A genuine topological descent step for closed-fibre clopen effectivity.
The clopen lift on the proper cover is an EXPLICIT hypothesis. No henselian
or projective effectivity theorem is asserted here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- A closed subset of a proper scheme over a local ring is empty if it misses
its actual closed fibre. -/
theorem proper_local_closed_empty_of_closedFibre_empty
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [IsProper p]
    (Z : Set X) (hZ : IsClosed Z)
    (hempty : ∀ x ∈ Z, p x ≠ IsLocalRing.closedPoint R) : Z = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hc : IsClosed (p '' Z) := p.isClosedMap Z hZ
  have hm : IsLocalRing.closedPoint R ∈ p '' Z :=
    (IsLocalRing.specializes_closedPoint (p x)).mem_closed hc ⟨x,hx,rfl⟩
  obtain ⟨z,hz,he⟩ := hm
  exact hempty z hz he

/-- If a clopen subset of a proper surjective cover is saturated on the
closed fibre, properness makes it saturated everywhere and its image clopen.
All maps are the original maps over the same local coefficient ring. -/
theorem properSurjective_local_clopen_image
    {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (π : Y ⟶ X)
    [IsProper p] [IsProper π] [Surjective π]
    (U : Set Y) (hU : IsClopen U)
    (hsat : ∀ y z : Y, p (π y) = IsLocalRing.closedPoint R →
      π y = π z → (y ∈ U ↔ z ∈ U)) :
    IsClopen (π '' U) ∧ π ⁻¹' (π '' U) = U := by
  have hA : IsClosed (π '' U) := π.isClosedMap U hU.1
  have hB : IsClosed (π '' Uᶜ) := π.isClosedMap Uᶜ hU.2.isClosed_compl
  have hdisj : (π '' U) ∩ (π '' Uᶜ) = ∅ := by
    apply proper_local_closed_empty_of_closedFibre_empty p _ (hA.inter hB)
    intro x hx he
    obtain ⟨y,hy,hyx⟩ := hx.1
    obtain ⟨z,hz,hzx⟩ := hx.2
    exact hz ((hsat y z (by simpa only [hyx] using! he) (hyx.trans hzx.symm)).mp hy)
  have hcomp : (π '' U)ᶜ = π '' Uᶜ := by
    apply Set.Subset.antisymm
    · exact Set.subset_image_compl π.surjective
    · intro x hx hxA
      have : x ∈ (π '' U) ∩ (π '' Uᶜ) := ⟨hxA,hx⟩
      rw [hdisj] at this
      exact this
  refine ⟨⟨hA,?_⟩,?_⟩
  · rw [← isClosed_compl_iff,hcomp]
    exact hB
  · ext y
    constructor
    · intro hy
      by_contra hn
      have hx : π y ∈ (π '' U) ∩ (π '' Uᶜ) := ⟨hy,⟨y,hn,rfl⟩⟩
      rw [hdisj] at hx
      exact hx
    · intro hy
      exact ⟨y,hy,rfl⟩

/-- A clopen lift of the pulled-back closed-fibre partition on the proper
cover therefore yields a literal clopen lift on the original target. -/
theorem properSurjective_local_closedFibre_clopen_descends
    {R : Type u} [CommRing R] [IsLocalRing R] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (π : Y ⟶ X)
    [IsProper p] [IsProper π] [Surjective π]
    (W : Set X) (U : Set Y) (hU : IsClopen U)
    (htrace : ∀ y : Y, p (π y) = IsLocalRing.closedPoint R →
      (y ∈ U ↔ π y ∈ W)) :
    ∃ V : Set X, IsClopen V ∧ ∀ x : X,
      p x = IsLocalRing.closedPoint R → (x ∈ V ↔ x ∈ W) := by
  obtain ⟨hcl,hsat⟩ := properSurjective_local_clopen_image p π U hU (by
    intro y z hy he
    rw [htrace y hy,htrace z (he ▸ hy),he])
  refine ⟨π '' U,hcl,?_⟩
  intro x hx
  obtain ⟨y,rfl⟩ := π.surjective x
  have hy : π y ∈ π '' U ↔ y ∈ U := by
    change y ∈ π ⁻¹' (π '' U) ↔ y ∈ U
    rw [hsat]
  exact hy.trans (htrace y hx)

end VasiuICM
#print axioms VasiuICM.proper_local_closed_empty_of_closedFibre_empty
#print axioms VasiuICM.properSurjective_local_clopen_image
#print axioms VasiuICM.properSurjective_local_closedFibre_clopen_descends
