import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.Group.Action.Defs

/-! Saturated opens for a closed orbit quotient. No free
action, separatedness, or topology on the acting group is required. -/
noncomputable section
namespace VasiuICM
universe u v w t
variable {X : Type u} {Y : Type v} {Z : Type w} {G : Type t}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Group G] [MulAction G X]

/-- The open downstairs obtained by removing the image of the closed complement. -/
def invariantClosedQuotientOpenSet (q : X → Y) (f : X → Z) (V : Set Z) : Set Y :=
  (q '' (f ⁻¹' V)ᶜ)ᶜ

 theorem invariantClosedQuotientOpenSet_isOpen
    (q : X → Y) (hq : IsClosedMap q) (f : X → Z) (hf : Continuous f)
    (V : Set Z) (hV : IsOpen V) :
    IsOpen (invariantClosedQuotientOpenSet q f V) := by
  exact (hq _ (hV.preimage hf).isClosed_compl).isOpen_compl

 theorem invariantClosedQuotientOpenSet_preimage
    (q : X → Y)
    (horbit : ∀ x x' : X, q x = q x' → ∃ g : G, g • x = x')
    (f : X → Z) (hfinv : ∀ (g : G) (x : X), f (g • x) = f x)
    (V : Set Z) :
    q ⁻¹' invariantClosedQuotientOpenSet q f V = f ⁻¹' V := by
  ext x
  change (q x ∉ q '' (f ⁻¹' V)ᶜ) ↔ f x ∈ V
  constructor
  · intro hx
    by_contra hn
    exact hx ⟨x, hn, rfl⟩
  · intro hx
    rintro ⟨x', hx', heq⟩
    obtain ⟨g, hg⟩ := horbit x x' heq.symm
    apply hx'
    change f x' ∈ V
    rw [← hg, hfinv]
    exact hx

/-- For a surjective closed orbit map, every invariant inverse image of an
open is exactly the inverse image of an actual open downstairs. -/
 theorem invariantClosedQuotient_exists_open
    (q : X → Y) (hsurj : Function.Surjective q) (hq : IsClosedMap q)
    (horbit : ∀ x x' : X, q x = q x' → ∃ g : G, g • x = x')
    (f : X → Z) (hf : Continuous f)
    (hfinv : ∀ (g : G) (x : X), f (g • x) = f x)
    (V : Set Z) (hV : IsOpen V) :
    ∃ W : Set Y, IsOpen W ∧ q ⁻¹' W = f ⁻¹' V ∧ q '' (f ⁻¹' V) = W := by
  refine ⟨invariantClosedQuotientOpenSet q f V,
    invariantClosedQuotientOpenSet_isOpen q hq f hf V hV,
    invariantClosedQuotientOpenSet_preimage q horbit f hfinv V, ?_⟩
  rw [← invariantClosedQuotientOpenSet_preimage q horbit f hfinv V]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, hy, rfl⟩

end VasiuICM
#print axioms VasiuICM.invariantClosedQuotientOpenSet_preimage
#print axioms VasiuICM.invariantClosedQuotient_exists_open
