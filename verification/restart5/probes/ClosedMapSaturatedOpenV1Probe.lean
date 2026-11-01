import Mathlib.Topology.Maps.Basic

/- The largest target subset whose entire preimage lies
inside U is open for a closed map. No surjectivity, orbit, or purity premise. -/
set_option autoImplicit false
namespace VasiuICM
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def closedMapSaturatedOpen (q : X → Y) (U : Set X) : Set Y :=
  (q '' Uᶜ)ᶜ

theorem closedMapSaturatedOpen_isOpen (q : X → Y) (hq : IsClosedMap q)
    (U : Set X) (hU : IsOpen U) : IsOpen (closedMapSaturatedOpen q U) :=
  (hq Uᶜ hU.isClosed_compl).isOpen_compl

theorem closedMapSaturatedOpen_preimage_subset (q : X → Y) (U : Set X) :
    q ⁻¹' closedMapSaturatedOpen q U ⊆ U := by
  intro x hx
  by_contra hnot
  exact hx ⟨x,hnot,rfl⟩

/-- Useful exact readback: membership means the whole fibre lies in U. -/
theorem mem_closedMapSaturatedOpen_iff (q : X → Y) (U : Set X) (y : Y) :
    y ∈ closedMapSaturatedOpen q U ↔ ∀ x, q x = y → x ∈ U := by
  constructor
  · intro hy x hxy
    by_contra hx
    exact hy ⟨x,hx,hxy⟩
  · intro h hy
    obtain ⟨x,hx,hxy⟩ := hy
    exact hx (h x hxy)
end VasiuICM
#print axioms VasiuICM.closedMapSaturatedOpen_isOpen
#print axioms VasiuICM.closedMapSaturatedOpen_preimage_subset
