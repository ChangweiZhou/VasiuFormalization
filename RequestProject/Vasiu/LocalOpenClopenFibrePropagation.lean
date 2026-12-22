import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Connected.Clopen

/-! Actual clopen propagation over a local base. Openness, not properness,
propagates both nonempty sides from the closed fibre to every ordinary fibre.
No clopen lift is manufactured here, and no geometric bad-locus openness is
asserted. The base may be the localization of a completion at its residue point;
there is no assumption that the entire completion is local. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
namespace VasiuICM

/-- Membership in the image is exactly nonemptiness on the actual scheme fibre. -/
theorem scheme_fibre_preimage_nonempty_iff_image
    {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Set X) (s : Y) :
    ((p.fiberι s) ⁻¹' U).Nonempty ↔ s ∈ p '' U := by
  constructor
  · rintro ⟨x, hx⟩
    have hr : p.fiberι s x ∈ Set.range (p.fiberι s) := ⟨x, rfl⟩
    rw [p.range_fiberι s] at hr
    exact ⟨p.fiberι s x, hx, hr⟩
  · rintro ⟨x, hx, hs⟩
    have hr : x ∈ Set.range (p.fiberι s) := by
      rw [p.range_fiberι s]
      exact hs
    obtain ⟨y, hy⟩ := hr
    exact ⟨y, by simpa only [Set.mem_preimage, hy] using! hx⟩

/-- An open image containing the closed point of a local spectrum is all of it. -/
theorem local_openMap_image_eq_univ_of_closedPoint_mem
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (hp : IsOpenMap p)
    (U : Set X) (hU : IsOpen U)
    (hc : IsLocalRing.closedPoint R ∈ p '' U) : p '' U = Set.univ := by
  apply Set.eq_univ_of_forall
  intro s
  exact (IsLocalRing.specializes_closedPoint s).mem_open (hp U hU) hc

/-- A given global clopen decomposition whose two sides meet the closed fibre
has two nonempty clopen sides on each actual ordinary fibre. -/
theorem local_openMap_clopen_split_all_fibres
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (hp : IsOpenMap p)
    (U : Set X) (hU : IsClopen U)
    (hleft : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' U).Nonempty)
    (hright : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' Uᶜ).Nonempty)
    (s : Spec (.of R)) :
    IsClopen ((p.fiberι s) ⁻¹' U) ∧
      ((p.fiberι s) ⁻¹' U).Nonempty ∧
      ((p.fiberι s) ⁻¹' Uᶜ).Nonempty := by
  have hA : p '' U = Set.univ :=
    local_openMap_image_eq_univ_of_closedPoint_mem p hp U hU.2
      ((scheme_fibre_preimage_nonempty_iff_image p U _).mp hleft)
  have hB : p '' Uᶜ = Set.univ :=
    local_openMap_image_eq_univ_of_closedPoint_mem p hp Uᶜ hU.1.isOpen_compl
      ((scheme_fibre_preimage_nonempty_iff_image p Uᶜ _).mp hright)
  refine ⟨hU.preimage (p.fiberι s).continuous, ?_, ?_⟩
  · apply (scheme_fibre_preimage_nonempty_iff_image p U s).mpr
    rw [hA]
    trivial
  · apply (scheme_fibre_preimage_nonempty_iff_image p Uᶜ s).mpr
    rw [hB]
    trivial

/-- Openness propagates a lifted closed-fibre disconnection to every fibre. -/
theorem local_openMap_not_preconnected_fibres
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) (hp : IsOpenMap p)
    (U : Set X) (hU : IsClopen U)
    (hleft : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' U).Nonempty)
    (hright : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' Uᶜ).Nonempty)
    (s : Spec (.of R)) : ¬ PreconnectedSpace (p.fiber s) := by
  intro hconn
  letI : PreconnectedSpace (p.fiber s) := hconn
  obtain ⟨hc, hl, x, hx⟩ :=
    local_openMap_clopen_split_all_fibres p hp U hU hleft hright s
  have he : (p.fiberι s) ⁻¹' U = Set.univ := hc.eq_univ hl
  have hxU : x ∈ (p.fiberι s) ⁻¹' U := by rw [he]; trivial
  exact hx hxU

/-- In particular, this applies to the original flat locally finitely presented
family over a local ring. The global clopen lift remains an explicit input. -/
theorem local_flat_lfp_not_preconnected_fibres
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of R)) [Flat p] [LocallyOfFinitePresentation p]
    (U : Set X) (hU : IsClopen U)
    (hleft : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' U).Nonempty)
    (hright : ((p.fiberι (IsLocalRing.closedPoint R)) ⁻¹' Uᶜ).Nonempty)
    (s : Spec (.of R)) : ¬ PreconnectedSpace (p.fiber s) :=
  local_openMap_not_preconnected_fibres p p.isOpenMap U hU hleft hright s

end VasiuICM

#print axioms VasiuICM.local_openMap_clopen_split_all_fibres
#print axioms VasiuICM.local_flat_lfp_not_preconnected_fibres
