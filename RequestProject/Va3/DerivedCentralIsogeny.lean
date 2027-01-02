import RequestProject.Concrete.AffineGroupMorphismProperties

/-!
# Decoupled derived-group central isogeny datum (Step 5B)

Extracts the pure algebraic-group content of `derivedMap_isCentralIsogeny` from
`Va3/Remark3214.lean` and `FiniteShimuraTripleMap` (`Conditional/CorrectedPreabelianTransferBase.lean`)
into a standalone module depending only on `RequestProject.Concrete.AffineGroupMorphismProperties`.

This cleanly separates the group-theoretic central-isogeny condition (`G₁^der → G₂^der`) from
Shimura-datum boundaries, reflex primes, and `Remark3214Statement`, providing the minimal interface
consumed by:
* `Va3/Remark3214.lean` (replacing target levels without altering the derived-group isogeny), and
* `OPEN-5` (`Va3 6.2.3`, `G₁ ⇒ G₂` central-isogeny invariance of SHS / ICM).
-/

noncomputable section

namespace VasiuICM.Va3

universe u v

/-- Pure algebraic-group package capturing a morphism `φ : G₁ → G₂` of affine group schemes over `k`
together with chosen closed subgroups `G₁^der ⊆ G₁`, `G₂^der ⊆ G₂` such that the restricted map
`derivedMap : G₁^der → G₂^der` is a central isogeny (finite flat central kernel + fppf surjective). -/
structure DerivedCentralIsogenyData {k : Type u} [CommRing k]
    (G₁ G₂ : AffineGroupHopf.{u, v} k) (hom : AffineGroupHopf.Hom G₁ G₂) where
  /-- The closed subgroup playing the role of `G₁^der`. -/
  sourceDerived : G₁.ClosedSubgroup
  /-- The closed subgroup playing the role of `G₂^der`. -/
  targetDerived : G₂.ClosedSubgroup
  /-- The induced morphism `G₁^der → G₂^der`. -/
  derivedMap : AffineGroupHopf.Hom sourceDerived.toAffineGroup targetDerived.toAffineGroup
  /-- The derived map is the restriction of `hom` along the closed-subgroup inclusions. -/
  derivedMap_commutes :
    AffineGroupHopf.Hom.comp hom sourceDerived.inclusion =
      AffineGroupHopf.Hom.comp targetDerived.inclusion derivedMap
  /-- The induced derived-group map is a central isogeny. -/
  derivedMap_isCentralIsogeny :
    AffineGroupHopf.Hom.IsCentralIsogeny derivedMap

namespace DerivedCentralIsogenyData

variable {k : Type u} [CommRing k] {G₁ G₂ : AffineGroupHopf.{u, v} k}
  {hom : AffineGroupHopf.Hom G₁ G₂}

/-- The kernel of `derivedMap` is central in `sourceDerived`. -/
theorem kernel_isCentral (d : DerivedCentralIsogenyData G₁ G₂ hom) :
    (AffineGroupHopf.Hom.kernel d.derivedMap).IsCentral :=
  d.derivedMap_isCentralIsogeny.central

/-- The coordinate algebra of `ker(derivedMap)` is finite over `k`. -/
theorem kernel_isFinite (d : DerivedCentralIsogenyData G₁ G₂ hom) :
    Module.Finite k (AffineGroupHopf.Hom.kernel d.derivedMap).toAffineGroup.Coord :=
  d.derivedMap_isCentralIsogeny.1.finite

/-- The coordinate algebra of `ker(derivedMap)` is flat over `k`. -/
theorem kernel_isFlat (d : DerivedCentralIsogenyData G₁ G₂ hom) :
    Module.Flat k (AffineGroupHopf.Hom.kernel d.derivedMap).toAffineGroup.Coord :=
  d.derivedMap_isCentralIsogeny.1.flat

/-- `derivedMap` is fppf surjective. -/
theorem isFppfSurjective (d : DerivedCentralIsogenyData G₁ G₂ hom) :
    d.derivedMap.IsFppfSurjective :=
  d.derivedMap_isCentralIsogeny.isFppfSurjective

/-- Any isomorphism of affine groups yields a canonical `DerivedCentralIsogenyData` with trivial
central kernel on the full group (or any matching closed subgroup). -/
def ofIsomorphism (G₁ G₂ : AffineGroupHopf.{u, v} k) (φ : AffineGroupHopf.Hom G₁ G₂)
    (_hφ : φ.IsIsomorphism)
    (sourceDerived : G₁.ClosedSubgroup) (targetDerived : G₂.ClosedSubgroup)
    (derivedMap : AffineGroupHopf.Hom sourceDerived.toAffineGroup targetDerived.toAffineGroup)
    (hcomm : AffineGroupHopf.Hom.comp φ sourceDerived.inclusion =
      AffineGroupHopf.Hom.comp targetDerived.inclusion derivedMap)
    (hiso : derivedMap.IsIsomorphism) :
    DerivedCentralIsogenyData G₁ G₂ φ where
  sourceDerived := sourceDerived
  targetDerived := targetDerived
  derivedMap := derivedMap
  derivedMap_commutes := hcomm
  derivedMap_isCentralIsogeny := hiso.isCentralIsogeny

end DerivedCentralIsogenyData

end VasiuICM.Va3
