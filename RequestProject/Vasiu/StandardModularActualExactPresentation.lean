import RequestProject.Vasiu.StandardModularActualVa3Component

/-!
# Va3 6.2.3's component presentation at the exact actual generic objects

Informal source references.

* `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712 (the component step) and line
  664 (`K₀ = W(𝔽)[1/p]`).
* `Va3_src/Va3_2003.tex`, §3.2.7(2), (3): the adjoint replacement and the
  toric-part replacement.

`StandardModularActualVa3Component.actualBoundaryPresentation` builds Va3's
component presentation at the boundary carrying the three actual generic
objects *from three presentations supplied by the caller*.  This module removes
the caller entirely at the **exact** production package
(`StandardModularExactGenericPackage.exactModularGenericPackage`):

* `exactCoverObjectPresentation` — the Hodge-cover object is the fine
  level-three modular scheme, for which connectedness and Va3's `K₀` clause are
  the theorems of `StandardModularVa3K0ComponentConnectedness` (this is the
  presentation `levelThreeGenericObjectPresentation`, at the exact cover index);
* `exactTargetObjectPresentation` — the toric-target object is transported to
  the cover object along the actual class-set isomorphism of Round 2
  (`StandardModularExactGenericObjects.targetToCoverIso`), so its connectedness
  and `K₀` clause are the cover's;
* `exactAdjointConnected` — the actual adjoint object `Spec R^σ` is connected,
  its coordinate ring being a subalgebra of a domain;
* `exactModularBoundaryPresentation` — **the argument-free component
  presentation** at `actualModularBoundary (exactModularGenericPackage …)`, for
  `p ≥ 5`.

Va3's `K₀` clause is *not* asserted for the adjoint object: after the
reindexing of `ModularGenericPresentation` the clause is required exactly at the
two indices whose generic objects the component step inspects (the Hodge-cover
and toric-target ones).  Nothing here assumes that the three objects agree, and
nothing here assumes the cover-to-adjoint comparison is invertible — it is not
(`actualModularBoundary_coverToAdjoint_not_isIso`).
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularActualExactPresentation

open CategoryTheory AlgebraicGeometry Limits
open ModularCurveLiteralSemantics StandardModularFixedModelBoundary
open StandardModularFixedGenericK0Components
open StandardModularExactGenericObjects StandardModularAdjointGenericObject
open StandardModularExactGenericPackage StandardModularActualGenericBoundary
open StandardModularVa3GenericBoundaryComponent StandardModularHeckeVa3Component

variable {p : ℕ} {hp : p.Prime} [Fact p.Prime]

/-! ## 1. The Hodge-cover and toric-target objects -/

/-- **The exact Hodge-cover generic object is presented by the fine level-three
modular scheme.**

At the exact production index the cover object *is* the fine level-three modular
scheme over `Spec ℚ`, so the presentation is the one already established for it:
connectedness of the level-three coordinate ring and Va3 6.2.3's `K₀` clause at
`K₀ = Frac(W(𝔽̄_p))`. -/
def exactCoverObjectPresentation (hp3 : p ≠ 3) :
    GenericObjectPresentation p hp (coverGenericObject p hp) :=
  levelThreeGenericObjectPresentation p hp hp3

/-- **The exact toric-target generic object is presented by the same scheme.**

Va3 §3.2.7(3)'s toric-target object is the class-set coproduct of copies of the
Hodge cover, and at the exact production level that class set is a singleton
(`StandardModularExactGenericObjects.targetToCoverIso`, the actual
toric-target-to-cover scheme isomorphism).  Connectedness and the `K₀` clause
are therefore transported from the cover. -/
def exactTargetObjectPresentation (five_le_p : 5 ≤ p) (hp3 : p ≠ 3) :
    GenericObjectPresentation p hp (targetGenericObject p hp) where
  W := (exactCoverObjectPresentation (p := p) (hp := hp) hp3).W
  wq := (exactCoverObjectPresentation (p := p) (hp := hp) hp3).wq
  iso := targetToCoverIso p hp five_le_p ≪≫
    (exactCoverObjectPresentation (p := p) (hp := hp) hp3).iso
  isoOver := by
    have h := (exactCoverObjectPresentation (p := p) (hp := hp) hp3).isoOver
    rw [Iso.trans_hom, targetToCoverIso_hom, Category.assoc, ← h,
      ← Category.assoc, targetToCoverHom_over]
  connectedW := (exactCoverObjectPresentation (p := p) (hp := hp) hp3).connectedW
  k0 := (exactCoverObjectPresentation (p := p) (hp := hp) hp3).k0

/-! ## 2. The actual adjoint object -/

/-- The deck invariants of the fine level-three coordinate ring form a domain:
they are a subalgebra of one. -/
instance adjointSubalgebra_isDomain : IsDomain adjointSubalgebra :=
  inferInstance

/-- **The actual adjoint generic object `Spec R^σ` is connected.**

It is the spectrum of a domain — the invariants of the deck involution inside
the fine level-three coordinate ring.  No `K₀` clause is claimed for it: Va3's
component step inspects the components of the Hodge-cover and toric-target
objects only. -/
theorem exactAdjointConnected :
    ConnectedSpace (Spec (CommRingCat.of adjointSubalgebra)) :=
  connectedSpace_Spec_of_isDomain _

omit [Fact p.Prime] in
/-- The actual adjoint object over `Spec ℚ`, as the presentation records it. -/
theorem exactAdjointIsoOver :
    (adjointGenericObject p hp).structureMorphism ≫ (genericBaseRatIso p hp).hom =
      (Iso.refl (adjointGenericObject p hp).carrier).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ adjointSubalgebra)) := by
  rw [Iso.refl_hom, Category.id_comp]
  show adjointStructureMorphism p hp ≫ (genericBaseRatIso p hp).hom = _
  rw [adjointStructureMorphism, Category.assoc,
    ratToGenericBase_comp_genericBaseRatIso_hom, Category.comp_id]

/-! ## 3. The argument-free presentation at the exact package -/

/-- The scheme over `Spec ℚ` attached to each modular datum index by the exact
package: the fine level-three scheme at the Hodge-cover and toric-target
indices, and `Spec R^σ` at the adjoint index. -/
def exactW (hp3 : p ≠ 3) : boundary.Datum → Scheme.{0}
  | .cover => (exactCoverObjectPresentation (p := p) (hp := hp) hp3).W
  | .adjoint => Spec (CommRingCat.of adjointSubalgebra)
  | .target => (exactCoverObjectPresentation (p := p) (hp := hp) hp3).W

/-- Its structure morphism over `Spec ℚ`. -/
def exactWq (hp3 : p ≠ 3) :
    (X : boundary.Datum) → exactW (p := p) (hp := hp) hp3 X ⟶ Spec (CommRingCat.of ℚ)
  | .cover => (exactCoverObjectPresentation (p := p) (hp := hp) hp3).wq
  | .adjoint => Spec.map (CommRingCat.ofHom (algebraMap ℚ adjointSubalgebra))
  | .target => (exactCoverObjectPresentation (p := p) (hp := hp) hp3).wq

/-- **Va3 6.2.3's component presentation at the boundary carrying the exact
actual generic objects, with no caller input.**

The three attached objects are the actual Hodge cover, the actual adjoint
quotient `Spec R^σ` and the actual toric-target class-set object; all three are
connected, and Va3's `K₀` clause holds at the two indices at which the component
step uses it. -/
def exactModularBoundaryPresentation (five_le_p : 5 ≤ p) :
    ModularGenericPresentation p hp
      (actualModularBoundary (exactModularGenericPackage p hp five_le_p)) where
  W := exactW (p := p) (hp := hp) (by omega)
  wq := exactWq (p := p) (hp := hp) (by omega)
  connectedW X := by
    cases X
    · exact (exactCoverObjectPresentation (p := p) (hp := hp) (by omega)).connectedW
    · exact exactAdjointConnected
    · exact (exactCoverObjectPresentation (p := p) (hp := hp) (by omega)).connectedW
  k0 X hX := by
    cases X
    · exact fun incl h pt hr =>
        (exactCoverObjectPresentation (p := p) (hp := hp) (by omega)).k0 incl h pt hr
    · exact absurd rfl hX
    · exact fun incl h pt hr =>
        (exactTargetObjectPresentation (p := p) (hp := hp) five_le_p (by omega)).k0
          incl h pt hr
  exists_iso := by
    intro G H X v hv
    subst hv
    cases X
    · rw [actualModularBoundary_cover (exactModularGenericPackage p hp five_le_p) G H]
      exact ⟨(exactCoverObjectPresentation (p := p) (hp := hp) (by omega)).iso,
        genericBaseRatIso p hp,
        (exactCoverObjectPresentation (p := p) (hp := hp) (by omega)).isoOver⟩
    · rw [actualModularBoundary_adjoint (exactModularGenericPackage p hp five_le_p) G H]
      exact ⟨Iso.refl _, genericBaseRatIso p hp, exactAdjointIsoOver⟩
    · rw [actualModularBoundary_target (exactModularGenericPackage p hp five_le_p) G H]
      exact ⟨(exactTargetObjectPresentation (p := p) (hp := hp) five_le_p (by omega)).iso,
        genericBaseRatIso p hp,
        (exactTargetObjectPresentation (p := p) (hp := hp) five_le_p (by omega)).isoOver⟩

end StandardModularActualExactPresentation
end VasiuICM
