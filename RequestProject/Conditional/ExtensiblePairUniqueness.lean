import RequestProject.Conditional.GenericDominanceUniqueness
import RequestProject.Conditional.ExtensiblePairExtension

/-!
# Uniqueness in the extensible-pair extension property

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.1 1) and 3.2.3.2 a).

The extension property of [Va3, 3.2.3.2 a)] asks that every morphism `U → M` from the
open member of an extensible pair `(Y,U)` extend **uniquely** to `Y`.  As for the
extension property of [Va3, 3.2.3 3)] (`GenericDominance.hasExtensionProperty_of_exists`),
the uniqueness half is automatic for separated models and reduced test schemes: the open
`U` contains the generic fibre, which is dense in a flat `Y` over a domain, so two
extensions agreeing on `U` agree.  Only existence carries content.

## Contents

* `IsExtensiblePair.dense`, `IsExtensiblePair.isDominant_ι` — the open member is dense.
* `IsExtensiblePair.hom_ext` — morphisms to a separated model agreeing on `U` are equal.
* `hasExtensiblePairExtensionProperty_of_exists` — for a flat reduced test class and a
  separated model, existence implies the extensible-pair extension property.
-/

noncomputable section

namespace VasiuICM.ICMGeometry

open AlgebraicGeometry CategoryTheory

universe u

variable {O : Type u} [CommRing O] [IsDomain O]

/-- **The open member of an extensible pair is dense**: it contains the generic fibre,
which is dense in a scheme flat over a domain. -/
theorem IsExtensiblePair.dense {Y : Scheme.{u}} {fY : Y ⟶ baseScheme O} {U : Y.Opens}
    (h : IsExtensiblePair fY U) : Dense (U : Set Y) := by
  haveI : Flat fY := h.flat
  exact Dense.mono h.genericFibre_subset (genericFibreProj fY).denseRange

/-- The inclusion of the open member of an extensible pair is dominant. -/
theorem IsExtensiblePair.isDominant_ι {Y : Scheme.{u}} {fY : Y ⟶ baseScheme O}
    {U : Y.Opens} (h : IsExtensiblePair fY U) : IsDominant U.ι := by
  refine ⟨?_⟩
  change Dense (Set.range U.ι.base)
  rw [Scheme.Opens.range_ι]
  exact h.dense

/-- **Uniqueness for extensible pairs.**  Two `O`-morphisms from a reduced `Y` to a
separated model which agree on the open member of an extensible pair are equal. -/
theorem IsExtensiblePair.hom_ext {M Y : Scheme.{u}} {f : M ⟶ baseScheme O} [IsSeparated f]
    {fY : Y ⟶ baseScheme O} [IsReduced Y] {U : Y.Opens} (hU : IsExtensiblePair fY U)
    {v w : Y ⟶ M} (hv : v ≫ f = fY) (hw : w ≫ f = fY) (h : U.ι ≫ v = U.ι ≫ w) : v = w := by
  haveI := hU.isDominant_ι
  exact ext_of_isDominant_of_isSeparated f (by rw [hv, hw]) U.ι h

/-- The **existence half alone** of the extensible-pair extension property. -/
def HasExtensiblePairExtensionPropertyExistence (T : HealthyRegularTestClass O)
    {M : Scheme.{u}} (f : M ⟶ baseScheme O) : Prop :=
  ∀ ⦃Y : Scheme.{u}⦄ (fY : Y ⟶ baseScheme O), T.IsHealthyRegular fY →
    ∀ U : Y.Opens, IsExtensiblePair fY U →
      ∀ u : U.toScheme ⟶ M, u ≫ f = U.ι ≫ fY →
        ∃ v : Y ⟶ M, v ≫ f = fY ∧ U.ι ≫ v = u

/-- **Existence implies the extensible-pair extension property** for a flat reduced test
class and a separated model: the uniqueness half of [Va3, 3.2.3.2 a)] is automatic. -/
theorem hasExtensiblePairExtensionProperty_of_exists {T : HealthyRegularTestClass O}
    (hT : GenericDominance.IsFlatReducedTestClass T) {M : Scheme.{u}}
    (f : M ⟶ baseScheme O) [IsSeparated f]
    (hex : HasExtensiblePairExtensionPropertyExistence T f) :
    HasExtensiblePairExtensionProperty T f := by
  intro Y fY hY U hU u hu
  obtain ⟨v, hv, hvu⟩ := hex fY hY U hU u hu
  haveI := hT.reduced fY hY
  refine ⟨⟨v, hv⟩, hvu, ?_⟩
  rintro ⟨w, hw⟩ hwu
  exact Subtype.ext (hU.hom_ext hw hv (hwu.trans hvu.symm))

end VasiuICM.ICMGeometry
