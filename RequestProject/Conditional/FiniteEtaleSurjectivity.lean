import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# A nonempty finite étale morphism onto a connected base is surjective

Informal source reference: `Va3_src/Va3_2003.tex`, 3.2.3 2) — the full prime-to-`p`
object is a pro-étale cover of a finite level, i.e. the projective limit of a tower
whose transition morphisms are **finite étale surjective**.

Every producer of such a tower that this project can draw on — including the
finite-level moduli producers of the FLT donor corpus, whose level-forgetting
theorems conclude `IsFinite π ∧ Etale π` — supplies finiteness and étaleness but
*not* surjectivity.  This module shows that on a connected base the third
condition is not independent data: the image of a finite étale morphism is open
(flat + locally of finite presentation) and closed (finite morphisms are
universally closed), hence clopen, hence everything as soon as the source is
nonempty.

The lemma is true and stays available for genuinely connected towers, but it is
**not** used on the Shimura production path: finite-level Shimura varieties are not
geometrically connected in general, so connectedness is not a source fact (audit
item 10 of `docs/HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).  There the
transition surjectivity is derived from the quotient projections instead
(`FiniteLevel.surjective_transition_of_surjective_proj`,
`ProEtale.FiniteEtaleTower.ofSurjectiveCone`).
-/

namespace VasiuICM
namespace FiniteEtaleSurjectivity

open AlgebraicGeometry CategoryTheory

universe u

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The image of a finite étale morphism is closed: a finite morphism is
universally closed. -/
theorem isClosed_range_of_isFinite [IsFinite f] : IsClosed (Set.range f.base) := by
  simpa using! f.isClosedMap Set.univ isClosed_univ

/-- The image of an étale morphism is open: étale morphisms are flat and locally
of finite presentation, hence universally open. -/
theorem isOpen_range_of_etale [Etale f] : IsOpen (Set.range f.base) :=
  f.isOpenMap.isOpen_range

/-- **A finite étale morphism with nonempty source onto a connected base is
surjective.** -/
theorem surjective_of_etale_of_isFinite [Etale f] [IsFinite f]
    [PreconnectedSpace Y] [Nonempty X] : Surjective f := by
  refine ⟨?_⟩
  rw [← Set.range_eq_univ]
  exact IsClopen.eq_univ ⟨isClosed_range_of_isFinite f, isOpen_range_of_etale f⟩
    (Set.range_nonempty _)

/-- The packaged form consumed by the tower interfaces: finiteness and étaleness
alone give the full `Etale ∧ IsFinite ∧ Surjective` transition clause. -/
theorem etale_and_isFinite_and_surjective [Etale f] [IsFinite f]
    [PreconnectedSpace Y] [Nonempty X] :
    Etale f ∧ IsFinite f ∧ Surjective f :=
  ⟨‹_›, ‹_›, surjective_of_etale_of_isFinite f⟩

/-! ## Non-vacuity and necessity of the hypotheses -/

/-- The hypothesis set is satisfiable, so the theorem is not vacuous. -/
example : Surjective (𝟙 (Spec (CommRingCat.of ℤ))) :=
  surjective_of_etale_of_isFinite _

/-- `Nonempty X` cannot be dropped: a morphism out of an empty scheme onto a
nonempty base is never surjective, however finite and étale it is. -/
theorem not_surjective_of_isEmpty [IsEmpty X] [Nonempty Y] : ¬ Surjective f := by
  rintro ⟨h⟩
  exact IsEmpty.elim ‹IsEmpty X› (h (Classical.arbitrary Y)).choose

end FiniteEtaleSurjectivity
end VasiuICM
