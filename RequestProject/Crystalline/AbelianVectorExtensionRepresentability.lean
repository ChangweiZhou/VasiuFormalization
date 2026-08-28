import RequestProject.Crystalline.AbelianUniversalVectorExtension
import RequestProject.Crystalline.LocallyFreeVectorExtensionClassification

/-!
# The abelian-scheme boundary, expressed through representability

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I: the universal extension is
  constructed by classifying the vector extensions of `A` and proving that the
  classifying functor is representable.
* W. Messing, LNM 264, Ch. IV; Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2.

Round M-CRYS 6B left exactly one source-facing existence boundary for an
abelian scheme `A` over `Spec R`:

```text
AbelianSchemeUniversalVectorExtensionExists A
  = ∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X.
```

`RequestProject/Crystalline/VectorExtensionClassification.lean` reduces that
statement to the classical Mazur–Messing representability theorem.  This file
transports the reduction to the abelian-scheme boundary itself, in both
directions.  No dual abelian scheme, no `Pic⁰`, no coherent cohomology and no
`Hom`-into-Witt candidate is used.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {R : CommRingCat.{u}}

/-! ## The corrected (round M-CRYS 6D) abelian bridge

The bridge below is the one the project stands behind: its hypotheses are the
corrected, locally-free representability theorem and nothing else.  In
particular it does **not** mention `LocallyFreeVectorGroupsAreFree`, which is
false over a general base and was (wrongly) part of the round-6C bridge kept
below for the record. -/

/-- **The abelian-scheme existence boundary, from locally free
representability** (proved, round M-CRYS 6D).

For an actual abelian scheme `A` over `Spec R`, the corrected Mazur–Messing
representability theorem — pushouts of vector extensions by *finite locally
free* vector groups exist, and some finite locally free vector group `K` carries
a rigid extension representing the classifying functor `V ↦ Ext(A, V)` on the
actual source category — implies the round-6B source-facing existence boundary
`AbelianSchemeUniversalVectorExtensionExists A`.

No global-freeness bridge occurs: an arbitrary Messing extension of `A` enters
the classification through its own locally free kernel. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_representabilityLocallyFree
    (A : AbelianSchemeCore (Spec R))
    (h : MazurMessingRepresentabilityTheoremLocallyFree A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  messingUniversalVectorExtensionExists_of_representabilityLocallyFree h

/-! ## The superseded round-6C bridge (finite free category)

The next theorem is **retracted as the final existence theorem**: its category
of vector groups is the finite *free* one, so it needs the generally false
`LocallyFreeVectorGroupsAreFree (Spec R)`.  It is kept because it is
mathematically correct as stated, and because the finite free classification is
a genuine specialization of the corrected one
(`extVecRepresentation_of_locallyFree`); it must not be used as the
source-facing bridge. -/

/-- **The reduction, in the direction that matters** (proved): for an actual
abelian scheme `A` over `Spec R`, the classical Mazur–Messing representability
theorem for `A` — pushouts of vector extensions exist, and some finite free
vector group `V(O^k)` carries a rigid extension representing the classifying
functor `ExtVec_A` — together with the (explicitly carried, unproved) statement
that finite locally free vector groups over `Spec R` are globally free, implies
the round-6B source-facing existence boundary
`AbelianSchemeUniversalVectorExtensionExists A`.

This is the precise sense in which round M-CRYS 6C replaces "there exists some
universal extension" by a sharper classical statement. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_representability
    (A : AbelianSchemeCore (Spec R))
    (hfree : LocallyFreeVectorGroupsAreFree (Spec R))
    (h : MazurMessingRepresentabilityTheorem A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  messingUniversalVectorExtensionExists_of_representability hfree h

/-- **The converse direction** (proved): if the universal vector extension
`E(A)` of an abelian scheme exists and its kernel is identified with a finite
free vector group `V(O^k)`, then — given pushouts and the short five lemma —
the classifying functor `ExtVec_A` is represented by `V(O^k)`.

The kernel identification is an explicit hypothesis: `ker E(A)` is only known to
be finite *locally* free (`isVectorGroupLocally_universalVectorKernel`). -/
theorem vectorExtensionFunctorRepresentedBy_of_abelianUVE
    (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A)
    (H : VectorExtensionPushoutRepresentability A.toCommGroupSchemeOver)
    (hfive : ExtensionShortFiveLemma A.toCommGroupSchemeOver) {k : Type u} [Finite k]
    (kerIso : GroupSchemeIsoOver (universalVectorKernel A h) (vectorGroupOn k (Spec R))) :
    VectorExtensionFunctorRepresentedBy H k :=
  extVecRepresentation_of_universal_extension H hfive
    ⟨universalVectorExtension A h, kerIso⟩ (isUniversal_universalVectorExtension A h)

/-- **The converse of the corrected bridge** (proved, round M-CRYS 6D): if the
universal vector extension `E(A)` of an abelian scheme exists, then — given
pushouts and the short five lemma in the locally free category — the classifying
functor `V ↦ Ext(A, V)` is represented by the *actual* kernel of `E(A)`.

Unlike the round-6C converse below, this needs **no** identification of
`ker E(A)` with a finite free vector group: the kernel is a locally free vector
group (`isVectorGroupLocally_universalVectorKernel`), hence already an object of
the source category. -/
theorem vectorExtensionFunctorRepresentedByLocallyFree_of_abelianUVE
    (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A)
    (H : VectorExtensionPushoutRepresentabilityLocallyFree A.toCommGroupSchemeOver)
    (hfive : ExtensionShortFiveLemmaLocallyFree A.toCommGroupSchemeOver) :
    VectorExtensionFunctorRepresentedByLocallyFree H
      ⟨universalVectorKernel A h, isVectorGroupLocally_universalVectorKernel A h⟩ :=
  vectorExtensionFunctorRepresentedByLocallyFree_of_universal H hfive
    (MessingVectorExtension.toByGroup (universalVectorExtension A h))
    (isUniversal_universalVectorExtension A h)

/-- The two statements of this file are about one and the same boundary: the
source-facing abelian existence statement is the Messing existence statement for
`A`, as recorded in round M-CRYS 6B. -/
theorem abelianSchemeUniversalVectorExtensionExists_eq_messing
    (A : AbelianSchemeCore (Spec R)) :
    AbelianSchemeUniversalVectorExtensionExists A
      = MessingUniversalVectorExtensionExistsStatement A.toCommGroupSchemeOver := rfl

end Messing
end Dieudonne
end Va3
