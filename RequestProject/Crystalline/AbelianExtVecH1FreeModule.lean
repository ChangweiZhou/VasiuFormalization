import RequestProject.Crystalline.AbelianExtVecH1Representation
import RequestProject.Crystalline.ModuleVectorGroupFree

/-!
# The representing vector group of an abelian scheme, built from an actual module

Informal source references.

* B. Mazur and W. Messing, *Universal extensions and one dimensional
  crystalline cohomology*, LNM 370, Ch. I §§1–2: for an abelian scheme
  `f : A → S` the functor `V ↦ Ext(A, V)` on locally free vector groups is
  represented by the vector group `V(M^∨)` of the dual of the finite locally
  free module `M = R¹f_*O_A`, and the universal extension is the extension
  classified by the identity of the representing object.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. IV §1.

## What this file adds (round M-CRYS 6G, §§5, 9, 10)

`RequestProject/Crystalline/AbelianExtVecH1Representation.lean` turns a natural
classification `Hom(K, −) ≃ Ext(A, −)` into an *actual* representing extension
and then into the actual universal Messing vector extension.  There the
representing vector group `K` is an abstract input.

Here the representing vector group is **constructed from an actual module**:
`RequestProject/Crystalline/ModuleVectorGroupFree.lean` builds, out of a finite
free `R`-module `N`, the actual group scheme `V(N) = Spec Sym_R(N)` over
`Spec R` and proves that it is an actual vector group, hence an actual
`LocallyFreeVectorGroup (Spec R)`.  Classically `N = (R¹f_*O_A)^∨`.

So the chain realized by this file is

```text
finite free module N            (classically (R¹f_*O_A)^∨)
   ↓  V(−) = Spec Sym(−)        (actual relative spectrum of the symmetric algebra)
K = V(N) : LocallyFreeVectorGroup (Spec R)
   ↓  natural classification Hom(K, −) ≃ Ext(A, −)
actual representing extension U : VectorExtensionByGroup A K
   ↓  rounds 6E + 6F
actual universal Messing vector extension
   ↓
AbelianSchemeUniversalVectorExtensionExists A.
```

Only the middle arrow — the coherent-cohomological classification itself — is an
input; it is audited in `ABELIAN_VECTOR_EXTENSION_H1_SOURCE_AUDIT.md`.  The
statement of the final theorem mentions no global-freeness bridge, no dual
abelian scheme, no `Hom`-into-Witt candidate, no `ω_{A^∨}` and no
caller-selected extension-class type.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {R : CommRingCat.{u}}

/-! ## 1. The classification datum with a constructed representing object -/

/-- **The relative-`H¹` classification datum with an actual module** (round
M-CRYS 6G §§5–7).

The datum consists of

* the pushout structure of round 6E,
* an actual finite free `R`-module `N` with an actual finite basis — classically
  `N = (R¹f_*O_A)^∨`, the dual of the coherent module `R¹f_*O_A` —, and
* the natural classification `Hom(V(N), V) ≃ Ext(A, V)` of vector extensions,
  stated for the *constructed* vector group `V(N) = Spec Sym_R(N)`.

Unlike `RelativeH1ExtVecDatum`, the representing object is not an abstract
input: it is the actual vector group of the actual module. -/
structure RelativeH1FreeModuleDatum (A : CommGroupSchemeOver (Spec R)) where
  /-- Pushouts of vector extensions along linear maps exist (round 6E). -/
  pushouts : VectorExtensionPushoutRepresentabilityLocallyFree A
  /-- The representing module, classically `(R¹f_*O_A)^∨`. -/
  N : Type u
  /-- Its additive structure. -/
  [addCommGroup : AddCommGroup N]
  /-- Its `R`-module structure. -/
  [module : Module R N]
  /-- The index type of a finite basis. -/
  index : Type u
  /-- Finiteness of the index type: `N` has finite rank. -/
  [fintype : Fintype index]
  /-- An actual finite basis of `N`. -/
  basis : Module.Basis index R N
  /-- The natural classification of vector extensions by the constructed vector
  group `V(N)`. -/
  representation : ExtVecNaturalRepresentationLF A pushouts
    (VasiuICM.locallyFreeVectorGroupOfBasis basis)

namespace RelativeH1FreeModuleDatum

variable {A : CommGroupSchemeOver (Spec R)}

attribute [instance] RelativeH1FreeModuleDatum.addCommGroup
  RelativeH1FreeModuleDatum.module RelativeH1FreeModuleDatum.fintype

/-- **The representing vector group of the datum**: the actual vector group
`V(N) = Spec Sym_R(N)` of the actual module `N`. -/
def K (D : RelativeH1FreeModuleDatum A) : LocallyFreeVectorGroup (Spec R) :=
  VasiuICM.locallyFreeVectorGroupOfBasis D.basis

@[simp] theorem K_toGroup (D : RelativeH1FreeModuleDatum A) :
    D.K.toGroup = VasiuICM.moduleVectorGroup R D.N := rfl

/-- The carrier of the representing vector group is the actual relative spectrum
of the actual symmetric algebra of `N`. -/
@[simp] theorem K_carrier (D : RelativeH1FreeModuleDatum A) :
    D.K.toGroup.carrier = Spec (VasiuICM.ModuleVectorGroup.symRing R D.N) := rfl

/-- The datum, read as an abstract relative-`H¹` classification datum. -/
def toRelativeH1ExtVecDatum (D : RelativeH1FreeModuleDatum A) : RelativeH1ExtVecDatum A :=
  ⟨D.pushouts, D.K, D.representation⟩

/-- **The actual universal extension attached to the datum**: an actual
extension of `A` by the actual vector group `V(N)`. -/
def universalExtension (D : RelativeH1FreeModuleDatum A) : VectorExtensionByGroup A D.K :=
  D.representation.universalExtension

/-- The constructed extension represents the classifying functor (proved). -/
theorem extVecRepresentationLocallyFree (D : RelativeH1FreeModuleDatum A) :
    ExtVecRepresentationLocallyFree D.pushouts D.universalExtension :=
  D.representation.extVecRepresentationLocallyFree_universalExtension

/-- **The round-6F boundary is discharged by the datum** (proved). -/
theorem mazurMessingRepresentabilityTheoremLocallyFree' (D : RelativeH1FreeModuleDatum A) :
    MazurMessingRepresentabilityTheoremLocallyFree' A :=
  D.toRelativeH1ExtVecDatum.mazurMessingRepresentabilityTheoremLocallyFree'

/-- **Universality of the constructed extension** (proved, round 6G §9): with
the round-6F input `Hom(A, V) = 0`, the actual extension of `A` by the actual
vector group `V(N)` is a universal Messing vector extension. -/
theorem isUniversal_universalExtension (D : RelativeH1FreeModuleDatum A)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A) :
    IsUniversalMessingVectorExtension D.universalExtension.toMessingVectorExtension :=
  D.toRelativeH1ExtVecDatum.isUniversal_universalExtension hAV

end RelativeH1FreeModuleDatum

/-! ## 2. The abelian bridge -/

/-- **The abelian-scheme existence boundary, from a relative-`H¹` classification
whose representing object is the actual vector group of an actual finite free
module** (proved, round M-CRYS 6G §10).

For an actual abelian scheme `A` over `Spec R`:

```text
finite free module N with Hom(V(N), −) ≃ Ext(A, −)
+ Hom(A, V) = 0 for locally free vector groups V
⟹ AbelianSchemeUniversalVectorExtensionExists A.
```

The universal extension produced is the actual extension of `A` by the actual
vector group `V(N) = Spec Sym_R(N)` representing the universal class. -/
theorem abelianSchemeUniversalVectorExtensionExists_of_h1FreeModule
    (A : AbelianSchemeCore (Spec R))
    (D : RelativeH1FreeModuleDatum A.toCommGroupSchemeOver)
    (hAV : AbelianToLocallyFreeVectorGroupHomZero A.toCommGroupSchemeOver) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  abelianSchemeUniversalVectorExtensionExists_of_relativeH1Datum A
    D.toRelativeH1ExtVecDatum hAV

end Messing
end Dieudonne
end Va3

end
