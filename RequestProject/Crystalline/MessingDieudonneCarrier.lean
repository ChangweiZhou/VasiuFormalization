import RequestProject.Crystalline.MessingVectorExtension
import RequestProject.Crystalline.LieTangent
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# The actual source-facing Dieudonné carrier `D_Messing(X) = Lie(E)^∨`

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: "let `(M, Φ_M, ∇)` be the evaluation at
  the thickening attached naturally to the closed embedding
  `Spec(V/pV) ↪ Spec(R_e)` of the Frobenius crystal over `V/pV` defined by
  taking **the dual of the Lie algebra of the universal vector extension of the
  abelian scheme `A` (or of the `p`-divisible group of `A`)** (see [Me] and
  [Fa3])".
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I and IV.

## What this file is

The source-facing carrier of Va3 §5.2.2, built from the actual objects the
project now has, with nothing arbitrary and — since round M-CRYS 5D — nothing
affine left in the chain:

```text
actual Messing universal vector extension  X : MessingVectorExtension A
        ↓                (fppf-exact, locally free kernel, no `Vec` parameter)
actual intrinsic Lie     LieTangent R X.E   (dual numbers at the identity)
        ↓
actual carrier           dMessing X = Lie(X.E)^∨
```

### The M-CRYS 5D correction

Before this round the carrier was `Module.Dual R (Va3.Lie.lieOfAffine R X.E)`,
and `lieOfAffine` computes `Lie` from the **global sections** `Γ(E, O_E)`, so
the carrier could only be formed under an instance `[IsAffine X.E.carrier]`,
isolated as `UniversalVectorExtensionTotalSpaceAffine X`.

That requirement is **source-incorrect** for the abelian-scheme route Vasiu
§5.2.2 uses: the universal vector extension of a positive-dimensional abelian
scheme is not an affine group scheme.  The carrier is therefore now built from

```text
Va3.Lie.LieTangent R X.E
```

the intrinsic Lie algebra at the identity section, defined by morphisms
`Spec R[ε] ⟶ E` over `Spec R` reducing to the identity
(`RequestProject/Crystalline/LieTangent.lean`).  **No affineness hypothesis
occurs anywhere in this file**, and the earlier affineness boundary is no
longer reachable from the source-facing existence statement.

Three things this file deliberately does **not** do:

* it does not attach a Frobenius, a filtration or a connection to the carrier —
  those are recorded below only as *typed construction targets*
  (`DMessingFrobeniusStatement`, `DMessingFreeFiniteStatement`), not as data;
* it does not identify the carrier with an arbitrary `FModule`;
* it does not construct the crystal evaluation at
  `Spec(V/pV) ↪ Spec(R_e)`.

## Main declarations

* `Va3.Dieudonne.Messing.dMessing` — the carrier `Lie(E)^∨`, formable for an
  arbitrary (possibly non-affine) Messing extension.
* `Va3.Dieudonne.Messing.dMessing_unique` — independence from the choice of
  universal vector extension.
* `Va3.Dieudonne.Messing.dMessingOfHom` — contravariant functoriality in the
  total space.
* `Va3.Dieudonne.Messing.exists_hom_over_of_messing_pullbackDatum` — the
  extension-level functoriality supplied by the universal property, which the
  previous item turns into a map of carriers.
* `Va3.Dieudonne.Messing.MessingCarrierExistsStatement` — the exact remaining
  source-facing existence boundary: existence of a universal Messing vector
  extension, with **no** affineness clause.
* `Va3.Dieudonne.Messing.DMessingFrobeniusStatement`,
  `Va3.Dieudonne.Messing.DMessingFreeFiniteStatement` — Vasiu's further
  assertions about `M`, as targets on the actual carrier.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry VasiuICM Va3.Lie
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable {R : CommRingCat.{u}} {A B : CommGroupSchemeOver (Spec R)}

/-! ## 1. The carrier -/

/-- **The source-facing Dieudonné carrier of Va3 §5.2.2**, for an actual
Messing vector extension `0 → V → E → A → 0`:

```text
D_Messing(X) = Lie(E)^∨.
```

Every ingredient is actual and intrinsic:

* `X : MessingVectorExtension A` is an fppf-exact extension by a finite locally
  free vector group — there is no class parameter `Vec` to choose;
* `Lie` is `Va3.Lie.LieTangent`, the intrinsic Lie algebra at the identity
  built from dual numbers, so **no affineness of the total space is
  required** — which is what makes the construction applicable to the
  universal vector extension of an abelian scheme (round M-CRYS 5D);
* the dual is taken *after* `Lie`, which is Vasiu's order and turns Messing's
  covariant crystal into Vasiu's contravariant `M`.

No Frobenius, filtration or connection is attached: this is the carrier
only. -/
abbrev dMessing (X : MessingVectorExtension A) : Type u :=
  Module.Dual R (LieTangent R X.E)

/-- The carrier is an actual `R`-module (Va3 §5.2.2: `M` is an `R_e`-module). -/
example (X : MessingVectorExtension A) : Module R (dMessing X) := inferInstance

/-- **Contravariant functoriality of the carrier in the total space.**

A homomorphism `f : E(X) ⟶ E(Y)` of the total spaces induces `Lie(f)` and hence,
by transposition, an `R`-linear map `D_Messing(Y) → D_Messing(X)`.  No
affineness hypothesis. -/
def dMessingOfHom {X : MessingVectorExtension A} {Y : MessingVectorExtension B}
    (f : X.E.overObj ⟶ Y.E.overObj) [IsMonHom f] :
    dMessing Y →ₗ[R] dMessing X :=
  Module.Dual.transpose (lieTangentMap f)

/-! ## 2. Independence of the chosen universal extension -/

/-- **`D_Messing` does not depend on the choice of universal vector
extension.**

Any two universal Messing extensions of `A` have canonically isomorphic total
spaces (`isUniversalMessingVectorExtension_unique_iso`), hence isomorphic Lie
algebras and isomorphic duals.  This is what makes the carrier an invariant of
`A`, as Va3 §5.2.2 requires when it speaks of *the* crystal of `A`. -/
theorem dMessing_unique {X Y : MessingVectorExtension A}
    (hX : IsUniversalMessingVectorExtension X) (hY : IsUniversalMessingVectorExtension Y) :
    Nonempty (dMessing X ≃ₗ[R] dMessing Y) := by
  obtain ⟨f, g, hf, hg, -, -, hfg, hgf⟩ := isUniversalMessingVectorExtension_unique_iso hX hY
  haveI := hf
  haveI := hg
  refine ⟨((Lie.lieTangentCongr (R := R) (G := X.E) (H := Y.E)
    { toGroupSchemeHomOver := GroupSchemeHomOver.ofOverHom f
      isIso_toHom := ⟨g.left, congrArg CommaMorphism.left hfg,
        congrArg CommaMorphism.left hgf⟩ }).dualMap).symm⟩

/-! ## 3. Functoriality along a homomorphism of the base group -/

/-- **Extension-level functoriality** (the Messing-category form of
`Va3.Dieudonne.exists_hom_over_of_pullbackDatum`).

Let `X` be a universal Messing extension of `A`, let `u : A ⟶ B` be a
homomorphism and let `Y` be a Messing extension of `B`.  Given a *pullback
datum* — a Messing extension `Z` of `A` and a homomorphism `Z.E ⟶ Y.E` covering
`u` (classically `Z = A ×_B Y`) — the universal property produces a
homomorphism `E(A) ⟶ Y.E` over `u`.

Composing with `dMessingOfHom` gives the induced map of carriers
`D_Messing(Y) → D_Messing(X)`, which is the functoriality Vasiu's crystal
has. -/
theorem exists_hom_over_of_messing_pullbackDatum {X : MessingVectorExtension A}
    (hX : IsUniversalMessingVectorExtension X) (u : GroupSchemeHomOver A B)
    (Y : MessingVectorExtension B) (Z : MessingVectorExtension A)
    (w : Z.E.overObj ⟶ Y.E.overObj) [IsMonHom w]
    (hw : w ≫ Y.proj = Z.proj ≫ u.overHom) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, IsMonHom f ∧ f ≫ Y.proj = X.proj ≫ u.overHom := by
  obtain ⟨v, ⟨hvmon, hv⟩, -⟩ := hX Z
  haveI := hvmon
  exact ⟨v ≫ w, inferInstance, by rw [Category.assoc, hw, ← Category.assoc, hv]⟩

/-- **The map of carriers induced by a homomorphism of the base groups**, given
the pullback datum of the previous theorem: `dMessingOfHom` applied to the
extension-level morphism produced by the universal property.  The variance is
Vasiu's contravariant one. -/
def dMessingMapOfPullbackDatum {X : MessingVectorExtension A}
    (hX : IsUniversalMessingVectorExtension X)
    (u : GroupSchemeHomOver A B) (Y : MessingVectorExtension B)
    (Z : MessingVectorExtension A) (w : Z.E.overObj ⟶ Y.E.overObj) [IsMonHom w]
    (hw : w ≫ Y.proj = Z.proj ≫ u.overHom) :
    dMessing Y →ₗ[R] dMessing X :=
  haveI := (exists_hom_over_of_messing_pullbackDatum hX u Y Z w hw).choose_spec.1
  dMessingOfHom (exists_hom_over_of_messing_pullbackDatum hX u Y Z w hw).choose

/-- The induced map of carriers really comes from a homomorphism of total spaces
lying over `u`. -/
theorem dMessingMapOfPullbackDatum_spec {X : MessingVectorExtension A}
    (hX : IsUniversalMessingVectorExtension X)
    (u : GroupSchemeHomOver A B) (Y : MessingVectorExtension B)
    (Z : MessingVectorExtension A) (w : Z.E.overObj ⟶ Y.E.overObj) [IsMonHom w]
    (hw : w ≫ Y.proj = Z.proj ≫ u.overHom) :
    ∃ (f : X.E.overObj ⟶ Y.E.overObj) (hf : IsMonHom f),
      f ≫ Y.proj = X.proj ≫ u.overHom ∧
        dMessingMapOfPullbackDatum hX u Y Z w hw =
          haveI := hf; dMessingOfHom (X := X) (Y := Y) f :=
  ⟨_, (exists_hom_over_of_messing_pullbackDatum hX u Y Z w hw).choose_spec.1,
    (exists_hom_over_of_messing_pullbackDatum hX u Y Z w hw).choose_spec.2, rfl⟩

/-! ## 4. The remaining source-facing existence boundary -/

/-- **Boundary (the source-facing carrier exists).**

For an actual commutative group scheme `A` over an actual affine base `Spec R`
there is an actual Messing universal vector extension of `A`.  Given such an
`X`, the carrier `dMessing X` of Va3 §5.2.2 is *constructed*, not postulated.

This proposition is the **exact** remaining source-facing existence boundary:
Messing's existence theorem (LNM 264, Ch. IV), and nothing else.  In particular
(round M-CRYS 5D, §12) it no longer contains the affineness clause
`UniversalVectorExtensionTotalSpaceAffine X`, which was source-incorrect: the
universal vector extension of a positive-dimensional abelian scheme is not
affine.  It is not proved here and nothing assumes it. -/
def MessingCarrierExistsStatement (A : CommGroupSchemeOver (Spec R)) : Prop :=
  ∃ X : MessingVectorExtension A, IsUniversalMessingVectorExtension X

/-- The corrected existence boundary is literally Messing's existence statement
for the source-facing extension notion: the affineness clause has been removed,
not merely hidden. -/
theorem messingCarrierExistsStatement_eq (A : CommGroupSchemeOver (Spec R)) :
    MessingCarrierExistsStatement A
      = MessingUniversalVectorExtensionExistsStatement A := rfl

/-! ## 5. Vasiu's further assertions, as targets on the actual carrier

These are *statements about the constructed carrier*, not structure attached to
it.  Rounds M-CRYS 5C/5D explicitly forbid bundling a Frobenius, a filtration or
a connection with the carrier and calling the bundle the source object. -/

/-- **Target (Va3 §5.2.2, "`Φ_M` is a `Φ`-linear endomorphism of `M`").**

There is a `Φ`-semilinear endomorphism of the actual carrier.  Not proved, not
assumed, and not attached to `dMessing` as data. -/
def DMessingFrobeniusStatement (X : MessingVectorExtension A) (Phi : R →+* R) : Prop :=
  ∃ F : dMessing X →+ dMessing X, ∀ (a : R) (m : dMessing X), F (a • m) = Phi a • F m

/-- **Target (Va3 §5.2.2, "`M` is a free `R_e`-module of dimension
`dim_ℚ(W)`").**

The actual carrier is finite free. Over a general base this requires Messing's
structure theory. Below, the freeness part is proved automatically at the PID
bases relevant to Target M, leaving finite generation as the source content. -/
def DMessingFreeFiniteStatement (X : MessingVectorExtension A) : Prop :=
  Module.Free R (dMessing X) ∧ Module.Finite R (dMessing X)

/-- The Messing carrier is torsion-free over every domain, without any
finiteness or smoothness hypothesis on the Lie algebra. This follows from the
source-correct definition `D_Messing(X) = Hom_R(Lie(E), R)`: a dual module
takes values in the torsion-free regular module `R`. -/
theorem dMessing_isTorsionFree (X : MessingVectorExtension A) [IsDomain R] :
    Module.IsTorsionFree R (dMessing X) := by
  infer_instance

/-- Over a Noetherian base, finite generation of the intrinsic Lie algebra
passes to the Messing carrier by duality. -/
theorem dMessing_finite_of_lie_finite (X : MessingVectorExtension A)
    [IsNoetherianRing R] [Module.Finite R (LieTangent R X.E)] :
    Module.Finite R (dMessing X) := by
  infer_instance

/-- Over a PID, the freeness half of Vasiu's finite-free assertion is automatic
once finiteness of the actual Messing carrier has been proved. Thus, at the
localized number-ring bases used by Target M, the remaining mathematical
content of `DMessingFreeFiniteStatement` is finite generation alone. -/
theorem dMessingFreeFiniteStatement_iff_finite
    (X : MessingVectorExtension A) [IsDomain R] [IsPrincipalIdealRing R] :
    DMessingFreeFiniteStatement X ↔ Module.Finite R (dMessing X) := by
  constructor
  · exact fun h ↦ h.2
  · intro hfinite
    letI : Module.Finite R (dMessing X) := hfinite
    letI : Module.IsTorsionFree R (dMessing X) := dMessing_isTorsionFree X
    exact ⟨Module.free_of_finite_type_torsion_free', hfinite⟩

end Messing
end Dieudonne
end Va3
