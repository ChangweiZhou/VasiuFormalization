import RequestProject.Crystalline.MessingDieudonneCrystal
import RequestProject.Crystalline.LieTangentBaseChange
import RequestProject.Crystalline.LieTangentAffineComparison
import RequestProject.Crystalline.LieChartBaseChange
import RequestProject.Crystalline.AbelianBaseChange
import RequestProject.Crystalline.VectorExtensionUnderlyingTorsor

/-!
# The universal vector extension of an abelian scheme, intrinsically
(round M-CRYS 6B)

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: "let `(M, Φ_M, ∇)` be the evaluation at
  the thickening attached naturally to the closed embedding
  `Spec(V/pV) ↪ Spec(R_e)` of the Frobenius crystal over `V/pV` defined by taking
  **the dual of the Lie algebra of the universal vector extension of the abelian
  scheme `A`** (or of the `p`-divisible group of `A`) (see [Me] and [Fa3])."
  Round M-CRYS 5D froze the **abelian-scheme** route, and this file implements
  it; the `p`-divisible-group route is deliberately not formalised (the
  `p`-divisible group is present only through its finite-level tower).
* Va3 §5.2.2.1 (`(M_0, φ_0) := (M, Φ_M) ⊗_{R_e} V_0`) and §5.2.2
  (`M/F¹(R_e)M = H¹_dR(A/V)`) are the base-change and Hodge-filtration
  assertions that §§4–5 below type.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. I §1.10 and Ch. IV; B. Mazur and W. Messing, *Universal extensions and one
  dimensional crystalline cohomology*, LNM 370, Ch. I §1.9 — the classical
  existence theorem frozen in §1 below.

## 0. What changed in round M-CRYS 6B (source-fidelity correction)

Round M-CRYS 6A made the existence boundary, the object `E(A)`, the carrier
`D_Messing(A)`, the base-change comparison and the Hodge sequence depend on a
datum `DualAbelianSchemeDatum A` whose `dual` field was **not** pinned down as
`A^∨ = Pic⁰_{A/S}`: the datum recorded only an abelian scheme over the same base
with the same Lie rank.  Making the source-facing existence theorem depend on
such a datum, and calling the resulting kernel `ω_{A^∨}`, over-claimed.

In this round:

* the source-facing existence statement is **intrinsic in `A`** — it is the
  already-correct Messing boundary
  `AbelianSchemeMessingCarrierExistsStatement A`, i.e.
  `∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
     IsUniversalMessingVectorExtension X`;
* `E(A)`, its kernel, `Lie(ker E(A))` and `D_Messing(A)` are built from `A` and
  that existence proof alone;
* the under-determined dual datum is quarantined in
  `RequestProject/Crystalline/DualAbelianQuarantine.lean`
  (`Va3.Dieudonne.Messing.Quarantine.DualAbelianSchemeCandidateDatum`), where the
  classical identification `Lie(ker E(A)) ≅ ω_{A^∨}` is stated as a *separate,
  comparison-only* target premised on a genuine duality predicate that the
  project does not supply;
* the Hodge-type sequence derived here is the **intrinsic dual Lie sequence**

  ```text
  0 ⟶ Lie(A)^∨ ⟶ D_Messing(A) ⟶ Lie(ker E(A))^∨ ⟶ 0 ,
  ```

  whose orientation is forced by the already formalised Lie-exactness statement
  `0 → Lie(ker E) → Lie(E) → Lie(A) → 0` (dualising reverses the arrows);
  identifying the terminal term with `Lie(A^∨)` is again comparison-only.

## 1. The classical theorem, frozen

For an abelian scheme `f : A → S` over an **arbitrary** base scheme `S` (no
noetherian, affine, or characteristic hypothesis is needed; Mazur–Messing I.1.9)
there is a short exact sequence of fppf sheaves of abelian groups on `S`

```text
0 ⟶ V(A) ⟶ E(A) ⟶ A ⟶ 0
```

with the following properties.

* **`E(A)` exists intrinsically.**  The existence theorem is a statement about
  `A` alone; no presentation of `A^∨` is an input to it.  This is the content of
  §2 below.
* **Vector-group kernel.**  `V(A)` is a vector group, i.e. the kernel of the
  extension is a finite locally free vector group — a *structural* field of
  `MessingVectorExtension`, hence available for the actual object produced in
  §3.
* **Universal property.**  `E(A)` is initial among extensions of `A` by vector
  groups; the project's formalised form is
  `Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension`, equivalent because a
  morphism over `A` induces a unique map of kernels (round M-CRYS 5D,
  `existsUnique_kerMap`).
* **Classical identification of the kernel** (*not* used to construct `E(A)`).
  `V(A)` is the vector group of `ω_{A^∨} = e^*Ω¹_{A^∨/S} = (R¹f_*O_A)^∨`, the
  invariant differentials of the dual abelian scheme.  This is a comparison
  theorem between `E(A)` and a genuine `A^∨`, and it is quarantined in
  `DualAbelianQuarantine.lean`.
* **Base change.**  Formation of `E(A)` commutes with arbitrary base change;
  §4 types this intrinsically (no dual presentation on either side).
* **Relation to `H¹_dR`.**  `Lie(E(A)) ≅ H¹_dR(A^∨/S)`; dualising the Lie
  sequence of `E(A)` gives the sequence of §5.  No de Rham cohomology is built.

## 2. Contents

* `Va3.Lie.omegaTangent` — the intrinsic `ω_G = Lie(G)^∨`.
* `Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists` — the
  intrinsic existence boundary, definitionally the round-5D Messing boundary.
* `Va3.Dieudonne.Messing.universalVectorExtension`,
  `isUniversal_universalVectorExtension` — the actual `E(A)`.
* `Va3.Dieudonne.Messing.universalVectorKernel`,
  `universalVectorKernelModule`,
  `isVectorGroupLocally_universalVectorKernel` — the intrinsic kernel.
* `Va3.Dieudonne.Messing.dMessingAbelianUVE` — `D_Messing(A) = Lie(E(A))^∨`.
* `Va3.Dieudonne.Messing.UniversalVectorExtensionBaseChangeStatement` and
  `dMessingAbelianUVE_baseChange` — §4.
* `Va3.Dieudonne.Messing.LieOfExtensionExactStatement`,
  `dual_shortExact_of_lieExact`,
  `intrinsicDualLieSequence_of_abelianUVE` — §5.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Lie

open VasiuICM

/-- **The invariant differentials `ω_G` of a commutative group scheme over an
affine base**, in the intrinsic (affineness-free) formulation used since round
M-CRYS 5D:

```text
ω_G  :=  Lie(G)^∨ ,
```

with `Lie` the tangent space at the identity section
(`Va3.Lie.LieTangent`).  For a smooth group scheme over `Spec R` this is the
classical `e^*Ω¹_{G/Spec R}`; the pinned Mathlib has no sheaf of relative
differentials for schemes, so the dual-of-`Lie` description is the one used
throughout.

It is applied in this file only to group schemes that are actually present:
`A` itself and the kernel of the universal vector extension of `A`.  Applying it
to a *dual* abelian scheme is a quarantined comparison (round M-CRYS 6B, §6). -/
abbrev omegaTangent (R : CommRingCat.{u}) (G : CommGroupSchemeOver (Spec R)) : Type u :=
  Module.Dual R (LieTangent R G)

end Lie
end Va3

namespace Va3
namespace Dieudonne
namespace Messing

open VasiuICM Va3.Lie

variable {R : CommRingCat.{u}}

/-! ## 3. Existence of `E(A)`, intrinsically (round M-CRYS 6B, §§1–2) -/

/-- **Boundary (the universal vector extension of an abelian scheme exists).**

This is the classical existence theorem of Mazur–Messing I.1.9 / Messing LNM 264
Ch. I §1.10, stated for an *actual* `AbelianSchemeCore` over an actual affine
base and **intrinsically in `A`**:

```text
∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
  IsUniversalMessingVectorExtension X .
```

It is by definition the already-correct round-5D boundary
`AbelianSchemeMessingCarrierExistsStatement A` (itself
`MessingCarrierExistsStatement A.toCommGroupSchemeOver`), so this is an
abelian-facing *name*, not a second boundary
(`abelianSchemeUniversalVectorExtensionExists_eq` records the equality, which is
`rfl`).

Sharpness, in the three senses of round M-CRYS 6A §2 that survive the 6B
correction:

* it cannot return an arbitrary **extension**: the output is a
  `MessingVectorExtension`, i.e. fppf-exact (flat, surjective, locally of finite
  presentation projection) with a finite locally free vector group as kernel, and
  with no class parameter `Vec`;
* it cannot return an arbitrary **Lie module**: the carrier `D_Messing(A)` of §3
  is *computed* from the produced object, never supplied;
* it takes **no dual datum**: in particular it cannot inspect an
  under-determined candidate for `A^∨` (round M-CRYS 6B, §§1, 5, 9).

There is **no affineness hypothesis** anywhere in the statement: the universal
vector extension of a positive-dimensional abelian scheme is not affine. -/
def AbelianSchemeUniversalVectorExtensionExists (A : AbelianSchemeCore (Spec R)) : Prop :=
  AbelianSchemeMessingCarrierExistsStatement A

/-- The abelian-facing existence name is *literally* the round-5D Messing
carrier boundary; no theorem was duplicated (round M-CRYS 6B, §1). -/
theorem abelianSchemeUniversalVectorExtensionExists_eq (A : AbelianSchemeCore (Spec R)) :
    AbelianSchemeUniversalVectorExtensionExists A
      = MessingCarrierExistsStatement A.toCommGroupSchemeOver := rfl

/-- Unfolded form of the intrinsic existence boundary: exactly the "smallest
remaining theorem" of round M-CRYS 6B. -/
theorem abelianSchemeUniversalVectorExtensionExists_iff (A : AbelianSchemeCore (Spec R)) :
    AbelianSchemeUniversalVectorExtensionExists A ↔
      ∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
        IsUniversalMessingVectorExtension X := Iff.rfl

/-- **The actual universal vector extension `E(A)` of an abelian scheme**,
produced by the single intrinsic existence theorem of §2.

Everything downstream — `ker E(A)`, `Lie(E(A))`, `D_Messing(A)`, the base-change
comparison and the dual Lie sequence — is built from this actual object and from
`A` alone: no dual datum, no canonical-kernel clause, no arbitrary module, no
affineness hypothesis. -/
def universalVectorExtension (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    MessingVectorExtension A.toCommGroupSchemeOver :=
  h.choose

/-- `E(A)` satisfies Messing's universal property (round M-CRYS 6B, §2). -/
theorem isUniversal_universalVectorExtension (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    IsUniversalMessingVectorExtension (universalVectorExtension A h) :=
  h.choose_spec

/-- The projection `E(A) → A` is an actual fppf cover: this is the fppf
exactness on the right of Messing's sequence, and it is **derived** from the
structure of the produced object, not assumed separately. -/
theorem isFppfCover_proj_universalVectorExtension (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    IsFppfCoverMorphism (universalVectorExtension A h).proj.left :=
  (universalVectorExtension A h).proj_isFppfCover

/-- The intrinsic existence boundary is the round-5D carrier boundary; recorded
as a theorem for the audit (round M-CRYS 6B, §1: no duplication). -/
theorem messingCarrierExists_of_abelianUVE {A : AbelianSchemeCore (Spec R)}
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    AbelianSchemeMessingCarrierExistsStatement A := h

/-! ## 4. The intrinsic universal kernel (round M-CRYS 6B, §4) -/

/-- **The kernel of the universal vector extension**, `ker E(A)`, as an actual
commutative group scheme over `Spec R`.

It is *not* called `V(ω_{A^∨})`: identifying it with the vector group of the
invariant differentials of the dual abelian scheme is a separate comparison
(quarantined in `DualAbelianQuarantine.lean`), which needs a genuine `A^∨`. -/
def universalVectorKernel (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) : CommGroupSchemeOver (Spec R) :=
  (universalVectorExtension A h).ker

/-- **The intrinsic tangent module of the universal kernel**,
`Lie(ker E(A))`.

Classically this is `ω_{A^∨}`; in this project that identification is a
comparison target and not a definition, so the module is named after what it
actually is. -/
abbrev universalVectorKernelModule (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) : Type u :=
  LieTangent R (universalVectorKernel A h)

/-- **The universal kernel is an actual finite locally free vector group**
(round M-CRYS 6B, §4, derived): this is a structural field of
`MessingVectorExtension`, so it is a property of the produced object rather than
an extra hypothesis. -/
theorem isVectorGroupLocally_universalVectorKernel (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) :
    IsVectorGroupLocally (universalVectorKernel A h) :=
  (universalVectorExtension A h).ker_vec

/-! ## 5. `D_Messing(A)`, intrinsically (round M-CRYS 6B, §3) -/

/-- **Vasiu's carrier for an actual abelian scheme, formed on the actual
universal vector extension** (Va3 §5.2.2):

```text
D_Messing(A)  =  Lie(E(A))^∨ .
```

It depends on `A` and on the intrinsic existence proof `h` only — no dual datum,
no affineness hypothesis — and the dependence on `h` is removed by
`dMessingAbelianUVE_unique`. -/
abbrev dMessingAbelianUVE (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) : Type u :=
  dMessingAbelian A (universalVectorExtension A h)

/-- `D_Messing(A)` is an actual `R`-module (Va3 §5.2.2: "`M` is a free
`R_e`-module"). -/
example (A : AbelianSchemeCore (Spec R)) (h : AbelianSchemeUniversalVectorExtensionExists A) :
    Module R (dMessingAbelianUVE A h) :=
  inferInstance

/-- **`D_Messing(A)` is independent of the proof of existence** (round
M-CRYS 6B, §3), hence of the chosen universal vector extension.  The proof uses
only the already-formalised universal property (via `dMessing_unique`). -/
theorem dMessingAbelianUVE_unique (A : AbelianSchemeCore (Spec R))
    (h h' : AbelianSchemeUniversalVectorExtensionExists A) :
    Nonempty (dMessingAbelianUVE A h ≃ₗ[R] dMessingAbelianUVE A h') :=
  dMessing_unique (isUniversal_universalVectorExtension A h)
    (isUniversal_universalVectorExtension A h')

/-- More generally, the carrier of *any* universal Messing extension of `A` is
isomorphic to `D_Messing(A)`; the existence boundary is only used to produce one
such extension. -/
theorem dMessingAbelianUVE_eq_of_isUniversal (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    {X : MessingVectorExtension A.toCommGroupSchemeOver}
    (hX : IsUniversalMessingVectorExtension X) :
    Nonempty (dMessingAbelianUVE A h ≃ₗ[R] dMessing X) :=
  dMessing_unique (isUniversal_universalVectorExtension A h) hX

/-! ## 6. Base change (round M-CRYS 6B, §8) -/

section BaseChange

variable {R' : CommRingCat.{u}} (phi : R ⟶ R')

/-- **Boundary (base change of the universal vector extension), intrinsic.**

Formation of the universal vector extension commutes with base change:

```text
E(A)_{R'}  ≅  E(A_{R'}) ,
```

as commutative group schemes over `Spec R'` (Mazur–Messing I.1.9).  This is the
compatibility Va3 §5.2.2.1 uses when it forms `(M_0, φ_0) = (M, Φ_M) ⊗_{R_e} V_0`.

Round M-CRYS 6B retypes it: it is indexed by `A, h` and `A_{R'}, h'` and by
**no dual presentations** `D, D'`.  It is isolated from existence, as round
M-CRYS 6A §8 already required.  The comparison itself is now derived below
from the sharper source assertion that the base-changed Messing extension
remains universal. -/
def UniversalVectorExtensionBaseChangeStatement (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (h' : AbelianSchemeUniversalVectorExtensionExists (A.baseChange (Spec.map phi))) :
    Prop :=
  Nonempty (GroupSchemeIsoOver
    ((universalVectorExtension A h).E.baseChange (Spec.map phi))
    (universalVectorExtension (A.baseChange (Spec.map phi)) h').E)

/-- **Preservation of universality under base change supplies existence over
the new base.**  The base-changed source extension is already an actual
Messing extension, so once the Mazur--Messing universal property is known for
it, no independent existence theorem for `A_{R'}` is required. -/
theorem universalVectorExtensionExists_of_isUniversal_baseChange
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (hker : IsVectorGroupLocally
      ((universalVectorExtension A h).ker.baseChange (Spec.map phi)))
    (hbc : IsUniversalMessingVectorExtension
      ((universalVectorExtension A h).baseChange (Spec.map phi) hker)) :
    AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (Spec.map phi)) :=
  ⟨(universalVectorExtension A h).baseChange (Spec.map phi) hker, hbc⟩

/-- **The UVE comparison is a consequence of preservation of universality.**

After the source universal extension is base-changed as an actual Messing
extension, no separate comparison theorem is needed: if that extension still
satisfies Messing's universal property over the new base, uniqueness of
universal extensions constructs the required group-scheme isomorphism.  Thus
the remaining Mazur--Messing base-change content is precisely preservation of
the universal property (together with the standard locally-free-kernel
identification), rather than the conclusion-shaped comparison isomorphism. -/
theorem universalVectorExtensionBaseChange_of_isUniversal_baseChange
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (h' : AbelianSchemeUniversalVectorExtensionExists
      (A.baseChange (Spec.map phi)))
    (hker : IsVectorGroupLocally
      ((universalVectorExtension A h).ker.baseChange (Spec.map phi)))
    (hbc : IsUniversalMessingVectorExtension
      ((universalVectorExtension A h).baseChange (Spec.map phi) hker)) :
    UniversalVectorExtensionBaseChangeStatement phi A h h' := by
  obtain ⟨f, g, hf, hg, -, -, hfg, hgf⟩ :=
    isUniversalMessingVectorExtension_unique_iso hbc
      (isUniversal_universalVectorExtension
        (A.baseChange (Spec.map phi)) h')
  exact ⟨
    { toGroupSchemeHomOver := GroupSchemeHomOver.ofOverHom f
      isIso_toHom := ⟨g.left, congrArg CommaMorphism.left hfg,
        congrArg CommaMorphism.left hgf⟩ }⟩

/-- **The intrinsic Lie base-change theorem for the universal extension.**

Formerly the isolated boundary `Va3.Lie.LieTangentIsBaseChangeStatement`, it is
now a theorem of
`RequestProject/Crystalline/LieChartBaseChange.lean`: `Lie` is computed on an
affine identity chart, that chart base-changes to an affine identity chart of
the base-changed group, and the conormal module of a chart commutes with
scalar extension.  Smoothness of the total space follows from smoothness of
the abelian scheme because every Messing torsor projection is now proved
smooth in `VectorExtensionUnderlyingTorsor.lean`. -/
theorem lieTangentIsBaseChange_universalVectorExtension
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    [IsLocalRing R] [IsLocalRing R'] [IsDomain R] [IsPrincipalIdealRing R]
    [Smooth A.hom] :
    LieTangentIsBaseChangeStatement phi (universalVectorExtension A h).E := by
  letI : Smooth (universalVectorExtension A h).proj.left :=
    (universalVectorExtension A h).proj_smooth
  letI : Smooth (universalVectorExtension A h).E.hom :=
    (universalVectorExtension A h).totalSpace_smooth
  exact Va3.Lie.AffineIdentityChart.lieTangentIsBaseChange phi
    (universalVectorExtension A h).E

/-- **`D_Messing` commutes with base change** (round M-CRYS 6B, §8, derived,
intrinsic).

Given

* the intrinsic base-change comparison for the universal extension itself
  (`UniversalVectorExtensionBaseChangeStatement`, the isolated boundary above),
* the base-change theorem for the intrinsic Lie algebra applied to the actual
  total space `E(A)` (`Va3.Lie.LieTangentIsBaseChangeStatement`, the boundary
  isolated in round M-CRYS 5D §7), and
* finite freeness of `Lie(E(A))` (Va3 §5.2.2: "`M` is a free `R_e`-module of
  dimension `dim_ℚ(W)`"),

one obtains the actual `R'`-linear isomorphism

```text
D_Messing(A) ⊗_R R'  ≅  D_Messing(A_{R'}) .
```

The hypotheses are exactly those of the round-6A version with the dual data
`D, D'` deleted; the proof is unchanged (base change of duals for finite free
modules, composed with the Lie algebra of the comparison isomorphism). -/
theorem dMessingAbelianUVE_baseChange (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (h' : AbelianSchemeUniversalVectorExtensionExists (A.baseChange (Spec.map phi)))
    (hE : UniversalVectorExtensionBaseChangeStatement phi A h h')
    (hLie : LieTangentIsBaseChangeStatement phi (universalVectorExtension A h).E)
    [Module.Free R (LieTangent R (universalVectorExtension A h).E)]
    [Module.Finite R (LieTangent R (universalVectorExtension A h).E)] :
    letI : Algebra R R' := (CommRingCat.Hom.hom phi).toAlgebra
    Nonempty (TensorProduct R R' (dMessingAbelianUVE A h)
      ≃ₗ[R'] dMessingAbelianUVE (A.baseChange (Spec.map phi)) h') := by
  letI : Algebra R R' := (CommRingCat.Hom.hom phi).toAlgebra
  letI : Module R (LieTangent R' ((universalVectorExtension A h).E.baseChange
      (Spec.map phi))) := Module.compHom _ (CommRingCat.Hom.hom phi)
  letI : IsScalarTower R R' (LieTangent R' ((universalVectorExtension A h).E.baseChange
      (Spec.map phi))) := ⟨fun r s v => mul_smul (CommRingCat.Hom.hom phi r) s v⟩
  obtain ⟨e⟩ := hE
  have eL : LieTangent R' ((universalVectorExtension A h).E.baseChange (Spec.map phi))
      ≃ₗ[R'] LieTangent R' (universalVectorExtension (A.baseChange (Spec.map phi)) h').E :=
    lieTangentCongr e
  exact ⟨(hLie.toDualBaseChange).trans (Module.Dual.congr eL)⟩

/-- **`D_Messing` commutes with base change**, with the intrinsic Lie
base-change theorem and the finite-freeness of `Lie(E(A))` both discharged.

Over a local principal ideal domain, smoothness of the abelian scheme and of
the torsor projection make `Lie(E(A))` finite free and make `Lie` commute with
base change, so the only input left is the universal-extension comparison
`hE` itself. -/
theorem dMessingAbelianUVE_baseChange_of_smooth (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (h' : AbelianSchemeUniversalVectorExtensionExists (A.baseChange (Spec.map phi)))
    (hE : UniversalVectorExtensionBaseChangeStatement phi A h h')
    [IsLocalRing R] [IsLocalRing R'] [IsDomain R] [IsPrincipalIdealRing R]
    [Smooth A.hom] :
    letI : Algebra R R' := (CommRingCat.Hom.hom phi).toAlgebra
    Nonempty (TensorProduct R R' (dMessingAbelianUVE A h)
      ≃ₗ[R'] dMessingAbelianUVE (A.baseChange (Spec.map phi)) h') := by
  letI : Smooth (universalVectorExtension A h).proj.left :=
    (universalVectorExtension A h).proj_smooth
  letI : Smooth (universalVectorExtension A h).E.hom :=
    (universalVectorExtension A h).totalSpace_smooth
  have hff := Va3.Lie.AffineIdentityChart.lieTangent_free_finite
    (universalVectorExtension A h).E
  letI : Module.Free R (LieTangent R (universalVectorExtension A h).E) := hff.1
  letI : Module.Finite R (LieTangent R (universalVectorExtension A h).E) := hff.2
  exact dMessingAbelianUVE_baseChange phi A h h' hE
    (lieTangentIsBaseChange_universalVectorExtension phi A h)

end BaseChange

/-! ## 7. The intrinsic dual Lie sequence (round M-CRYS 6B, §7)

Nothing of de Rham cohomology is built here.  What is built is the dual of the
Lie sequence of the actual extension, which is the shape the Hodge filtration
`F¹(M)` of Va3 §5.2.2 will have after the de Rham comparison
`M/F¹(R_e)M = H¹_dR(A/V)`.

**Orientation.**  Messing's sequence is `0 → ker E → E → A → 0`, so the Lie
sequence is `0 → Lie(ker E) → Lie(E) → Lie(A) → 0` and dualising *reverses* the
arrows:

```text
0 ⟶ Lie(A)^∨ ⟶ Lie(E)^∨ ⟶ Lie(ker E)^∨ ⟶ 0 ,
```

i.e. `ω_A` on the left and `ω_{ker E(A)}` on the right, with `D_Messing(A)` in
the middle.  Identifying the right-hand term with `Lie(A^∨)` requires the
genuine dual abelian scheme and is quarantined. -/

section HodgeSequence

variable {A : CommGroupSchemeOver (Spec R)}

/-- **Exactness of `Lie` on a Messing extension.**

For an fppf-exact sequence `0 → V → E → A → 0` of *smooth* group schemes the Lie
sequence

```text
0 ⟶ Lie(V) ⟶ Lie(E) ⟶ Lie(A) ⟶ 0
```

is short exact (Messing, LNM 264, Ch. I).  The formal kernel clauses are proved
below, and surjectivity on the right follows from smooth infinitesimal lifting
in `LieTangentAffineComparison.lean`. -/
def LieOfExtensionExactStatement (X : MessingVectorExtension A) : Prop :=
  Function.Injective (lieTangentMap X.incl) ∧
    Function.Exact (lieTangentMap X.incl) (lieTangentMap X.proj) ∧
      Function.Surjective (lieTangentMap X.proj)

/-- The injectivity part of the Lie sequence is formal: the extension's kernel
universal property makes `ker → E` a monomorphism, and intrinsic `Lie`
preserves monomorphisms. -/
theorem lieTangentMap_incl_injective (X : MessingVectorExtension A) :
    Function.Injective (lieTangentMap X.incl) := by
  letI : Mono X.incl := VectorExtension.incl_mono X.toVectorExtension
  exact lieTangentMap_injective_of_mono X.incl

/-- The two differentials in the Lie sequence compose to zero because the
underlying extension maps compose to the trivial group homomorphism. -/
theorem lieTangentMap_incl_comp_proj (X : MessingVectorExtension A) :
    (lieTangentMap X.proj).comp (lieTangentMap X.incl) = 0 := by
  refine LinearMap.ext fun v ↦ LieTangent.ext ?_
  show (v.hom ≫ X.incl) ≫ X.proj = 1
  rw [Category.assoc, X.comp_trivial, MonObj.comp_one]

/-- Exactness in the middle is also formal for the intrinsic tangent carrier.
A tangent vector of `E` killed by `d proj` is an actual dual-number morphism
killed by `proj`, so the kernel universal property factors it uniquely through
`ker`. The tangent and infinitesimal-additivity conditions descend across the
monic kernel inclusion. -/
theorem lieTangentMap_ker_le_range (X : MessingVectorExtension A) :
    LinearMap.ker (lieTangentMap X.proj) ≤
      LinearMap.range (lieTangentMap X.incl) := by
  letI : Mono X.incl := VectorExtension.incl_mono X.toVectorExtension
  intro v hv
  have hvMap : lieTangentMap X.proj v = 0 := LinearMap.mem_ker.mp hv
  have hvHom : v.hom ≫ X.proj = 1 := by
    have h := congrArg LieTangent.hom hvMap
    simpa only [lieTangentMap_hom, LieTangent.hom_zero] using! h
  obtain ⟨g, hg, -⟩ := X.incl_isKernel v.hom hvHom
  have hgTangent : IsTangentVector g := by
    apply (cancel_mono X.incl).mp
    rw [Category.assoc, hg, v.isTangentVector, MonObj.one_comp]
  have hgAdditive : IsInfinitesimallyAdditive g := by
    apply (cancel_mono X.incl).mp
    rw [Category.assoc, hg, v.isInfinitesimallyAdditive, MonObj.mul_comp,
      Category.assoc, Category.assoc, hg]
  refine ⟨LieTangent.mk g hgTangent hgAdditive, ?_⟩
  apply LieTangent.ext
  exact hg

/-- Consequently, the full Lie-exactness statement needs only the substantive
infinitesimal lifting inclusion `ker(d proj) ⊆ range(d incl)` and surjectivity
of `d proj`. Injectivity and the reverse inclusion are theorems. -/
theorem lieOfExtensionExact_of_ker_le_range_of_surjective
    (X : MessingVectorExtension A)
    (hLift : LinearMap.ker (lieTangentMap X.proj) ≤
      LinearMap.range (lieTangentMap X.incl))
    (hSurj : Function.Surjective (lieTangentMap X.proj)) :
    LieOfExtensionExactStatement X :=
  ⟨lieTangentMap_incl_injective X,
    LinearMap.exact_of_comp_eq_zero_of_ker_le_range
      (lieTangentMap_incl_comp_proj X) hLift,
    hSurj⟩

/-- Therefore Messing's Lie sequence is short exact as soon as the differential
of the fppf projection is surjective. The categorical kernel property supplies
all remaining exactness clauses. -/
theorem lieOfExtensionExact_of_surjective (X : MessingVectorExtension A)
    (hSurj : Function.Surjective (lieTangentMap X.proj)) :
    LieOfExtensionExactStatement X :=
  lieOfExtensionExact_of_ker_le_range_of_surjective X
    (lieTangentMap_ker_le_range X) hSurj

/-- For the intrinsic tangent construction and the source-correct categorical
kernel notion, Messing Lie exactness is equivalent to surjectivity of the
differential of the projection. -/
theorem lieOfExtensionExact_iff_surjective (X : MessingVectorExtension A) :
    LieOfExtensionExactStatement X ↔
      Function.Surjective (lieTangentMap X.proj) :=
  ⟨fun h ↦ h.2.2, lieOfExtensionExact_of_surjective X⟩

/-- **The Lie sequence of a smooth Messing projection is short exact.**

Smoothness lifts every based dual-number point of the quotient through the
projection, hence makes its intrinsic tangent map surjective.  The categorical
kernel property of the extension supplies injectivity on the left and
exactness in the middle. -/
theorem lieOfExtensionExact_of_smooth [IsLocalRing R]
    (X : MessingVectorExtension A) [Smooth X.proj.left] :
    LieOfExtensionExactStatement X :=
  lieOfExtensionExact_of_surjective X
    (Va3.Lie.lieTangentMap_surjective_of_smooth X.proj)

/-- **Every Messing extension over a local affine base has a short exact Lie
sequence.**  Its torsor projection is smooth, so no separate infinitesimal
lifting or tangent-surjectivity premise remains. -/
theorem lieOfExtensionExact [IsLocalRing R]
    (X : MessingVectorExtension A) : LieOfExtensionExactStatement X := by
  letI : Smooth X.proj.left := X.proj_smooth
  exact lieOfExtensionExact_of_smooth X

/-! ### Finite projective modules in a split exact sequence -/

/-- In a short exact sequence whose quotient is projective, finite generation
of the two endpoint modules implies finite generation of the middle module.
The projective quotient splits the sequence, so the middle module is linearly
equivalent to the product of the endpoints. -/
theorem finite_middle_of_exact_of_projective_right
    {Rr V L W : Type*} [CommRing Rr]
    [AddCommGroup V] [Module Rr V] [AddCommGroup L] [Module Rr L]
    [AddCommGroup W] [Module Rr W]
    [Module.Finite Rr V] [Module.Finite Rr W] [Module.Projective Rr W]
    (i : V →ₗ[Rr] L) (p : L →ₗ[Rr] W)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) : Module.Finite Rr L := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, -, -⟩ := ((Function.Exact.split_tfae' hexact).out 0 2 rfl rfl).mp
    ⟨hi, s, hs⟩
  exact Module.Finite.equiv e.symm

/-- Under the same splitting, projectivity of both endpoints implies
projectivity of the middle module. -/
theorem projective_middle_of_exact_of_projective_ends
    {Rr V L W : Type*} [CommRing Rr]
    [AddCommGroup V] [Module Rr V] [AddCommGroup L] [Module Rr L]
    [AddCommGroup W] [Module Rr W]
    [Module.Projective Rr V] [Module.Projective Rr W]
    (i : V →ₗ[Rr] L) (p : L →ₗ[Rr] W)
    (hi : Function.Injective i) (hexact : Function.Exact i p)
    (hp : Function.Surjective p) : Module.Projective Rr L := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hp)
  obtain ⟨e, -, -⟩ := ((Function.Exact.split_tfae' hexact).out 0 2 rfl rfl).mp
    ⟨hi, s, hs⟩
  exact Module.Projective.of_equiv e.symm

/-- The source Lie-exactness theorem reduces finite projectivity of the total
Lie algebra to the standard finite-projectivity theorems for the vector kernel
and the abelian quotient. No finiteness hypothesis on `Lie(E)` is used. -/
theorem lieTangent_finite_projective_of_lieExact (X : MessingVectorExtension A)
    [Module.Finite R (LieTangent R X.ker)]
    [Module.Projective R (LieTangent R X.ker)]
    [Module.Finite R (LieTangent R A)]
    [Module.Projective R (LieTangent R A)]
    (hX : LieOfExtensionExactStatement X) :
    Module.Finite R (LieTangent R X.E) ∧
      Module.Projective R (LieTangent R X.E) :=
  ⟨finite_middle_of_exact_of_projective_right
      (lieTangentMap X.incl) (lieTangentMap X.proj) hX.1 hX.2.1 hX.2.2,
    projective_middle_of_exact_of_projective_ends
      (lieTangentMap X.incl) (lieTangentMap X.proj) hX.1 hX.2.1 hX.2.2⟩

end HodgeSequence

/-! ### Dualising a short exact sequence of modules

Two general lemmas, proved here, which turn the Lie sequence into its dual.
They are the only place where the projectivity of `Lie(A)` is used. -/

section DualExact

variable {Rr : Type*} [CommRing Rr] {V L W : Type*}
  [AddCommGroup V] [Module Rr V] [AddCommGroup L] [Module Rr L]
  [AddCommGroup W] [Module Rr W]

/-- If `0 → V → L → W → 0` is exact and `W` is projective, then restriction of
functionals `L^∨ → V^∨` is surjective (the sequence splits). -/
theorem dualMap_surjective_of_exact [Module.Projective Rr W]
    (i : V →ₗ[Rr] L) (p : L →ₗ[Rr] W) (hi : Function.Injective i)
    (hexact : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Surjective i.dualMap := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hsapp : ∀ w : W, p (s w) = w := fun w => congrArg (fun t : W →ₗ[Rr] W => t w) hs
  set q : L →ₗ[Rr] L := LinearMap.id - s ∘ₗ p with hq
  have hqapp : ∀ l : L, q l = l - s (p l) := by intro l; simp [hq]
  have hqmem : ∀ l : L, q l ∈ LinearMap.range i := by
    intro l
    refine (hexact (q l)).mp ?_
    rw [hqapp l]
    simp [hsapp]
  set q' : L →ₗ[Rr] LinearMap.range i := LinearMap.codRestrict _ q hqmem with hq'
  set r : L →ₗ[Rr] V := (LinearEquiv.ofInjective i hi).symm.toLinearMap ∘ₗ q' with hr
  have hri : ∀ v : V, r (i v) = v := by
    intro v
    have hpi : p (i v) = 0 := hexact.apply_apply_eq_zero v
    have hq0 : q (i v) = i v := by rw [hqapp, hpi]; simp
    have h2 : q' (i v) = (LinearEquiv.ofInjective i hi) v := by
      apply Subtype.ext
      simpa [hq'] using! hq0
    rw [hr]
    simp [h2]
  intro phi
  exact ⟨phi ∘ₗ r, by ext v; simp [hri v]⟩

/-- If `0 → V → L → W → 0` is exact and `W` is projective, then the dual
sequence is exact in the middle: `W^∨ → L^∨ → V^∨`. -/
theorem exact_dualMap_of_exact [Module.Projective Rr W]
    (i : V →ₗ[Rr] L) (p : L →ₗ[Rr] W)
    (hexact : Function.Exact i p) (hp : Function.Surjective p) :
    Function.Exact p.dualMap i.dualMap := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hsapp : ∀ w : W, p (s w) = w := fun w => congrArg (fun t : W →ₗ[Rr] W => t w) hs
  intro g
  constructor
  · intro hg
    refine ⟨g ∘ₗ s, ?_⟩
    ext l
    have hmem : l - s (p l) ∈ LinearMap.range i := by
      refine (hexact _).mp ?_
      simp [hsapp]
    obtain ⟨v, hv⟩ := hmem
    have hzero : g (l - s (p l)) = 0 := by
      rw [← hv]
      exact congrArg (fun t : Module.Dual Rr V => t v) hg
    rw [map_sub, sub_eq_zero] at hzero
    simp [← hzero]
  · rintro ⟨f, rfl⟩
    ext v
    simp [hexact.apply_apply_eq_zero v]

end DualExact

section HodgeSequenceAbelian

variable {A : CommGroupSchemeOver (Spec R)}

/-- **The dual of the Lie sequence of a Messing extension is short exact**
(proved, given the isolated Lie-exactness statement and projectivity of
`Lie(A)`):

```text
0 ⟶ ω_A ⟶ Lie(E)^∨ ⟶ Lie(ker E)^∨ ⟶ 0 .
```

The middle term is the Vasiu carrier `D_Messing`, and `ω_A = Lie(A)^∨`. -/
theorem dual_shortExact_of_lieExact (X : MessingVectorExtension A)
    [Module.Projective R (LieTangent R A)]
    (hX : LieOfExtensionExactStatement X) :
    Function.Injective (lieTangentMap X.proj).dualMap ∧
      Function.Exact (lieTangentMap X.proj).dualMap (lieTangentMap X.incl).dualMap ∧
        Function.Surjective (lieTangentMap X.incl).dualMap :=
  ⟨LinearMap.dualMap_injective_of_surjective hX.2.2,
    exact_dualMap_of_exact _ _ hX.2.1 hX.2.2,
    dualMap_surjective_of_exact _ _ hX.1 hX.2.1 hX.2.2⟩

/-- **The intrinsic dual Lie sequence of an abelian scheme** (round M-CRYS 6B,
§7; derived, no dual abelian scheme involved).

Given the actual universal vector extension `E(A)` of §2 over a local base,
its Lie sequence is automatically exact and `Lie(A)` is automatically
projective by a smooth affine identity chart.  Therefore

there is an actual short exact sequence of `R`-modules

```text
0 ⟶ ω_A ⟶ D_Messing(A) ⟶ Lie(ker E(A))^∨ ⟶ 0 ,
```

with `ω_A = Lie(A)^∨` on the left and the dual of the intrinsic universal-kernel
module on the right.  The orientation is the one forced by
`LieOfExtensionExactStatement` (`0 → Lie(ker E) → Lie(E) → Lie(A) → 0`), read
through `dual_shortExact_of_lieExact`; it is *not* written from memory.

Identifying the right-hand term with `Lie(A^∨)` — equivalently, the left-hand
description of `Lie(ker E(A))` as `ω_{A^∨}` — is the separate duality comparison
of `DualAbelianQuarantine.lean` and is deliberately absent here. -/
theorem intrinsicDualLieSequence_of_abelianUVE (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    [IsLocalRing R] :
    ∃ (inj : omegaTangent R A.toCommGroupSchemeOver →ₗ[R] dMessingAbelianUVE A h)
      (pr : dMessingAbelianUVE A h →ₗ[R]
        Module.Dual R (universalVectorKernelModule A h)),
      Function.Injective inj ∧ Function.Exact inj pr ∧ Function.Surjective pr := by
  letI : Module.Projective R (LieTangent R A.toCommGroupSchemeOver) := by
    obtain ⟨U, hUaff, hUone⟩ :=
      LieTangent.exists_affineOpen_identitySection
        (R := R) (G := A.toCommGroupSchemeOver)
    exact AffineIdentityChart.lieTangent_projective U hUone hUaff
  obtain ⟨hinj, hex, hsurj⟩ := dual_shortExact_of_lieExact
    (universalVectorExtension A h) (lieOfExtensionExact (universalVectorExtension A h))
  exact ⟨(lieTangentMap (universalVectorExtension A h).proj).dualMap,
    (lieTangentMap (universalVectorExtension A h).incl).dualMap, hinj, hex, hsurj⟩

end HodgeSequenceAbelian

end Messing
end Dieudonne
end Va3

end
