import RequestProject.Crystalline.DieudonneCrystalBoundaries
import RequestProject.Crystalline.FModuleTensor
import RequestProject.Crystalline.MessingDieudonneCarrier

/-!
# The source-facing Messing/Vasiu Dieudonné object

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: "let `(M, Φ_M, ∇)` be the evaluation at
  the thickening attached naturally to the closed embedding
  `Spec(V/pV) ↪ Spec(R_e)` of the **Frobenius crystal over `V/pV` defined by
  taking the dual of the Lie algebra of the universal vector extension of the
  abelian scheme `A` (or of the `p`-divisible group of `A`)** (see [Me] and
  [Fa3])".  Loc. cit. further records: `M` is a free `R_e`-module of rank
  `dim_ℚ W`; `F¹(M) ⊆ M` is the inverse image of the Hodge filtration of
  `H¹_dR(A/V)`; the restriction of `Φ_M` to `F¹(M)` is divisible by `p`; `∇` is
  an integrable connection, nilpotent mod `p`, and `Φ_M` is `∇`-parallel and
  `Φ`-linear.
* Vasiu §5.2.2.1: the specialization `(M_0, φ_0) := (M, Φ_M) ⊗_{R_e} V_0` **is**
  the contravariant Dieudonné module of `A_𝔽`.
* [Me] W. Messing, *The crystals associated to Barsotti–Tate groups, with
  applications to abelian schemes*, LNM 264, Springer 1972 — the universal
  vector extension `0 → V → E(G) → G → 0` and the crystal `Lie E(G)`.
* [Fa3] G. Faltings, *Integral crystalline cohomology over very ramified
  valuation rings* — the ring `R_e` and the filtered Frobenius modules.

## Round M-CRYS 5C: what changed in this file

Before this round the source-facing path of this file consisted of

```text
Vec : CommGroupSchemeOver S → Prop     (an arbitrary class of "vectorial" groups)
LieAlgebraDatum                        (an arbitrary module called "the Lie algebra")
UniversalVectorExtensionTower Vec G    (universal extensions of the finite levels)
MessingDieudonneCrystalData            (an arbitrary FModule mapping onto the duals)
```

All four are now **quarantined** in the namespace
`Va3.Dieudonne.Messing.Quarantine` at the bottom of this file: their abstract
mathematics is intact and still compiles, nothing was deleted, but nothing on
the source-facing path uses them.  The reasons, established by the audits of
round M-CRYS 5C and recorded in `MESSING_CARRIER_INTEGRATION_REPORT.md`:

* **`Vec`** is superfluous: the project now has the intrinsic vector groups
  `V(O_S^n)` (`VasiuICM.IsVectorGroup`) and their locally free form
  (`VasiuICM.IsVectorGroupLocally`), so the source-facing extension notion
  `Va3.Dieudonne.Messing.MessingVectorExtension` has no class parameter at all.
* **`LieAlgebraDatum`** is superfluous: the project now constructs `Lie`
  intrinsically at the identity section (`Va3.Lie.LieTangent`, round M-CRYS 5D),
  with no affineness hypothesis; the coordinate-ring construction
  `Va3.Lie.lieOfAffine` survives only for affine examples.
* **`UniversalVectorExtensionTower`** is not the source object.  Vasiu §5.2.2
  and Messing LNM 264 Ch. IV take the universal vector extension **of the
  abelian scheme `A`, or of its `p`-divisible group `G`, itself** — not a
  compatible system of universal extensions of the finite levels `G[p^n]`.
  A finite-level description exists in the literature (Mazur–Messing), but it
  is a *comparison theorem*, unproved here; the tower is therefore classified
  **DERIVABLE-BUT-UNPROVED** and kept off the source-facing path.
* **`MessingDieudonneCrystalData`** bundled an arbitrary `FModule` with an
  arbitrary filtration and called the bundle the source object.  Round M-CRYS
  5C stops honestly at the carrier; Frobenius, filtration and connection are
  recorded as typed targets on the actual carrier
  (`Va3.Dieudonne.Messing.DMessingFrobeniusStatement`,
  `Va3.Dieudonne.Messing.DMessingFreeFiniteStatement`) and are *not* attached
  as data.

## The source-facing path now

```text
MessingVectorExtension A          fppf-exact extension of the actual group
    (RequestProject/Crystalline/MessingVectorExtension.lean)
        ↓  intrinsic Lie at the identity (dual numbers), no affineness
Va3.Lie.LieTangent R X.E
        ↓  dual
dMessing X = Lie(X.E)^∨           (RequestProject/Crystalline/MessingDieudonneCarrier.lean)
```

and this file only adds the abelian-scheme facing wrappers and the honest
existence boundary.

## Main declarations

* `Va3.Dieudonne.Messing.dMessingAbelian` — Vasiu's carrier for an actual
  abelian scheme over an actual affine base.
* `Va3.Dieudonne.Messing.AbelianSchemeMessingCarrierExistsStatement` — the
  exact remaining source-facing existence boundary.
* `Va3.Dieudonne.Messing.isAffine_pDivisibleStage` — the finite levels of a
  `p`-divisible group over an affine base are affine (proved), so the gated
  `Lie` applies to them.
* `Va3.Dieudonne.Messing.Quarantine.*` — the former architecture, retained but
  off the source path.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

open VasiuICM

/-! ## 1. The source-facing objects -/

section SourceFacing

variable {R : CommRingCat.{u}} {p : ℕ}

/-- **The source-facing Dieudonné carrier of an actual abelian scheme**
(Va3 §5.2.2: "the dual of the Lie algebra of the universal vector extension of
the abelian scheme `A`").

`X` is an actual Messing vector extension of the actual abelian scheme `A` over
the actual affine base `Spec R`: fppf-exact, with a finite locally free vector
group as kernel and no arbitrary class parameter.  The carrier is
`Lie(X.E)^∨`, formed with the intrinsic tangent Lie algebra
`Va3.Lie.LieTangent` — in particular `A` and the total space `X.E` need **not**
be affine, which is what Va3 §5.2.2 requires of an abelian scheme (round
M-CRYS 5D, §10). -/
abbrev dMessingAbelian (A : AbelianSchemeCore (Spec R))
    (X : MessingVectorExtension A.toCommGroupSchemeOver) : Type u :=
  dMessing X

/-- **Boundary (existence of Vasiu's §5.2.2 object for an abelian scheme).**

There is a universal Messing vector extension of the actual abelian scheme `A`
over `Spec R`.  Given such data the carrier is *constructed*; this proposition
is the entire remaining source-facing existence boundary (Messing, LNM 264,
Ch. IV).  Since round M-CRYS 5D it carries **no affineness clause**: the
universal vector extension of a positive-dimensional abelian scheme is not
affine, and the intrinsic `Lie` no longer needs it.  It is not proved here,
nothing assumes it, and the `Hom`-into-Witt candidate does not discharge it. -/
def AbelianSchemeMessingCarrierExistsStatement (A : AbelianSchemeCore (Spec R)) : Prop :=
  MessingCarrierExistsStatement A.toCommGroupSchemeOver

/-- **The finite levels of a `p`-divisible group over an affine base are
affine** (proved).

Each `G[p^n]` is finite locally free over `Spec R`, hence its carrier is an
actual affine scheme, so the affine coordinate-ring `Va3.Lie.lieOfAffine`
applies to it in addition to the intrinsic `Va3.Lie.LieTangent`.  This is a
statement about the finite levels only; it is *not* used by the source-facing
carrier, which since round M-CRYS 5D requires no affineness at all. -/
theorem isAffine_pDivisibleStage (G : PDivisibleGroup (Spec R) p) (n : ℕ) :
    IsAffine (G.stage n).carrier :=
  Va3.Lie.isAffine_of_isFiniteLocallyFree (G.finiteLocallyFree n)

end SourceFacing

/-! ## 2. Quarantine: the pre-5C architecture

Nothing below is on the source-facing path.  It is kept because its abstract
mathematics (the universal-property bookkeeping, the anti-vacuity lemma) is
correct and was verified in earlier rounds, and because deleting it would erase
the record of what was replaced.  The guards in
`RequestProject/Audit/MessingCarrierSourceFidelityGuards.lean` fail if any of
these names re-enters the source-facing path. -/

namespace Quarantine

/-! ### Q1. Universal vector extensions of the finite levels (quarantined) -/

section Tower

variable {S : Scheme.{u}} {p : ℕ}

/-- **Messing's universal vector extensions of the levels of a `p`-divisible
group.**

For each `n` an actual universal vector extension `0 → V_n → E(G_n) → G_n → 0`
of the actual finite level `G_n` (Messing, LNM 264, Ch. IV), together with the
actual transition morphisms `E(G_n) ⟶ E(G_{n+1})` covering the transitions
`G_n ↪ G_{n+1}` of the `p`-divisible group.  Messing's crystal of `G` is
built from `Lie E(G) = lim_n Lie E(G_n)`.

The orientation is the source one: the extensions are extensions **of the
levels of `G` itself**, by vector groups, and the transitions go in the same
direction as those of `G`. -/
structure UniversalVectorExtensionTower (Vec : CommGroupSchemeOver S → Prop)
    (G : PDivisibleGroup S p) where
  /-- The universal vector extension of the level `G_n`. -/
  level : ∀ n, VectorExtension Vec (G.stage n)
  /-- Each level extension is universal. -/
  universal : ∀ n, IsUniversalVectorExtension (level n)
  /-- The transition `E(G_n) ⟶ E(G_{n+1})`. -/
  trans : ∀ n, (level n).E.overObj ⟶ (level (n + 1)).E.overObj
  /-- The transitions are homomorphisms of group schemes. -/
  trans_isMonHom : ∀ n, IsMonHom (trans n)
  /-- The transitions cover the transitions of the `p`-divisible group. -/
  trans_proj : ∀ n,
    trans n ≫ (level (n + 1)).proj = (level n).proj ≫ transOver G n

attribute [instance] UniversalVectorExtensionTower.trans_isMonHom

end Tower

/-! ### Q2. Lie algebras as a datum (quarantined) -/

/-- **The Lie algebra of the total space of a vector extension**, as a datum.

Vasiu §5.2.2 forms `Lie` of the universal vector extension and then dualizes.
The pinned Mathlib provides no Lie-algebra functor for `Scheme`-valued group
objects (there is no sheaf of relative differentials for schemes), so the Lie
algebra is supplied as structured data rather than constructed.  This is a
recorded boundary, listed in `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`. -/
structure LieAlgebraDatum {S : Scheme.{u}} (Λ : Type u) [CommRing Λ]
    (_E : CommGroupSchemeOver S) where
  /-- The underlying module of the Lie algebra. -/
  carrier : Type u
  [addCommGroup : AddCommGroup carrier]
  [isModule : Module Λ carrier]

attribute [instance] LieAlgebraDatum.addCommGroup LieAlgebraDatum.isModule

/-! ### Q3. The former source-facing crystal datum (quarantined) -/

section Data

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {Phi : Λ →+* Λ} {p : ℕ}

/-- **The Messing/Vasiu Dieudonné crystal datum of an actual `p`-divisible
group** (Va3 §5.2.2, following [Me] and [Fa3]).

The load-bearing content follows Vasiu's definition literally:

```text
universal vector extension  →  Lie  →  dual  →  crystal
```

* `uve`: Messing's universal vector extensions of the levels `G_n`;
* `lie`: their Lie algebras, with the functorial transition maps
  `Lie E(G_n) → Lie E(G_{n+1})`;
* `crystal`: an actual `Λ`-module with an actual `Φ`-semilinear Frobenius
  (Vasiu's `(M, Φ_M)`);
* `dualLevel`, `dualLevel_surjective`, `dualLevel_compat`,
  `dualLevel_separating`: the crystal **is** the dual of the Lie algebra of the
  universal vector extension — it maps onto every `Dual Λ (Lie E(G_n))`,
  compatibly with the transitions, and nothing but `0` is annihilated by all of
  these maps.  These four fields are what prevents an arbitrary `Λ`-module with
  a semilinear endomorphism from being accepted as a Messing realization;
* `free`, `finite`: Va3 §5.2.2, "`M` is a free `R_e`-module of dimension
  `dim_ℚ(W)`";
* `Fil` and `frob_Fil_divisible`: Va3 §5.2.2, "the restriction of `Φ_M` to
  `F¹(M)` is divisible by `p`".  Note that `Fil` is **not** defined as the image
  of a Verschiebung: over Vasiu's base ring `R_e` there is no Verschiebung, and
  `F¹(M)` is the inverse image of the Hodge filtration of `H¹_dR(A/V)`.

Not represented here (recorded boundaries, deliberately *not* faked): the base
ring `R_e` with its divided-power filtration and Frobenius lift, the connection
`∇` with its integrability and nilpotence mod `p`, the identification
`M/F¹(R_e)M = H¹_dR(A/V)`, and the crystal structure on all PD thickenings. -/
structure MessingDieudonneCrystalData (Λ : Type u) [CommRing Λ] (Phi : Λ →+* Λ)
    (p : ℕ) {S : Scheme.{u}} (G : PDivisibleGroup S p) where
  /-- The class of vectorial group schemes (a parameter: `𝔾ₐ` is not available
  as a `Scheme`-valued group object in the pinned Mathlib). -/
  Vec : CommGroupSchemeOver S → Prop
  /-- Messing's universal vector extensions of the levels of `G`. -/
  uve : UniversalVectorExtensionTower Vec G
  /-- The Lie algebra of the total space of the level-`n` universal extension. -/
  lie : ∀ n, LieAlgebraDatum Λ (uve.level n).E
  /-- Functoriality of `Lie` along the transitions of the tower. -/
  lieTrans : ∀ n, (lie n).carrier →ₗ[Λ] (lie (n + 1)).carrier
  /-- The crystal `(M, Φ_M)` of Va3 §5.2.2: a `Λ`-module with a `Φ`-semilinear
  Frobenius. -/
  crystal : FModule.{u, u} Λ Phi
  /-- The crystal maps to the `Λ`-dual of each level Lie algebra. -/
  dualLevel : ∀ n, crystal.carrier →ₗ[Λ] Module.Dual Λ (lie n).carrier
  /-- Each of these maps is surjective: the crystal really covers the dual Lie
  algebra of the universal vector extension. -/
  dualLevel_surjective : ∀ n, Function.Surjective (dualLevel n)
  /-- The maps are compatible with the transitions of the tower. -/
  dualLevel_compat : ∀ (n : ℕ) (m : crystal.carrier),
    dualLevel n m = Module.Dual.transpose (lieTrans n) (dualLevel (n + 1) m)
  /-- The crystal has no more elements than the dual Lie algebras see. -/
  dualLevel_separating : ∀ m : crystal.carrier, (∀ n, dualLevel n m = 0) → m = 0
  /-- Va3 §5.2.2: `M` is a free module. -/
  free : Module.Free Λ crystal.carrier
  /-- Va3 §5.2.2: `M` is of finite rank (`dim_ℚ W`). -/
  finite : Module.Finite Λ crystal.carrier
  /-- Va3 §5.2.2: the filtration `F¹(M)`, the inverse image of the Hodge
  filtration of `H¹_dR(A/V)`. -/
  Fil : Submodule Λ crystal.carrier
  /-- Va3 §5.2.2: "the restriction of `Φ_M` to `F¹(M)` is divisible by `p`". -/
  frob_Fil_divisible : ∀ m ∈ Fil, ∃ m', crystal.F m = (p : Λ) • m'

/-- **Boundary (existence of the Messing/Vasiu Dieudonné crystal).**

For an actual `p`-divisible group `G` over `S` there exist a class of vectorial
group schemes, universal vector extensions of the levels of `G`, their Lie
algebras, and a crystal realising the dual of that Lie algebra with Vasiu's
Frobenius and filtration.

This is the *single* existence boundary of the source-facing side (Messing,
LNM 264; Faltings, [Fa3]).  It is not proved in this project, nothing assumes
it, and — crucially — the `Hom`-into-Witt candidate does **not** discharge
it. -/
def MessingDieudonneCrystalExistsStatement (Λ : Type u) [CommRing Λ]
    (Phi : Λ →+* Λ) (p : ℕ) {S : Scheme.{u}} (G : PDivisibleGroup S p) : Prop :=
  Nonempty (MessingDieudonneCrystalData Λ Phi p G)

/-! ### Anti-vacuity: the carrier constrains its crystal -/

/-- If the crystal of a Messing datum is the zero module then every dual Lie
algebra of the universal vector extension vanishes.  (Proved from surjectivity
of `dualLevel`.)  Consequently a datum whose universal vector extensions have
nonzero Lie algebras cannot have a zero crystal. -/
theorem lieDual_subsingleton_of_crystal_subsingleton {G : PDivisibleGroup S p}
    (D : MessingDieudonneCrystalData Λ Phi p G)
    (h : Subsingleton D.crystal.carrier) (n : ℕ) :
    Subsingleton (Module.Dual Λ (D.lie n).carrier) := by
  constructor
  intro f g
  obtain ⟨m, rfl⟩ := D.dualLevel_surjective n f
  obtain ⟨m', rfl⟩ := D.dualLevel_surjective n g
  rw [h.elim m m']

end Data

/-! ### Q4. The comparison with the `Hom`-into-Witt candidate (quarantined) -/

section Comparison

variable {S : Scheme.{u}} {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {p : ℕ}

/-- **The comparison statement: the `Hom`-into-Witt candidate is a Messing
realization.**

There is a `Λ`-linear isomorphism from the candidate module
`lim_n Hom(G_n, W_n)` onto the crystal of a Messing datum, intertwining the two
Frobenii and carrying the image of the candidate Verschiebung onto Vasiu's
filtration `F¹`.

This is exactly the identification that Vasiu's §5.2.2/§5.2.2.1 would require
and that this project has **not** proved.  Nothing in the project assumes it or
uses it as a hypothesis; it is stated so that any future claim that the
candidate "is the Vasiu Dieudonné crystal" must exhibit a proof of it. -/
def HomWittCandidateIsMessingRealization (Co : HomWittCoefficients S Λ sigma p)
    (G : PDivisibleGroup S p)
    (D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G) : Prop :=
  ∃ e : (homWittCandidateModule G Co).carrier ≃ₗ[Λ] D.crystal.carrier,
    (∀ x, e ((homWittCandidateModule G Co).F x) = D.crystal.F (e x)) ∧
      Submodule.map (e : (homWittCandidateModule G Co).carrier →ₗ[Λ] D.crystal.carrier)
        (homWittCandidateModule G Co).verImage = D.Fil

/-- **Boundary (the comparison, as an existential statement).**

Some Messing datum for `G` is realized by the `Hom`-into-Witt candidate built
from the coefficient data `Co`.  Unproved; see
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`. -/
def HomWittCandidateIsMessingRealizationStatement
    (Co : HomWittCoefficients S Λ sigma p) (G : PDivisibleGroup S p) : Prop :=
  ∃ D : MessingDieudonneCrystalData Λ (sigma : Λ →+* Λ) p G,
    HomWittCandidateIsMessingRealization Co G D

end Comparison


end Quarantine

end Messing
end Dieudonne
end Va3
