import RequestProject.Crystalline.HomWittCandidatePerfectField
import RequestProject.Crystalline.CrystalOfModules
import RequestProject.Crystalline.AbelianPDivisibleGroup

/-!
# The three remaining crystalline boundaries, stated precisely

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2: "the Frobenius crystal over `V/pV` defined by taking the dual of
  the Lie algebra of the universal vector extension of the abelian scheme `A`",
  and its identification with `H¹_dR`.
* Va3 §5.2.4, §5.4.1 e): crystalline evaluation at the PD thickenings
  `W_n(k) ↠ k`.

Round M-CRYS 4 constructs the perfect-field Dieudonné module (an actual
`W(k)`-module with actual `F`, `V`, `F V = V F = p`) in
`HomWittCandidateModule.lean` / `HomWittCandidatePerfectField.lean`.  Three
classical inputs are *not* constructed, and this file states each of them as a
precisely typed proposition, indexed by the **actual** objects.  None of them is
an axiom, and nothing in the project consumes them as a hypothesis.

1. **Crystal extension** (§5 of the round instructions):
   `HomWittCandidateCrystalExtensionStatement` — the perfect-field evaluation extends
   to an actual `Va3.Crystalline.CrystalOfModules` on the crystalline test
   category, whose value at the actual thickening `W_n(k) ↠ k` is
   `D(G)/p^n D(G)`.

2. **Universal vector extension** (§6): the universal property itself is
   *defined* here (`IsUniversalVectorExtension`) and its **uniqueness is
   proved** (`isUniversalVectorExtension_unique_iso`); only the *existence* is
   left as a boundary (`UniversalVectorExtensionExistsStatement`), together with
   the honest record that the class of vectorial group schemes cannot yet be
   defined intrinsically, because the additive group scheme `𝔾ₐ` over a base
   scheme is not available (there is no Hopf-algebra-to-scheme-group-object
   bridge in the pinned Mathlib).

3. **De Rham comparison** (§7): algebraic de Rham cohomology of schemes does
   not exist in the pinned Mathlib (there is no sheaf of relative differentials
   for schemes and no sheaf cohomology of schemes).  A de Rham realization is
   therefore a structured datum `DeRhamRealization` (a module with a Hodge
   submodule) and the comparison is the typed statement
   `IsCrystallineComparison`: an actual `W(k)`-linear isomorphism
   `D(A[p^∞]) ≅ H¹_dR(A)^*` carrying the Hodge filtration `V·D(A[p^∞])` onto the
   annihilator of `ω_A`.  It is *not* an opaque predicate.
-/

universe u v

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne

open VasiuICM

/-! ## 1. Crystal extension -/

section CrystalExtension

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- **Boundary (crystal extension).**

There is an actual crystal of modules on the crystalline test category over
`(W(k), pW(k), γ)` whose value at the actual PD thickening `W_n(k) ↠ k` is the
reduction `D(G)/p^n D(G)` of the actual Dieudonné module of the actual
`p`-divisible group `G`: for each `n ≥ 1` there is a surjection from `D(G)`,
semilinear along the structural map `W(k) → W_n(k)`, whose kernel is exactly
`p^n D(G)`.

This is a fully typed statement about the actual objects; it is not proved in
this project (it requires the crystalline base-change theory of Berthelot,
Breen and Messing).

**Quarantine notice (round M-CRYS 4A).**  The statement is about the
`Hom`-into-Witt *candidate*, not about Vasiu's crystal: proving it would not
produce Messing's crystal, because the candidate is not known to agree with the
dual Lie algebra of the universal vector extension (and does not agree with the
contravariant Dieudonné module on multiplicative-type parts).  The source-facing
existence statement is
`Va3.Dieudonne.Messing.MessingDieudonneCrystalExistsStatement`. -/
def HomWittCandidateCrystalExtensionStatement
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p) : Prop :=
  ∃ C : Crystalline.CrystalOfModules.{u, u} (WittBase.wittDividedPowers p k),
    ∀ (n : ℕ) (hn : 0 < n),
      ∃ e : (perfectFieldHomWittCandidateModule p k Co G).carrier
              →ₛₗ[algebraMap (𝕎 k) (Crystalline.wittThickening p k hn).T]
            C.obj (Crystalline.wittThickening p k hn),
        Function.Surjective e ∧
          ∀ m, e m = 0 ↔ ∃ m', m = ((p : 𝕎 k) ^ n) • m'

end CrystalExtension

/-! ## 2. Universal vector extension -/

section UniversalVectorExtension

variable {S : Scheme.{u}}

/-- **An extension of a commutative group scheme `A` by a group scheme in the
class `Vec`** (Messing, LNM 264, Ch. I–IV; Vasiu §5.2.2).

**Orientation (source convention, corrected in round M-CRYS 4A).**  Messing's
universal vector extension of a Barsotti–Tate group `G` (or of an abelian
scheme `A`) is an extension

```text
0 → V → E(G) → G → 0
```

*of `G` itself* — not of its Cartier dual — by a **vector group** `V` (for an
abelian scheme, `V = ω_{A^∨}`).  Messing's crystal is `Lie E(G)`, a covariant
object; Vasiu §5.2.2 takes the **dual of the Lie algebra**, obtaining a
contravariant object whose reduction is `H¹_dR(A/V)`.  The `Lie`-then-`dual`
order is load-bearing, and the extension is attached to `G`, its dual entering
only through the vector group.

All data are actual: an actual commutative group scheme `E`, an actual
homomorphism `proj : E → A`, an actual kernel-side group scheme in the class
`Vec`, an actual homomorphism into `E`, and — added in this round — the actual
**exactness** conditions: `proj` is an epimorphism and `incl` realises `ker` as
the categorical kernel of `proj`.  Without those the structure was satisfied by
non-extensions (e.g. `incl = 1` with `ker` arbitrary).

`Vec` is an explicit parameter because the class of *vectorial* group schemes
(finite products of `𝔾ₐ`, or the additive group of a locally free sheaf) cannot
be defined intrinsically in the pinned Mathlib: there is no construction of
`𝔾ₐ` as an `AlgebraicGeometry.Scheme`-valued group object.  That gap is the
precise boundary recorded in
`DIEUDONNE_CRYSTAL_IMPLEMENTATION_REPORT.md`, §6. -/
structure VectorExtension (Vec : CommGroupSchemeOver S → Prop)
    (A : CommGroupSchemeOver S) where
  /-- The total space of the extension. -/
  E : CommGroupSchemeOver S
  /-- The kernel group scheme. -/
  ker : CommGroupSchemeOver S
  /-- The kernel is vectorial. -/
  ker_vec : Vec ker
  /-- The inclusion of the kernel. -/
  incl : ker.overObj ⟶ E.overObj
  /-- The inclusion is a homomorphism. -/
  incl_isMonHom : IsMonHom incl
  /-- The projection to `A`. -/
  proj : E.overObj ⟶ A.overObj
  /-- The projection is a homomorphism. -/
  proj_isMonHom : IsMonHom proj
  /-- The composite `ker → E → A` is the trivial homomorphism. -/
  comp_trivial : incl ≫ proj = 1
  /-- Exactness on the right: `proj` is an epimorphism. -/
  proj_epi : Epi proj
  /-- Exactness in the middle: `incl` realises `ker` as the kernel of `proj`,
  i.e. every `S`-morphism into `E` killed by `proj` factors uniquely through
  `ker`. -/
  incl_isKernel : ∀ {Z : Over S} (h : Z ⟶ E.overObj), h ≫ proj = 1 →
    ∃! g : Z ⟶ ker.overObj, g ≫ incl = h

attribute [instance] VectorExtension.incl_isMonHom VectorExtension.proj_isMonHom
  VectorExtension.proj_epi

/-- The kernel inclusion in a vector extension is a monomorphism. This is a
formal consequence of the uniqueness clause in its actual kernel universal
property, not an additional exactness assumption. -/
instance VectorExtension.incl_mono {Vec : CommGroupSchemeOver S → Prop}
    {A : CommGroupSchemeOver S} (X : VectorExtension Vec A) : Mono X.incl := by
  constructor
  intro Z g₁ g₂ hg
  have hh : (g₂ ≫ X.incl) ≫ X.proj = 1 := by
    rw [Category.assoc, X.comp_trivial, MonObj.comp_one]
  exact (X.incl_isKernel (g₂ ≫ X.incl) hh).unique hg rfl

/-- **The universal property of the universal vector extension of `A`.**

`X` is universal if every extension `Y` of `A` by a vectorial group scheme
receives a *unique* homomorphism from the total space of `X` over `A`; i.e. `X`
is initial in the category of vector extensions of `A`.  This is Messing's
universal property (equivalently: every such `Y` is a pushout of `X` along a
unique linear map of the vector groups), and it is the property Va3 §5.2.2 uses
when it identifies the crystal with the dual Lie algebra of the universal
vector extension of `A` (or of the `p`-divisible group of `A`). -/
def IsUniversalVectorExtension {Vec : CommGroupSchemeOver S → Prop}
    {A : CommGroupSchemeOver S} (X : VectorExtension Vec A) : Prop :=
  ∀ Y : VectorExtension Vec A,
    ∃! f : X.E.overObj ⟶ Y.E.overObj, IsMonHom f ∧ f ≫ Y.proj = X.proj

/-- **Uniqueness of the universal vector extension** (proved).

Two universal vector extensions of the same `A` are canonically isomorphic:
there are homomorphisms in both directions over `A` whose composites are the
identities.  This is the standard universal-object argument, and it means the
only thing still missing in §6 is *existence*. -/
theorem isUniversalVectorExtension_unique_iso {Vec : CommGroupSchemeOver S → Prop}
    {A : CommGroupSchemeOver S} {X Y : VectorExtension Vec A}
    (hX : IsUniversalVectorExtension X) (hY : IsUniversalVectorExtension Y) :
    ∃ f : X.E.overObj ⟶ Y.E.overObj, ∃ g : Y.E.overObj ⟶ X.E.overObj,
      IsMonHom f ∧ IsMonHom g ∧ f ≫ Y.proj = X.proj ∧ g ≫ X.proj = Y.proj ∧
        f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ := by
  obtain ⟨f, ⟨hfmon, hf⟩, huf⟩ := hX Y
  obtain ⟨g, ⟨hgmon, hg⟩, hug⟩ := hY X
  refine ⟨f, g, hfmon, hgmon, hf, hg, ?_, ?_⟩
  · obtain ⟨_, _, hu⟩ := hX X
    rw [hu (f ≫ g) ⟨by haveI := hfmon; haveI := hgmon; infer_instance, by
      rw [Category.assoc, hg, hf]⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _⟩]
  · obtain ⟨_, _, hu⟩ := hY Y
    rw [hu (g ≫ f) ⟨by haveI := hfmon; haveI := hgmon; infer_instance, by
      rw [Category.assoc, hf, hg]⟩,
      hu (𝟙 _) ⟨inferInstance, Category.id_comp _⟩]

/-- **Boundary (existence of the universal vector extension).**

For a class `Vec` of vectorial group schemes and an actual commutative group
scheme `A` over `S`, a universal vector extension exists (Messing, LNM 264,
Ch. IV).  This is *not* proved here.  The statement depends on the
caller-supplied class `Vec`: for a class that is too small it is false, so it is
not vacuous, but neither is it source-certified as long as `Vec` is a
parameter. -/
def UniversalVectorExtensionExistsStatement (Vec : CommGroupSchemeOver S → Prop)
    (A : CommGroupSchemeOver S) : Prop :=
  ∃ X : VectorExtension Vec A, IsUniversalVectorExtension X

end UniversalVectorExtension

/-! ## 3. De Rham realization and the crystalline comparison -/

section DeRham

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- **A de Rham realization**: a module `H1` (intended: `H¹_dR(A/W(k))`)
together with an actual submodule `omega` (intended: `ω_A`, the Hodge
filtration).

This is a structured datum, not a construction, because the pinned Mathlib has
no sheaf of relative differentials for schemes and no sheaf cohomology of
schemes; algebraic de Rham cohomology therefore does not exist in the library.
Isolating it here is exactly the instruction of §7 ("if algebraic de Rham
cohomology itself is absent, isolate that construction before the comparison
theorem"). -/
structure DeRhamRealization (Λ : Type u) [CommRing Λ] where
  /-- The first de Rham cohomology module. -/
  H1 : Type u
  [addCommGroup : AddCommGroup H1]
  [isModule : Module Λ H1]
  /-- The Hodge filtration `ω ⊆ H¹_dR`. -/
  omega : Submodule Λ H1

attribute [instance] DeRhamRealization.addCommGroup DeRhamRealization.isModule

/-- **The crystalline–de Rham comparison, as a typed statement.**

`M` (intended: the Hodge-filtered Dieudonné module of `A[p^∞]`) is comparable
to `dR` (intended: `H¹_dR(A/W(k))` with its Hodge filtration `ω_A`) if there is
an actual `Λ`-linear isomorphism

```text
M ≅ Hom_Λ(H¹_dR, Λ) = (H¹_dR)^*
```

carrying the Hodge filtration `F¹(M)` of `M` onto the annihilator of `ω`.  The
dual appears because Vasiu's conventions are contravariant; the annihilator is
the dual of the quotient `H¹_dR/ω`, matching the fact (proved in
`HodgeFiltration.lean`) that `M/F¹(M)` is killed by `p`.

This is a genuine typed comparison, not an opaque `CrystallineComparison`
predicate. -/
def IsCrystallineComparison {Λ : Type u} [CommRing Λ] {sigma : Λ ≃+* Λ} {q : ℕ}
    (M : FilteredFVModule.{u, u} Λ sigma q) (dR : DeRhamRealization Λ) : Prop :=
  ∃ e : M.toFVModule.carrier ≃ₗ[Λ] Module.Dual Λ dR.H1,
    Submodule.map (e : M.toFVModule.carrier →ₗ[Λ] Module.Dual Λ dR.H1) M.Fil
      = dR.omega.dualAnnihilator

/-- **Boundary (crystalline–de Rham comparison for an abelian scheme).**

For an actual abelian scheme `A` over `Spec k` whose multiplication by `p` is an
isogeny, the Hodge-filtered Dieudonné module of the actual `p`-divisible group
`A[p^∞]` is comparable, in the above typed sense, to any de Rham realization of
`A`.  The construction of the de Rham realization itself is the missing
ingredient; see §7 of the report. -/
def HomWittCandidateDeRhamComparisonStatement
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (A : AbelianSchemeCore (specOfField k)) (hA : A.IsogenyTheorem p)
    (dR : DeRhamRealization (𝕎 k)) : Prop :=
  IsCrystallineComparison
    (perfectFieldHomWittCandidateVerFiltered p k Co (A.pDivisibleGroup_of_isogeny p hA)) dR

end DeRham

end Dieudonne
end Va3
