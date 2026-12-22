import Mathlib.Tactic.Common
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Vasiu's integral canonical models — abstract framework (Sections 1, 2, 9)

This file formalizes the *structural / logical* backbone of the source
`Vasiu_integral_models_streamlined.tex` ("Integral Canonical Models of Shimura
Varieties. A streamlined reconstruction of Vasiu's preabelian-type program").

The geometric objects of the paper (Shimura varieties, abelian schemes,
crystalline cohomology, reductive `ℤ_p`-group schemes, …) are far beyond the
current Mathlib library.  We therefore model them *abstractly*: the category of
`O`-schemes is an arbitrary category `Sch`, its generic fibre is captured by a
functor `genFib : Sch ⥤ Gen`, and the paper's predicates ("healthy", "smooth",
…) are abstract predicates on `Sch`.  Over this abstraction the *extension
property* arguments of §2 and §9 are genuine, non-vacuous statements, and their
proofs (Uniqueness, Recognition) are the real category-theoretic arguments of
the paper.

Results that the source explicitly imports as black boxes ("status: input") are
represented as hypotheses, never as axioms.
-/

open CategoryTheory

namespace VasiuICM

universe u v

section Framework

variable {Sch : Type u} [Category Sch] {Gen : Type v} [Category Gen]

/-- **Definition (Healthy regular scheme) — §2.2 of the source.**

The source: "Let `O` be a discrete valuation ring of mixed characteristic.  A
regular, flat `O`-scheme `Y` is *healthy* if, whenever `U ⊆ Y` contains the
generic fibre and `Y ∖ U` has codimension at least two, every abelian scheme over
`U` extends to an abelian scheme over `Y`."

Modeled abstractly over a type `OpenSub` of open subschemes of `Y`:
`ContainsGenericFibre U` and `CodimGeTwoComplement U` capture the two conditions
on `U`, and `AbelianSchemeExtends U` says that every abelian scheme over `U`
extends over `Y`.  Healthiness is the resulting implication for all such `U`.
The abstract predicate `Healthy : Sch → Prop` used elsewhere in this development
is the corresponding proposition attached to a scheme. -/
def HealthyRegular {OpenSub : Type*} (ContainsGenericFibre : OpenSub → Prop)
    (CodimGeTwoComplement : OpenSub → Prop) (AbelianSchemeExtends : OpenSub → Prop) :
    Prop :=
  ∀ U : OpenSub, ContainsGenericFibre U → CodimGeTwoComplement U →
    AbelianSchemeExtends U

/-- **Definition (Extension property, EP) — §2.2 of the source.**

The source: "An `O`-scheme `T` has the extension property (EP) if for every
healthy regular `O`-scheme `Y`, each morphism `Y_{Frac(O)} → T_{Frac(O)}`
extends uniquely to `Y → T`."

Here `genFib : Sch ⥤ Gen` plays the role of the generic-fibre functor
`(·)_{Frac(O)}`, and `Healthy : Sch → Prop` is the abstract "healthy regular"
predicate of §2.2 (Definition, *Healthy regular scheme*). -/
def HasEP (genFib : Sch ⥤ Gen) (Healthy : Sch → Prop) (T : Sch) : Prop :=
  ∀ (Y : Sch), Healthy Y →
    ∀ (φ : genFib.obj Y ⟶ genFib.obj T), ∃! Φ : Y ⟶ T, genFib.map Φ = φ

/-- **Definition (Integral canonical model) — Definition `def:icm`, §2.2.**

The source (Definition, *Integral canonical model*): a smooth `O`-scheme `𝒩`
with `𝒩_E ≃ Sh_H(G,X)` on the generic fibre, whose small finite levels are of
finite type with finite-étale transition maps, and which has EP.

**This is a fragment of that definition, over an arbitrary category** (audit N02 of
`VASIU_HOSTILE_AUDIT_2026-09-20_ROUND2.md`): only smoothness, EP and the generic
identification are kept.  The finite-type, finite-étale-tower and Hecke-equivariance
clauses are *not* formalized here (a clause in a docstring is not a hypothesis).  The
scheme-level predicates are `ICMGeometry.IsIntegralCanonicalModel` (single object),
`ModelGeometryBoundary.IsFiniteLevelOfICM` and `ICMGeometry.AllLevelCoverWithEP` (EP on
the all-level object), and the carriers `FullHeckeICM.FullPrimeToPICM`,
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`. -/
structure IsICM (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    (Sh : Gen) (N : Sch) : Prop where
  /-- `𝒩` is smooth over `O`. -/
  smooth : Smooth N
  /-- `𝒩` has the extension property. -/
  ep : HasEP genFib Healthy N
  /-- The generic fibre `𝒩_E` is isomorphic to the Shimura variety `Sh`. -/
  gen : Nonempty (genFib.obj N ≅ Sh)

/-
**Proposition (Uniqueness) — Proposition `prop:uniqueness`, §2.2.**

The source: "An integral canonical model, if it exists, is unique up to a unique
`G(𝔸_f^p)`-equivariant isomorphism inducing the identity on the generic fibre."

Proof (as in the source): apply EP of `N₂` to the identification of generic
fibres coming from `i₁, i₂` (valid since a smooth `O`-scheme is healthy,
hypothesis `smooth_healthy`); this produces `N₁ → N₂`.  Reversing the roles
produces the inverse, and uniqueness in EP forces the two composites to be the
identity.  The equivariance clause holds on the dense generic fibre and hence
everywhere by separatedness; we formalize the core statement that the inducing
isomorphism exists and is unique.
-/
theorem icm_unique (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    (smooth_healthy : ∀ {Y : Sch}, Smooth Y → Healthy Y)
    {Sh : Gen} {N₁ N₂ : Sch}
    (hs₁ : Smooth N₁) (hs₂ : Smooth N₂)
    (ep₁ : HasEP genFib Healthy N₁) (ep₂ : HasEP genFib Healthy N₂)
    (i₁ : genFib.obj N₁ ≅ Sh) (i₂ : genFib.obj N₂ ≅ Sh) :
    ∃! Φ : N₁ ≅ N₂, genFib.map Φ.hom ≫ i₂.hom = i₁.hom := by
  -- By EP of $N₂$, there exists a unique morphism $f : N₁ \to N₂$ such that $genFib.map f = i₁.hom ≫ i₂.inv$.
  obtain ⟨f, hf⟩ : ∃! f : N₁ ⟶ N₂, genFib.map f = i₁.hom ≫ i₂.inv := by
    exact ep₂ _ ( smooth_healthy hs₁ ) _;
  -- By EP of $N₁$, there exists a unique morphism $g : N₂ \to N₁$ such that $genFib.map g = i₂.hom ≫ i₁.inv$.
  obtain ⟨g, hg⟩ : ∃! g : N₂ ⟶ N₁, genFib.map g = i₂.hom ≫ i₁.inv := by
    exact ep₁ N₂ ( smooth_healthy hs₂ ) _;
  refine' ⟨ ⟨ f, g, _, _ ⟩, _, _ ⟩;
  all_goals norm_num [ hf.1, hg.1 ];
  any_goals intro y hy; ext;
  any_goals apply ep₁ N₁ ( smooth_healthy hs₁ ) ( 𝟙 _ ) |> ExistsUnique.unique; simp +decide [ hf.1, hg.1 ];
  any_goals apply ep₂ N₂ ( smooth_healthy hs₂ ) ( 𝟙 _ ) |> ExistsUnique.unique; simp +decide [ hf.1, hg.1 ];
  any_goals exact genFib.map_id _;
  exact hf.2 _ ( by simpa [ hf.1 ] using! congr_arg ( fun x => x ≫ i₂.inv ) hy )

/-- **Proposition (Recognition criterion) — §9.1 of the source.**

The source: "Let `𝒳` be a smooth model of `Sh_H(G,X)` over `O_{E,(v)}`.  If
(1) `𝒳` has EP, (2) at sufficiently small level it is of finite type, and (3)
its generic identification is compatible with the Hecke action, then `𝒳` is the
integral canonical model."

Proof: "This is Definition `def:icm` plus uniqueness, Proposition
`prop:uniqueness`."  We formalize the first half — that the three conditions
exhibit `𝒳` as an integral canonical model — the uniqueness being
`icm_unique`. -/
theorem recognition_criterion (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    {Sh : Gen} {X : Sch}
    (hs : Smooth X) (hep : HasEP genFib Healthy X) (hi : genFib.obj X ≅ Sh) :
    IsICM genFib Healthy Smooth Sh X :=
  ⟨hs, hep, ⟨hi⟩⟩

/-- **Proposition (Formal smoothness is the missing property) — Proposition
`prop:normalization-criterion`, §2.2.**

The source: "Let `𝒩` be the normalization of the closure of `Sh_H(G,X)` in
`𝒜_O`.  Then `𝒩` is normal, has EP, and is an integral canonical model if it is
formally smooth over `O`."

The geometric facts that the normalization is normal and inherits EP (from the
EP of the Siegel moduli scheme, the valuative criterion, and the universal
property of normalization) are taken as hypotheses `hep` and are documented in
the source's proof.  The remaining implication — formal smoothness together
with local finite presentation gives smoothness, whence Definition `def:icm`
applies — is the assembly formalized here (`fs_smooth`). -/
theorem normalization_is_icm (genFib : Sch ⥤ Gen) (Healthy Smooth : Sch → Prop)
    (FormallySmooth : Sch → Prop) {Sh : Gen} {N : Sch}
    (fs_smooth : FormallySmooth N → Smooth N)
    (hep : HasEP genFib Healthy N) (hi : genFib.obj N ≅ Sh)
    (hfs : FormallySmooth N) :
    IsICM genFib Healthy Smooth Sh N :=
  ⟨fs_smooth hfs, hep, ⟨hi⟩⟩

end Framework

end VasiuICM