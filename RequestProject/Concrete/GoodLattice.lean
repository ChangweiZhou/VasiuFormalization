import Mathlib.Algebra.Module.Lattice
import Mathlib.RingTheory.Finiteness.Prod
import RequestProject.Concrete.LocalizedIntegers
import RequestProject.Concrete.SymplecticSimilitude
import RequestProject.Concrete.PerfectAlternating

/-!
# Vasiu §5.8.3: the data a *good lattice* depends on

## Source (Vasiu, `math/0307098`, §5.8.3, Definition)

> Let `f : (G,X) ↪ (GSp(W,ψ),S)` be an injective map and let `p` be a prime
> such that `G` is unramified over `ℚ_p`.  A `ℤ_(p)`-lattice `L` of `W` is
> called **good with respect to `f`** if `ψ` induces a perfect form
> `ψ : L ⊗ L → ℤ_(p)` and if the Zariski closure of `G` in `GSp(L,ψ)` is a
> reductive group over `ℤ_(p)`.

Goodness is therefore **not** a property of a lattice alone.  It depends on the
embedding `f`, on the group `G`, on the form `ψ`, and on the prime `p`, and its
second half is a statement about an integral group scheme.  The earlier
blueprint field

```lean
IsGoodLatticeAt : {M : Type u} → [AddCommGroup M] → Submodule ℤ M → ℕ → Prop
```

could not express this: its argument list was too weak (no `f`, no `G`, no `ψ`)
and its base ring was `ℤ` rather than `ℤ_(p)`.  This module supplies the
context objects that carry the data actually occurring in the definition.

Vasiu §5.8.1 defines a *different* notion, "good embedding with respect to
`p`", which is a property of the injective map `f` alone (the hypotheses of
§5.1, resp. §5.7.1, are satisfied) and mentions no lattice.  The two notions
are related by §5.8.4/§5.8.6 (existence of a good lattice implies `f` is a
(very) good embedding for `p` large), but they are not the same notion, and
they are kept apart here: goodness of a lattice is indexed by a
`GoodLatticeSourceContext`, goodness of an embedding by the lattice-free
`SymplecticEmbeddingContext`.

## What is concrete here and what is not

* the base ring `ℤ_(p)` is the actual localization of `ℤ` at `p`
  (`VasiuICM.IntLocalizedAt`);
* `W` is an actual `ℚ`-vector space, `ψ` an actual alternating `ℚ`-bilinear
  form, `L` an actual finitely generated `ℤ_(p)`-submodule of `W` spanning `W`
  over `ℚ`;
* `GSp(W,ψ)` is the actual group of symplectic similitudes
  (`VasiuICM.similitudeGroup`) and `f` an actual injective group homomorphism
  into it;
* condition (1) of §5.8.3 — that `ψ` induces a **perfect** form on `L` — is
  therefore an actual mathematical statement,
  `SymplecticSpaceContext.InducesPerfectFormOn`, phrased with the globally
  defined `VasiuICM.IsPerfectAlternating` of cluster 1, and it is *proved* to
  be stable under the Segre/direct-sum construction;
* condition (2) — reductivity of the Zariski closure of `G` in `GSp(L,ψ)` over
  `ℤ_(p)` — is **not** formalizable with the present library: it needs affine
  group schemes over `ℤ_(p)` and their reductivity.  It stays an external
  predicate, but one indexed by *all* the context data `(G, f, ψ, L, p)`; see
  `VasiuICM.HodgeCoverTheory.IsReductiveZariskiClosureWithRespectTo`.

The Shimura pair `(G,X)` itself, and the unramifiedness of `G` over `ℚ_p`, are
likewise beyond the current library; the context carries the group `G` and the
prime `p`, and the Shimura-datum side is supplied by the blueprint layer.

See `ARCHITECTURE_INVERSION_CLUSTER_2_GOOD_LATTICE_REPORT.md`.
-/

namespace VasiuICM

universe u

/-! ## The two direct-sum constructions agree -/

/-- The direct sum of bilinear forms used by the similitude-group layer
(`VasiuICM.directSumBilin`) is the same form as the one used by the
perfect-alternating layer (`VasiuICM.directSumAlternatingForm`).  This is what
lets the stability theorem `IsPerfectAlternating.directSum` be applied to the
product of two symplectic-space contexts. -/
theorem directSumBilin_eq_directSumAlternatingForm {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (b : LinearMap.BilinForm K M) (c : LinearMap.BilinForm K N) :
    directSumBilin b c = directSumAlternatingForm b c :=
  LinearMap.ext fun _ => LinearMap.ext fun _ => rfl

/-! ## Rational symplectic spaces over `ℤ_(p)` -/

/-- **The ambient symplectic space of Vasiu §5.8.3.**  A *rational symplectic
space*: a finite-dimensional `ℚ`-vector space `W` with a **perfect alternating**
form `ψ` on it, viewed also as a `ℤ_(p)`-module compatibly with the inclusion
`ℤ_(p) ⊆ ℚ`, so that `ℤ_(p)`-lattices of `W` can be spoken about.

This is Vasiu §2.1 on the nose for the base `R = ℚ`:

> for every free module `M` of finite rank … a bilinear form is perfect if it
> induces an isomorphism `M → M*`; a pair `(M,ψ)` with `ψ` a perfect
> alternating form is a symplectic space.

Over the field `ℚ`, "free of finite rank" is `FiniteDimensional ℚ W`, and
perfect alternation is the global definition `VasiuICM.IsPerfectAlternating` of
cluster 1.  Alternation alone would be strictly weaker: the zero form on a
nonzero space is alternating and not perfect
(`VasiuICM.not_isPerfectAlternating_zero`). -/
structure SymplecticSpaceContext (p : ℕ) (hp : p.Prime) where
  /-- The rational vector space `W` of the source definition. -/
  W : Type u
  /-- `W` is an additive group. -/
  [addCommGroupW : AddCommGroup W]
  /-- `W` is a `ℚ`-vector space. -/
  [moduleQW : Module ℚ W]
  /-- `W` is finite-dimensional over `ℚ` (Vasiu §2.1: free of finite rank). -/
  [finiteDimensionalQW : FiniteDimensional ℚ W]
  /-- `W` is in particular a `ℤ_(p)`-module. -/
  [moduleZpW : Module (IntLocalizedAt p hp) W]
  /-- The two scalar actions are compatible: `ℤ_(p) ⊆ ℚ` acts through `ℚ`. -/
  [towerW : IsScalarTower (IntLocalizedAt p hp) ℚ W]
  /-- The form `ψ` of the source definition. -/
  psi : LinearMap.BilinForm ℚ W
  /-- `ψ` is a **perfect alternating** form, so that `(W,ψ)` is a symplectic
  space in the sense of Vasiu §2.1 — not merely an alternating one. -/
  psi_perfectAlternating : IsPerfectAlternating psi

attribute [instance] SymplecticSpaceContext.addCommGroupW
attribute [instance] SymplecticSpaceContext.moduleQW
attribute [instance] SymplecticSpaceContext.finiteDimensionalQW
attribute [instance] SymplecticSpaceContext.moduleZpW
attribute [instance] SymplecticSpaceContext.towerW

namespace SymplecticSpaceContext

variable {p : ℕ} {hp : p.Prime}

/-- `ψ` is alternating.  A *derived* projection now: it follows from
`psi_perfectAlternating`. -/
theorem psi_isAlt (S : SymplecticSpaceContext.{u} p hp) (x : S.W) : S.psi x x = 0 :=
  S.psi_perfectAlternating.isAlt x

/-- `ψ` is perfect: the induced map `W → W*` into the linear dual is an
isomorphism (Vasiu §2.1).  A *derived* projection. -/
theorem psi_pairing_bijective (S : SymplecticSpaceContext.{u} p hp) :
    Function.Bijective (alternatingPairingMap S.psi) :=
  S.psi_perfectAlternating.perfect

/-- `ψ` is antisymmetric. -/
theorem psi_neg_swap (S : SymplecticSpaceContext.{u} p hp) (x y : S.W) :
    S.psi x y = - S.psi y x :=
  S.psi_perfectAlternating.neg_swap x y

/-- **Nondegeneracy.**  A vector of `W` pairing to zero against all of `W` is
zero. -/
theorem eq_zero_of_forall_psi_eq_zero (S : SymplecticSpaceContext.{u} p hp) {x : S.W}
    (hx : ∀ y, S.psi x y = 0) : x = 0 :=
  S.psi_perfectAlternating.eq_zero_of_forall_eq_zero hx

/-- **Regression: a degenerate form cannot inhabit the context.**  If the form
carried by a `SymplecticSpaceContext` is the zero form, then `W` is the zero
space.  Equivalently, there is no such context on a nonzero `W` with `ψ = 0`,
although the zero form is alternating.  This is the exact content the old
`psi_isAlt`-only field failed to capture. -/
theorem eq_zero_of_psi_eq_zero (S : SymplecticSpaceContext.{u} p hp) (h : S.psi = 0)
    (x : S.W) : x = 0 :=
  S.eq_zero_of_forall_psi_eq_zero (fun y => by rw [h]; rfl)

/-- **Regression, contrapositive form.**  On a nonzero `W` the form of a
rational symplectic space cannot be the zero form, even though the zero form is
alternating. -/
theorem psi_ne_zero_of_nontrivial (S : SymplecticSpaceContext.{u} p hp)
    [Nontrivial S.W] : S.psi ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : S.W)
  exact hx (S.eq_zero_of_psi_eq_zero h x)

/-- **`GSp(W, ψ)` of Vasiu §5.8.3** — the similitude group of the perfect
alternating form of a rational symplectic space.

The generic construction `VasiuICM.similitudeGroup b` applies to an arbitrary
bilinear form and is *not* by itself Vasiu's group; this abbreviation is the
source-facing specialisation, available only when `(W,ψ)` really is a
symplectic space in the sense of Vasiu §2.1. -/
abbrev GSp (S : SymplecticSpaceContext.{u} p hp) : Subgroup (S.W ≃ₗ[ℚ] S.W) :=
  similitudeGroup S.psi

/-- **`ℤ_(p)`-lattice of `W`** in the sense of Vasiu §5.8.3: a finitely
generated `ℤ_(p)`-submodule which spans `W` over `ℚ`. -/
structure IsLattice (S : SymplecticSpaceContext.{u} p hp)
    (L : Submodule (IntLocalizedAt p hp) S.W) : Prop where
  /-- A lattice is finitely generated over `ℤ_(p)`. -/
  fg : L.FG
  /-- A lattice of `W` spans `W` over `ℚ`. -/
  spans : Submodule.span ℚ (L : Set S.W) = ⊤

/-- **Finite coordinates for a Vasiu lattice.**  Every `ℤ_(p)`-lattice in a
rational symplectic space admits a basis indexed by a finite type.

The proof uses actual arithmetic of the base: `ℤ_(p)` is a local Dedekind
domain, hence a PID.  The lattice is finitely generated by definition and is
torsion-free because it is a submodule of the rational vector space `W` along
the injective inclusion `ℤ_(p) ↪ ℚ`.  Thus it is finite free.  This is the
coordinate datum needed to replace the point-level `GSp(W,ψ)` target by a
represented finite general-linear ambient in the R1/R2A comparison. -/
noncomputable def IsLattice.finBasis
    (S : SymplecticSpaceContext.{u} p hp)
    (L : Submodule (IntLocalizedAt p hp) S.W)
    (hL : S.IsLattice L) :
    Module.Basis (Fin (Module.finrank (IntLocalizedAt p hp) L))
      (IntLocalizedAt p hp) L := by
  letI : Module.Finite (IntLocalizedAt p hp) L := Module.Finite.of_fg hL.fg
  letI : Module.IsTorsionFree (IntLocalizedAt p hp) S.W :=
    Module.IsTorsionFree.of_smul_eq_zero fun r x hx => by
      have hx' : (algebraMap (IntLocalizedAt p hp) ℚ r) • x = 0 := by
        simpa only [IsScalarTower.algebraMap_smul] using! hx
      rcases smul_eq_zero.mp hx' with hr | hx
      · apply Or.inl
        apply intLocalizedAt_algebraMap_injective p hp
        simpa using! hr
      · exact Or.inr hx
  letI : Module.Free (IntLocalizedAt p hp) L :=
    Module.free_of_finite_type_torsion_free'
  exact Module.finBasis (IntLocalizedAt p hp) L

/-- The finite integral lattice basis extends to a rational basis of the
ambient symplectic space with the *same* coordinate index.  Hence integral and
generic-fibre matrix representations can be compared without choosing a
second unrelated rational basis. -/
noncomputable def IsLattice.rationalBasis
    (S : SymplecticSpaceContext.{u} p hp)
    (L : Submodule (IntLocalizedAt p hp) S.W)
    (hL : S.IsLattice L) :
    Module.Basis (Fin (Module.finrank (IntLocalizedAt p hp) L)) ℚ S.W := by
  -- Mathlib Dec 2026: a spanning lattice is now `Submodule.IsFullLattice`.
  letI : Submodule.IsFullLattice ℚ L :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hL.fg, span_eq_top := hL.spans }
  exact (hL.finBasis S L).extendOfIsLattice ℚ

/-- A lattice has the same finite rank over `ℤ_(p)` as its ambient rational
space has over `ℚ`.  Thus the represented `GL` built from `finBasis` has the
correct rational dimension, rather than merely some finite coordinate type. -/
theorem IsLattice.finrank_eq
    (S : SymplecticSpaceContext.{u} p hp)
    (L : Submodule (IntLocalizedAt p hp) S.W)
    (hL : S.IsLattice L) :
    Module.finrank (IntLocalizedAt p hp) L = Module.finrank ℚ S.W := by
  -- Mathlib Dec 2026: a spanning lattice is now `Submodule.IsFullLattice`.
  letI : Submodule.IsFullLattice ℚ L :=
    { toIsLattice := Submodule.IsLattice.of_fg ℚ hL.fg, span_eq_top := hL.spans }
  exact Submodule.IsFullLattice.finrank_eq ℚ L

/-- **Condition (1) of Vasiu §5.8.3**: `ψ` induces a *perfect* form
`L ⊗ L → ℤ_(p)`.

Formalized as: there is a `ℤ_(p)`-bilinear form on `L` which is perfect
alternating in the global sense of cluster 1
(`VasiuICM.IsPerfectAlternating`, Vasiu §2.1) and whose values are the values
of `ψ` under the inclusion `ℤ_(p) ⊆ ℚ`.  "Induces" is exactly this: the
restriction of `ψ` to `L` takes values in `ℤ_(p)` and is perfect there. -/
def InducesPerfectFormOn (S : SymplecticSpaceContext.{u} p hp)
    (L : Submodule (IntLocalizedAt p hp) S.W) : Prop :=
  ∃ psiL : LinearMap.BilinForm (IntLocalizedAt p hp) L,
    IsPerfectAlternating psiL ∧
      ∀ x y : L, algebraMap (IntLocalizedAt p hp) ℚ (psiL x y) = S.psi x y

/-- **The lattice condition is consistent with the ambient perfect form.**
If `ψ` induces a perfect form on `L`, then the *ambient* `ψ` is already
nondegenerate along `L`: a vector of `L` pairing to zero with every vector of
`L` is zero.

Ambient perfectness is deliberately *not* an extra hypothesis here — it is
carried by the `SymplecticSpaceContext` (Vasiu §2.1) and so belongs to the
space, not to the good-lattice condition (Vasiu §5.8.3).  This statement only
uses condition (1) itself, together with the injectivity of `ℤ_(p) ↪ ℚ`. -/
theorem InducesPerfectFormOn.eq_zero_of_forall_psi_eq_zero
    {S : SymplecticSpaceContext.{u} p hp} {L : Submodule (IntLocalizedAt p hp) S.W}
    (h : S.InducesPerfectFormOn L) {x : S.W} (hx : x ∈ L)
    (hzero : ∀ y ∈ L, S.psi x y = 0) : x = 0 := by
  obtain ⟨psiL, hperf, hval⟩ := h
  have hxL : (⟨x, hx⟩ : L) = 0 := by
    refine hperf.eq_zero_of_forall_eq_zero fun y => ?_
    refine intLocalizedAt_algebraMap_injective p hp ?_
    rw [hval ⟨x, hx⟩ y, map_zero]
    exact hzero (y : S.W) y.2
  exact congrArg Subtype.val hxL

/-- **The induced form is compatible with the ambient one on a spanning
lattice.**  If `L` spans `W` over `ℚ`, a vector of `L` pairing to zero against
all of `L` is zero — which is also what the ambient perfect form of the
context gives.  The two nondegeneracy statements therefore agree on `L`. -/
theorem InducesPerfectFormOn.ambient_consistent
    {S : SymplecticSpaceContext.{u} p hp} {L : Submodule (IntLocalizedAt p hp) S.W}
    (h : S.InducesPerfectFormOn L) {x : S.W} (hx : x ∈ L) :
    ((∀ y ∈ L, S.psi x y = 0) ↔ (∀ y : S.W, S.psi x y = 0)) := by
  constructor
  · intro hL y
    have hx0 : x = 0 := h.eq_zero_of_forall_psi_eq_zero hx hL
    simp [hx0]
  · intro hW y _
    exact hW y

/-- The direct sum `(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)` of two rational symplectic spaces.
This is the target of the Segre embedding used in Vasiu §6.5.1.

It is again a *rational symplectic space*: the product of two
finite-dimensional `ℚ`-vector spaces is finite-dimensional, and the direct sum
of two perfect alternating forms is perfect alternating
(`VasiuICM.IsPerfectAlternating.directSum`) — so the constructor preserves
perfectness, not merely alternation. -/
def prod (S₁ S₂ : SymplecticSpaceContext.{u} p hp) : SymplecticSpaceContext.{u} p hp where
  W := S₁.W × S₂.W
  psi := directSumBilin S₁.psi S₂.psi
  psi_perfectAlternating := by
    rw [directSumBilin_eq_directSumAlternatingForm]
    exact S₁.psi_perfectAlternating.directSum S₂.psi_perfectAlternating

@[simp] theorem prod_psi (S₁ S₂ : SymplecticSpaceContext.{u} p hp) :
    (S₁.prod S₂).psi = directSumBilin S₁.psi S₂.psi := rfl

/-- The product of two rational symplectic spaces is again one: its form is
perfect alternating.  (Restatement of the field of `prod`, for use as a
standalone source-facing statement.) -/
theorem prod_psi_perfectAlternating (S₁ S₂ : SymplecticSpaceContext.{u} p hp) :
    IsPerfectAlternating (directSumBilin S₁.psi S₂.psi) :=
  (S₁.prod S₂).psi_perfectAlternating

end SymplecticSpaceContext

/-! ## A product submodule is the direct sum of its factors -/

section ProdSubmodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The canonical identification `↥(L₁ × L₂) ≃ ↥L₁ × ↥L₂` of a product
submodule with the direct sum of its factors. -/
def prodSubmoduleEquiv (L₁ : Submodule R M) (L₂ : Submodule R N) :
    (L₁.prod L₂) ≃ₗ[R] L₁ × L₂ where
  toFun x := (⟨x.1.1, (Submodule.mem_prod.mp x.2).1⟩, ⟨x.1.2, (Submodule.mem_prod.mp x.2).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨(y.1.1, y.2.1), Submodule.mem_prod.mpr ⟨y.1.2, y.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem prodSubmoduleEquiv_apply (L₁ : Submodule R M) (L₂ : Submodule R N)
    (x : L₁.prod L₂) :
    ((prodSubmoduleEquiv L₁ L₂ x).1 : M) = (x : M × N).1 ∧
      ((prodSubmoduleEquiv L₁ L₂ x).2 : N) = (x : M × N).2 := ⟨rfl, rfl⟩

/-- If two submodules each span their ambient space over a larger scalar ring,
so does their product.  Used to see that a product of lattices is a lattice. -/
theorem span_coe_prod_eq_top {K : Type*} [Field K] [Algebra R K]
    [Module K M] [IsScalarTower R K M] [Module K N] [IsScalarTower R K N]
    {L₁ : Submodule R M} {L₂ : Submodule R N}
    (h₁ : Submodule.span K (L₁ : Set M) = ⊤)
    (h₂ : Submodule.span K (L₂ : Set N) = ⊤) :
    Submodule.span K ((L₁.prod L₂ : Submodule R (M × N)) : Set (M × N)) = ⊤ := by
  set P : Submodule K (M × N) :=
    Submodule.span K ((L₁.prod L₂ : Submodule R (M × N)) : Set (M × N))
  have hinl : ∀ x : M, x ∈ Submodule.span K (L₁ : Set M) → ((x, (0 : N)) ∈ P) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
        exact Submodule.subset_span (Submodule.mem_prod.mpr ⟨hy, L₂.zero_mem⟩)
    | zero => exact P.zero_mem
    | add y z _ _ hy hz => simpa using! P.add_mem hy hz
    | smul c y _ hy => simpa using! P.smul_mem c hy
  have hinr : ∀ y : N, y ∈ Submodule.span K (L₂ : Set N) → (((0 : M), y) ∈ P) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
        exact Submodule.subset_span (Submodule.mem_prod.mpr ⟨L₁.zero_mem, hz⟩)
    | zero => exact P.zero_mem
    | add z w _ _ hz hw => simpa using! P.add_mem hz hw
    | smul c z _ hz => simpa using! P.smul_mem c hz
  refine eq_top_iff.mpr fun z _ => ?_
  have hz : z = (z.1, 0) + (0, z.2) := by ext <;> simp
  rw [hz]
  exact P.add_mem (hinl z.1 (h₁ ▸ Submodule.mem_top)) (hinr z.2 (h₂ ▸ Submodule.mem_top))

end ProdSubmodule

/-! ## Vasiu §5.8.3, condition (1), is stable under direct sums -/

namespace SymplecticSpaceContext

variable {p : ℕ} {hp : p.Prime}

set_option maxHeartbeats 200000 in
/-- **Condition (1) of Vasiu §5.8.3 is stable under the Segre construction.**
If `ψ₁` induces a perfect form on `L₁` and `ψ₂` induces a perfect form on `L₂`,
then `ψ₁ ⊕ ψ₂` induces a perfect form on `L₁ × L₂`.

This is a *theorem*, not an assumed interface field: it is the product step of
Vasiu §6.5.1 for the perfectness half of goodness. -/
theorem InducesPerfectFormOn.prod {S₁ S₂ : SymplecticSpaceContext.{u} p hp}
    {L₁ : Submodule (IntLocalizedAt p hp) S₁.W}
    {L₂ : Submodule (IntLocalizedAt p hp) S₂.W}
    (h₁ : S₁.InducesPerfectFormOn L₁) (h₂ : S₂.InducesPerfectFormOn L₂) :
    (S₁.prod S₂).InducesPerfectFormOn (L₁.prod L₂) := by
  obtain ⟨b₁, hb₁, hv₁⟩ := h₁
  obtain ⟨b₂, hb₂, hv₂⟩ := h₂
  refine ⟨_, (hb₁.directSum hb₂).congr (prodSubmoduleEquiv L₁ L₂), ?_⟩
  intro x y
  change algebraMap (IntLocalizedAt p hp) ℚ
      (b₁ (prodSubmoduleEquiv L₁ L₂ x).1 (prodSubmoduleEquiv L₁ L₂ y).1 +
        b₂ (prodSubmoduleEquiv L₁ L₂ x).2 (prodSubmoduleEquiv L₁ L₂ y).2) = _
  rw [map_add, hv₁, hv₂]
  rfl

end SymplecticSpaceContext

/-! ## Embedding contexts (Vasiu §5.8.1 data) -/

/-- **The embedding datum of Vasiu §§5.8.1/5.8.3**: a rational symplectic space
`(W,ψ)` together with an injective homomorphism `f : G → GSp(W,ψ)`.

Only the group-scheme side of `(G,X) ↪ (GSp(W,ψ),S)` is represented: the
Shimura pairs themselves are beyond the present library.  No lattice occurs
here — §5.8.1's notion of a *good embedding with respect to `p`* is a property
of `f` and `p` only. -/
structure SymplecticEmbeddingContext (p : ℕ) (hp : p.Prime) (G : Type u) [Group G] where
  /-- The rational symplectic space `(W, ψ)`. -/
  space : SymplecticSpaceContext.{u} p hp
  /-- The map `f : G → GSp(W,ψ)` of the source definition. -/
  f : G →* similitudeGroup space.psi
  /-- `f` is injective, as required by "injective map". -/
  f_injective : Function.Injective f

/-- **The full context of Vasiu §5.8.3**: the embedding datum together with the
`ℤ_(p)`-lattice `L` of `W` whose goodness is being asserted. -/
structure GoodLatticeSourceContext (p : ℕ) (hp : p.Prime) (G : Type u) [Group G] where
  /-- The symplectic space and the injective map `f`. -/
  embedding : SymplecticEmbeddingContext.{u} p hp G
  /-- The `ℤ_(p)`-lattice `L` of the source definition. -/
  lattice : Submodule (IntLocalizedAt p hp) embedding.space.W
  /-- `L` really is a `ℤ_(p)`-lattice of `W`. -/
  lattice_isLattice : embedding.space.IsLattice lattice

namespace GoodLatticeSourceContext

variable {p : ℕ} {hp : p.Prime} {G : Type u} [Group G]

/-- The rational vector space `W` of the context. -/
abbrev W (ctx : GoodLatticeSourceContext p hp G) : Type u := ctx.embedding.space.W

/-- The form `ψ` of the context. -/
abbrev psi (ctx : GoodLatticeSourceContext p hp G) :
    LinearMap.BilinForm ℚ ctx.embedding.space.W := ctx.embedding.space.psi

/-- The map `f : G → GSp(W,ψ)` of the context. -/
abbrev f (ctx : GoodLatticeSourceContext p hp G) :
    G →* similitudeGroup ctx.embedding.space.psi := ctx.embedding.f

/-- **Condition (1) of Vasiu §5.8.3** for the full context: `ψ` induces a
perfect form `L ⊗ L → ℤ_(p)`. -/
abbrev InducesPerfectFormOnLattice (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ctx.embedding.space.InducesPerfectFormOn ctx.lattice

end GoodLatticeSourceContext

/-! ## The Segre construction (Vasiu §4.3.17, used in §6.5.1) -/

variable {p : ℕ} {hp : p.Prime}

/-- **The Hodge quasi-product condition.**  Two embeddings `f₁`, `f₂` can be
assembled into an embedding into `GSp(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)` exactly when, pointwise
along `e : P ≃ G₁ × G₂`, the two similitude characters agree.  This is the
locus cut out by the fibre product over `𝔾_m`, i.e. Vasiu's Hodge quasi-product
group. -/
def SegreCompatible {G₁ G₂ P : Type u} [Group G₁] [Group G₂] [Group P]
    (E₁ : SymplecticEmbeddingContext.{u} p hp G₁)
    (E₂ : SymplecticEmbeddingContext.{u} p hp G₂)
    (e : P ≃* (G₁ × G₂)) : Prop :=
  ∀ x : P, ∃ c : ℚˣ,
    IsSimilitudeWithFactor E₁.space.psi (E₁.f (e x).1 : E₁.space.W ≃ₗ[ℚ] E₁.space.W) c ∧
      IsSimilitudeWithFactor E₂.space.psi (E₂.f (e x).2 : E₂.space.W ≃ₗ[ℚ] E₂.space.W) c

namespace SymplecticEmbeddingContext

variable {G₁ G₂ P : Type u} [Group G₁] [Group G₂] [Group P]

/-- The underlying automorphism of `W₁ ⊕ W₂` attached to a point of `P` by the
Segre construction. -/
def segreAut (E₁ : SymplecticEmbeddingContext.{u} p hp G₁)
    (E₂ : SymplecticEmbeddingContext.{u} p hp G₂) (e : P ≃* (G₁ × G₂)) (x : P) :
    (E₁.space.W × E₂.space.W) ≃ₗ[ℚ] (E₁.space.W × E₂.space.W) :=
  LinearEquiv.prodCongr (E₁.f (e x).1 : E₁.space.W ≃ₗ[ℚ] E₁.space.W)
    (E₂.f (e x).2 : E₂.space.W ≃ₗ[ℚ] E₂.space.W)

/-- **The Segre embedding of a Hodge quasi-product** (Vasiu §4.3.17, §6.5.1):
`P ≅ G₁ × G₂ → GSp(W₁ ⊕ W₂, ψ₁ ⊕ ψ₂)`, defined whenever the two similitude
characters agree pointwise. -/
def segre (E₁ : SymplecticEmbeddingContext.{u} p hp G₁)
    (E₂ : SymplecticEmbeddingContext.{u} p hp G₂) (e : P ≃* (G₁ × G₂))
    (hc : SegreCompatible E₁ E₂ e) :
    SymplecticEmbeddingContext.{u} p hp P where
  space := E₁.space.prod E₂.space
  f :=
    { toFun := fun x => ⟨E₁.segreAut E₂ e x, by
        obtain ⟨c, h₁, h₂⟩ := hc x
        exact ⟨c, isSimilitudeWithFactor_prod h₁ h₂⟩⟩
      map_one' := by
        apply Subtype.ext
        apply LinearEquiv.toLinearMap_injective
        apply LinearMap.ext
        intro z
        simp [segreAut]
        all_goals rfl
      map_mul' := by
        intro a b
        apply Subtype.ext
        apply LinearEquiv.toLinearMap_injective
        apply LinearMap.ext
        intro z
        simp only [segreAut, Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
        rfl }
  f_injective := by
    intro a b hab
    have hab' : E₁.segreAut E₂ e a = E₁.segreAut E₂ e b := congrArg Subtype.val hab
    apply e.injective
    apply Prod.ext
    · apply E₁.f_injective
      apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.ext
      intro z
      have := congrArg (fun g => (g (z, 0)).1) hab'
      simpa [segreAut] using! this
    · apply E₂.f_injective
      apply Subtype.ext
      apply LinearEquiv.toLinearMap_injective
      apply LinearMap.ext
      intro z
      have := congrArg (fun g => (g (0, z)).2) hab'
      simpa [segreAut] using! this

/-- Transport of an embedding context along an equality of primes.  The
primality proofs are irrelevant, so this is a pure re-indexing. -/
def castPrime {p q : ℕ} {hp : p.Prime} {hq : q.Prime} {G : Type u} [Group G]
    (E : SymplecticEmbeddingContext.{u} p hp G) (h : p = q) :
    SymplecticEmbeddingContext.{u} q hq G := by
  subst h; exact E

@[simp] theorem castPrime_rfl {p : ℕ} {hp : p.Prime} {G : Type u} [Group G]
    (E : SymplecticEmbeddingContext.{u} p hp G) :
    E.castPrime (hq := hp) rfl = E := rfl

@[simp] theorem segre_f_val (E₁ : SymplecticEmbeddingContext.{u} p hp G₁)
    (E₂ : SymplecticEmbeddingContext.{u} p hp G₂) (e : P ≃* (G₁ × G₂))
    (hc : SegreCompatible E₁ E₂ e) (x : P) :
    ((E₁.segre E₂ e hc).f x).val = E₁.segreAut E₂ e x := rfl

@[simp] theorem segre_space (E₁ : SymplecticEmbeddingContext.{u} p hp G₁)
    (E₂ : SymplecticEmbeddingContext.{u} p hp G₂) (e : P ≃* (G₁ × G₂))
    (hc : SegreCompatible E₁ E₂ e) :
    (E₁.segre E₂ e hc).space = E₁.space.prod E₂.space := rfl

end SymplecticEmbeddingContext

namespace GoodLatticeSourceContext

variable {G₁ G₂ P : Type u} [Group G₁] [Group G₂] [Group P]

/-- **The Segre product of two good-lattice contexts** (Vasiu §6.5.1): the
direct-sum symplectic space, the Segre embedding of the quasi-product group,
and the product lattice `L₁ × L₂`. -/
def segre (ctx₁ : GoodLatticeSourceContext.{u} p hp G₁)
    (ctx₂ : GoodLatticeSourceContext.{u} p hp G₂) (e : P ≃* (G₁ × G₂))
    (hc : SegreCompatible ctx₁.embedding ctx₂.embedding e) :
    GoodLatticeSourceContext.{u} p hp P where
  embedding := ctx₁.embedding.segre ctx₂.embedding e hc
  lattice := ctx₁.lattice.prod ctx₂.lattice
  lattice_isLattice :=
    { fg := ctx₁.lattice_isLattice.fg.prod ctx₂.lattice_isLattice.fg
      spans := span_coe_prod_eq_top ctx₁.lattice_isLattice.spans
        ctx₂.lattice_isLattice.spans }

/-- Transport of a good-lattice context along an equality of primes. -/
def castPrime {p q : ℕ} {hp : p.Prime} {hq : q.Prime} {G : Type u} [Group G]
    (ctx : GoodLatticeSourceContext.{u} p hp G) (h : p = q) :
    GoodLatticeSourceContext.{u} q hq G := by
  subst h; exact ctx

@[simp] theorem castPrime_embedding {p q : ℕ} {hp : p.Prime} {hq : q.Prime}
    {G : Type u} [Group G] (ctx : GoodLatticeSourceContext.{u} p hp G) (h : p = q) :
    (ctx.castPrime (hq := hq) h).embedding = ctx.embedding.castPrime h := by
  subst h; rfl

/-- **Condition (1) of Vasiu §5.8.3 is stable under the §6.5.1 Segre product.**
A proved theorem, not an assumed field. -/
theorem InducesPerfectFormOnLattice.segre {ctx₁ : GoodLatticeSourceContext.{u} p hp G₁}
    {ctx₂ : GoodLatticeSourceContext.{u} p hp G₂} {e : P ≃* (G₁ × G₂)}
    {hc : SegreCompatible ctx₁.embedding ctx₂.embedding e}
    (h₁ : ctx₁.InducesPerfectFormOnLattice) (h₂ : ctx₂.InducesPerfectFormOnLattice) :
    (ctx₁.segre ctx₂ e hc).InducesPerfectFormOnLattice :=
  h₁.prod h₂

end GoodLatticeSourceContext

end VasiuICM

#print axioms VasiuICM.SymplecticSpaceContext.IsLattice.rationalBasis
#print axioms VasiuICM.SymplecticSpaceContext.IsLattice.finrank_eq
