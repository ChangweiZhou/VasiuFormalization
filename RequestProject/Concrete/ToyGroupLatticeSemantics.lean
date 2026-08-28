import RequestProject.Concrete.PerfectAlternating

/-!
# Toy group-and-lattice proxy semantics

**TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.**

> These are provisional proxy semantics for the toy-model audit only.
> They are not asserted to be Vasiu's exact Shimura-theoretic definitions.

Each definition below is an ordinary global Mathlib-grounded predicate, so no
caller can reinterpret it.  That is the *only* property they are claimed to
have.  In particular:

* `ToyIsGoodLatticeAt` is `p`-saturation of a lattice.  It is **not** verified
  against Vasiu's notion of a good lattice, which is a statement about
  self-dual `ℤ_p`-lattices inside a symplectic space together with a reductive
  integral model.
* `ToyIsIsogeny` is a surjection of abstract groups with finite kernel.  Vasiu's
  isogenies are morphisms of group *schemes*; the abstract-group condition is
  not asserted to be equivalent.
* `ToyIsGoodEmbeddingAt` and `ToyIsCentralExtension` are similarly abstract
  group-theoretic proxies.
Perfect alternating forms used to be on this list.  They no longer are: the
source-fidelity audit certified the notion as an `EXACT_MATCH` with Vasiu
`math/0307098` §2.1, and it has been promoted out of the toy layer to the
global definition `VasiuICM.IsPerfectAlternating` of
`RequestProject.Concrete.PerfectAlternating`.

Consequently this module is used **only** by the toy-model audit
(`RequestProject.Audit.NontrivialToyModel`).  It is deliberately *not* imported
by `RequestProject.Conditional.HodgeCoverTheory` or by any other blueprint
signature, and no Moonen-facing endpoint may be upgraded from `blueprint`
status by anything proved here.

Non-vacuity of these predicates (positive *and* negative witnesses) is proved
in `RequestProject.Audit.NontrivialToyModel`.
-/

namespace VasiuICM

/-- **Toy proxy semantics.**  A lattice `L ⊆ M` is declared *good at `p`* when
it is `p`-saturated.  This is a proxy, not Vasiu's good-lattice condition. -/
def ToyIsGoodLatticeAt {M : Type*} [AddCommGroup M]
    (L : Submodule ℤ M) (p : ℕ) : Prop :=
  ∀ x : M, (p : ℤ) • x ∈ L → x ∈ L

/-- **Toy proxy semantics.**  A realization `f` is declared a *good embedding at
`p`* relative to `L` when `f` is injective and `L` is good at `p` in the toy
sense. -/
def ToyIsGoodEmbeddingAt {G H M : Type*} [Group G] [Group H] [AddCommGroup M]
    (f : G →* H) (L : Submodule ℤ M) (p : ℕ) : Prop :=
  Function.Injective f ∧ ToyIsGoodLatticeAt L p

/-- **Toy proxy semantics.**  An abstract group homomorphism is declared a
*central extension* when it is surjective and its kernel is central. -/
def ToyIsCentralExtension {G H : Type*} [Group G] [Group H] (f : G →* H) : Prop :=
  Function.Surjective f ∧ f.ker ≤ Subgroup.center G

/-- **Toy proxy semantics.**  An abstract group homomorphism is declared an
*isogeny* when it is surjective with finite kernel.  Vasiu's isogenies are
morphisms of group schemes; this is only a proxy. -/
def ToyIsIsogeny {G H : Type*} [Group G] [Group H] (f : G →* H) : Prop :=
  Function.Surjective f ∧ Finite f.ker

/-! ## Stability properties of the toy predicates -/

/-- `p`-saturation is stable under finite products. -/
theorem toyIsGoodLatticeAt_prod {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (L₁ : Submodule ℤ M) (L₂ : Submodule ℤ N) (p : ℕ)
    (h₁ : ToyIsGoodLatticeAt L₁ p) (h₂ : ToyIsGoodLatticeAt L₂ p) :
    ToyIsGoodLatticeAt (L₁.prod L₂) p := by
  rintro ⟨x, y⟩ hxy
  rw [Submodule.mem_prod] at hxy ⊢
  exact ⟨h₁ x hxy.1, h₂ y hxy.2⟩

/-- Toy good embeddings are stable under precomposition with a group
isomorphism. -/
theorem toyIsGoodEmbeddingAt_comp_equiv {G H P M : Type*}
    [Group G] [Group H] [Group P] [AddCommGroup M]
    (e : P ≃* G) (f : G →* H) (L : Submodule ℤ M) (p : ℕ)
    (h : ToyIsGoodEmbeddingAt f L p) :
    ToyIsGoodEmbeddingAt (f.comp e.toMonoidHom) L p :=
  ⟨h.1.comp e.toEquiv.injective, h.2⟩

/-- Toy good embeddings are stable under products. -/
theorem toyIsGoodEmbeddingAt_prod {G₁ G₂ H₁ H₂ M N : Type*}
    [Group G₁] [Group G₂] [Group H₁] [Group H₂]
    [AddCommGroup M] [AddCommGroup N]
    (f₁ : G₁ →* H₁) (f₂ : G₂ →* H₂)
    (L₁ : Submodule ℤ M) (L₂ : Submodule ℤ N) (p : ℕ)
    (h₁ : ToyIsGoodEmbeddingAt f₁ L₁ p) (h₂ : ToyIsGoodEmbeddingAt f₂ L₂ p) :
    ToyIsGoodEmbeddingAt (MonoidHom.prodMap f₁ f₂) (L₁.prod L₂) p :=
  ⟨Function.Injective.prodMap h₁.1 h₂.1, toyIsGoodLatticeAt_prod L₁ L₂ p h₁.2 h₂.2⟩

end VasiuICM
