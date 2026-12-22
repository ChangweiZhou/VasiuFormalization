import Mathlib.Tactic.NormNum.Prime
import RequestProject.Audit.Attributes
import RequestProject.Concrete.ToyGroupLatticeSemantics
import RequestProject.Conditional.HodgeCoverTheory

/-!
# A deliberately nontrivial toy model of the good-cover semantics

**TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.**

This module exists for exactly one reason: to show that the semantic
vocabulary of `VasiuICM.HodgeCoverTheory` admits at least one interpretation in
which its predicates have real content and **can fail**.  It validates
non-vacuity of the framework only.  It is not an interpretation of Shimura
varieties, and it does not upgrade any Moonen-facing endpoint above
`blueprint`.

The interpreting notions are the **provisional proxy semantics** of
`RequestProject.Concrete.ToyGroupLatticeSemantics`.  They are defined *outside*
the abstract signature, from Mathlib groups, modules, bilinear forms,
submodules and homomorphisms, and they are **not** asserted to be Vasiu's exact
Shimura-theoretic definitions:

* `ToyIsGoodLatticeAt` — `p`-saturation of a lattice, i.e. the quotient by
  it has no `p`-torsion (the strongest self-duality-flavoured condition
  expressible from the data `(L, p)` alone, which is all the abstract field
  receives);
* `ToyIsCentralExtension` — surjective with central kernel;
* `ToyIsIsogeny` — surjective with finite kernel.

Each comes with a **positive and a negative witness**, so no predicate of this
model is constantly `True`.  Only then is the toy `HodgeCoverTheory` adapter
assembled from them.

Good lattices are **no longer** interpreted by `ToyIsGoodLatticeAt` either.
After the cluster-2 architecture inversion, Vasiu §5.8.3's first condition (`ψ`
induces a perfect form on `L`) is an actual mathematical statement about an
actual `ℤ_(p)`-lattice, and only the integral Zariski-closure condition remains
a field of the signature.  The toy interpretation of *that* field below is
"the lattice is nonzero"; it is a toy, not an approximation of reductivity, and
`ToyIsGoodLatticeAt` (`p`-saturation) is kept in this module only, never
identified with Vasiu's good-lattice notion.

Perfect alternating forms are **no longer** interpreted here.  That notion has
been migrated out of the caller-selected signature altogether and is now the
global, source-faithful definition `VasiuICM.IsPerfectAlternating` of
`RequestProject.Concrete.PerfectAlternating`, with its own positive and
negative witnesses; `toy_perfectAlternating_separates` below merely records
those witnesses alongside the toy ones.
-/

namespace Moonenv.ToyModel

open VasiuICM

/-! ## Good and bad lattices -/

/-- **Positive witness.**  The full lattice is good at every prime. -/
theorem top_isGoodLatticeAt (p : ℕ) :
    ToyIsGoodLatticeAt (⊤ : Submodule ℤ ℤ) p := fun _ _ => trivial

/-- **Negative witness.**  The sublattice `5ℤ ⊆ ℤ` is *not* good at `5`:
`5 • 1` lies in it but `1` does not. -/
theorem span_five_not_isGoodLatticeAt :
    ¬ ToyIsGoodLatticeAt (Submodule.span ℤ {(5 : ℤ)}) 5 := by
  intro h
  have h5 : ((5 : ℕ) : ℤ) • (1 : ℤ) ∈ Submodule.span ℤ {(5 : ℤ)} := by
    refine Submodule.mem_span_singleton.mpr ⟨1, ?_⟩
    push_cast
    ring
  have h1 := h 1 h5
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
  rw [smul_eq_mul] at hc
  omega

/-- The same sublattice *is* good at `3`, so goodness genuinely depends on the
prime. -/
theorem span_five_isGoodLatticeAt_three :
    ToyIsGoodLatticeAt (Submodule.span ℤ {(5 : ℤ)}) 3 := by
  intro x hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [smul_eq_mul] at hc
  push_cast at hc
  refine Submodule.mem_span_singleton.mpr ⟨2 * c - x, ?_⟩
  rw [smul_eq_mul]
  linear_combination 2 * hc

/-- `p`-saturation is stable under products, as the abstract signature
requires. -/
theorem toyIsGoodLatticeAt_prod {M N : Type*} [AddCommGroup M]
    [AddCommGroup N] (L₁ : Submodule ℤ M) (L₂ : Submodule ℤ N) (p : ℕ)
    (h₁ : ToyIsGoodLatticeAt L₁ p) (h₂ : ToyIsGoodLatticeAt L₂ p) :
    ToyIsGoodLatticeAt (L₁.prod L₂) p := by
  rintro ⟨x, y⟩ hxy
  rw [Submodule.mem_prod] at hxy ⊢
  exact ⟨h₁ x hxy.1, h₂ y hxy.2⟩

/-! ## Central extensions and isogenies -/

/-- The quotient of any group by its centre is a central extension. -/
theorem quotientByCentre_isCentralExtension (G : Type*) [Group G] :
    ToyIsCentralExtension (QuotientGroup.mk' (Subgroup.center G)) :=
  ⟨QuotientGroup.mk'_surjective _, by rw [QuotientGroup.ker_mk']⟩

/-- **Positive witness.**  A central extension of an actual nonabelian group:
the quotient of the symmetric group on three letters by its centre. -/
theorem toyCentralExtension_positive :
    ToyIsCentralExtension
      (QuotientGroup.mk' (Subgroup.center (Equiv.Perm (Fin 3)))) :=
  quotientByCentre_isCentralExtension _

/-- The symmetric group on three letters has non-central elements. -/
theorem perm3_not_all_central :
    ¬ ∀ g : Equiv.Perm (Fin 3), g ∈ Subgroup.center (Equiv.Perm (Fin 3)) := by
  decide

/-- **Negative witness.**  The map from the symmetric group on three letters to
the trivial group is surjective, but it is *not* a central extension: its
kernel is everything, and not everything is central. -/
theorem toyCentralExtension_negative :
    ¬ ToyIsCentralExtension
      (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 1)) := by
  rintro ⟨-, hker⟩
  exact perm3_not_all_central fun g => hker (Subsingleton.elim _ _)

/-- **Positive witness.**  The quotient of a finite group by its centre is an
isogeny: it is surjective with finite kernel. -/
theorem toyIsogeny_positive :
    ToyIsIsogeny (QuotientGroup.mk' (Subgroup.center (Equiv.Perm (Fin 3)))) :=
  ⟨QuotientGroup.mk'_surjective _, inferInstance⟩

/-- **Negative witness.**  The map from the infinite cyclic group to the
trivial group is surjective but has infinite kernel, so it is not an
isogeny. -/
theorem toyIsogeny_negative :
    ¬ ToyIsIsogeny (1 : Multiplicative ℤ →* Equiv.Perm (Fin 1)) := by
  rintro ⟨-, hfin⟩
  have hsub : (⊤ : Subgroup (Multiplicative ℤ)) ≤
      (1 : Multiplicative ℤ →* Equiv.Perm (Fin 1)).ker := fun g _ =>
    Subsingleton.elim _ _
  haveI : Finite (⊤ : Subgroup (Multiplicative ℤ)) :=
    Finite.of_injective (Subgroup.inclusion hsub) (Subgroup.inclusion_injective hsub)
  haveI : Finite (Multiplicative ℤ) :=
    Finite.of_equiv _ (Subgroup.topEquiv (G := Multiplicative ℤ)).toEquiv
  haveI : Finite ℤ := Finite.of_equiv _ (Multiplicative.toAdd (α := ℤ))
  exact not_finite ℤ

/-! ## The toy adapter

Only now — after the concrete theorems above — is the abstract signature
instantiated.  Every semantic field below is one of the concrete definitions,
so none of them is constantly `True`. -/

/-! ## Toy interpretation of the integral Zariski-closure condition

Vasiu §5.8.3's second condition is not expressible in the present library, so
the signature keeps it as an external predicate.  This module interprets it, as
a *toy*, by "the lattice is nonzero", and exhibits a context where it holds and
a context where it fails. -/

/-- A product of submodules with a nonzero first factor is nonzero. -/
theorem toy_prod_ne_bot {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {L₁ : Submodule R M} {L₂ : Submodule R N}
    (h₁ : L₁ ≠ ⊥) : L₁.prod L₂ ≠ ⊥ := by
  intro h
  refine h₁ (Submodule.eq_bot_iff _ |>.mpr fun x hx => ?_)
  have : ((x, (0 : N)) : M × N) ∈ L₁.prod L₂ :=
    Submodule.mem_prod.mpr ⟨hx, L₂.zero_mem⟩
  rw [h, Submodule.mem_bot] at this
  exact congrArg Prod.fst this

variable {p : ℕ} {hp : p.Prime}

/-- **Toy context with a nonzero lattice**: the standard rank-two rational
symplectic space `W = ℚ²` with the perfect alternating form
`ψ(x,y) = x₀y₁ − x₁y₀`.

A one-dimensional space cannot be used here: an alternating form on it is
necessarily zero, and the zero form on a nonzero space is not perfect
(`VasiuICM.not_isPerfectAlternating_zero`), so it cannot inhabit the Vasiu §2.1
context. -/
noncomputable def toyRatSpace (p : ℕ) (hp : p.Prime) : SymplecticSpaceContext.{0} p hp where
  W := Fin 2 → ℚ
  psi := standardSymplecticOn ℚ
  psi_perfectAlternating := standardSymplecticOn_isPerfectAlternating ℚ

/-- The lattice `ℤ_(p)² ⊆ ℚ²`, spanned by the two standard basis vectors. -/
noncomputable def toyRatLattice (p : ℕ) (hp : p.Prime) :
    Submodule (IntLocalizedAt p hp) (toyRatSpace p hp).W :=
  Submodule.span (IntLocalizedAt p hp) {![1, 0], ![0, 1]}

theorem toyRatLattice_spans (p : ℕ) (hp : p.Prime) :
    Submodule.span ℚ
        ((Submodule.span (IntLocalizedAt p hp) {![(1 : ℚ), 0], ![(0 : ℚ), 1]} :
          Submodule (IntLocalizedAt p hp) (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) = ⊤ := by
  set P : Submodule ℚ (Fin 2 → ℚ) :=
    Submodule.span ℚ
      ((Submodule.span (IntLocalizedAt p hp) {![(1 : ℚ), 0], ![(0 : ℚ), 1]} :
        Submodule (IntLocalizedAt p hp) (Fin 2 → ℚ)) : Set (Fin 2 → ℚ))
  have he0 : ![(1 : ℚ), 0] ∈ P :=
    Submodule.subset_span (Submodule.subset_span (by simp))
  have he1 : ![(0 : ℚ), 1] ∈ P :=
    Submodule.subset_span (Submodule.subset_span (by simp))
  refine eq_top_iff.mpr fun q _ => ?_
  have hq : q = q 0 • ![(1 : ℚ), 0] + q 1 • ![(0 : ℚ), 1] := pi_fin2_eq_on ℚ q
  rw [hq]
  exact P.add_mem (P.smul_mem _ he0) (P.smul_mem _ he1)

theorem toyRatLattice_isLattice (p : ℕ) (hp : p.Prime) :
    (toyRatSpace p hp).IsLattice (toyRatLattice p hp) where
  fg := Submodule.fg_span ((Set.finite_singleton _).insert _)
  spans := toyRatLattice_spans p hp

theorem toyRatLattice_ne_bot (p : ℕ) (hp : p.Prime) : toyRatLattice p hp ≠ ⊥ := by
  intro h
  have h1 : ![(1 : ℚ), 0] ∈ toyRatLattice p hp :=
    Submodule.subset_span (by simp)
  rw [h, Submodule.mem_bot] at h1
  have := congrFun h1 0
  simp at this

/-- Every submodule of `PUnit` is everything (and nothing). -/
theorem toy_punit_submodule_eq_top {R : Type*} [Semiring R] [Module R PUnit]
    (L : Submodule R PUnit) : L = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = 0 := Subsingleton.elim _ _
  exact hx ▸ L.zero_mem

/-- **Toy context with a zero lattice**: `W = PUnit`, where every submodule is
zero. -/
def toyTrivialSpace (p : ℕ) (hp : p.Prime) : SymplecticSpaceContext.{0} p hp where
  W := PUnit
  psi := 0
  psi_perfectAlternating := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro f
      refine ⟨0, LinearMap.ext fun y => ?_⟩
      have hy : y = 0 := Subsingleton.elim _ _
      have hf : f y = 0 := by rw [hy, map_zero]
      rw [hf]
      rfl

/-- A good-lattice context over `W = ℚ`, with the trivial group. -/
noncomputable def toyGoodContext (p : ℕ) (hp : p.Prime) :
    GoodLatticeSourceContext p hp PUnit where
  embedding := { space := toyRatSpace p hp, f := 1, f_injective := fun _ _ _ => rfl }
  lattice := toyRatLattice p hp
  lattice_isLattice := toyRatLattice_isLattice p hp

/-- A good-lattice context over `W = PUnit`, with the trivial group. -/
def toyBadContext (p : ℕ) (hp : p.Prime) :
    GoodLatticeSourceContext p hp PUnit where
  embedding := { space := toyTrivialSpace p hp, f := 1, f_injective := fun _ _ _ => rfl }
  lattice := ⊤
  lattice_isLattice :=
    { fg := ⟨∅, toy_punit_submodule_eq_top _⟩
      spans := toy_punit_submodule_eq_top _ }

/-- **TOY MODEL — NOT A SHIMURA-THEORETIC INSTANTIATION.**

A `HodgeCoverTheory` whose semantic vocabulary is interpreted by the concrete
definitions of this file.  Adjoint groups are actual central quotients, derived
groups are actual commutator subgroups, isogenies and central extensions are
actual surjections with finite respectively central kernel, perfect alternating
forms are actual unimodular alternating forms, and good lattices are actual
`p`-saturated lattices. -/
noncomputable def toyHodgeCoverTheory : HodgeCoverTheory.{0} where
  ShimuraDatum := ℕ
  IsHodgeDatum := fun G _ d => Nontrivial G ∧ 0 < d
  AdjointGroup := fun G _ => G ⧸ Subgroup.center G
  adjointGroup := inferInstance
  AdjointDatum := id
  DerivedGroup := fun G _ => ↥(commutator G)
  derivedGroup := inferInstance
  IsIsogeny := fun f => ToyIsIsogeny f
  DatumProduct := Nat.lcm
  ReflexField := fun _ => ReflexNumberField.rat
  ToricReflexField := fun _ => ReflexNumberField.rat
  IntegralModel := fun _ _ => Submodule ℤ (Fin 2 → ℤ)
  IsIntegralModel := fun p L => ToyIsGoodLatticeAt L p
  IsUnramified := fun p L => ToyIsGoodLatticeAt L p
  HyperspecialLevel := fun _ _ => ℕ
  IsLevelCompatible := fun a b => a = b
  IsReductiveZariskiClosureWithRespectTo := fun ctx => ctx.lattice ≠ ⊥
  IsGoodEmbeddingWithRespectTo := fun E => Nontrivial E.space.W
  IsCentralExtension := fun f => ToyIsCentralExtension f
  reductiveZariskiClosure_segre := fun _ _ _ _ h₁ _ => toy_prod_ne_bot h₁
  goodEmbedding_segre := fun _ _ _ _ h₁ _ => by
    obtain ⟨x, y, hxy⟩ := h₁
    exact ⟨(x, 0), (y, 0), fun h => hxy (congrArg Prod.fst h)⟩

/-! ## No-confusion witnesses for the toy model

These are the theorems the milestone actually asks for: in this interpretation
the semantic predicates are *not* satisfied by every object. -/

/-- **No-confusion witness.**  In the toy model there is a §5.8.3 context whose
integral Zariski-closure condition fails, namely the one over `W = PUnit`. -/
theorem toy_exists_bad_lattice :
    ∃ ctx : GoodLatticeSourceContext 5 (by norm_num) PUnit,
      ¬ toyHodgeCoverTheory.IsReductiveZariskiClosureWithRespectTo ctx :=
  ⟨toyBadContext 5 (by norm_num), fun h => absurd (toy_punit_submodule_eq_top ⊥).symm h⟩

/-- **No-confusion witness.**  And there is a §5.8.3 context where it holds, so
the predicate is neither constantly false. -/
theorem toy_exists_good_lattice :
    ∃ ctx : GoodLatticeSourceContext 5 (by norm_num) PUnit,
      toyHodgeCoverTheory.IsReductiveZariskiClosureWithRespectTo ctx :=
  ⟨toyGoodContext 5 (by norm_num), toyRatLattice_ne_bot 5 (by norm_num)⟩

/-- **No-confusion witness.**  There is a homomorphism that is not a central
extension in the toy model, and one that is. -/
theorem toy_centralExtension_separates :
    (¬ toyHodgeCoverTheory.IsCentralExtension
        (1 : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 1))) ∧
      toyHodgeCoverTheory.IsCentralExtension
        (QuotientGroup.mk' (Subgroup.center (Equiv.Perm (Fin 3)))) :=
  ⟨toyCentralExtension_negative, toyCentralExtension_positive⟩

/-- **No-confusion witness.**  There is a homomorphism that is not an isogeny
in the toy model, and one that is. -/
theorem toy_isogeny_separates :
    (¬ toyHodgeCoverTheory.IsIsogeny
        (1 : Multiplicative ℤ →* Equiv.Perm (Fin 1))) ∧
      toyHodgeCoverTheory.IsIsogeny
        (QuotientGroup.mk' (Subgroup.center (Equiv.Perm (Fin 3)))) :=
  ⟨toyIsogeny_negative, toyIsogeny_positive⟩

/-- **No-confusion witness for the migrated notion.**  Perfect alternation is
no longer a field of `HodgeCoverTheory`, so this statement is about the global
definition `VasiuICM.IsPerfectAlternating`: the doubled rank-two symplectic
form over `ℤ` is not perfect alternating, and the standard one is. -/
theorem toy_perfectAlternating_separates :
    (¬ IsPerfectAlternating doubledSymplectic) ∧
      IsPerfectAlternating standardSymplectic :=
  ⟨doubledSymplectic_not_isPerfectAlternating, standardSymplectic_isPerfectAlternating⟩

/-! ## Registration

The toy tag never upgrades a Moonen endpoint from `blueprint` to `verified`. -/

attribute [moonenv_toy_instance] toyHodgeCoverTheory
attribute [moonenv_toy_instance] toy_exists_bad_lattice
attribute [moonenv_toy_instance] toy_centralExtension_separates
attribute [moonenv_toy_instance] toy_isogeny_separates
attribute [moonenv_toy_instance] toy_perfectAlternating_separates

end Moonenv.ToyModel
