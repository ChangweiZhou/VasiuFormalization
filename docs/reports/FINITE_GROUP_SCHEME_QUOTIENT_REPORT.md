# Finite-group quotients of affine schemes — Scheme 6 report

Date: 15 August 2026.

All declarations below live in namespace `VasiuICM.FiniteGroupQuotient` and are contained in
six new files, none of which modifies any pre-existing file of the project:

| File (under `RequestProject/Concrete/`) | Content |
|---|---|
| `FiniteGroupInvariants.lean` | invariant algebra `A^Γ`, ring-level universal property, orbit polynomial, integrality, module finiteness |
| `AffineFiniteGroupQuotient.lean` | the action on `Spec A`, the quotient `Spec A^Γ`, the affine-target universal property, integral/finite morphism |
| `FiniteGroupQuotientTorsor.lean` | the torsor criterion `A ⊗_R A ≅ ∏_Γ A`, unramifiedness, étaleness |
| `FiniteGroupQuotientTransition.lean` | quotient in stages, deck group `Γ/N`, transitions `M/H₂ → M/H₁` |
| `FiniteGroupQuotientExamples.lean` | nonvacuity: trivial action, swap action, non-free dual-number action |
| `FiniteLevelAffineQuotientAdapter.lean` | adapters into the Scheme-4 finite-level interface; the single gluing boundary |

Focused builds of all six modules pass; the files contain no `sorry`, no `axiom`, and no
`@[implemented_by]`.

---

## 1. Source audit

The finite-level clauses actually used are:

* **[Va3, 3.4.5]** (`Va3_src/Va3_2003.tex`, line 2193): for compact opens `H̃₀ ⊂ H₀` one may
  assume `H̃₀` normal in `H₀`, the deck group `C₀ = H₀/H̃₀` is **finite**, `𝓜/H₀` is the
  quotient of `𝓜/H̃₀` by `C₀`, and the transition is étale **because the action of `C₀` is
  free**. Freeness is a hypothesis of the source, not a consequence of finiteness.
* **[Va3, 3.4.5.1]** (line 2197): a finite group `C` acting on a `V`-algebra `R` with fixed
  ring `R^C`; freeness of the action on `R[1/p]` is what propagates to `R`.
* **[Va3, 3.2.3 2)]** and **[GST, 8.2.3]**: the transitions `M/H₂ → M/H₁` are finite étale.

Accordingly the formalization keeps *finite ⇒ integral/finite* separate from
*free (torsor) ⇒ étale*, and never derives the latter from finiteness alone.

## 2. Actual constructions

* `invariantSubalgebra O A Γ : Subalgebra O A` — the actual fixed subalgebra `A^Γ`
  (`FixedPoints.subalgebra`), with `mem_invariantSubalgebra`, injectivity of `A^Γ → A`,
  `Algebra.IsInvariant` and `IsScalarTower` instances.
* `specAction O A Γ : HeckeAction Γ (affineStructMap O A)` — the actual action of `Γ` on
  `Spec A` over `Spec O`, obtained by applying `Spec` to the algebra automorphisms `γ⁻¹`.
* `quotientScheme O A Γ = Spec (A^Γ)` and `quotientProj O A Γ : Spec A ⟶ Spec A^Γ`, defined as
  `Spec.map` of the actual inclusion `A^Γ → A`. There is **no** abstract "quotient scheme"
  field anywhere: the quotient is a definition from invariants.
* `quotientStructMap`, `quotientProj_structMap` (compatibility over `Spec O`) and
  `quotientProj_invariant` (the projection is actually `Γ`-invariant).

## 3. Proved universal properties

* Ring level: `existsUnique_lift_of_invariant` — any ring map `B → A` with invariant image
  factors uniquely through `A^Γ`; the factorization is `liftInvariantRingHom`.
* Scheme level, affine targets: the predicate `IsAffineTargetQuotient` is the Scheme-4
  `IsFiniteLevelQuotient` with the test objects restricted to affine schemes (invariance +
  unique factorization of every invariant morphism to a `Spec R`). The main theorem

      isAffineTargetQuotient_quotientProj :
        IsAffineTargetQuotient (specAction O A Γ) ⊤ (quotientProj O A Γ)

  is **proved unconditionally**, with actual morphism equalities (`descAffine`,
  `proj_descAffine`, `hom_ext_affine`), plus transfer along isomorphisms (`comp_iso`) and the
  implication `IsFiniteLevelQuotient → IsAffineTargetQuotient` (`of_isFiniteLevelQuotient`).
* Trivial action: `isFiniteLevelQuotient_of_trivial` proves the **full** Scheme-4 universal
  property (all scheme targets, not merely affine ones) with no boundary hypothesis.

## 4. Integrality and finiteness — status: proved

* `orbitPolynomial` = `MulSemiringAction.charpoly`, i.e. `∏_{γ∈Γ} (T − γ·a)`, with
  `orbitPolynomial_monic`, `orbitPolynomial_eval` (it kills `a`) and
  `orbitPolynomial_coeff_mem` (its coefficients actually lie in `A^Γ`).
* `isIntegral_over_invariantSubalgebra` / `isIntegral_invariantSubalgebra` (for `Finite Γ`):
  every `a ∈ A` is actually integral over `A^Γ`, from the orbit polynomial.
* `isIntegralHom_quotientProj` (`Finite Γ`): `Spec A → Spec A^Γ` is an actual integral morphism.
* `moduleFinite_invariantSubalgebra`: for `O` noetherian and `A` module-finite over `O`, `A^Γ`
  is module-finite over `O`; `isFinite_quotientProj` (`Module.Finite O A`): the projection is
  an actual **finite** morphism.

No external algebra theorem is used for this section: it is fully proved.

## 5. Freeness / torsor condition and étaleness

The freeness condition is mathematically typed, not a content-free `Prop`:

    torsorMap R A Γ : A ⊗[R] A →ₐ[R] (Γ → A),    a ⊗ b ↦ (γ ↦ a · γ•b)
    IsFiniteGroupTorsor R A Γ : Prop := Function.Bijective (torsorMap R A Γ)

Results:

* `formallyUnramified_of_isFiniteGroupTorsor` — **proved unconditionally**: a torsor is
  formally unramified over `R` (the diagonal ideal is generated by an idempotent, hence its
  cotangent module vanishes and `Ω_{A/R} = 0`).
* `etale_of_isFiniteGroupTorsor_of_field` — **proved**: over a field base, a torsor which is of
  finite type is étale.
* `etale_of_isFiniteGroupTorsor_of_formallySmooth` — **proved**: torsor + formally smooth +
  finite presentation ⇒ étale.
* `TorsorIsFormallySmooth` — the **one** isolated ring-theoretic boundary: torsor ⇒ formally
  smooth. Mathlib has neither faithfully flat descent of flatness along `A → A ⊗_R A ≅ ∏_Γ A`
  nor "flat + unramified + finite presentation ⇒ étale", so this half is stated once, globally
  quantified over all data. Unramifiedness is *not* assumed — it is proved.
* Consequences: `etale_of_isFiniteGroupTorsor`, `etale_specMap_of_etale`,
  `etale_specMap_of_isFiniteGroupTorsor_of_field`, and
  `finite_etale_quotientProj` (finite **and** étale projection under the torsor hypothesis).

## 6. Transitions `H₂ ⊂ H₁`

For `N ⊴ Γ`:

* `subgroupInvariants O A Γ N = A^N`, stable under `Γ` (`smul_mem_subgroupInvariants`);
* `deckAction : MulSemiringAction (Γ ⧸ N) A^N` — the actual action of the actual finite deck
  group on `M/H₂`;
* **quotient in stages**: `invariantSubalgebra_deck_eq` and the algebra isomorphism
  `deckInvariantEquiv : A^Γ ≃ₐ[O] (A^N)^{Γ/N}`;
* `transitionMap : Spec A^N ⟶ Spec A^Γ` with `quotientProj_transitionMap` proving the actual
  compatibility `M → M/H₂ → M/H₁`;
* `isAffineTargetQuotient_transitionMap` — the transition is itself an actual quotient by the
  deck group (affine targets), and `isAffineTargetQuotient_levelTransition` states this for
  `H₂ ≤ H₁` via `H₂.subgroupOf H₁`;
* `isIntegralHom_transitionMap`, `isFinite_transitionMap`, and
  `etale_transitionMap_of_torsor` — the actual finite and étale properties of the transition.

## 7. Nonvacuity

* (A) Trivial action: `invariantSubalgebra_eq_top_of_trivial`, `isIso_quotientProj_of_trivial`,
  and the boundary-free `isFiniteLevelQuotient_of_trivial`; instantiated concretely on `ℚ`
  with a nontrivial group acting trivially (`isFiniteLevelQuotient_trivial_swapGroup`).
* (B) Nontrivial action: the swap on `ℚ × ℚ` (`swapEquiv`, `swapEquiv_ne_one`), with
  `invariantSubalgebra_swap = ⊥` and an actual `IsFinite (quotientProj ℚ (ℚ × ℚ) swapGroup)`.
* (C) **Guard against "finite quotient ⇒ étale"**: `not_isFiniteGroupTorsor_of_trivial` (a
  nontrivial group acting trivially is never a torsor) and, for a non-free action with trivial
  invariants, `not_isFiniteGroupTorsor_negEps`: the order-2 action `ε ↦ −ε` on the dual numbers
  `ℚ[ε]` has `A^Γ = ⊥ = ℚ` but fails the torsor criterion (`eps_tmul_eps_ne_zero` exhibits a
  nonzero kernel element). So the étale conclusion genuinely requires freeness.

## 8. Effect on the Scheme-4 `FiniteLevelQuotient` boundary

`HeckeEquivariantICM.lean` and the other Codex-owned files are **unmodified**; the adapters live
in `FiniteLevelAffineQuotientAdapter.lean`:

* `affineFiniteLevelQuotient` and `transitionFiniteLevelQuotient` package the constructed
  quotient and the constructed transition as actual Scheme-4 `FiniteLevelQuotient` data, with
  `affineFiniteLevelQuotient_proj`, `_structMor` and `transitionFiniteLevelQuotient_proj`
  identifying the underlying morphisms;
* they consume `AffineQuotientIsCategoricalInSchemes` — the single statement
  "affine-target quotient ⇒ quotient for all scheme targets".

Before Scheme 6, the boundary was *existence of the quotient scheme `M/H` together with its
universal property*. After Scheme 6 the quotient object, the projection, the transitions, the
invariance, the integrality and the finiteness are all theorems, and only two Prop-valued
statements remain, both stated once and globally quantified:

1. `AffineQuotientIsCategoricalInSchemes` — upgrading the proved affine-target universal
   property to arbitrary scheme targets;
2. `StableAffineCoverQuotientGluingTheorem` — gluing the affine quotients of a `Γ`-stable
   affine cover to a global quotient (the situation of [Va3, 3.2.3 2)]). Its hypothesis is the
   actual existence of a stable affine cover, which the affine case actually satisfies
   (`stableAffineCover_of_affine`), giving `exists_finiteLevelQuotient_of_gluing`.

Plus the single ring-theoretic boundary `TorsorIsFormallySmooth` on the étale side. No other
external input is used, and no quotient is an abstract field of a structure anywhere.

## 9. Audit commands run

    lake build RequestProject.Concrete.FiniteGroupInvariants \
               RequestProject.Concrete.AffineFiniteGroupQuotient \
               RequestProject.Concrete.FiniteGroupQuotientTorsor \
               RequestProject.Concrete.FiniteGroupQuotientTransition \
               RequestProject.Concrete.FiniteGroupQuotientExamples \
               RequestProject.Concrete.FiniteLevelAffineQuotientAdapter
    rg -n "sorry|axiom |@\[implemented_by\]" RequestProject/Concrete/FiniteGroup*.lean \
       RequestProject/Concrete/AffineFiniteGroupQuotient.lean \
       RequestProject/Concrete/FiniteLevelAffineQuotientAdapter.lean
    git diff --check

All pass; the `rg` scan returns nothing.
