# FLT donor: measured port cost and what it actually supplies

Date: 2026-09-22.
Donor: `fermats-last-theorem-main` (Anthropic FLT corpus), `lean-toolchain =
leanprover/lean4:v4.33.1`.  This project: Lean/Mathlib **v4.28.0**.
Supersedes the availability finding of `FLT_FULL_LEVEL_PRODUCER_AUDIT.md` (2026-09-15),
which concluded that the donor material was not present in this environment.  It is: the
full donor tree is `~/Downloads/fermats-last-theorem-main.zip`, and the numbers below were
measured from it.  The repository policy of `docs/FLT_REUSE_LEDGER.md` is unchanged — any
port lands as a copied source closure under `RequestProject/External/FLT` with provenance
in `third_party/fermats-last-theorem`.

Method: transitive closure of the donor's own `import` graph, excluding `Mathlib.*`
(every donor file imports all of Mathlib, so Mathlib is not part of the port; the
closure below is the donor-specific code that would have to be backported).

## 1. Measured closure of each candidate theorem

| Donor declaration | modules | lines | MB |
|---|---:|---:|---:|
| `ModularCurve.LevelModuliPackageAbs` (definition only) | 2 | 169 | 0.0 |
| `ModularCurve.FullLevel.exists_levelModuliPackageAbs_trivial_of_isUnit_two_three_gamma0Pow` | 189 | 29,394 | 1.5 |
| `ModularCurve.FullLevel.gl2Laws_of_not_dvd` | 100 | 37,126 | 1.7 |
| `ModularCurve.LevelRelabelling.exists_isModuliRelabelling_gamma0Pow` | 398 | 69,106 | 3.5 |
| `ModularCurve.FullLevel.smooth_tensorProduct_levelModuliPackageAbs_gamma0Pow_of_isFractionRing` | 581 | 100,204 | 5.3 |
| `ModularCurve.HpoolLevelRing.exists_finite_etale_levelRing_self` | 1,008 | 148,285 | 8.3 |
| `CerednikDrinfeld.QM.IsFineModuli.exists_isFineModuliT_finite_etale_forget` | 1,913 | 310,885 | 21.1 |
| `ModularCurve.FullLevel.flat_levelModuliPackageAbs_gamma0Pow_of_isDiscreteValuationRing_of_five_le` | 3,060 | 450,142 | 30.2 |
| `AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective` | 3,138 | 451,646 | 33.9 |
| union of the six modular items above | 3,921 | 603,646 | 38.8 |

Incremental cost, cheapest first:

```
 +package existence   +189 modules  -> 189 modules / 29k lines
 +level relabelling   +285          -> 474 / 76k
 +generic smoothness  +223          -> 697 / 114k
 +finite etale rings  +916          -> 1613 / 247k
 +GL2 laws            + 67          -> 1680 / 277k
 +flatness            +2241         -> 3921 / 604k
```

Every donor theorem file discharges its proof with `p2m_exact_reverting` against a
`P2M/Sol/...` module, so the `P2M` tactic infrastructure is inside every closure
(it is counted above).

Discipline of the donor, checked directly on the tree rather than taken from its README:
`grep` over `Definitions/`, `Theorems/` and `P2M/` finds no `sorry`, no `axiom`
declaration, and no `native_decide` or `@[implemented_by]`.

## 2. Three corrections to the earlier reading of the donor

**(a) `exists_levelModuliPackageAbs_restrictScalars_gamma0Pow` is not a producer.**
It takes `P₀ : LevelModuliPackageAbs A₀ (rigidDataPow A₀ ...)` as a *hypothesis* and
produces a package over `A` together with a base-change comparison.  It is a
restriction-of-scalars adapter.  The ground producer is
`..._trivial_of_isUnit_two_three_gamma0Pow` (189 modules), which yields
`Algebra.FiniteType A P.B₀` and `Algebra.IsIntegral ↥(Algebra.adjoin A {P.j₀}) P.B₀`.

**(b) `LevelRelabelling.exists_isModuliRelabelling_gamma0Pow` is not a tower transition.**
Its conclusion is `∃ ρ : ↥(CongruenceSubgroup.Gamma0 M') → (rigidDataPow A ℓ M' q ...).ProblemAut`:
a `Γ₀(M')`-action by moduli automorphisms on *one fixed* level.  That is the Hecke /
diamond socket, not the `N ∣ M` level-forgetting map.

**(c) The `N ∣ M` level-forgetting map is absent at the moduli-datum level.**
`gamma0PowComponent A M'` has `obj T = ↥M'.primeFactors → T[X]` with
`IsLevel W h = ∀ p ∈ M'.primeFactors, IsGamma0PowAt W p (M'.factorization p) (h p)`.
Forgetting from `M` to `N ∣ M` means producing the `p^{v_N(p)}` kernel polynomial from
the `p^{v_M(p)}` one, and the donor has no `IsGamma0PowAt` level-weakening theorem
(the `IsGamma0PowAt` theorem list contains variable change, representability,
cyclicity and cardinality, but no weakening).  So `PrincipalLevelTower.forget` in
`RequestProject/Concrete/LevelModuliTower.lean` is **not** discharged by the donor's
modular-curve material.

## 3. What the donor does supply that had not been identified

**(i) The transition, as geometry, in a Shimura-curve setting.**
`CerednikDrinfeld.QM.IsFineModuli.exists_isFineModuliT_finite_etale_forget` produces,
over a complete DVR `𝒪` with `𝒪/π` of order `r`:

```
∃ (Mℓ : Scheme) (fMℓ : Mℓ ⟶ Spec 𝒪) (ptFℓ …) (hMℓ : IsFineModuliT Λ N n ℓ Mℓ fMℓ ptFℓ)
  (πℓ : Mℓ ⟶ M) (hπℓf : πℓ ≫ fM = fMℓ) (hπℓ : … moduli compatibility …),
  IsFinite πℓ ∧ Etale πℓ
```

That is exactly the `etale`/`finite` clauses of `VasiuICM.IsSmoothLevelTower`, for
fake elliptic curves over an indefinite quaternion algebra — a Hodge-type Shimura
curve, i.e. nearer Vasiu's setting than modular curves are.  Cost 1,913 modules.

Caveat, so that the number is not read as more than it is: the statement is
`∀ ℓ, ∃ Mℓ … πℓ : Mℓ ⟶ M …`, i.e. **one extra level at a time over a fixed base**,
not a filtered system over a poset.  `VasiuICM.FiniteEtaleTower` additionally needs
`transition_id` and `transition_comp`.  Those should follow from uniqueness in
`IsFineModuliT` (the donor has
`IsFineModuliT_ext_of_comp_forget_eq_of_specMap_comp_eq_of_isNilpotent_ker`), but that
derivation is not itself a donor theorem and would have to be written here.

**(ii) The Siegel/Mumford ambient model.**
`AlgebraicGeometry.FramedPolarisedAbelianScheme.exists_isFineModuli_quasiProjective`
gives, over any `𝒪` with `n` invertible, a fine moduli scheme `H ⟶ Spec 𝒪` for framed
polarised abelian schemes of genus `g`, level `N`, framing `n`, which is separated,
quasi-compact, locally of finite presentation, has the affine-covering property, and
is quasi-projective (an immersion into `Proj` of a polynomial ring over `𝒪`).  This is
the ambient model the assignment's corrected source order starts from.  Cost 3,138
modules.

**(iii) The donor's extension property is literally this project's, for the smooth class.**
`Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier.lean`:

```
def NeronUniqueExtension (f : X ⟶ Spec R) : Prop :=
  ∀ (T : Scheme) (t : T ⟶ Spec R), Smooth t →
    Function.Bijective (genericFibreRestrict R K f t)
```

`RequestProject/External/FLT/NeronExtensionInterface.lean` proves that the `∃!` shape
of `ICMGeometry.HasExtensionProperty` and this `Function.Bijective` shape are the same
statement, so the only real difference is the **test class**.  That difference is
one-directional and already machine-checked here: healthy regular EP ⟹ smooth EP
(`ICMGeometry.hasExtensionProperty_smoothTestClass_of_hasExtensionProperty`), converse
not proved and not following.  A donor Néron bundle is therefore consumable where only
the smooth-class EP is needed, and is **not** a substitute for Vasiu's EP.

**(iv) But the Siegel tower has no level-forgetting theorem either.**
The donor's `FramedPolarisedAbelianScheme` theorem list contains no degeneracy or
level-forgetting morphism between framings `n ∣ m`; it has the fine moduli scheme for
one fixed `(g, N, n)` and `exists_monoidHom_aut_forall_pt_act_eq_of_isFineModuli`, an
automorphism action derived from the fine moduli property (the fixed-level Hecke
socket).  The **only** place the donor proves a finite étale level-forgetting morphism
of integral models is the Čerednik–Drinfeld item (i).

**(v) Surjectivity of the transitions need not be ported at all.**
The donor's forgetting theorems conclude `IsFinite π ∧ Etale π` and say nothing about
surjectivity, which `IsSmoothLevelTower` also requires.
*Corrected 2026-09-24 (audit item 10 of `HOSTILE_AUDIT_AND_SOURCE_CHECK_2026-09-22.md`).*
The original version of this paragraph derived surjectivity from connectedness of the
levels, which is not a source fact: finite-level Shimura varieties are not geometrically
connected in general.  `RequestProject/Conditional/LevelTowerSurjectivity.lean` now
derives transition surjectivity from surjectivity of the quotient projections
`𝓜 → 𝓜/H` (pro-étale covers by [Va3, 3.2.3 2)]), and
`RequestProject/Concrete/FiniteEtaleTowerOfFinite.lean` (`ofSurjectiveCone`) does the
same for `FiniteEtaleTower`.  The connected-base lemma in
`RequestProject/Conditional/FiniteEtaleSurjectivity.lean` remains true but is not on the
production path.

## 4. Recommended cut

1. Do not port the flatness theorem (3,060 modules) or the Siegel producer (3,138)
   in the near term.
2. The cheapest closure that yields a *genuinely nontrivial* represented finite level
   is 189 modules / 29k lines.  It yields one level, not a tower.
3. The tower transition is the binding constraint.  Either port the Čerednik–Drinfeld
   forgetting theorem (1,913 modules), or prove the missing `IsGamma0PowAt` level
   weakening internally — the ingredients
   (`IsGamma0PowAt_isAddCyclic_closure_and_natCard_eq_pow`,
   `IsGamma0PowAt_zmultiples_eq_zmultiples_of_isRoot_of_addOrderOf_eq`) are in the
   189-module closure's neighbourhood.
4. Before any of that, the typed sockets on this side must be exact, so that a port
   plugs in rather than needing redesign.  That is what §3 (iii) and (iv) close.

## 5. Not a completion claim

Nothing above constructs the all-level carrier, the correct generic identification,
the full prime-to-`p` Hecke action, or the source-appropriate arithmetic extension
property.  This document measures a dependency, and §3 (iii)/(iv) remove two
assumptions from the interfaces that would consume it.
