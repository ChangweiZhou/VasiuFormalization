import Mathlib.Data.Nat.Basic

/-!
# Integral tensors and recovery of the reductive group (Section 3)

This file formalizes Section 3 of `Vasiu_integral_models_streamlined.tex`
("Integral tensors and recovery of the reductive group").

The objects of this section — reductive group schemes over `ℤ_p`, schematic
closures in `GSp(M,ψ)`, Chevalley root data, the Killing form on an integral Lie
algebra — are not available in Mathlib.  We therefore:

* name the section's central notion (*integrally reductive / admissible tensor
  family*, Definition `def:admissible-tensors`) as an abstract predicate,
  recording its precise meaning in the docstring;
* state the two geometric theorems (Lie recovery, toric tensors) as named
  implications (their proofs are the paper's Chevalley/weight-space arguments,
  beyond current Mathlib);
* and *genuinely prove* the arithmetic heart of the admissibility corollary,
  namely that degree-four tensors satisfy the Faltings bound `≤ 2(p-2)` for
  every prime `p ≥ 5`.
-/

namespace VasiuICM

section Tensors

/-- **Definition (Integrally reductive / admissible tensor family) — Definition
`def:admissible-tensors`, §3.1.**

The source: a finite family of `H`-fixed tensors `(s_α) ⊆ W^⊗` is *integrally
reductive over `O`* if, for every faithfully flat reduced `O`-algebra `R` and
every finite free `R`-lattice `M ⊆ W ⊗_K R[1/π]` which (1) makes `ψ` perfect and
(2) contains every `s_α` integrally, the schematic closure of `H_{R[1/π]}` in
`GSp(M,ψ)` is a reductive `R`-group scheme.  The family is *admissible at `p`* if
it is integrally reductive over `ℤ_p`, is contained in a self-dual lattice, and
has degree at most `2(p-2)`.

Since reductive group schemes and schematic closures are not in Mathlib, the
"integrally reductive over `ℤ_p`" clause is the abstract proposition
`IntegrallyReductiveOverZp`, and `degree` is the maximal tensor degree of the
family.  `AdmissibleAtP` combines the three clauses of the definition. -/
def AdmissibleAtP (p : ℕ) (IntegrallyReductiveOverZp SelfDualLattice : Prop)
    (degree : ℕ) : Prop :=
  IntegrallyReductiveOverZp ∧ SelfDualLattice ∧ degree ≤ 2 * (p - 2)

/-- **Proposition (Lie recovery) — Proposition `prop:lie-recovery`, §3.2.**

The source: "Let `p` be odd.  Suppose `p` is at least the largest dimension of an
irreducible module obtained by restricting `W_{Q̄}` to a root `𝔰𝔩₂ ⊆ 𝔤_{0,Q̄}`.
If `π₀, B, B*` are integral on a lattice `L`, then the family `(π₀, B, B*)` is
integrally reductive for `G₀`."

The proof recovers the group from its Lie algebra via a Chevalley root
decomposition.  The intervening polynomial algebra is now verified by
`RootVectorNilpotenceData.rootOneParameter_add`: once the separate root-`𝔰𝔩₂`
input supplies `xᵖ = 0` and the factorials below `p` are units, the integral
family `t ↦ exp_<p(t x)` satisfies the additive one-parameter law and has
explicit inverse at `-t`.  Deriving that nilpotence bound, choosing integral
Chevalley root spaces, reconstructing the group from root and torus data, and
proving smooth reductivity and schematic-closure equality remain outside this
algebraic step.  Thus the final implication to integral reductivity is still
recorded as a downstream hypothesis, without claiming a root subgroup scheme. -/
def LieRecovery (pOdd rootSl2Bound integralOnLattice
    IntegrallyReductiveDerived : Prop) : Prop :=
  pOdd → rootSl2Bound → integralOnLattice → IntegrallyReductiveDerived

/-- **Lemma (Toric tensors) — §3.3 of the source.**

The source: "Let `T` be the maximal central torus of a reductive subgroup
`G ⊆ GL(W)`.  After excluding finitely many primes, there is a finite family of
`G`-fixed endomorphisms of a lattice `L` which is integrally reductive for the
given torus `T`.  No assertion is made that these degree-two tensors cut out `T`
as their full stabilizer."

The proof uses the `T`-weight-space decomposition after strict henselization; it
is a geometric argument beyond Mathlib.  We record its statement: excluding
finitely many primes yields an integrally reductive toric family. -/
def ToricTensors (excludesFinitelyManyPrimes IntegrallyReductiveToric : Prop) :
    Prop :=
  excludesFinitelyManyPrimes → IntegrallyReductiveToric

/-- **Arithmetic core of the Corollary (Admissible tensors for Hodge data),
§3.3.**

The source: "Degree four is bounded by `2(p-2)` exactly for `p ≥ 4`, hence for
every prime `p ≥ 5`."  This is the genuine, self-contained arithmetic fact
underlying the corollary's degree condition. -/
theorem degree_four_le_bound {p : ℕ} (hp : 5 ≤ p) : 4 ≤ 2 * (p - 2) := by
  omega

/-- **Corollary (Admissible tensors for Hodge data) — §3.3 of the source.**

The source: "Let `(G,X) ↪ (GSp(W,ψ),S)` be fixed.  Outside a finite set of
primes, the union of the three tensors of Proposition `prop:lie-recovery` with
the toric tensors is admissible at `p` for `G`.  For a Hodge representation the
root-`𝔰𝔩₂` bound is at most `2` … hence tensors of degree four are allowed once
`p ≥ 5`."

Proof (source): "The derived and central closures are reductive by the
proposition and lemma.  Their almost-direct product is reductive, and its image
in `GSp(L,ψ)` is the closure of `G`.  Degree four is bounded by `2(p-2)` exactly
for `p ≥ 4`, hence for every prime `p ≥ 5`."

We formalize this as a genuine assembly: given that the derived family and the
toric family are integrally reductive, that their almost-direct product is again
integrally reductive (`combined_reductive`, the "almost-direct product is
reductive" step), that the family lies in a self-dual lattice, and that the
degree is four, the family is admissible at every prime `p ≥ 5` — the degree
bound being `degree_four_le_bound`. -/
theorem admissible_for_hodge {p : ℕ} (hp : 5 ≤ p)
    {IntegrallyReductiveDerived IntegrallyReductiveToric
      IntegrallyReductiveG SelfDualLattice : Prop}
    (hderived : IntegrallyReductiveDerived)
    (htoric : IntegrallyReductiveToric)
    (hsd : SelfDualLattice)
    (combined_reductive :
      IntegrallyReductiveDerived → IntegrallyReductiveToric →
        IntegrallyReductiveG) :
    AdmissibleAtP p IntegrallyReductiveG SelfDualLattice 4 :=
  ⟨combined_reductive hderived htoric, hsd, degree_four_le_bound hp⟩

end Tensors

end VasiuICM
