import RequestProject.Crystalline.HodgeFiltration
import RequestProject.Crystalline.WittBase

/-!
# The `Hom`-into-Witt candidate over a perfect field

**Quarantine notice (source-fidelity round M-CRYS 4A).**  The objects of this
file are the perfect-field instance of the *candidate* construction of
`RequestProject/Crystalline/HomWittCandidateModule.lean`.  They are not
certified to be Vasiu's crystalline realization; see
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md` (verdict **C**) and the source-facing
carrier `Va3.Dieudonne.Messing.MessingDieudonneCrystalData`.

Informal source references (Vasiu, `Va3_src/Va3_2003.tex`).

* Va3 §5.2.2–§5.2.4: Vasiu evaluates the crystalline realization at
  `k` algebraically closed (in particular perfect) of characteristic `p`, and
  the resulting object is a `W(k)`-module with `σ`-linear Frobenius — this is
  the object the present file *approximates*.
* Va3 §5.4.1: the object with its Hodge filtration is what
  Grothendieck–Messing deforms.  Note that in §5.2.2 the filtration `F¹(M)` is
  defined as the inverse image of the Hodge filtration of `H¹_dR(A/V)`, **not**
  as the image of a Verschiebung; the identification `F¹ = V(M)` used below is
  the classical perfect-field special-fibre statement and is not proved here.

## Content

This file instantiates the general construction of
`RequestProject/Crystalline/HomWittCandidateModule.lean` at

```text
S = Spec k,   Λ = W(k),   σ = the Witt Frobenius automorphism,
```

for `k` a perfect field of characteristic `p`.  It then

* produces the actual `W(k)`-module with `F`, `V`, `F V = V F = p`, from an
  actual `p`-divisible group over `Spec k`
  (`perfectFieldHomWittCandidateModule`);
* produces the actual `V`-image-filtered object;
* **proves** that the quotient `M / V M` is an actual `k`-vector space
  (`hodgeQuotientModuleOverResidueField`);
* states, with fully typed statements and no axioms, two properties that the
  classical contravariant Dieudonné functor over a perfect field has and that
  the candidate is *not* known to have: finite freeness and full faithfulness.
  Nothing in the project assumes them, and they are now named as statements
  about the candidate, not as certified theorems of the source functor.
-/

universe u

open CategoryTheory AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne

open VasiuICM

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- The base scheme `Spec k` of the special fibre at which Va3 §5.2 evaluates. -/
abbrev specOfField : Scheme.{u} := Spec (CommRingCat.of k)

/-- **The `Hom`-into-Witt candidate realization of an actual `p`-divisible
group over a perfect field `k`.**

The underlying `W(k)`-module is the actual inverse limit of the actual
`Hom`-groups `Hom_{Spec k-groups}(G_n, W_n)`; `F` and `V` are actual
post-compositions with the Frobenius and Verschiebung of the coefficient
object, and `F V = V F = p` is proved, not assumed.

This is **not** certified to be the object Va3 §5.2.2 calls "the Dieudonné
module `(M, Φ_M)`": for `p`-divisible groups with a nontrivial multiplicative
part the `Hom`-into-Witt formula does not compute the contravariant Dieudonné
module (`Hom(μ_{p^n}, W_n) = 0`).  See
`DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`. -/
def perfectFieldHomWittCandidateModule
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p) :
    FVModule.{u, u} (𝕎 k) (WittBase.sigma p k) p :=
  homWittCandidateModule G Co

/-- **The `V`-image-filtered candidate module over a perfect field**: the module
above together with the actual submodule `V·M`.

Scope warning: `V·M` is the classical Hodge filtration of the Dieudonné module
of a `p`-divisible group over a **perfect field** only.  Vasiu's `F¹(M)` in
§5.2.2 lives over the divided-power ring `R_e`, is defined as the inverse image
of the Hodge filtration of `H¹_dR(A/V)`, and satisfies only the inclusion
`F¹(R_e)M ⊆ F¹(M)`.  No identification of the two is proved here. -/
def perfectFieldHomWittCandidateVerFiltered
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p) :
    FilteredFVModule.{u, u} (𝕎 k) (WittBase.sigma p k) p :=
  (perfectFieldHomWittCandidateModule p k Co G).verImageFiltered

/-! ### The Hodge quotient is a `k`-vector space -/

/-- The residue isomorphism `W(k)/pW(k) ≃ k`, from `WittBase.ker_residue`. -/
def wittQuotientEquiv : (𝕎 k ⧸ Ideal.span {(p : 𝕎 k)}) ≃+* k :=
  (Ideal.quotEquivOfEq (WittBase.ker_residue p k).symm).trans
    (RingHom.quotientKerEquivOfSurjective (WittBase.residue_surjective p k))

/-- **The Hodge-filtration quotient of a filtered `F`-`V` module over `W(k)` is
an actual `k`-vector space.**

Because `p·M ⊆ F¹(M)`, the quotient is killed by `p`, hence is a module over
`W(k)/pW(k) ≃ k`.  This is the identification of the quotient asked for in §8:
`M / F¹(M)` is a `k`-vector space (classically `Lie` of the dual `p`-divisible
group). -/
def hodgeQuotientModuleOverResidueField
    (M : FilteredFVModule.{u, u} (𝕎 k) (WittBase.sigma p k) p) :
    Module k M.quotient := by
  have htors : Module.IsTorsionBySet (𝕎 k) M.quotient
      (Ideal.span {(p : 𝕎 k)} : Ideal (𝕎 k)) := by
    apply (Module.isTorsionBySet_span_singleton_iff (p : 𝕎 k)).2
    intro x
    exact M.quotient_p_smul_eq_zero x
  letI : Module (𝕎 k ⧸ Ideal.span {(p : 𝕎 k)}) M.quotient := htors.module
  exact Module.compHom _ (wittQuotientEquiv p k).symm.toRingHom

/-! ### Properties of the classical functor, stated for the candidate

Neither statement is assumed anywhere in the project.  Both are properties the
classical contravariant Dieudonné functor has; asserting them *of the candidate*
is a nontrivial claim, and in fact the second one fails for the candidate as
soon as the coefficient data are degenerate. -/

/-- **Boundary (finiteness, stated for the candidate).**

For every actual `p`-divisible group over `Spec k` the candidate module
constructed here is a finite free `W(k)`-module.  Classically the contravariant
Dieudonné module is finite free of rank the height of `G`.  This statement is
*not* proved in this project, and it is false for degenerate coefficient data
(e.g. `HomWittCoefficients.trivial` with `G` of positive height). -/
def HomWittCandidateFiniteFreeStatement
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p) : Prop :=
  ∀ G : PDivisibleGroup (specOfField k) p,
    (perfectFieldHomWittCandidateModule p k Co G).IsFiniteFree

/-- **Boundary (full faithfulness, stated for the candidate).**

For all actual `p`-divisible groups `G`, `H` over `Spec k`, the actual map
`Hom(G, H) → Hom(D_cand(H), D_cand(G))` constructed in `homWittCandidateMap` is
bijective.  The classical contravariant Dieudonné functor over a perfect field
is fully faithful; whether the candidate is, is *not* proved here, and it fails
for degenerate coefficient data. -/
def HomWittCandidateFullyFaithfulStatement
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p) : Prop :=
  ∀ G H : PDivisibleGroup (specOfField k) p,
    Function.Bijective
      (fun u : PDivisibleGroup.Hom G H => homWittCandidateMap (sigma := WittBase.sigma p k) Co u)

end Dieudonne
end Va3
