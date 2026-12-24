import Mathlib

/-!
# `Γ(X, O_X)` is a field for a connected reduced scheme, universally closed over a field

Informal source references.

* Round M-CRYS 6R of this project (field-base cleanup): the statement
  `Γ(A, O_A) = K` for an abelian variety `A/K` was previously available only
  under the extra caller-supplied hypothesis `IsIntegral A.carrier`.  This file
  supplies the replacement, **Route B** of the round: a *direct* `H⁰` argument
  which needs only *reducedness* of the total space (a consequence of
  smoothness, see
  `RequestProject/Verified/SmoothOverFieldReduced.lean`) and *connectedness* of
  the total space (a consequence of geometric connectedness of the fibres).
* Mumford, *Abelian Varieties*, §II.4: for an abelian variety `A` over a field
  `K` one has `Γ(A, O_A) = K`.  The classical proof quoted there uses
  integrality; the argument formalized here replaces integrality by
  "reduced + connected", which is strictly weaker and is available from the
  actual fields of an abelian scheme.
* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I: the consumer of `Γ(A, O_A) = K` is the rigidity
  input `Hom(A, V) = 0`.

## The shape of the argument

Let `f : X ⟶ Spec K` be universally closed (e.g. proper), with `X` reduced,
connected and nonempty.  Then:

1. `AlgebraicGeometry.isIntegral_appTop_of_universallyClosed` — which requires
   *no* integrality of `X` — makes `Γ(X, O_X)` an integral `K`-algebra;
2. `X` connected forces `Γ(X, O_X)` to have no idempotents besides `0` and `1`
   (the two basic opens of `e` and `1 - e` are disjoint and cover `X`), where
   reducedness turns "empty basic open" into "zero section";
3. an integral, reduced, nontrivial algebra over a field whose only idempotents
   are `0` and `1` is a field (elementary: split the minimal-type relation
   `f = X ^ m * g` at the root `0` and use Bézout in `K[X]`).

## HOSTILE GUARD — do not "simplify" this file

The load-bearing hypothesis of `eq_zero_or_one_of_isIdempotentElem` and of
`isField_globalSections_of_universallyClosed` is **`ConnectedSpace X` together
with `IsReduced X`**, and the *conclusion* is only about idempotents / global
sections — never about irreducibility.  In particular:

> **`ConnectedSpace X` + `IsReduced X` does NOT imply `IrreducibleSpace X`.**

The union of the two coordinate axes in `A²` is reduced and connected but
reducible; so is `Spec (k[x,y]/(xy))`.  Any future refactor that tries to shorten
this development by deriving `IsIntegral X` from `IsReduced X` and
`ConnectedSpace X` is **mathematically false** and must be rejected.  Deriving
irreducibility would require a genuinely stronger local input (regularity /
local irreducibility of a smooth scheme), which the pinned Mathlib does not
provide; this file deliberately avoids needing it.

## Main declarations

* `VasiuICM.FieldGlobalSections.isField_of_isIntegral_of_trivialIdempotents` —
  the algebra lemma.
* `VasiuICM.FieldGlobalSections.nontrivial_globalSections` — a nonempty scheme
  has nontrivial global sections.
* `VasiuICM.FieldGlobalSections.eq_zero_or_one_of_isIdempotentElem` — a connected
  reduced scheme has no nontrivial idempotent global sections.
* `VasiuICM.FieldGlobalSections.isField_globalSections_of_universallyClosed` —
  the `H⁰` theorem.
* `VasiuICM.FieldGlobalSections.connectedSpace_of_connected_geometric_fibre` —
  connectedness of the total space from connectedness of a geometric fibre over
  a field base.

No `sorry`, no new axiom.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial

namespace VasiuICM
namespace FieldGlobalSections

/-! ## 1. The algebra lemma -/

/-- **An integral, reduced, nontrivial algebra over a field with only the trivial
idempotents is a field.**

This is the algebraic heart of Route B of round M-CRYS 6R (see the module
docstring): it replaces the classical appeal to integrality of the total space of
an abelian variety.

Proof.  Let `x ≠ 0`.  Integrality gives a monic `f ∈ K[X]` with `f(x) = 0`.
Factor `f = X ^ m * g` at the root `0`, so that `X ∤ g`.  Then
`(x * g(x)) ^ (m + 1) = 0`, so `x * g(x) = 0` because the ring is reduced.
Since `X` is irreducible and `X ∤ g`, Bézout in `K[X]` gives `u * X + v * g = 1`;
evaluating at `x` shows that `e := u(x) * x` satisfies `e * (1 - e) = 0`, i.e.
`e` is idempotent.  If `e = 1` then `x` is invertible; if `e = 0` then `v(x)g(x)`
is `1`, whence `x = x * v(x) * g(x) = 0`, contradicting `x ≠ 0`. -/
theorem isField_of_isIntegral_of_trivialIdempotents (K B : Type*) [Field K] [CommRing B]
    [Algebra K B] [IsReduced B] [Nontrivial B] (hint : Algebra.IsIntegral K B)
    (hidem : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) : IsField B := by
  refine ⟨exists_pair_ne B, mul_comm, ?_⟩
  intro x hx
  obtain ⟨f, hfm, hf⟩ := hint.isIntegral x
  obtain ⟨g, hg, hgd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hfm.ne_zero 0
  rw [map_zero, sub_zero] at hg hgd
  have hxg : x * aeval x g = 0 := by
    refine IsReduced.eq_zero _ ⟨f.rootMultiplicity 0 + 1, ?_⟩
    have h0 : aeval x f = 0 := hf
    rw [hg] at h0
    simp only [map_mul, map_pow, aeval_X] at h0
    calc (x * aeval x g) ^ (f.rootMultiplicity 0 + 1)
        = (x ^ f.rootMultiplicity 0 * aeval x g) * (x * aeval x g ^ f.rootMultiplicity 0) := by
          ring
      _ = 0 := by rw [h0]; ring
  -- Mathlib Dec 2026: instance search for Bezout on `K[X]` times out, so give the path.
  have : IsBezout K[X] :=
    @IsBezout.of_isPrincipalIdealRing K[X] _ (EuclideanDomain.instIsPrincipalIdealRing)
  obtain ⟨u, v, huv⟩ := Polynomial.irreducible_X.coprime_iff_not_dvd.mpr hgd
  have heval : aeval x u * x + aeval x v * aeval x g = 1 := by
    have := congrArg (aeval x) huv
    simpa using! this
  have hidm : IsIdempotentElem (aeval x u * x) := by
    have hsub : (1 : B) - aeval x u * x = aeval x v * aeval x g := by linear_combination -heval
    have h1 : (aeval x u * x) * (1 - aeval x u * x) = 0 := by
      rw [hsub]
      calc aeval x u * x * (aeval x v * aeval x g)
          = (aeval x u * aeval x v) * (x * aeval x g) := by ring
        _ = 0 := by rw [hxg]; ring
    show (aeval x u * x) * (aeval x u * x) = aeval x u * x
    linear_combination -h1
  rcases hidem _ hidm with h0 | h1
  · exact absurd
      (by
        calc x = x * (aeval x v * aeval x g) := by
              rw [show aeval x v * aeval x g = 1 by rw [h0, zero_add] at heval; exact heval]; ring
          _ = aeval x v * (x * aeval x g) := by ring
          _ = 0 := by rw [hxg]; ring) hx
  · exact ⟨aeval x u, by rw [mul_comm]; exact h1⟩

/-! ## 2. Global sections of a connected reduced scheme -/

/-- **A nonempty scheme has nontrivial global sections.**

If `Γ(X, O_X)` were trivial then `1 = 0`, hence `⊤ = X.basicOpen 1 = X.basicOpen 0 = ⊥`,
so `X` would be empty. -/
theorem nontrivial_globalSections (X : Scheme.{u}) [Nonempty X] : Nontrivial Γ(X, ⊤) := by
  rcases subsingleton_or_nontrivial Γ(X, ⊤) with _ | h
  · exfalso
    have h1 : (1 : Γ(X, ⊤)) = 0 := Subsingleton.elim _ _
    have htb : (⊤ : X.Opens) = ⊥ := by
      have h2 := X.basicOpen_one (U := ⊤)
      rw [h1] at h2
      exact h2.symm.trans (by simp)
    obtain ⟨x⟩ := ‹Nonempty X›
    have : x ∈ (⊥ : X.Opens) := htb ▸ (show x ∈ (⊤ : X.Opens) from trivial)
    simp at this
  · exact h

/-- **A connected reduced scheme has no idempotent global sections other than `0`
and `1`.**

The basic opens of `e` and of `1 - e` are disjoint (their intersection is the
basic open of `e * (1 - e) = 0`) and cover `X` (because `e + (1 - e) = 1`), so
`X.basicOpen e` is clopen.  Connectedness makes it `∅` or the whole space, and
reducedness (`AlgebraicGeometry.eq_zero_of_basicOpen_eq_bot`) converts an empty
basic open into a vanishing section.

**Hostile note.**  This does *not* say that `X` is irreducible: a reduced
connected scheme can perfectly well be reducible (two crossing lines).  Only the
statement about idempotents is claimed, and only that statement is used
downstream. -/
theorem eq_zero_or_one_of_isIdempotentElem (X : Scheme.{u}) [ConnectedSpace X] [IsReduced X]
    (e : Γ(X, ⊤)) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hdisj : X.basicOpen e ⊓ X.basicOpen (1 - e) = ⊥ := by
    rw [← Scheme.basicOpen_mul]
    rw [show e * (1 - e) = 0 by
      have h := he
      unfold IsIdempotentElem at h
      linear_combination -h]
    simp
  have hcover : (⊤ : X.Opens) ≤ X.basicOpen e ⊔ X.basicOpen (1 - e) := by
    have h := X.basicOpen_add_le (U := ⊤) e (1 - e)
    simpa using! h
  have hclopen : IsClopen (X.basicOpen e : Set X) := by
    refine ⟨?_, (X.basicOpen e).isOpen⟩
    rw [← isOpen_compl_iff]
    rw [show (X.basicOpen e : Set X)ᶜ = (X.basicOpen (1 - e) : Set X) from
      Set.eq_of_subset_of_subset
        (fun x hx => by
          rcases hcover (show x ∈ (⊤ : X.Opens) from trivial) with h | h
          · exact absurd h hx
          · exact h)
        (fun x hx hx2 =>
          absurd (show x ∈ X.basicOpen e ⊓ X.basicOpen (1 - e) from ⟨hx2, hx⟩)
            (by rw [hdisj]; exact fun h => h))]
    exact (X.basicOpen (1 - e)).isOpen
  rcases isClopen_iff.mp hclopen with h | h
  · exact Or.inl (eq_zero_of_basicOpen_eq_bot e (by ext x; simp [h]))
  · refine Or.inr ?_
    have hbot : X.basicOpen (1 - e) = ⊥ := by
      ext x
      simp only [SetLike.mem_coe]
      refine ⟨fun hx => ?_, fun hx => absurd hx (by simp)⟩
      exact absurd
        (show x ∈ X.basicOpen e ⊓ X.basicOpen (1 - e) from
          ⟨show x ∈ (X.basicOpen e : Set X) by rw [h]; trivial, hx⟩)
        (by rw [hdisj]; exact fun h => h)
    have := eq_zero_of_basicOpen_eq_bot (1 - e) hbot
    linear_combination -this

/-! ## 3. The `H⁰` theorem -/

/-- **`Γ(X, O_X)` is a field for a connected reduced scheme universally closed over
a field.**

This is Route B of round M-CRYS 6R: the replacement for the classical
"`X` integral" hypothesis in the proof that `Γ(A, O_A) = K` for an abelian
variety.  Mathlib's `AlgebraicGeometry.isIntegral_appTop_of_universallyClosed`
already supplies integrality of `Γ(Spec K, O) ⟶ Γ(X, O_X)` with no hypothesis on
`X`; connectedness kills the idempotents and reducedness kills the nilpotents,
and `isField_of_isIntegral_of_trivialIdempotents` concludes. -/
theorem isField_globalSections_of_universallyClosed {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [UniversallyClosed f] [IsReduced X]
    [ConnectedSpace X] : IsField Γ(X, ⊤) := by
  haveI : Nontrivial Γ(X, ⊤) := nontrivial_globalSections X
  letI : Algebra K Γ(X, ⊤) :=
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom).toAlgebra
  have hint : Algebra.IsIntegral K Γ(X, ⊤) := by
    constructor
    intro x
    have h1 : ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom).IsIntegral :=
      RingHom.isIntegral_of_surjective _
        ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1
          inferInstance).2
    have h2 : (f.appTop.hom).IsIntegral := isIntegral_appTop_of_universallyClosed f
    have h3 := RingHom.IsIntegral.trans _ _ h1 h2
    show RingHom.IsIntegralElem (algebraMap K Γ(X, ⊤)) x
    rw [RingHom.algebraMap_toAlgebra]
    exact h3 x
  exact isField_of_isIntegral_of_trivialIdempotents K _ hint
    (eq_zero_or_one_of_isIdempotentElem X)

/-! ## 4. Connectedness of the total space from a connected geometric fibre -/

/-- **The spectrum of an extension field surjects onto the spectrum of the base
field.**  Both are one-point spaces. -/
theorem surjective_specMap_algebraMap (K L : Type u) [Field K] [Field L] [Algebra K L] :
    Surjective (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  constructor
  intro y
  have : Nonempty (Spec (CommRingCat.of L) : Type u) := by
    dsimp [Spec]; infer_instance
  obtain ⟨x⟩ := this
  exact ⟨x, Subsingleton.elim _ _⟩

/-- **Connectedness of the total space of a scheme over a field, from
connectedness of its geometric fibre.**

For `f : X ⟶ Spec K` over a field, the geometric fibre over the (unique) point of
`Spec K` computed with an algebraic closure `K̄` is the base change
`X ×_{Spec K} Spec K̄`; the projection to `X` is surjective because
`Spec K̄ ⟶ Spec K` is, and surjectivity of scheme morphisms is stable under base
change.  A continuous surjective image of a connected space is connected.

This is exactly what turns the abelian-scheme field `HasGeometricallyConnectedFibres`
into `ConnectedSpace X` over a field base. -/
theorem connectedSpace_of_connected_geometric_fibre {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K))
    (hc : ∀ (K' : Type u) [Field K'] [IsAlgClosed K']
      (s : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K)),
      ConnectedSpace ((Limits.pullback f s : Scheme.{u}) : Type u)) :
    ConnectedSpace X := by
  set s : Spec (CommRingCat.of (AlgebraicClosure K)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) with hs
  haveI : Surjective s := surjective_specMap_algebraMap K (AlgebraicClosure K)
  haveI := hc (AlgebraicClosure K) s
  haveI : Surjective (pullback.fst f s) := inferInstance
  exact (Scheme.Hom.surjective (pullback.fst f s)).connectedSpace (Scheme.Hom.continuous _)

end FieldGlobalSections
end VasiuICM
