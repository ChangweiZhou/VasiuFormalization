import Mathlib

/-!
# Affine descent along a finite group quotient (Section 7, affine core)

Section 7 of `Vasiu_integral_models_streamlined.tex` studies the quotient
`𝒩 / Δ` of an integral canonical model by a finite constant group `Δ`
(Lemma `lem:free-quotient`), asserting that the projection is finite étale and
that smoothness / EP descend along it.  The scheme-theoretic quotient and the
finite-étale/smoothness descent are beyond the current library, but the
**affine core** — that in the affine chart `Spec B → Spec B^Δ` the projection is
*integral* (a prerequisite for finiteness of the quotient map) — is genuine
commutative algebra that we prove here over concrete objects.

We take a commutative ring `B` with an action of a finite group `G` by ring
automorphisms (`MulSemiringAction`), let `B^G = FixedPoints.subring B G` be the
invariant subring, and prove that `B` is an integral extension of `B^G`.  This
is exactly the ring-theoretic content of "`Spec B → Spec B^Δ` is finite" in the
affine setting; freeness/étaleness of the action (needed for the full
finite-étale conclusion) is *not* assumed here — only the finiteness of `G`.

This uses Mathlib's invariant-extension theory
(`Algebra.IsInvariant.isIntegral`) applied to the concrete fixed subring; no
placeholder `Prop` stands in for integrality.
-/

open scoped Pointwise

namespace VasiuICM.AffineDescent

variable (B G : Type*) [CommRing B] [Group G] [Finite G] [MulSemiringAction G B]

/-- The natural algebra structure of `B` over its invariant subring `B^G`. -/
noncomputable instance fixedSubringAlgebra :
    Algebra (FixedPoints.subring B G) B :=
  Algebra.ofSubsemiring (FixedPoints.subring B G)

/-- Every fixed point of `B` under `G` lies in the invariant subring `B^G`
(indeed, by definition).  This exhibits the `Algebra.IsInvariant` property that
drives the integrality theorem. -/
instance : Algebra.IsInvariant (FixedPoints.subring B G) B G :=
  ⟨fun b hb => ⟨⟨b, fun g => hb g⟩, rfl⟩⟩

/-- **Affine descent core of Lemma `lem:free-quotient`, §7.1 — genuinely
proved.**

For a finite group `G` acting on a commutative ring `B` by ring automorphisms,
`B` is an *integral* extension of its invariant subring `B^G`.  Equivalently, the
affine quotient morphism `Spec B → Spec B^G` is integral — the ring-theoretic
step underlying finiteness of the quotient map in §7.

This is proved over concrete objects (the ring `B`, the group `G`, the fixed
subring `FixedPoints.subring B G`); the only hypothesis is finiteness of `G`, so
the conclusion follows from structurally weaker data than a "finite étale"
assumption. -/
theorem fixedSubring_isIntegral :
    Algebra.IsIntegral (FixedPoints.subring B G) B :=
  Algebra.IsInvariant.isIntegral (FixedPoints.subring B G) B G

end VasiuICM.AffineDescent
