import RequestProject.Crystalline.AbelianUniversalVectorExtension

/-!
# Quarantine: candidate dual abelian schemes, and the kernel/`ω_{A^∨}` comparison
(round M-CRYS 6B, §§5–6)

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2 — the carrier `M` is the dual of the Lie
  algebra of the universal vector extension of `A`.  The *dual abelian scheme*
  does not appear in that sentence; it appears only in the classical
  identification of the kernel of the universal extension.
* B. Mazur and W. Messing, *Universal extensions and one dimensional crystalline
  cohomology*, LNM 370, Ch. I §1.9: the kernel of `E(A) → A` is the vector group
  of `ω_{A^∨} = e^*Ω¹_{A^∨/S}`, `A^∨` the dual abelian scheme.
* Grothendieck, FGA (representability of `Pic⁰_{A/S}`); Faltings–Chai I.1 — the
  existence of `A^∨` together with the Poincaré biextension.

## Why this file exists

Round M-CRYS 6A attached a datum `DualAbelianSchemeDatum A` to the source-facing
universal-extension boundary.  That datum records only

* an actual abelian scheme `dual` over the same base, and
* the equality `rank Lie(A) = rank Lie(dual)`,

and therefore does **not** express that `dual` represents `Pic⁰_{A/S}`: the
pinned Mathlib has no relative Picard functor, no line bundles relative to a
base and no quasi-coherent machinery to state it with.  In particular the datum
is satisfied by `A` itself for *every* `A` (`selfCandidateDatum` below, a proved
theorem), so it carries no duality information whatever.

Round M-CRYS 6B therefore:

* keeps the datum, but renames and re-namespaces it as an explicitly
  **non-source-certified** candidate, `Quarantine.DualAbelianSchemeCandidateDatum`;
* removes it from every source-facing declaration: the existence boundary
  `Va3.Dieudonne.Messing.AbelianSchemeUniversalVectorExtensionExists`, the object
  `universalVectorExtension`, the kernel `universalVectorKernel`, the carrier
  `dMessingAbelianUVE`, the base-change statement and the intrinsic dual Lie
  sequence are all intrinsic in `A` and cannot mention it
  (machine-checked in `RequestProject/Audit/AbelianUVEIntrinsicGuards.lean`);
* states the genuine classical identification `Lie(ker E(A)) ≅ ω_{A^∨}` as a
  **comparison-only** target, premised on a duality predicate that this project
  does not, and presently cannot, supply.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing
namespace Quarantine

open VasiuICM Va3.Lie

variable {R : CommRingCat.{u}}

/-! ## 1. The quarantined candidate datum (round M-CRYS 6B, §5) -/

/-- **Quarantined, non-source-certified: a *candidate* dual abelian scheme for
`A`** (the round-6A `DualAbelianSchemeDatum`, renamed and moved).

It records an actual `AbelianSchemeCore (Spec R)` together with the one
expressible classical compatibility `dim A^∨ = dim A`, as an equality of the
ranks of the intrinsic Lie modules.

**What is deliberately not recorded**: that `dual` represents `Pic⁰_{A/S}`, with
its Poincaré biextension.  That is the *characterising* property of the dual
abelian scheme, and the pinned Mathlib cannot state it.  Consequently this datum
does not pin `A^∨` down at all — see `selfCandidateDatum` and
`dualAbelianSchemeCandidateExists`, both proved, which show that the datum is
satisfied by `A` itself for every abelian scheme `A`.

No source-facing declaration may depend on this structure. -/
structure DualAbelianSchemeCandidateDatum (A : AbelianSchemeCore (Spec R)) where
  /-- The candidate dual abelian scheme, an actual abelian scheme over the same
  base.  It is *not* certified to represent `Pic⁰_{A/S}`. -/
  dual : AbelianSchemeCore (Spec R)
  /-- The candidate has the same relative dimension as `A`; recorded as the
  equality of the ranks of the intrinsic Lie modules. -/
  lieRank_eq : Module.rank R (LieTangent R A.toCommGroupSchemeOver)
      = Module.rank R (LieTangent R dual.toCommGroupSchemeOver)

/-- Existence of a candidate dual datum.  Unlike the classical statement
"`Pic⁰_{A/S}` is representable", this is **not** a boundary: it is provable for
every `A` (see `dualAbelianSchemeCandidateExists`). -/
def DualAbelianSchemeCandidateExists (A : AbelianSchemeCore (Spec R)) : Prop :=
  Nonempty (DualAbelianSchemeCandidateDatum A)

/-! ## 2. Hostile test: the candidate datum carries no duality information
(round M-CRYS 6B, §9) -/

/-- **Hostile test (proved).**  Every abelian scheme is a candidate dual of
itself: the rank condition holds by `rfl`.  So a `DualAbelianSchemeCandidateDatum`
is compatible with `A^∨ = A`, whatever `A` is. -/
def selfCandidateDatum (A : AbelianSchemeCore (Spec R)) :
    DualAbelianSchemeCandidateDatum A :=
  { dual := A, lieRank_eq := rfl }

/-- **Hostile test (proved).**  *Any* abelian scheme over the same base whose Lie
module has the same rank as `Lie(A)` — related to `A` in no other way — is a
candidate dual of `A`.  Two such candidates are therefore available whenever two
same-rank abelian schemes are. -/
def candidateDatum_of_lieRank_eq (A B : AbelianSchemeCore (Spec R))
    (hrank : Module.rank R (LieTangent R A.toCommGroupSchemeOver)
      = Module.rank R (LieTangent R B.toCommGroupSchemeOver)) :
    DualAbelianSchemeCandidateDatum A :=
  { dual := B, lieRank_eq := hrank }

/-- **Hostile test (proved).**  The candidate-datum existence statement is
vacuous: it holds for every abelian scheme, with no input.  A genuine dual
abelian scheme is *not* obtained this way, which is exactly why the datum may
not appear on the source path. -/
theorem dualAbelianSchemeCandidateExists (A : AbelianSchemeCore (Spec R)) :
    DualAbelianSchemeCandidateExists A :=
  ⟨selfCandidateDatum A⟩

/-- The `ω` module of a *candidate* dual: `Lie(candidate)^∨`.  It is called
`candidateOmega`, not `ω_{A^∨}`, because the candidate is not certified to be
`A^∨`. -/
abbrev candidateOmega {A : AbelianSchemeCore (Spec R)}
    (D : DualAbelianSchemeCandidateDatum A) : Type u :=
  omegaTangent R D.dual.toCommGroupSchemeOver

/-- The round-6A clause "the kernel of `X` is the vector group of `ω_{A^∨}`",
retained here only as a property of a *candidate*.  It is not a hypothesis of
any source-facing declaration any more. -/
def HasCandidateVectorKernel {A : AbelianSchemeCore (Spec R)}
    (D : DualAbelianSchemeCandidateDatum A)
    (X : MessingVectorExtension A.toCommGroupSchemeOver) : Prop :=
  Nonempty (LieTangent R X.ker ≃ₗ[R] candidateOmega D)

/-- The round-6A existence predicate, kept for comparison only (it is *not* the
source-facing boundary any more).  It is strictly stronger than the intrinsic
boundary of round 6B, as `abelianUVEExists_of_candidateVersion` records. -/
def CandidateUniversalVectorExtensionExists (A : AbelianSchemeCore (Spec R))
    (D : DualAbelianSchemeCandidateDatum A) : Prop :=
  ∃ X : MessingVectorExtension A.toCommGroupSchemeOver,
    IsUniversalMessingVectorExtension X ∧ HasCandidateVectorKernel D X

/-- The quarantined round-6A existence predicate implies the intrinsic
round-6B one; the converse is not claimed, and the intrinsic statement is the
one on the source path. -/
theorem abelianUVEExists_of_candidateVersion {A : AbelianSchemeCore (Spec R)}
    {D : DualAbelianSchemeCandidateDatum A}
    (h : CandidateUniversalVectorExtensionExists A D) :
    AbelianSchemeUniversalVectorExtensionExists A :=
  ⟨h.choose, h.choose_spec.1⟩

/-! ## 3. The true kernel comparison, as a separate target (round M-CRYS 6B, §6)

The classical theorem is:

```text
if  A^∨  is the genuine dual abelian scheme of  A  (it represents Pic⁰_{A/S},
with the Poincaré biextension),  then   Lie(ker E(A))  ≅  ω_{A^∨} .
```

The premise is *not expressible* in the pinned Mathlib.  Rather than pretend a
candidate datum supplies it, the comparison is stated as a family indexed by an
abstract duality predicate

```text
isDual : AbelianSchemeCore (Spec R) → AbelianSchemeCore (Spec R) → Prop ,
```

whose **intended** meaning is "`Adual` represents `Pic⁰_{A/S}` with its Poincaré
biextension".  The project supplies **no** such predicate — that absent supplier
is precisely the missing classical input — and the family is asserted only for
the intended one.  Nothing in this file, and nothing in the source-facing layer,
constructs `E(A)` from `isDual`: the predicate is comparison-only. -/

section DualComparison

variable (isDual : AbelianSchemeCore (Spec R) → AbelianSchemeCore (Spec R) → Prop)

/-- **Target (comparison only): the universal kernel is `ω` of the genuine dual
abelian scheme.**

For the intended duality predicate `isDual` (representability of `Pic⁰_{A/S}` by
`Adual`, with the Poincaré biextension), the statement says

```text
Lie(ker E(A))  ≅  ω_{A^∨}  =  Lie(A^∨)^∨ ,
```

Mazur–Messing I.1.9.  The premise `isDual A Adual` is used essentially: for a
weak predicate the family is a different (and generally false) assertion, which
is exactly why no candidate datum may be substituted for it — see
`candidateRelation_forces_selfDual`.

This target is *not* used to construct `E(A)`, `ker E(A)`, `D_Messing(A)` or the
intrinsic dual Lie sequence; all of those are intrinsic in `A`. -/
def UniversalVectorKernelOmegaDualComparison (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A) : Prop :=
  ∀ Adual : AbelianSchemeCore (Spec R), isDual A Adual →
    Nonempty (universalVectorKernelModule A h
      ≃ₗ[R] omegaTangent R Adual.toCommGroupSchemeOver)

end DualComparison

/-- The relation "there is a candidate dual datum with this `dual`", i.e. the
round-6A notion of duality, spelled out as a relation on abelian schemes. -/
def IsCandidateDualRelation (A Adual : AbelianSchemeCore (Spec R)) : Prop :=
  Module.rank R (LieTangent R A.toCommGroupSchemeOver)
    = Module.rank R (LieTangent R Adual.toCommGroupSchemeOver)

/-- **Hostile test (proved): the candidate relation cannot serve as the duality
premise.**

If the comparison target held for the candidate relation
`IsCandidateDualRelation` (equal Lie ranks), then — taking `Adual = A`, which the
relation permits by reflexivity — it would force

```text
Lie(ker E(A))  ≅  ω_A ,
```

an assertion about `A` alone which has no classical justification (classically
the kernel is `ω_{A^∨}`, and `A ≇ A^∨` in general).  So substituting the
quarantined candidate notion for a genuine duality predicate degenerates the
comparison; the former architecture cannot be reintroduced through this door. -/
theorem candidateRelation_forces_selfDual (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (hcomp : UniversalVectorKernelOmegaDualComparison IsCandidateDualRelation A h) :
    Nonempty (universalVectorKernelModule A h
      ≃ₗ[R] omegaTangent R A.toCommGroupSchemeOver) :=
  hcomp A rfl

/-! ## 4. The Hodge sequence with the dual identified (comparison only)
(round M-CRYS 6B, §7) -/

/-- **The Hodge sequence with the terminal term identified with `Lie(A^∨)`**
(comparison only; proved from the intrinsic sequence plus the duality
comparison).

Inputs:

* the intrinsic dual Lie sequence of `E(A)`
  (`intrinsicDualLieSequence_of_abelianUVE`; over the local base its
  Lie-exactness and the projectivity of `Lie(A)` are theorems);
* the duality comparison `Lie(ker E(A)) ≅ ω_{Adual}` for a genuine dual
  `Adual` — i.e. the target of §3, applied to `Adual` with the duality premise
  `isDual A Adual` supplied by the caller;
* reflexivity of `Lie(Adual)` (automatic for finite locally free modules).

Conclusion: an actual short exact sequence of `R`-modules

```text
0 ⟶ ω_A ⟶ D_Messing(A) ⟶ Lie(A^∨) ⟶ 0 ,
```

the classical Hodge sequence.  It is *not* available without the duality
premise: without it the honest statement is the intrinsic one, whose terminal
term is `Lie(ker E(A))^∨`. -/
theorem hodgeSequence_of_dualComparison
    (isDual : AbelianSchemeCore (Spec R) → AbelianSchemeCore (Spec R) → Prop)
    (A : AbelianSchemeCore (Spec R))
    (h : AbelianSchemeUniversalVectorExtensionExists A)
    (Adual : AbelianSchemeCore (Spec R)) (hdual : isDual A Adual)
    (hcomp : UniversalVectorKernelOmegaDualComparison isDual A h)
    [Module.IsReflexive R (LieTangent R Adual.toCommGroupSchemeOver)]
    [IsLocalRing R] :
    ∃ (inj : omegaTangent R A.toCommGroupSchemeOver →ₗ[R] dMessingAbelianUVE A h)
      (pr : dMessingAbelianUVE A h →ₗ[R] LieTangent R Adual.toCommGroupSchemeOver),
      Function.Injective inj ∧ Function.Exact inj pr ∧ Function.Surjective pr := by
  obtain ⟨inj, pr, hinj, hex, hsurj⟩ := intrinsicDualLieSequence_of_abelianUVE A h
  obtain ⟨k⟩ := hcomp Adual hdual
  -- `Lie(ker E(A))^∨ ≅ (ω_{A^∨})^∨ ≅ Lie(A^∨)` by the comparison and reflexivity
  let e : Module.Dual R (universalVectorKernelModule A h)
      ≃ₗ[R] LieTangent R Adual.toCommGroupSchemeOver :=
    (Module.Dual.congr k).trans
      (Module.evalEquiv R (LieTangent R Adual.toCommGroupSchemeOver)).symm
  refine ⟨inj, (e : _ ≃ₗ[R] _).toLinearMap ∘ₗ pr, hinj, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      refine (hex x).mp ?_
      have hx' : e (pr x) = 0 := hx
      simpa using! (LinearEquiv.map_eq_zero_iff e).mp hx'
    · intro hx
      have := (hex x).mpr hx
      simp [this]
  · intro y
    obtain ⟨x, hx⟩ := hsurj (e.symm y)
    exact ⟨x, by simp [hx]⟩

end Quarantine
end Messing
end Dieudonne
end Va3

end
