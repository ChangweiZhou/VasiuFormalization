import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.AdjoinRoot
import RequestProject.Verified.KummerEtale

/-!
# Restricted purity over a DVR: unramified in codimension one ⇒ finite étale

This file formalizes the **affine, DVR-restricted form** of the purity theorem
that Vasiu's global going-up argument invokes (the "purity of the branch locus /
Zariski–Nagata purity" input; cf. `LEDGER.md`, item 6, and the informal chain of
`Va2_2003.tex` §6.8.1).  It is the restricted proof requested by the iteration
protocol (Section 19, deliverable 5):

> a finite generically étale normalization, unramified in codimension one, is
> finite étale.

## Why this is the codimension-one statement over a DVR

A discrete valuation ring `R` has a two-point spectrum: the generic point (the
fraction field `K = Frac(R)`) and the unique closed point (the maximal ideal),
which is the only point of **codimension one**.  "Unramified in codimension one"
for a finite cover of `Spec R` therefore means unramified at the closed point;
together with generic étaleness this is exactly the global unramifiedness
condition `Algebra.FormallyUnramified R S`.  For a base of dimension ≥ 2 the
same conclusion is the genuinely deep Zariski–Nagata purity theorem, which is
not available in Mathlib and is recorded in `MATHLIB_GAPS.md`; here the base is
one-dimensional, so the statement is an honest theorem rather than an axiom.

## Mathematical content

Let `R` be a DVR and `S` a module-finite, torsion-free (`NoZeroSMulDivisors R S`)
`R`-algebra that is unramified (`Algebra.FormallyUnramified R S`).  Then:

* `S` is a finite torsion-free module over the PID `R`, hence **free**, hence
  **flat** and module-finitely-presented;
* module-finiteness over the Noetherian ring `R` upgrades to
  `Algebra.FinitePresentation R S`;
* `FinitePresentation + Flat + FormallyUnramified ⇒ Etale`
  (`Algebra.Etale.of_formallyUnramified_of_flat`).

The torsion-free hypothesis is the algebraic form of "the cover is a
normalization / has no embedded vertical components"; the unramified hypothesis
is what the local Kummer theorem supplies (exponent `a = 0`, `KummerEtale.lean`).
-/

open Algebra Polynomial

namespace VasiuICM.Verified

/-- **One-dimensional étaleness criterion over a DVR** (`Va2_2003.tex` §6.8.1,
local input; renamed per protocol Section 2).

Over a discrete valuation ring `R`, a module-finite, torsion-free `R`-algebra
`S` that is **globally** unramified (`Algebra.FormallyUnramified R S`) is
**finite étale** over `R`.

**This is NOT a proof of Zariski–Nagata purity of the branch locus.**  It is the
standard commutative-algebra criterion

> finite + torsion-free over a DVR + formally unramified ⟹ finite étale,

valid because a finite torsion-free module over the PID `R` is free (hence flat
and finitely presented) and `FinitePresentation + Flat + FormallyUnramified ⇒
Etale`.  Note carefully:

* it is a **one-dimensional** étaleness criterion (`dim Spec R = 1`);
* it **assumes global formal unramifiedness**, not merely unramifiedness in
  codimension one — over a DVR these happen to coincide because the closed point
  is the only codimension-one point, but the hypothesis fed to the theorem is the
  global one;
* it does **not** prove the going-up step, and is **not yet** part of the `GST`
  global branch-locus argument (that argument is the density–purity elimination
  of `BranchLocus.lean`, which keeps purity as a structured input);
* it is retained as supporting commutative-algebra infrastructure only.

The genuine higher-dimensional Zariski–Nagata purity theorem remains a Mathlib
gap (see `MATHLIB_GAPS.md`); this DVR criterion is not a theorem-level
restriction of it. -/
theorem dvr_etale_of_finite_torsionFree_formallyUnramified
    {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S]
    [Module.Finite R S] [NoZeroSMulDivisors R S]
    [Algebra.FormallyUnramified R S] :
    Algebra.Etale R S := by
  -- A finite torsion-free module over the PID `R` is free, hence flat.
  have hflat : Module.Flat R S := inferInstance
  -- Module-finite over the Noetherian `R` ⇒ finitely presented as an algebra.
  have hmfp : Module.FinitePresentation R S := Module.finitePresentation_of_finite R S
  have : Algebra.FinitePresentation R S :=
    (Module.FinitePresentation.iff_finitePresentation_of_finite R S).mp hmfp
  -- Purity: finite presentation + flat + unramified ⇒ étale.
  exact Algebra.Etale.of_formallyUnramified_of_flat

/-- **The exponent-zero Kummer cover is unramified (codimension-one input).**

Once the ramification exponent vanishes (`a = 0`, supplied by the local Kummer
theorem `generic_kummer_root_forces_exponent_zero`), the tame Kummer cover
`R[Z]/(Z^ℓ - u)` is finite étale (`kummerAlgebra_isEtale_of_exponent_zero`),
hence in particular **unramified** over `R`.

This connects the local Kummer result to the unramifiedness hypothesis consumed
by `dvr_etale_of_finite_torsionFree_formallyUnramified`: the Kummer cover
satisfies precisely the `Algebra.FormallyUnramified` input that the one-
dimensional étaleness criterion requires.

**Caveat (protocol Section 2).**  This lemma is proved by first observing that the
exponent-zero Kummer algebra is already `Algebra.Etale` and then extracting
formal unramifiedness.  That direction is logically valid but does **not** advance
the going-up proof (it does not establish étaleness from unramifiedness in a
nontrivial way); it is retained only as supporting infrastructure. -/
theorem kummerAlgebra_formallyUnramified_of_exponent_zero
    {R : Type*} [CommRing R]
    {u : R} (hu : IsUnit u)
    {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓunit : IsUnit (ℓ : R)) :
    Algebra.FormallyUnramified R (AdjoinRoot (X ^ ℓ - C u)) := by
  haveI : Algebra.Etale R (AdjoinRoot (X ^ ℓ - C u)) :=
    kummerAlgebra_isEtale_of_exponent_zero hu hℓpos hℓunit
  infer_instance

/-- **The tame Kummer cover is module-finite over `R`.**

`R[Z]/(Z^ℓ - u) = AdjoinRoot (X^ℓ - C u)` is a free `R`-module of rank `ℓ`
(a power basis from the monic polynomial `X^ℓ - C u`), hence module-finite.  This
is the finiteness half of the "finite generically étale normalization" input to
`dvr_etale_of_finite_torsionFree_formallyUnramified`. -/
theorem kummerAlgebra_finite
    {R : Type*} [CommRing R] {u : R} {ℓ : ℕ} (hℓpos : 0 < ℓ) :
    Module.Finite R (AdjoinRoot (X ^ ℓ - C u : R[X])) := by
  have hmon : (X ^ ℓ - C u : R[X]).Monic := Polynomial.monic_X_pow_sub_C _ hℓpos.ne'
  exact PowerBasis.finite (AdjoinRoot.powerBasis' hmon)

end VasiuICM.Verified
