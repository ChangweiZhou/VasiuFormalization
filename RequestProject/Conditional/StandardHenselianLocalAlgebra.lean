import RequestProject.Reuse.PrimeHeightCompat
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Height

/-!
# Standard external local-algebra packages (new-prompt §5, §10, §20)

The GST / Vasiu quadratic-stage argument works over the **completed** (hence
strictly henselian) local base `R = W(k)[[x_1,…,x_d]]`, `k = \overline{k(v)}`
(see `GST_LOCAL_BASE_AUDIT.md`).  Two *standard* commutative-algebra facts about
such a base are not available off the shelf in Mathlib in the exact shape needed
here.  Following the external-package discipline (new-prompt §20), they are
isolated as explicit interfaces carrying **only** standard local-algebra content.

They must **not** assert any of the Vasiu-specific deductions (the split/full
stabilizer dichotomy, the order-two generic-fibre construction, horizontal parity,
the sectioned quadratic contradiction, the local finite `2`-group conclusion, or
the GST finite-level conclusion); those are proved elsewhere in the development.

## References
* Finite algebra over a henselian local ring ⇒ finite product of local rings:
  Raynaud, *Anneaux locaux henséliens*, LNM 169, Ch. I; or
  EGA IV, 18.5–18.8; Stacks Project, Tag 04GG / 04GE (idempotent lifting).
* Finite étale algebra over a strictly henselian local ring ⇒ trivial
  (`≅` a finite product of copies of the base; for a *local* factor, `≅` the
  base): SGA 1, Exp. I / VIII; Stacks Project, Tag 04GK / 0BSK.
-/

namespace VasiuICM.Conditional

open scoped Pointwise

universe u v

/-- **Standard package (new-prompt §5): decomposition of a finite algebra over a
henselian local ring into local factors.**

For a henselian local ring `R` and a module-finite `R`-algebra `C`, `C` is a
finite product of local finite `R`-algebras.  This is the idempotent-lifting
structure theorem; it is a *standard external* fact (Stacks Tag 04GG).

The interface carries only that decomposition.  It does **not** assert anything
about a group action, a selected factor, étaleness, or ramification.

The base ring is now **required to be henselian** (new-prompt §2, issue 1): the
decomposition into local factors is exactly the henselian idempotent-lifting
structure theorem, so the henselian hypothesis belongs in the type.  The index
set carries a usable `Fintype` instance (new-prompt §2) rather than a bare
`Finite` field. -/
structure HenselianFiniteAlgebraDecomposition
    (R C : Type*) [CommRing R] [IsLocalRing R] [HenselianLocalRing R]
    [CommRing C] [Algebra R C] where
  /-- `C` is module-finite over `R`. -/
  finite : Module.Finite R C
  /-- The (finite) index set of local factors. -/
  Index : Type
  /-- A usable `Fintype` instance on the index set (new-prompt §2). -/
  indexFintype : Fintype Index
  /-- Decidable equality on the index set (needed to talk about factor
  idempotents `Pi.single`). -/
  indexDecEq : DecidableEq Index
  /-- The local factors. -/
  Factor : Index → Type*
  /-- Each factor is a commutative ring. -/
  factor_commRing : ∀ j, CommRing (Factor j)
  /-- Each factor is an `R`-algebra. -/
  factor_algebra : ∀ j, letI := factor_commRing j; Algebra R (Factor j)
  /-- Each factor is a local ring. -/
  factor_local : ∀ j, letI := factor_commRing j; IsLocalRing (Factor j)
  /-- Each factor is module-finite over `R`. -/
  factor_finite : ∀ j, letI := factor_commRing j; letI := factor_algebra j;
    Module.Finite R (Factor j)
  /-- `C` is `R`-algebra isomorphic to the product of the local factors. -/
  decomposition : letI := fun j => factor_commRing j; letI := fun j => factor_algebra j;
    C ≃ₐ[R] (∀ j, Factor j)

/-- **Standard package (new-prompt §10): triviality of a finite étale local
algebra over a strictly henselian local ring.**

Over a strictly henselian local ring `R` (henselian with separably closed residue
field), every finite étale *local* `R`-algebra `S` is `R`-algebra isomorphic to
`R`.  This is a *standard external* fact (Stacks Tag 04GK / 0BSK).

The interface asserts only this triviality implication with all hypotheses
explicit.  It says nothing about the next quadratic stage or the `2`-group tower. -/
structure StrictHenselianEtaleLocalTrivialityPackage
    (R : Type u) [CommRing R] [IsLocalRing R] where
  /-- `R` is henselian. -/
  henselian : HenselianLocalRing R
  /-- The residue field of `R` is separably closed (strict henselianity). -/
  residue_sepClosed : IsSepClosed (IsLocalRing.ResidueField R)
  /-- The triviality conclusion: a finite étale local `R`-algebra is isomorphic to `R`. -/
  triviality : ∀ (S : Type v) [CommRing S] [Algebra R S] [IsLocalRing S]
    [Module.Finite R S] [Algebra.Etale R S], Nonempty (S ≃ₐ[R] R)

/-- **Standard package: height-one localizations of the regular / UFD source are
DVRs** (new-prompt §12, §20).

For the regular local (UFD) source ring `R = W(k)[[x_1,…,x_d]]` and a height-one
prime `r`, the localization `R_r` is a discrete valuation ring.  This is the
standard "regular local of dimension one ⇒ DVR" / "localization of a UFD at a
height-one prime is a DVR" fact (Stacks Tag 0BCH / 0AUW). -/
structure HeightOneLocalizationDVRPackage
    (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] where
  /-- For every height-one prime, the localization at it is a DVR. -/
  isDVR : ∀ (P : Ideal R) [P.IsPrime], P.primeHeight = (1 : ℕ∞) →
    IsDiscreteValuationRing (Localization.AtPrime P)

end VasiuICM.Conditional
