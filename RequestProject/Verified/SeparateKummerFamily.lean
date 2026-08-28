import RequestProject.Foundations.NoetherianTopology
import RequestProject.Verified.LocalGoingUp

/-!
# A dense family of *separately supplied* local Kummer algebras (protocol §2)

This file keeps the previous pointwise result, but **renamed** to reflect its
actual content (protocol §2): it concerns a family of local Kummer algebras
`R[Z]/(Z^ℓ − u(y)·π^{a(y)})` that are **separately supplied at every point `y`**
of an abstract space `Y`, *not* the localizations of one global finite cover.

It should therefore **not** be read as a finite-cover theorem.  The genuine
finite-cover statement — over one fixed extension `A → B`, with the Kummer algebra
tied to the actual localization `B_𝔮` by an explicit algebra equivalence — is
`RequestProject.Verified.etaleAtPrime_of_localKummerPresentation`.

The result combines:

* the abstract Noetherian density-versus-component contradiction
  (`Foundations.good_of_dense_goodLocus`, over the topological proxy
  `Foundations.PureBadLocusTopologicalData`), and
* the verified local going-up theorem `local_kummer_going_up` (generic lift ⇒
  exponent zero ⇒ the local Kummer algebra is finite étale).
-/

open TopologicalSpace Set Polynomial

namespace VasiuICM.Verified

/-- **A dense family of separately-supplied local Kummer algebras is everywhere
finite étale** (protocol §2, renamed).

At each point `y` of a Noetherian space `Y`, a *separately supplied* tame Kummer
algebra `R[Z]/(Z^ℓ − uu(y)·π^{aa(y)})` over a DVR `R` is given (there is **no**
global cover `B` and **no** map to any localization of one).  "Good at `y`" means
this local algebra is finite étale.  Given

* structured abstract purity for the resulting bad locus (`hclosed`, `purity`),
  packaged as the topological proxy `Foundations.PureBadLocusTopologicalData`, and
* a subset `U`, dense in `Y`, at whose points the generic point of the Kummer
  equation lifts over `Frac(R)`,

every point is good, i.e. every one of the separately supplied Kummer algebras is
finite étale.

This is a topological-proxy statement about a *family* of unrelated Kummer
algebras.  It is **not** a theorem about the localizations of a single finite
cover; for that, see `etaleAtPrime_of_localKummerPresentation`. -/
theorem good_everywhere_of_dense_separate_kummer_lifts
    {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y]
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) {ℓ : ℕ} (hℓpos : 0 < ℓ) (hℓunit : IsUnit (ℓ : R))
    (uu : Y → R) (aa : Y → ℕ)
    (hu : ∀ y, IsUnit (uu y)) (ha : ∀ y, aa y < ℓ)
    (hclosed : IsClosed
      {y | ¬ Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (uu y * π ^ (aa y))))})
    (purity :
      {y | ¬ Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (uu y * π ^ (aa y))))}.Nonempty →
        ∃ D ∈ irreducibleComponents Y,
          D ⊆ {y | ¬ Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (uu y * π ^ (aa y))))})
    {U : Set Y} (hU : Dense U)
    (hlift : ∀ y ∈ U, ∃ b : FractionRing R,
      b ^ ℓ = algebraMap R (FractionRing R) (uu y) *
        algebraMap R (FractionRing R) π ^ (aa y)) :
    ∀ y, Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (uu y * π ^ (aa y)))) := by
  set P : Foundations.PureBadLocusTopologicalData Y :=
    { Good := fun y => Algebra.Etale R (AdjoinRoot (X ^ ℓ - C (uu y * π ^ (aa y))))
      isClosed_badLocus := hclosed
      component_of_badLocus := purity }
  refine Foundations.good_of_dense_goodLocus P hU ?_
  intro y hy
  obtain ⟨b, hb⟩ := hlift y hy
  exact local_kummer_going_up hπ (hu y) hℓpos (ha y) hℓunit ⟨b, hb⟩

end VasiuICM.Verified
