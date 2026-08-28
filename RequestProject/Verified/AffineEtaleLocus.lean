import Mathlib.RingTheory.Etale.Locus

/-!
# Étaleness of a finite algebra at a prime, via the localized ring map (protocol §4, §5)

This file replaces the previous *topological proxy* — an arbitrary predicate
`EtaleAt : Y → Prop` on an arbitrary space — by a **concrete algebraic** notion of
étaleness at a prime of one fixed ring extension `A → B`.

## What is defined and proved here (no `sorry`, no new axioms)

* `VasiuICM.Verified.locAlg` — the induced algebra structure
  `A_𝔭 → B_𝔮` (`𝔭 = 𝔮 ∩ A`) coming from `Localization.localRingHom`; this is the
  localized ring map that the étaleness notion must involve (protocol §4).
* `VasiuICM.Verified.StrongEtaleLocalRingMap A B q` — the historical,
  over-strong condition `Algebra.Etale A_𝔭 B_𝔮`.
* `VasiuICM.Verified.EtaleAtPrime A B q` — the correct scheme-theoretic notion,
  defined as Mathlib's `Algebra.IsEtaleAt A q`.
* `VasiuICM.Verified.nonEtaleLocus A B` — the non-étale locus
  `{𝔮 ∈ Spec B : ¬ Algebra.IsEtaleAt A 𝔮}`, defined *from* `EtaleAtPrime`
  (protocol §5).  There is no `branch_eq` field: the locus **is** this formula.
* `notMem_nonEtaleLocus_iff` — `𝔮 ∉ nonEtaleLocus A B ↔ EtaleAtPrime A B 𝔮`,
  by definition (protocol §5).
* `etaleAtPrime_of_equiv` — étaleness at a prime is transported along an
  `A_𝔭`-algebra equivalence `B_𝔮 ≃ₐ E` (protocol §5, deliverable 5): if `E` is
  étale over `A_𝔭` and `B_𝔮 ≃ₐ[A_𝔭] E`, then `EtaleAtPrime A B 𝔮`.
* `mem_etaleLocus_iff_etaleAtPrime` identifies the corrected predicate with
  membership in Mathlib's étale locus; `etale_of_forall_etaleAtPrime` is the
  resulting local-to-global theorem under finite presentation.

If Mathlib provides openness of the étale locus for finitely presented morphisms
(`Algebra.isOpen_etaleLocus`), that openness is available for
`nonEtaleLocus` as its complement; see `notMem_nonEtaleLocus_iff`.
-/

open Polynomial

namespace VasiuICM.Verified

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- **The localized ring map `A_𝔭 → B_𝔮` as an algebra structure** (protocol §4).

For a prime `𝔮 ⊆ B` with contraction `𝔭 = 𝔮 ∩ A = 𝔮.comap (algebraMap A B)`,
`Localization.localRingHom` produces the ring homomorphism between the local
rings `A_𝔭 → B_𝔮`.  This is exactly the localized ring map that the notion of
"étale at `𝔮`" must refer to. -/
noncomputable abbrev locAlg (q : Ideal B) [q.IsPrime] :
    Algebra (Localization.AtPrime (q.comap (algebraMap A B))) (Localization.AtPrime q) :=
  (Localization.localRingHom (q.comap (algebraMap A B)) q (algebraMap A B) rfl).toAlgebra

/-- **Strong local-ring étaleness at `𝔮` (historical notion).**
This asks the local-ring map `A_𝔭 → B_𝔮` itself to be `Algebra.Etale`, hence
finitely presented.  It implies, but is not equivalent in general to, the usual
scheme-theoretic pointwise notion. -/
noncomputable def StrongEtaleLocalRingMap (q : Ideal B) [q.IsPrime] : Prop :=
  letI := locAlg A B q
  Algebra.Etale (Localization.AtPrime (q.comap (algebraMap A B))) (Localization.AtPrime q)

/-- **`A → B` is étale at the prime `𝔮`** (protocol §4), in Mathlib's
scheme-theoretic sense `Algebra.IsEtaleAt A 𝔮`. -/
noncomputable def EtaleAtPrime (q : Ideal B) [q.IsPrime] : Prop :=
  Algebra.IsEtaleAt A q

/-- **The non-étale locus of `A → B`** (protocol §5).

The set of primes `𝔮 ∈ Spec B` at which `A → B` is *not* étale, defined directly
by the formula `{𝔮 : ¬ EtaleAtPrime A B 𝔮}`.  There is deliberately no
`branch_eq` field packaged in a structure: the non-étale locus *is* this set. -/
def nonEtaleLocus : Set (PrimeSpectrum B) :=
  {q | ¬ EtaleAtPrime A B q.asIdeal}

variable {A B}

/-- **Basic equivalence** (protocol §5): a prime is outside the non-étale locus
iff `A → B` is étale there.  True by definition of `nonEtaleLocus`. -/
@[simp]
theorem notMem_nonEtaleLocus_iff (q : PrimeSpectrum B) :
    q ∉ nonEtaleLocus A B ↔ EtaleAtPrime A B q.asIdeal := by
  simp [nonEtaleLocus]

/-- **Membership in Mathlib's étale locus is the corrected pointwise notion.** -/
@[simp] theorem mem_etaleLocus_iff_etaleAtPrime (q : PrimeSpectrum B) :
    q ∈ Algebra.etaleLocus A B ↔ EtaleAtPrime A B q.asIdeal := by
  simp [EtaleAtPrime, Algebra.mem_etaleLocus_iff]

/-- **Formal étaleness of the local-ring map implies pointwise étaleness.**
This is the correct bridge used by the completed branch: after installing the
scalar tower `A → A_p → B_q`, localization is formally étale and formal
étaleness composes. -/
theorem etaleAtPrime_of_formallyEtale_localRing (q : Ideal B) [q.IsPrime]
    (h : letI := locAlg A B q
      Algebra.FormallyEtale
        (Localization.AtPrime (q.comap (algebraMap A B)))
        (Localization.AtPrime q)) : EtaleAtPrime A B q := by
  letI := locAlg A B q
  haveI : IsScalarTower A (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    show algebraMap B _ (algebraMap A B x) = _
    rw [← Localization.localRingHom_to_map (q.comap (algebraMap A B)) q (algebraMap A B) rfl x]
    rfl
  haveI : Algebra.FormallyEtale A (Localization.AtPrime (q.comap (algebraMap A B))) :=
    Algebra.FormallyEtale.of_isLocalization (q.comap (algebraMap A B)).primeCompl
  exact Algebra.FormallyEtale.comp A (Localization.AtPrime (q.comap (algebraMap A B)))
    (Localization.AtPrime q)

/-- **The historical strong local-ring condition implies pointwise étaleness.** -/
theorem etaleAtPrime_of_strongLocalRingEtale (q : Ideal B) [q.IsPrime]
    (h : StrongEtaleLocalRingMap A B q) : EtaleAtPrime A B q := by
  letI := locAlg A B q
  haveI : IsScalarTower A (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    show algebraMap B _ (algebraMap A B x) = _
    rw [← Localization.localRingHom_to_map (q.comap (algebraMap A B)) q (algebraMap A B) rfl x]
    rfl
  have h1 : Algebra.FormallyEtale (Localization.AtPrime (q.comap (algebraMap A B)))
      (Localization.AtPrime q) := h.formallyEtale
  haveI : Algebra.FormallyEtale A (Localization.AtPrime (q.comap (algebraMap A B))) :=
    Algebra.FormallyEtale.of_isLocalization (q.comap (algebraMap A B)).primeCompl
  exact Algebra.FormallyEtale.comp A (Localization.AtPrime (q.comap (algebraMap A B)))
    (Localization.AtPrime q)

/-- **Étaleness at a prime transports along an `A_𝔭`-algebra equivalence**
(protocol §5, deliverable 5).

If `E` is an `A_𝔭`-algebra that is étale over `A_𝔭`, and there is an
`A_𝔭`-algebra equivalence `B_𝔮 ≃ₐ[A_𝔭] E` (with `B_𝔮` carrying the localized-map
algebra structure `locAlg`), then `A → B` is étale at `𝔮`. -/
theorem etaleAtPrime_of_equiv
    (q : Ideal B) [q.IsPrime]
    (E : Type*) [CommRing E]
    [Algebra (Localization.AtPrime (q.comap (algebraMap A B))) E]
    [Algebra.Etale (Localization.AtPrime (q.comap (algebraMap A B))) E]
    (e : letI := locAlg A B q
      (Localization.AtPrime q) ≃ₐ[Localization.AtPrime (q.comap (algebraMap A B))] E) :
    EtaleAtPrime A B q := by
  apply etaleAtPrime_of_strongLocalRingEtale q
  letI := locAlg A B q
  exact Algebra.Etale.of_equiv e.symm

/-- **`EtaleAtPrime` implies Mathlib's `Algebra.IsEtaleAt`** (protocol §12, step 8).

This is now immediate because `EtaleAtPrime` is defined to be Mathlib's
`Algebra.IsEtaleAt`.  The theorem is retained as a compatibility bridge. -/
theorem isEtaleAt_of_etaleAtPrime (q : Ideal B) [q.IsPrime] (h : EtaleAtPrime A B q) :
    Algebra.IsEtaleAt A q := by
  exact h

/-- **Local-to-global étaleness for a finite algebra** (protocol §12, step 8).

A finitely presented `A`-algebra `B` that is étale at **every** prime of `B`
(`EtaleAtPrime A B 𝔮` for all `𝔮`) is `Algebra.Etale A B`.

Proof: étaleness at every prime makes the Mathlib étale locus the whole
spectrum (`Algebra.etaleLocus_eq_univ_iff`), giving `FormallyEtale A B`; combined
with finite presentation this is `Algebra.Etale A B`.  This is the genuine
local-to-global step, not an assumed input. -/
theorem etale_of_forall_etaleAtPrime [Algebra.FinitePresentation A B]
    (h : ∀ (q : Ideal B) [q.IsPrime], EtaleAtPrime A B q) :
    Algebra.Etale A B := by
  have huniv : Algebra.etaleLocus A B = Set.univ := by
    ext p
    simp only [Set.mem_univ, iff_true, Algebra.mem_etaleLocus_iff]
    exact isEtaleAt_of_etaleAtPrime p.asIdeal (h p.asIdeal)
  exact ⟨(Algebra.etaleLocus_eq_univ_iff).mp huniv, inferInstance⟩

end VasiuICM.Verified
