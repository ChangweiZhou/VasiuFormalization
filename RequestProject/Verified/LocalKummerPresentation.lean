import RequestProject.Verified.AffineEtaleLocus
import RequestProject.Verified.LocalGoingUp

/-!
# Local Kummer presentation of a localization of `B`, and étaleness at the prime
(protocol §6, §7, deliverables 6, 7)

This file introduces the **structured local Kummer presentation** of a
localization of *one fixed* finite algebra `B` over `A`, and proves the required
geometric integration:

> a local Kummer presentation of `B_𝔮` over `A_𝔭` + a generic lift over
> `Frac(A_𝔭)` ⟹ `A → B` is étale at `𝔮`.

Crucially, unlike the previous *pointwise* theorem
(`good_everywhere_of_dense_separate_kummer_lifts`, which attached an unrelated
Kummer algebra to every point of an abstract space), the Kummer algebra here is
tied by an explicit `A_𝔭`-algebra equivalence to the actual localization
`B_𝔮 = Localization.AtPrime 𝔮` of the fixed cover `B`.

## What is defined and proved here (no `sorry`, no new axioms)

* `LocalKummerPresentation A B q` — structured data: the local ring `A_𝔭` is a
  discrete valuation ring, with uniformizer `π`, tame Kummer unit `u`, degree `ℓ`
  (a unit, the tame hypothesis), exponent `a < ℓ`, and an `A_𝔭`-algebra
  equivalence `coverIso : B_𝔮 ≃ₐ[A_𝔭] A_𝔭[Z]/(Z^ℓ − u·π^a)` relating the
  localization of `B` to the Kummer algebra (protocol §6).
* `etaleAtPrime_of_localKummerPresentation` — from such a presentation plus a
  generic lift `b ∈ Frac(A_𝔭)` of the Kummer equation, `A → B` is étale at `𝔮`
  (protocol §7, deliverable 7).  The proof (i) runs the verified local going-up
  theorem `local_kummer_going_up` (generic lift ⇒ exponent zero ⇒ the Kummer
  algebra is finite étale over `A_𝔭`), then (ii) transports étaleness across
  `coverIso` via `etaleAtPrime_of_equiv`.  It **visibly uses** the equivalence
  connecting `B_𝔮` to the Kummer algebra.
-/

open Polynomial

namespace VasiuICM.Verified

variable (A B : Type*) [CommRing A] [CommRing B] [Algebra A B]

/-- **Local Kummer presentation of `B_𝔮` over `A_𝔭`** (protocol §6, deliverable 6).

For a prime `𝔮 ⊆ B` with contraction `𝔭 = 𝔮 ∩ A`, this packages the datum that
the localized cover `A_𝔭 → B_𝔮` is, up to `A_𝔭`-algebra isomorphism, a tame
Kummer algebra:

* `A_𝔭 = Localization.AtPrime 𝔭` is a **discrete valuation ring** (`instDVR`,
  `instDomain`);
* `π` is a uniformizer, `u` a unit, `ℓ > 0` the (tame) degree with `ℓ` a unit
  in `A_𝔭`, and `a < ℓ` the Kummer exponent;
* `coverIso` is an `A_𝔭`-algebra equivalence between the *actual localization*
  `B_𝔮` and the Kummer algebra `A_𝔭[Z]/(Z^ℓ − u·π^a)`.

The equivalence relates the Kummer algebra to the localization of the fixed
global algebra `B`, as required by protocol §6 — there is no unrelated Kummer
algebra. -/
structure LocalKummerPresentation (q : Ideal B) [q.IsPrime] where
  /-- The local ring `A_𝔭` is an integral domain. -/
  instDomain : IsDomain (Localization.AtPrime (q.comap (algebraMap A B)))
  /-- The local ring `A_𝔭` is a discrete valuation ring. -/
  instDVR : IsDiscreteValuationRing (Localization.AtPrime (q.comap (algebraMap A B)))
  /-- A uniformizer of `A_𝔭`. -/
  π : Localization.AtPrime (q.comap (algebraMap A B))
  /-- `π` is irreducible (a uniformizer). -/
  hπ : Irreducible π
  /-- The tame Kummer unit. -/
  u : Localization.AtPrime (q.comap (algebraMap A B))
  /-- `u` is a unit. -/
  hu : IsUnit u
  /-- The degree of the Kummer cover. -/
  ℓ : ℕ
  /-- `ℓ > 0`. -/
  hℓpos : 0 < ℓ
  /-- The Kummer exponent. -/
  a : ℕ
  /-- The Kummer normalization `a < ℓ`. -/
  halt : a < ℓ
  /-- **Tame hypothesis:** `ℓ` is a unit in `A_𝔭` (the algebraic form of
  `ℓ ≠ p`). -/
  hℓunit : IsUnit (ℓ : Localization.AtPrime (q.comap (algebraMap A B)))
  /-- The `A_𝔭`-algebra equivalence relating the *localization* `B_𝔮` of the
  fixed cover `B` to the Kummer algebra `A_𝔭[Z]/(Z^ℓ − u·π^a)`. -/
  coverIso : letI := locAlg A B q
    (Localization.AtPrime q) ≃ₐ[Localization.AtPrime (q.comap (algebraMap A B))]
      AdjoinRoot (X ^ ℓ - C (u * π ^ a))

variable {A B}

/-- **Local Kummer presentation + generic lift ⇒ étale at the prime** (protocol
§7, deliverable 7).

Given a `LocalKummerPresentation` of `B_𝔮` over `A_𝔭` and a generic lift — a root
`b ∈ Frac(A_𝔭)` of the local Kummer equation `b^ℓ = u·π^a` — the finite algebra
`A → B` is étale at `𝔮`.

Proof steps (protocol §7):
1. the verified `local_kummer_going_up` turns the generic lift into the
   exponent-zero conclusion and shows the Kummer algebra
   `A_𝔭[Z]/(Z^ℓ − u·π^a)` is finite étale over `A_𝔭`;
2. `etaleAtPrime_of_equiv` transports étaleness across the presentation's
   `A_𝔭`-algebra equivalence `coverIso : B_𝔮 ≃ₐ[A_𝔭] A_𝔭[Z]/(Z^ℓ − u·π^a)`;
3. hence `A_𝔭 → B_𝔮` is étale, i.e. `EtaleAtPrime A B 𝔮`.

The equivalence connecting the localization `B_𝔮` to the Kummer algebra is used
visibly in step 2. -/
theorem etaleAtPrime_of_localKummerPresentation
    {q : Ideal B} [q.IsPrime]
    (h : LocalKummerPresentation A B q)
    (hLift : ∃ b : FractionRing (Localization.AtPrime (q.comap (algebraMap A B))),
      b ^ h.ℓ = algebraMap _ _ h.u * algebraMap _ _ h.π ^ h.a) :
    EtaleAtPrime A B q := by
  haveI := h.instDomain
  haveI := h.instDVR
  haveI : Algebra.Etale (Localization.AtPrime (q.comap (algebraMap A B)))
      (AdjoinRoot (X ^ h.ℓ - C (h.u * h.π ^ h.a))) :=
    local_kummer_going_up h.hπ h.hu h.hℓpos h.halt h.hℓunit hLift
  exact etaleAtPrime_of_equiv q _ h.coverIso

end VasiuICM.Verified
