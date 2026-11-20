import Mathlib

/-!
# A connected, locally integral noetherian affine scheme is integral

Informal source reference.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*).  The proof uses the step

  > "A connected component of a smooth special fibre over an algebraically
  > closed field is irreducible.  If the cover were ramified at its generic
  > point, the closed ramification locus would contain the whole component,
  > including the chosen point."

  The mathematical content of the first sentence is: a *connected* scheme all of
  whose local rings are domains (which holds for a smooth — hence regular —
  scheme over a field) and which is locally noetherian is *irreducible*, and, if
  reduced, integral.

This module proves the affine, ring-theoretic form of that statement, which is
absent from Mathlib:

* `VasiuICM.exists_minimalPrime_le_all_of_connected` — in a noetherian ring
  whose spectrum is connected, if each prime contains at most one minimal prime,
  then there is a *single* minimal prime contained in every prime;
* `VasiuICM.minimalPrime_eq_comap_bot_of_localization_isDomain` — if `A_r` is a
  domain, every minimal prime below `r` equals the kernel of `A → A_r`, so at
  most one minimal prime lies below `r`;
* `VasiuICM.isDomain_of_connected_of_forall_localization_isDomain` — a
  nontrivial noetherian ring with connected spectrum all of whose localizations
  at primes are domains is itself a domain;
* `VasiuICM.irreducibleSpace_of_connected_of_forall_localization_isDomain` — the
  corresponding irreducibility of the spectrum, which is the form used in §8.1.

The argument is the standard one: in a noetherian ring there are finitely many
minimal primes, their closed loci cover the spectrum, the local-domain
hypothesis makes these loci pairwise disjoint, hence each is clopen; and a
connected spectrum then has exactly one minimal prime.
-/

set_option synthInstance.maxHeartbeats 400000

open PrimeSpectrum

namespace VasiuICM

/-- **One minimal prime below every prime, on a connected spectrum.**

Informal source: the irreducibility step in the proof of `prop:tame-going-up`
(§8.1 of `Vasiu_integral_models_streamlined.tex`).

If `A` is a nontrivial noetherian ring whose prime spectrum is connected and if
no prime of `A` contains two distinct minimal primes, then there is a minimal
prime of `A` contained in *every* prime of `A`. -/
theorem exists_minimalPrime_le_all_of_connected
    (A : Type*) [CommRing A] [IsNoetherianRing A] [Nontrivial A]
    [ConnectedSpace (PrimeSpectrum A)]
    (huniq : ∀ p q : Ideal A, p ∈ minimalPrimes A → q ∈ minimalPrimes A →
      ∀ r : Ideal A, r.IsPrime → p ≤ r → q ≤ r → p = q) :
    ∃ p ∈ minimalPrimes A, ∀ r : Ideal A, r.IsPrime → p ≤ r := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨r0⟩ : Nonempty (PrimeSpectrum A) := inferInstance
  obtain ⟨p0, hp0, hp0le⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := r0.asIdeal) bot_le
  have hcompl : (zeroLocus (p0 : Set A))ᶜ =
      ⋃ q ∈ (minimalPrimes A \ {p0}), zeroLocus (q : Set A) := by
    ext x
    simp only [Set.mem_compl_iff, mem_zeroLocus, Set.mem_iUnion, Set.mem_diff,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨q, hq, hqle⟩ :=
        Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := x.asIdeal) bot_le
      exact ⟨q, ⟨hq, fun h => hx (h ▸ hqle)⟩, hqle⟩
    · rintro ⟨q, ⟨hq, hqne⟩, hqle⟩ hx
      exact hqne (huniq q p0 hq hp0 x.asIdeal x.isPrime hqle hx)
  have hclosed : IsClosed ((zeroLocus (p0 : Set A))ᶜ) := by
    rw [hcompl]
    exact (hfin.subset Set.diff_subset).isClosed_biUnion fun q _ => isClosed_zeroLocus _
  have hclopen : IsClopen (zeroLocus (p0 : Set A)) :=
    ⟨isClosed_zeroLocus _, by simpa using hclosed.isOpen_compl⟩
  have huniv : zeroLocus (p0 : Set A) = Set.univ := hclopen.eq_univ ⟨r0, hp0le⟩
  refine ⟨p0, hp0, fun r hr => ?_⟩
  have hmem : (⟨r, hr⟩ : PrimeSpectrum A) ∈ zeroLocus (p0 : Set A) := by
    rw [huniv]; exact Set.mem_univ _
  exact hmem

/-- **A local domain sees only one minimal prime.**

Informal source: the local-integrality input of the irreducibility step in the
proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`); for a smooth scheme over a field the
local rings are regular, hence domains.

If the localization `A_r` at a prime `r` is a domain, then every minimal prime
`q ≤ r` of `A` equals the kernel of `A → A_r`.  In particular two minimal primes
below `r` coincide. -/
theorem minimalPrime_eq_comap_bot_of_localization_isDomain
    {A : Type*} [CommRing A] (r : Ideal A) [r.IsPrime]
    [IsDomain (Localization.AtPrime r)]
    (q : Ideal A) (hq : q ∈ minimalPrimes A) (hqr : q ≤ r) :
    q = Ideal.comap (algebraMap A (Localization.AtPrime r)) ⊥ := by
  set P := Ideal.comap (algebraMap A (Localization.AtPrime r))
    (⊥ : Ideal (Localization.AtPrime r)) with hPdef
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hPle : P ≤ q := by
    intro x hx
    have hx0 : algebraMap A (Localization.AtPrime r) x = 0 := by
      simpa [hPdef, Ideal.mem_comap] using hx
    obtain ⟨s, hs⟩ :=
      (IsLocalization.map_eq_zero_iff r.primeCompl (Localization.AtPrime r) x).mp hx0
    have hsq : (s : A) ∉ q := fun h => s.2 (hqr h)
    rcases hq.1.1.mem_or_mem (show (s : A) * x ∈ q by rw [hs]; exact q.zero_mem) with h | h
    · exact absurd h hsq
    · exact h
  exact (hq.2 ⟨hP, bot_le⟩ hPle).antisymm hPle

/-- **A connected, locally integral noetherian ring is a domain.**

Informal source: the sentence "a connected component of a smooth special fibre
over an algebraically closed field is irreducible" in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`), in its
affine algebraic form.

If `A` is a nontrivial noetherian ring whose prime spectrum is connected and all
of whose localizations `A_p` at primes are domains, then `A` is a domain. -/
theorem isDomain_of_connected_of_forall_localization_isDomain
    (A : Type*) [CommRing A] [IsNoetherianRing A] [Nontrivial A]
    [ConnectedSpace (PrimeSpectrum A)]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsDomain (Localization.AtPrime p)) :
    IsDomain A := by
  classical
  -- local domains force `A` to be reduced
  haveI hred : IsReduced A := by
    refine isReduced_ofLocalizationMaximal A fun J hJ => ?_
    haveI : J.IsPrime := hJ.isPrime
    haveI := h J
    infer_instance
  -- there is a single minimal prime, contained in every prime
  obtain ⟨p0, hp0, hp0le⟩ :=
    exists_minimalPrime_le_all_of_connected A (fun p q hp hq r hr hpr hqr => by
      haveI : r.IsPrime := hr
      haveI := h r
      rw [minimalPrime_eq_comap_bot_of_localization_isDomain r p hp hpr,
        minimalPrime_eq_comap_bot_of_localization_isDomain r q hq hqr])
  have hp0prime : p0.IsPrime := hp0.1.1
  -- reducedness forces that minimal prime to be `⊥`
  have hbot : p0 = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hnil : x ∈ nilradical A := by
      rw [nilradical_eq_sInf]
      exact Submodule.mem_sInf.mpr fun J hJ => hp0le J hJ hx
    simpa using hnil
  subst hbot
  exact IsDomain.of_bot_isPrime A

/-- **A connected, locally integral noetherian affine scheme is irreducible.**

Informal source: the irreducibility step in the proof of `prop:tame-going-up`
(§8.1 of `Vasiu_integral_models_streamlined.tex`).  This is the topological form
actually used there: connectedness plus local integrality gives irreducibility,
so a ramification locus that is closed and proper cannot contain the whole
component. -/
theorem irreducibleSpace_of_connected_of_forall_localization_isDomain
    (A : Type*) [CommRing A] [IsNoetherianRing A] [Nontrivial A]
    [ConnectedSpace (PrimeSpectrum A)]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsDomain (Localization.AtPrime p)) :
    IrreducibleSpace (PrimeSpectrum A) := by
  haveI := isDomain_of_connected_of_forall_localization_isDomain A h
  infer_instance

end VasiuICM
