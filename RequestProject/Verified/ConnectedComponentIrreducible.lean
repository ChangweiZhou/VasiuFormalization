import RequestProject.Verified.ConnectedLocallyDomainIsDomain

/-!
# A connected component of a locally integral scheme is irreducible

Informal source reference.

* `Vasiu_integral_models_streamlined.tex`, §8.1, proof of Proposition
  `prop:tame-going-up` (*Tame going-up criterion*).  The proof uses the step

  > "A connected component of a smooth special fibre over an algebraically
  > closed field is irreducible.  If the cover were ramified at its generic
  > point, the closed ramification locus would contain the whole component,
  > including the chosen point."

  Its mathematical content is: for a scheme all of whose local rings are
  domains (which holds for a smooth, hence regular, scheme over a field), each
  *connected* component is *irreducible*.

The affine, ring-theoretic form of this statement is proved in
`RequestProject/Verified/ConnectedLocallyDomainIsDomain.lean`.  The present
module upgrades it to the scheme-theoretic statement actually used in §8.1, in
three layers:

* purely topological — `VasiuICM.isIrreducible_union_of_isOpen`,
  `VasiuICM.isOpen_irreducibleComponent_of_locallyIrreducible`,
  `VasiuICM.connectedComponent_eq_irreducibleComponent_of_locallyIrreducible`,
  `VasiuICM.isIrreducible_connectedComponent_of_locallyIrreducible` and
  `VasiuICM.irreducibleSpace_of_connected_of_locallyIrreducible`: a space in
  which every point has an irreducible open neighbourhood has open irreducible
  components, so its connected components are irreducible;
* affine — `VasiuICM.exists_isOpen_isIrreducible_mem_primeSpectrum`: on the
  spectrum of a noetherian ring all of whose localizations at primes are
  domains, every point has an irreducible open neighbourhood, namely the
  (clopen) closed subset cut out by the unique minimal prime below it;
* scheme-theoretic — `VasiuICM.exists_isOpen_isIrreducible_nbhd_of_stalk_isDomain`,
  `VasiuICM.isIrreducible_connectedComponent_of_stalk_isDomain` and
  `VasiuICM.irreducibleSpace_of_connected_of_stalk_isDomain`: on a locally
  noetherian scheme whose local rings are domains, every connected component is
  irreducible, and a connected such scheme is irreducible.
-/

universe u

open AlgebraicGeometry CategoryTheory PrimeSpectrum

noncomputable section

namespace VasiuICM

/-! ### Topological layer -/

/-- **The union of an irreducible set and a meeting irreducible open set is
irreducible.**

Informal source: the step of the proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`) which enlarges an irreducible piece of
a component by an irreducible open neighbourhood.

Note that openness of `U` is essential: the union of the two coordinate axes is
not irreducible. -/
theorem isIrreducible_union_of_isOpen {X : Type*} [TopologicalSpace X] {Z U : Set X}
    (hZ : IsIrreducible Z) (hU : IsIrreducible U) (hUo : IsOpen U) (h : (Z ∩ U).Nonempty) :
    IsIrreducible (Z ∪ U) := by
  refine ⟨hZ.1.mono Set.subset_union_left, ?_⟩
  intro W₁ W₂ hW₁ hW₂ h₁ h₂
  have key : ∀ W : Set X, IsOpen W → ((Z ∪ U) ∩ W).Nonempty → (U ∩ W).Nonempty := by
    intro W hW hWm
    obtain ⟨z, hz, hzW⟩ := hWm
    rcases hz with hzZ | hzU
    · obtain ⟨y, hyZ, hyW, hyU⟩ := hZ.2 W U hW hUo ⟨z, hzZ, hzW⟩ h
      exact ⟨y, hyU, hyW⟩
    · exact ⟨z, hzU, hzW⟩
  obtain ⟨y, hy, hyW⟩ := hU.2 W₁ W₂ hW₁ hW₂ (key W₁ hW₁ h₁) (key W₂ hW₂ h₂)
  exact ⟨y, Or.inr hy, hyW⟩

/-- **Irreducible components of a locally irreducible space are open.**

Informal source: the irreducibility step in the proof of `prop:tame-going-up`
(§8.1 of `Vasiu_integral_models_streamlined.tex`); for a smooth scheme over a
field the local rings are domains, which is exactly what produces the
irreducible open neighbourhoods assumed here. -/
theorem isOpen_irreducibleComponent_of_locallyIrreducible {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) (x : X) :
    IsOpen (irreducibleComponent x) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨U, hUo, hyU, hUirr⟩ := h y
  refine ⟨U, ?_, hUo, hyU⟩
  have hun : IsIrreducible (irreducibleComponent x ∪ U) :=
    isIrreducible_union_of_isOpen isIrreducible_irreducibleComponent hUirr hUo ⟨y, hy, hyU⟩
  have heq := eq_irreducibleComponent (x := x) hun.2 Set.subset_union_left
  exact heq ▸ Set.subset_union_right

/-- **In a locally irreducible space, connected components and irreducible
components coincide.**

Informal source: the sentence "a connected component of a smooth special fibre
over an algebraically closed field is irreducible" in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`). -/
theorem connectedComponent_eq_irreducibleComponent_of_locallyIrreducible {X : Type*}
    [TopologicalSpace X] (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) (x : X) :
    connectedComponent x = irreducibleComponent x := by
  have hopen : IsOpen (irreducibleComponent x) :=
    isOpen_irreducibleComponent_of_locallyIrreducible h x
  have hclopen : IsClopen (irreducibleComponent x) := ⟨isClosed_irreducibleComponent, hopen⟩
  refine Set.Subset.antisymm ?_ ?_
  · exact hclopen.connectedComponent_subset mem_irreducibleComponent
  · exact isIrreducible_irreducibleComponent.isConnected.isPreconnected.subset_connectedComponent
      mem_irreducibleComponent

/-- **A connected component of a locally irreducible space is irreducible.**

Informal source: literally the sentence "a connected component of a smooth
special fibre over an algebraically closed field is irreducible" in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`). -/
theorem isIrreducible_connectedComponent_of_locallyIrreducible {X : Type*} [TopologicalSpace X]
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) (x : X) :
    IsIrreducible (connectedComponent x) := by
  rw [connectedComponent_eq_irreducibleComponent_of_locallyIrreducible h x]
  exact isIrreducible_irreducibleComponent

/-- **A connected, locally irreducible space is irreducible.**

Informal source: the same step of §8.1 of
`Vasiu_integral_models_streamlined.tex`, applied to a space which is already
connected. -/
theorem irreducibleSpace_of_connected_of_locallyIrreducible {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U) :
    IrreducibleSpace X := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  have huniv : irreducibleComponent x₀ = Set.univ := by
    rw [← connectedComponent_eq_irreducibleComponent_of_locallyIrreducible h x₀]
    exact PreconnectedSpace.connectedComponent_eq_univ x₀
  exact { toNonempty := ⟨x₀⟩
          isPreirreducible_univ := huniv ▸ isIrreducible_irreducibleComponent.2 }

/-! ### Affine layer -/

/-- **On the spectrum of a noetherian locally integral ring every point has an
irreducible open neighbourhood.**

Informal source: the affine form of the local input to the irreducibility step
in the proof of `prop:tame-going-up` (§8.1 of
`Vasiu_integral_models_streamlined.tex`).

The neighbourhood is `V(q)` for the unique minimal prime `q` below the given
point: the local-domain hypothesis makes the closed loci of the (finitely many)
minimal primes pairwise disjoint, so each of them is clopen, and `V(q)` is
irreducible because `q` is prime. -/
theorem exists_isOpen_isIrreducible_mem_primeSpectrum
    (A : Type*) [CommRing A] [IsNoetherianRing A]
    (h : ∀ (p : Ideal A) [p.IsPrime], IsDomain (Localization.AtPrime p))
    (r : PrimeSpectrum A) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧ r ∈ U ∧ IsIrreducible U := by
  classical
  have hfin : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
  obtain ⟨q, hq, hqle⟩ :=
    Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := r.asIdeal) bot_le
  have huniq : ∀ p p' : Ideal A, p ∈ minimalPrimes A → p' ∈ minimalPrimes A →
      ∀ s : Ideal A, s.IsPrime → p ≤ s → p' ≤ s → p = p' := by
    intro p p' hp hp' s hs hps hp's
    haveI : s.IsPrime := hs
    haveI := h s
    rw [minimalPrime_eq_comap_bot_of_localization_isDomain s p hp hps,
      minimalPrime_eq_comap_bot_of_localization_isDomain s p' hp' hp's]
  have hcompl : (zeroLocus (q : Set A))ᶜ =
      ⋃ q' ∈ (minimalPrimes A \ {q}), zeroLocus (q' : Set A) := by
    ext x
    simp only [Set.mem_compl_iff, mem_zeroLocus, Set.mem_iUnion, Set.mem_diff,
      Set.mem_singleton_iff, exists_prop]
    constructor
    · intro hx
      obtain ⟨q', hq', hq'le⟩ :=
        Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal A)) (J := x.asIdeal) bot_le
      exact ⟨q', ⟨hq', fun hh => hx (hh ▸ hq'le)⟩, hq'le⟩
    · rintro ⟨q', ⟨hq', hq'ne⟩, hq'le⟩ hx
      exact hq'ne (huniq q' q hq' hq x.asIdeal x.isPrime hq'le hx)
  have hclosed : IsClosed ((zeroLocus (q : Set A))ᶜ) := by
    rw [hcompl]
    exact (hfin.subset Set.diff_subset).isClosed_biUnion fun q' _ => isClosed_zeroLocus _
  refine ⟨zeroLocus (q : Set A), by simpa using hclosed.isOpen_compl, hqle, ?_⟩
  exact (isIrreducible_zeroLocus_iff_of_radical q hq.1.1.isRadical).mpr hq.1.1

/-! ### Scheme layer -/

/-- **On a locally noetherian scheme with integral local rings every point has an
irreducible open neighbourhood.**

Informal source: the local input to the irreducibility step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`); for a
smooth scheme over a field the local rings are regular, hence domains.

The proof chooses an affine chart `Spec R ⟶ X` around the point, transports the
domain hypothesis on stalks to the localizations of `R`, applies the affine
statement `exists_isOpen_isIrreducible_mem_primeSpectrum`, and pushes the
resulting neighbourhood forward along the open immersion. -/
theorem exists_isOpen_isIrreducible_nbhd_of_stalk_isDomain (X : Scheme.{u})
    [IsLocallyNoetherian X] (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsIrreducible U := by
  obtain ⟨R, f, hf, hxr, -⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (X := X) (x := x) (U := ⊤) trivial
  haveI := hf
  haveI : IsNoetherianRing R := by
    have h1 : IsAffineOpen (f ''ᵁ ⊤) := by
      have hrange : f ''ᵁ (⊤ : (Spec R).Opens) = f.opensRange := by simp
      rw [hrange]
      exact isAffineOpen_opensRange f
    have h2 : IsNoetherianRing Γ(X, f ''ᵁ ⊤) :=
      IsLocallyNoetherian.component_noetherian ⟨f ''ᵁ ⊤, h1⟩
    exact isNoetherianRing_of_ringEquiv _
      ((f.appIso ⊤).trans (Scheme.ΓSpecIso R)).commRingCatIsoToRingEquiv
  have hloc : ∀ (p : Ideal R) [p.IsPrime], IsDomain (Localization.AtPrime p) := by
    intro p hp
    let P : PrimeSpectrum R := ⟨p, hp⟩
    haveI := h (f.base P)
    have e : X.presheaf.stalk (f.base P) ≅ CommRingCat.of (Localization.AtPrime p) :=
      (asIso (f.stalkMap P)).trans (Spec.stalkIso R P)
    exact MulEquiv.isDomain (X.presheaf.stalk (f.base P))
      e.commRingCatIsoToRingEquiv.symm.toMulEquiv
  obtain ⟨P, hP⟩ := hxr
  obtain ⟨V, hVo, hPV, hVirr⟩ := exists_isOpen_isIrreducible_mem_primeSpectrum R hloc P
  exact ⟨f.base '' V, f.isOpenMap V hVo, ⟨P, hPV, hP⟩,
    hVirr.image _ f.base.hom.continuous.continuousOn⟩

/-- **A connected component of a locally noetherian scheme with integral local
rings is irreducible.**

Informal source: the sentence "a connected component of a smooth special fibre
over an algebraically closed field is irreducible" in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).  A
smooth scheme over a field is regular, so all its local rings are domains, which
is the hypothesis used here. -/
theorem isIrreducible_connectedComponent_of_stalk_isDomain (X : Scheme.{u})
    [IsLocallyNoetherian X] (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    IsIrreducible (connectedComponent x) :=
  isIrreducible_connectedComponent_of_locallyIrreducible
    (exists_isOpen_isIrreducible_nbhd_of_stalk_isDomain X h) x

/-- **A connected, locally noetherian scheme with integral local rings is
irreducible.**

Informal source: the same step of §8.1 of
`Vasiu_integral_models_streamlined.tex`, in the form applying to a component
already known to be connected; this is the scheme-theoretic counterpart of the
affine statement
`irreducibleSpace_of_connected_of_forall_localization_isDomain`. -/
theorem irreducibleSpace_of_connected_of_stalk_isDomain (X : Scheme.{u})
    [IsLocallyNoetherian X] [ConnectedSpace X] (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) :
    IrreducibleSpace X :=
  irreducibleSpace_of_connected_of_locallyIrreducible
    (exists_isOpen_isIrreducible_nbhd_of_stalk_isDomain X h)

/-- **A closed locus containing the generic point of a component contains the
whole component.**

Informal source: the second half of the step of the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`):

> "If the cover were ramified at its generic point, the closed ramification
> locus would contain the whole component, including the chosen point."

Formally: on a locally noetherian scheme whose local rings are domains, every
connected component `C` has a generic point `ξ` — the component is irreducible
and closed, and schemes are sober — and every closed subset containing `ξ`
contains all of `C`, in particular the chosen point `x`. -/
theorem exists_genericPoint_connectedComponent_of_stalk_isDomain (X : Scheme.{u})
    [IsLocallyNoetherian X] (h : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ ξ : X, closure {ξ} = connectedComponent x ∧
      ∀ Z : Set X, IsClosed Z → ξ ∈ Z → connectedComponent x ⊆ Z := by
  have hirr : IsIrreducible (connectedComponent x) :=
    isIrreducible_connectedComponent_of_stalk_isDomain X h x
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hirr isClosed_connectedComponent
  refine ⟨ξ, hξ, fun Z hZ hmem => ?_⟩
  rw [← hξ]
  exact hZ.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hmem)

end VasiuICM

end
