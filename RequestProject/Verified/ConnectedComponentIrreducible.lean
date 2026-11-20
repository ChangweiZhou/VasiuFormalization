import RequestProject.Verified.ConnectedLocallyDomainIsDomain
import RequestProject.Vasiu.ConnectedDomainStalks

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

/-! The topological, affine and scheme layers (`isIrreducible_union_of_isOpen`
through `irreducibleSpace_of_connected_of_stalk_isDomain`) live in
`RequestProject.Vasiu.ConnectedDomainStalks`. -/

/-! ### Scheme layer -/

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
