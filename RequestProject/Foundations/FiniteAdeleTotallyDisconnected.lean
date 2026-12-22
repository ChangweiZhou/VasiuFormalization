import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.Topology.Algebra.Nonarchimedean.TotallyDisconnected
import Mathlib.Topology.Algebra.Valued.ValuationTopology
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# The finite adele ring is totally disconnected

Informal source reference: `Va3_src/Va3_2003.tex`, §2.1, where the ambient
finite-adelic group is a locally compact **totally disconnected** topological
group.

Pinned Mathlib has no `TotallyDisconnectedSpace` instance for
`IsDedekindDomain.FiniteAdeleRing`, nor for the adic completions it is built
from.  Both are proved here:

* `nonarchimedeanAddGroup_of_valued` — a ring with a valuation topology is a
  nonarchimedean additive group, since the valuation balls are open additive
  subgroups and form a neighbourhood basis of `0`;
* `totallyDisconnectedSpace_of_valued` — hence, being Hausdorff, it is totally
  separated and so totally disconnected;
* `totallyDisconnectedSpace_of_continuous_injective` — a space admitting a
  continuous injection into a totally disconnected space is totally
  disconnected (no embedding hypothesis is needed: connected components map to
  singletons);
* `totallyDisconnectedSpace_finiteAdeleRing` — the finite adele ring of a
  Dedekind domain injects continuously into the product of the adic
  completions, so it is totally disconnected.
-/

namespace VasiuICM

open IsDedekindDomain

set_option synthInstance.maxHeartbeats 1000000

/-- **A continuous injection into a totally disconnected space forces total
disconnectedness.**  The image of a connected component is a singleton, and the
map is injective. -/
theorem totallyDisconnectedSpace_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TotallyDisconnectedSpace Y] {f : X → Y} (hf : Continuous f)
    (hinj : Function.Injective f) : TotallyDisconnectedSpace X := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro x
  have h := hf.image_connectedComponent_eq_singleton x
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_connectedComponent, fun y hy => ?_⟩
  refine hinj ?_
  have hmem := Set.mem_image_of_mem f hy
  rw [h] at hmem
  simpa using! hmem

/-- **A valuation topology is nonarchimedean**: every neighbourhood of `0`
contains an open additive subgroup, namely a valuation ball. -/
theorem nonarchimedeanAddGroup_of_valued (R : Type*) (Γ : Type*) [Ring R]
    [LinearOrderedCommGroupWithZero Γ] [Valued R Γ] : NonarchimedeanAddGroup R := by
  constructor
  intro U hU
  obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero R Γ).mem_iff.1 hU
  have hmem :
      ((Valuation.ltAddSubgroup (Valued.v (R := R)).restrict γ : AddSubgroup R) : Set R) ∈ nhds (0 : R) :=
    (Valued.hasBasis_nhds_zero R Γ).mem_of_mem (i := γ) trivial
  exact ⟨⟨Valuation.ltAddSubgroup (Valued.v (R := R)).restrict γ, AddSubgroup.isOpen_of_mem_nhds _ hmem⟩, hγ⟩

/-- **A Hausdorff ring with a valuation topology is totally disconnected**: it
is a nonarchimedean additive group, hence totally separated. -/
theorem totallyDisconnectedSpace_of_valued (R : Type*) (Γ : Type*) [Ring R]
    [LinearOrderedCommGroupWithZero Γ] [Valued R Γ] [T2Space R] :
    TotallyDisconnectedSpace R := by
  haveI := nonarchimedeanAddGroup_of_valued R Γ
  infer_instance

variable (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The adic completion of a Dedekind domain's fraction field at a height-one
prime is totally disconnected. -/
theorem totallyDisconnectedSpace_adicCompletion (v : HeightOneSpectrum R) :
    TotallyDisconnectedSpace (HeightOneSpectrum.adicCompletion K v) :=
  totallyDisconnectedSpace_of_valued (HeightOneSpectrum.adicCompletion K v)
    (WithZero (Multiplicative ℤ))

/-- **The finite adele ring is totally disconnected** ([Va3, §2.1] for the
ambient coefficient ring): it injects continuously into the product of the adic
completions, each of which is totally disconnected. -/
theorem totallyDisconnectedSpace_finiteAdeleRing :
    TotallyDisconnectedSpace (FiniteAdeleRing R K) := by
  haveI : ∀ v : HeightOneSpectrum R,
      TotallyDisconnectedSpace (HeightOneSpectrum.adicCompletion K v) :=
    totallyDisconnectedSpace_adicCompletion R K
  exact totallyDisconnectedSpace_of_continuous_injective
    (Y := ∀ v : HeightOneSpectrum R, HeightOneSpectrum.adicCompletion K v)
    (f := DFunLike.coe) RestrictedProduct.continuous_coe DFunLike.coe_injective

end VasiuICM
