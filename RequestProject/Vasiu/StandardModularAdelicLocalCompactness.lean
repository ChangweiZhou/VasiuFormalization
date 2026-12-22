import RequestProject.Vasiu.StandardModularAdelicTopologicalGroup
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleCompactness
import RequestProject.Foundations.FiniteAdeleLocallyCompact

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-!
# [Va3, §2.1] local compactness for the two ambient finite-adelic groups

Informal source reference: `Va3_src/Va3_2003.tex`, §2.1 — the ambient group of
a Shimura pair is a **locally compact** totally disconnected topological group.

This module closes the last clause of [Va3, §2.1] at the modular production
index.  Nothing new about the geometry is needed: both ambient point groups are
already known here to be topological groups
(`toricIdeleGroup_isTopologicalGroup`, `fullAmbientGroup_isTopologicalGroup`)
and both carry an actual **compact open** integral level
(`multiplicativeFiniteAdeleIntegralSubgroup_isCompact` / `_isOpen`,
`toricTargetFiniteAdeleIntegralSubgroup_isCompact`,
`toricTargetFiniteAdelicLevel_isOpen`).  A topological group with one compact
open subgroup is locally compact, since every point has the compact
neighbourhood obtained by translating that subgroup.

* `locallyCompactSpace_of_isCompact_isOpen_nhds_one` — that elementary
  criterion;
* `rationalFiniteAdeleRing_locallyCompact` — `𝔸_f` itself is locally compact
  (`VasiuICM.locallyCompactSpace_finiteAdeleRing_rat`);
* `toricIdeleGroup_locallyCompact` — `𝔾ₘ(𝔸_f)`;
* `fullAmbientGroup_locallyCompact` — `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`.

Together with `StandardModularAdelicTopologicalGroup`'s two topological-group
and two total-disconnectedness theorems, every clause of [Va3, §2.1] is now a
theorem at this index, so the caller fields `Va3WiringInputs.hlc` and
`Va3CorrectedHeckeCore.hlcFull` are removed rather than replaced.
-/

namespace VasiuICM

namespace StandardModularAdelicTopologicalGroup

open StandardModularVa3ComponentAction StandardModularVa3FullHecke

open scoped Pointwise

/-- **A topological group with a compact open neighbourhood of `1` is locally
compact** ([Va3, §2.1] is applied in this form to the two ambient groups: their
integral levels are compact open subgroups). -/
theorem locallyCompactSpace_of_isCompact_isOpen_nhds_one {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {K : Set G} (hK1 : (1 : G) ∈ K)
    (hc : IsCompact K) (ho : IsOpen K) : LocallyCompactSpace G := by
  haveI : WeaklyLocallyCompactSpace G :=
    ⟨fun x => ⟨x • K, hc.smul x, (ho.smul x).mem_nhds (by
      simpa using! Set.smul_mem_smul_set (a := x) hK1)⟩⟩
  infer_instance

/-- **The finite adele ring of `ℚ` is locally compact.**  This is the ported
FLT donor conclusion `VasiuICM.locallyCompactSpace_finiteAdeleRing_rat`. -/
theorem rationalFiniteAdeleRing_locallyCompact :
    LocallyCompactSpace RationalFiniteAdeleRing :=
  locallyCompactSpace_finiteAdeleRing_rat

/-- **[Va3, §2.1] for the toric idele group `𝔾ₘ(𝔸_f)`, local-compactness
half**: the integral idele subgroup is a compact open subgroup of it. -/
theorem toricIdeleGroup_locallyCompact :
    @LocallyCompactSpace ToricIdeleGroup multiplicativeFiniteAdelePointTopology := by
  letI : TopologicalSpace ToricIdeleGroup := multiplicativeFiniteAdelePointTopology
  haveI := toricIdeleGroup_isTopologicalGroup
  exact locallyCompactSpace_of_isCompact_isOpen_nhds_one
    (K := (multiplicativeFiniteAdeleIntegralSubgroup : Set ToricIdeleGroup))
    (one_mem _) multiplicativeFiniteAdeleIntegralSubgroup_isCompact
    multiplicativeFiniteAdeleIntegralSubgroup_isOpen

/-- **[Va3, §2.1] for the full ambient group `G₂(𝔸_f) = (GL₂ × 𝔾ₘ)(𝔸_f)`,
local-compactness half**: its integral level is a compact open subgroup. -/
theorem fullAmbientGroup_locallyCompact :
    @LocallyCompactSpace FullAmbientGroup toricTargetFiniteAdelePointTopology := by
  letI : TopologicalSpace FullAmbientGroup := toricTargetFiniteAdelePointTopology
  haveI := fullAmbientGroup_isTopologicalGroup
  exact locallyCompactSpace_of_isCompact_isOpen_nhds_one
    (K := (toricTargetFiniteAdeleIntegralSubgroup : Set FullAmbientGroup))
    (one_mem _) toricTargetFiniteAdeleIntegralSubgroup_isCompact
    toricTargetFiniteAdelicLevel_isOpen

end StandardModularAdelicTopologicalGroup

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularAdelicTopologicalGroup.rationalFiniteAdeleRing_locallyCompact
#print axioms VasiuICM.StandardModularAdelicTopologicalGroup.toricIdeleGroup_locallyCompact
#print axioms VasiuICM.StandardModularAdelicTopologicalGroup.fullAmbientGroup_locallyCompact
