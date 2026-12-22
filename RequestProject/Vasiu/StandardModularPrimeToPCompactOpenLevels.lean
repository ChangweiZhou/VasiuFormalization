import RequestProject.Vasiu.StandardModularHeckePrimeToPModel
import RequestProject.Vasiu.StandardModularAdelicLocalCompactness
import RequestProject.Foundations.FiniteAdeleTotallyDisconnected

/-!
# The actual compact open prime-to-`p` levels of the modular production

Informal source references.

* `Va3_src/Va3_2003.tex`, §2.1: the ambient group of a Shimura pair is a
  **locally compact totally disconnected topological group**; here it is the
  prime-to-`p` point group `G^ad(𝔸_f^p)` of the modular adjoint group
  (`StandardModularHeckePrimeToPModel.primeToPGroup`).
* `Va3_src/Va3_2003.tex`, 3.2.3 2): the finite-level quotients `𝓜/H^p` are
  indexed by the **compact open** subgroups `H^p` of that group, below a base
  level `H₀`.

## What this module supplies (K-CERT, Part A rows "internally constructed")

`StandardModularHeckePrimeToPModel.ModularPrimeToPICM` has three instance
fields ([Va3, §2.1]) and three level fields (`baseLevel`, `levelThree`,
`fineLevel`) which, until now, every caller had to choose.  All six are closed
here by **actual modular data**:

* `primeToPGroup_isTopologicalGroup`, `primeToPGroup_locallyCompact`,
  `primeToPGroup_totallyDisconnected` — [Va3, §2.1] for `G^ad(𝔸_f^p)`, from
  `AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology`,
  the compact open principal level below, and total disconnectedness of the
  away-from-`p` adele ring (`rationalAwayFromPAdeleRing_totallyDisconnected`,
  proved here exactly as `totallyDisconnectedSpace_finiteAdeleRing` is);
* `modularPrimeToPPrincipalLevel p hp c` — the actual principal prime-to-`p`
  level `K(N)^p ⊂ G^ad(𝔸_f^p)` of the actual level index
  `c : ModularPrincipalLevelIndex p`, as a
  `FiniteLevel.CompactOpenSubgroup (primeToPGroup p hp)`.  Its underlying
  subgroup is literally the existing
  `standardModularAdjointPrimeToPAwayFromPLevel`, so no finite-level system is
  duplicated;
* `modularPrimeToPPrincipalLevel_antitone` — `K(M)^p ⊆ K(N)^p` whenever
  `N ∣ M`, the actual inclusion of actual principal levels which the
  production's `fineLevel_le`/`levelThree_le` clauses need.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularPrimeToPCompactOpenLevels

open FiniteLevel StandardModularHeckePrimeToPModel

/-! ## 1. [Va3, §2.1] for the away-from-`p` adele ring -/

/-- **The away-from-`p` adele ring of `ℚ` is totally disconnected**
([Va3, §2.1] for the coefficient ring of the prime-to-`p` point group).

The proof is the one used for the full finite adele ring in
`totallyDisconnectedSpace_finiteAdeleRing`: the restricted product injects
continuously into the product of the adic completions, and each adic completion
is totally disconnected because its topology is a valuation topology. -/
theorem rationalAwayFromPAdeleRing_totallyDisconnected (p : ℕ) (hp : p.Prime) :
    TotallyDisconnectedSpace (RationalAwayFromPAdeleRing p hp) := by
  haveI : ∀ v : RationalAwayFromPPlaces p,
      TotallyDisconnectedSpace (IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v.1) :=
    fun v => totallyDisconnectedSpace_adicCompletion ℤ ℚ v.1
  refine totallyDisconnectedSpace_of_continuous_injective
    (Y := ∀ v : RationalAwayFromPPlaces p,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v.1)
    (f := fun x => (x : ∀ v : RationalAwayFromPPlaces p,
      IsDedekindDomain.HeightOneSpectrum.adicCompletion ℚ v.1))
    RestrictedProduct.continuous_coe ?_
  intro x y hxy
  exact rationalAwayFromPAdeleRing_ext (congrFun hxy)

/-! ## 2. [Va3, §2.1] for the prime-to-`p` point group `G^ad(𝔸_f^p)` -/

/-- **[Va3, §2.1], topological-group clause for `G^ad(𝔸_f^p)`**: the
coordinate-evaluation topology of `StandardModularHeckePrimeToPModel` makes the
prime-to-`p` point group a topological group.  This is the instance field
`ModularPrimeToPICM.topGroup`, here as a theorem. -/
theorem primeToPGroup_isTopologicalGroup (p : ℕ) (hp : p.Prime) :
    IsTopologicalGroup (primeToPGroup p hp) :=
  AffineGroupHopf.Points.isTopologicalGroup_evaluationTopology
    ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp)

/-- **[Va3, §2.1], total-disconnectedness clause for `G^ad(𝔸_f^p)`**: it is a
subspace of a product of copies of the away-from-`p` adele ring.  This is the
instance field `ModularPrimeToPICM.totallyDisconnected`, here as a theorem. -/
theorem primeToPGroup_totallyDisconnected (p : ℕ) (hp : p.Prime) :
    TotallyDisconnectedSpace (primeToPGroup p hp) := by
  haveI := rationalAwayFromPAdeleRing_totallyDisconnected p hp
  exact AffineGroupHopf.Points.totallyDisconnectedSpace_evaluationTopology
    ModularCurveShimura.adjointGroup (RationalAwayFromPAdeleRing p hp)

/-! ## 3. The actual principal prime-to-`p` levels `K(N)^p` -/

/-- **The actual principal prime-to-`p` level `K(N)^p` of `G^ad(𝔸_f^p)`**, as a
compact open subgroup in the sense of [Va3, 3.2.3 2)].

Its underlying subgroup is the existing
`standardModularAdjointPrimeToPAwayFromPLevel p hp c`, and its compactness and
openness are the existing theorem
`standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen`; nothing is
re-proved and no new level system is introduced. -/
def modularPrimeToPPrincipalLevel (p : ℕ) (hp : p.Prime)
    (c : ModularPrincipalLevelIndex p) : CompactOpenSubgroup (primeToPGroup p hp) where
  toSubgroup := (standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup
  isCompact' := (standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen p hp c).1
  isOpen' := (standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen p hp c).2

@[simp] theorem modularPrimeToPPrincipalLevel_toSubgroup (p : ℕ) (hp : p.Prime)
    (c : ModularPrincipalLevelIndex p) :
    (modularPrimeToPPrincipalLevel p hp c).toSubgroup =
      (standardModularAdjointPrimeToPAwayFromPLevel p hp c).subgroup := rfl

/-- **[Va3, §2.1], local-compactness clause for `G^ad(𝔸_f^p)`**: the actual
principal level `K(3)^p` is an actual compact open subgroup of it, and a
topological group with a compact open subgroup is locally compact.  This is the
instance field `ModularPrimeToPICM.locallyCompact`, here as a theorem. -/
theorem primeToPGroup_locallyCompact (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    LocallyCompactSpace (primeToPGroup p hp) := by
  haveI := primeToPGroup_isTopologicalGroup p hp
  exact StandardModularAdelicTopologicalGroup.locallyCompactSpace_of_isCompact_isOpen_nhds_one
    (K := ((modularPrimeToPPrincipalLevel p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)).toSubgroup : Set (primeToPGroup p hp)))
    (one_mem _)
    (modularPrimeToPPrincipalLevel p hp (ModularPrincipalLevelIndex.three p hp five_le_p)).isCompact'
    (modularPrimeToPPrincipalLevel p hp (ModularPrincipalLevelIndex.three p hp five_le_p)).isOpen'

/-! ## 4. Monotonicity of the principal levels in the level index -/

/-- An away-from-`p` integral multiple of `M` is an integral multiple of every
divisor `N` of `M`. -/
theorem awayFromPIntegralMultiple_of_dvd {p : ℕ} {hp : p.Prime} {N M : ℕ} (hNM : N ∣ M)
    {x : RationalAwayFromPAdeleRing p hp} (hx : awayFromPIntegralMultiple p hp M x) :
    awayFromPIntegralMultiple p hp N x := by
  obtain ⟨k, rfl⟩ := hNM
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨(k : RationalAwayFromPAdeleRing p hp) * a, ?_, by push_cast; ring⟩
  have hk : (k : RationalAwayFromPAdeleRing p hp) ∈ rationalAwayFromPIntegralSet p hp := by
    have : ((k : ℕ) • (1 : RationalAwayFromPAdeleRing p hp)) ∈
        RationalAwayFromPIntegralSet.addSubgroup p hp :=
      AddSubgroup.nsmul_mem _ (RationalAwayFromPIntegralSet.one_mem) k
    simpa using! this
  exact RationalAwayFromPIntegralSet.mul_mem hk ha

/-- **The principal prime-to-`p` levels are antitone in the level index**:
`K(M)^p ⊆ K(N)^p` whenever `N ∣ M`.  This is the actual inclusion of actual
compact open levels used by the production's `levelThree_le` and `fineLevel_le`
clauses. -/
theorem modularPrimeToPPrincipalLevel_antitone (p : ℕ) (hp : p.Prime)
    {c d : ModularPrincipalLevelIndex p} (hcd : c.1 ∣ d.1) :
    (modularPrimeToPPrincipalLevel p hp d).toSubgroup ≤
      (modularPrimeToPPrincipalLevel p hp c).toSubgroup := by
  intro g hg
  simp only [modularPrimeToPPrincipalLevel_toSubgroup,
    standardModularAdjointPrimeToPAwayFromPLevel, Subgroup.mem_comap] at hg ⊢
  obtain ⟨hint, hcong⟩ := hg
  refine ⟨hint, fun i j => awayFromPIntegralMultiple_of_dvd hcd (hcong i j)⟩

end StandardModularPrimeToPCompactOpenLevels
end VasiuICM
