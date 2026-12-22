import RequestProject.Vasiu.RationalAwayIntegralArrayNeighborhood
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness

/-! Neighborhoods at the actual represented identity contain integral inverse
pairs whose BOTH matrices are congruent to the identity modulo one prime-to-p
integer. This is derived from the native evaluation topology. -/
-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000
-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Filter IsDedekindDomain
open scoped Topology
namespace VasiuICM.GeneralLinearTwoAwayFromPCompactness
variable (p : ℕ) (hp : p.Prime)
local instance (v : RationalAwayFromPPlaces p) : ContinuousAdd (v.val.adicCompletionIntegers ℚ) :=
  ⟨((continuous_subtype_val.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
local instance : TopologicalSpace
    (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)) :=
  generalLinearTwoAwayFromPPointTopology

def identityInversePair : InversePairs (ell := p) :=
  ⟨(1,1),by
    change (1 : IntegralMatrix (ell := p))*1=1 ∧ (1 : IntegralMatrix (ell := p))*1=1
    exact ⟨one_mul _,one_mul _⟩⟩

theorem identityInversePair_point : inversePairPoint (hell := hp) (identityInversePair p) = 1 := by
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  rw [map_one]
  change (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ)
    ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm
      (inversePairMatrixUnit (hell := hp) (identityInversePair p))) = 1
  rw [MulEquiv.apply_symm_apply]
  apply Units.ext
  ext i j
  simp [inversePairMatrixUnit,identityInversePair,Matrix.one_apply]

def inversePairArray (x : (Fin 2 × Fin 2 × Fin 2) → RationalAwayFromPIntegralProduct p) :
    IntegralMatrix (ell := p) × IntegralMatrix (ell := p) :=
  (fun i j => x (0,i,j) + if i=j then 1 else 0,
   fun i j => x (1,i,j) + if i=j then 1 else 0)

theorem inversePairArray_continuous : Continuous (inversePairArray p) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => continuous_pi fun j => (continuous_apply (0,i,j)).add continuous_const
  · exact continuous_pi fun i => continuous_pi fun j => (continuous_apply (1,i,j)).add continuous_const

theorem inversePair_exists_principal_neighborhood
    (U : Set (GeneralLinearTwoAwayFromPGroup.Points (RationalAwayFromPAdeleRing p hp)))
    (hU : U ∈ 𝓝 1) :
    ∃ N : ℕ, N ≠ 0 ∧ Nat.Coprime N p ∧ ∀ z : InversePairs (ell := p),
      (∀ i j : Fin 2, ∃ x : RationalAwayFromPIntegralProduct p,
        z.val.1 i j - (if i=j then 1 else 0) = (N : RationalAwayFromPIntegralProduct p)*x) →
      (∀ i j : Fin 2, ∃ x : RationalAwayFromPIntegralProduct p,
        z.val.2 i j - (if i=j then 1 else 0) = (N : RationalAwayFromPIntegralProduct p)*x) →
      inversePairPoint (hell := hp) z ∈ U := by
  classical
  have hpre : (inversePairPoint (hell := hp)) ⁻¹' U ∈ 𝓝 (identityInversePair p) := by
    apply inversePairPoint_continuous.continuousAt.preimage_mem_nhds
    simpa only [identityInversePair_point] using! hU
  obtain ⟨V,hV,hsub⟩ := (mem_nhds_subtype (inversePairSet (ell := p))
    (identityInversePair p) ((inversePairPoint (hell := hp)) ⁻¹' U)).mp hpre
  have harray : (inversePairArray p) ⁻¹' V ∈ 𝓝 0 := by
    apply (inversePairArray_continuous p).continuousAt.preimage_mem_nhds
    simpa only [inversePairArray,Pi.zero_apply,zero_add,← Matrix.one_apply,identityInversePair] using! hV
  obtain ⟨N,hN,hcop,hNx⟩ := rationalAwayIntegralArray_exists_principal_mul_subset p hp
    ((inversePairArray p) ⁻¹' V) harray
  refine ⟨N,hN,hcop,?_⟩
  intro z hA hB
  choose x hx using hA
  choose y hy using hB
  let a : (Fin 2 × Fin 2 × Fin 2) → RationalAwayFromPIntegralProduct p :=
    fun i => if i.1=0 then x i.2.1 i.2.2 else y i.2.1 i.2.2
  have ha := hNx a
  have hz : inversePairArray p (fun i => (N : RationalAwayFromPIntegralProduct p)*a i) = z.val := by
    apply Prod.ext
    · funext i j
      change (N : RationalAwayFromPIntegralProduct p)*x i j + (if i=j then 1 else 0) = z.val.1 i j
      exact (eq_add_of_sub_eq (hx i j)).symm
    · funext i j
      change (N : RationalAwayFromPIntegralProduct p)*y i j + (if i=j then 1 else 0) = z.val.2 i j
      exact (eq_add_of_sub_eq (hy i j)).symm
  apply hsub
  change z.val ∈ V
  exact hz ▸ ha

end VasiuICM.GeneralLinearTwoAwayFromPCompactness
#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.identityInversePair_point
#print axioms VasiuICM.GeneralLinearTwoAwayFromPCompactness.inversePair_exists_principal_neighborhood
