import RequestProject.Vasiu.ProjectiveParameterOrigin
import RequestProject.Vasiu.ProjectiveChartOverlapBasicOpen
import RequestProject.Vasiu.IdentityDivisorOffIdentityFrame

/-! The actual [1:0] origin is outside the infinity chart. Thus the whole
inverse image of that chart is disjoint from the original identity section
for the SAME map with the already produced identity-origin equation. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite HomogeneousLocalization
namespace VasiuICM.ProjectiveLine

theorem origin_not_mem_oneChart (K : Type u) [Field K] :
    origin K ∉ Proj.basicOpen (P1Grading K) (Xc 1) := by
  have he : Away.isLocalizationElem (Xc_mem (R := K) 0)
      (Xc_mem (R := K) 1) = chartVar (R := K) 0 1 := by
    simp only [Away.isLocalizationElem, pow_one]
    rfl
  have hp : genericParameterMap K K 0 ⁻¹ᵁ
      Proj.basicOpen (P1Grading K) (Xc 1) = PrimeSpectrum.basicOpen (0 : K) := by
    rw [genericParameterMap, Scheme.Hom.comp_preimage,
      Proj.awayι_preimage_basicOpen (P1Grading K) (Xc_mem 0) one_pos (Xc_mem 1) one_pos,
      he, SpecMap_preimage_basicOpen]
    change PrimeSpectrum.basicOpen ((genericParameterChartHom K K 0)
      (chartVar (R := K) 0 1)) = PrimeSpectrum.basicOpen (0 : K)
    rw [genericParameterChartHom_coordinate]
  intro h
  have hm : IsLocalRing.closedPoint K ∈ genericParameterMap K K 0 ⁻¹ᵁ
      Proj.basicOpen (P1Grading K) (Xc 1) := h
  rw [hp, PrimeSpectrum.mem_basicOpen] at hm
  exact hm (Ideal.zero_mem _)

end VasiuICM.ProjectiveLine
namespace VasiuICM.AbelianSchemeCore
open ProjectiveLine
variable {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))

theorem infinityChart_preimage_off_identity
    (g : A.carrier ⟶ P1Proj K) (s : Spec (.of K))
    (hs : g (A.one s) = origin K) :
    ∀ p ∈ g ⁻¹ᵁ Proj.basicOpen (P1Grading K) (Xc 1),
      p ∉ Set.range A.one.base := by
  intro p hp ⟨s', hs'⟩
  have hsame : s' = s := Subsingleton.elim _ _
  subst s'
  have hpoint : g p = origin K := by rw [← hs']; exact hs
  apply origin_not_mem_oneChart K
  change g p ∈ Proj.basicOpen (P1Grading K) (Xc 1) at hp
  simpa only [hpoint] using! hp

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.ProjectiveLine.origin_not_mem_oneChart
#print axioms VasiuICM.AbelianSchemeCore.infinityChart_preimage_off_identity
