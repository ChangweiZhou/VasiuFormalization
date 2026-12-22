import RequestProject.Vasiu.NativeCubicCyclicQuotientCommGroup
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! The actual affine quotient chart complementary to Q+<P> contains the
ENTIRE identity section of the same glued cyclic quotient. The neighborhood
is produced from the original full basis, not supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
variable (n : ℕ) [NeZero n] (hu : IsUnit (n : R))
variable (P Q : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hn : 2 ≤ n)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) P Q)

include hn hb in
 theorem nativeCyclicSourceOne_mem_chartOne (s : Spec (.of R)) :
    (projectiveCommGroupScheme W).one s ∈ nativeCyclicChartOpen W n hu P Q 1 := by
  let G := projectiveCommGroupScheme W
  letI : IsProper G.hom := structureMorphism_isProper W
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveScheme_structure_smoothOfRelativeDimension W
  letI : Etale (G.torsion n).hom := (ellipticCubicAbelianScheme_torsion_finiteEtale W n hu).2
  letI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨hP,hQ⟩ := hb.generators_pow_eq_one G (𝟙 _) hn
  have hz : G.cyclicCosetSection n P Q 0 0 = G.one := by
    simpa only [CommGroupSchemeOver.cyclicCosetSection,Category.id_comp] using!
      G.basisTuple_zero_index (𝟙 _) P Q hP hQ
  have hzero : G.one s ∈ G.cyclicCosetRange n P Q 0 := by
    apply Set.mem_iUnion.mpr
    exact ⟨0,s,congrArg (fun k : Spec (.of R) ⟶ G.carrier => k s) hz⟩
  change G.one s ∉ G.cyclicCosetRange n P Q 1
  exact fun h => Set.disjoint_left.mp
    (G.cyclicCosetRange_disjoint n P Q hb (zero_ne_one : (0 : ZMod n) ≠ 1)) hzero h

theorem nativeCyclicQuotientOne_range_chartOne :
    Set.range (nativeCyclicQuotientCommGroup W n hu P Q hn hb).one.base ⊆
      Set.range (nativeCyclicGluedQuotientInclusion W n hu P Q hn hb 1).base := by
  rintro _ ⟨s,rfl⟩
  let z : (nativeCyclicChartOpen W n hu P Q ((1 : Fin 2).val : ZMod n)).toScheme :=
    ⟨(projectiveCommGroupScheme W).one s,
      by simpa using! nativeCyclicSourceOne_mem_chartOne W n hu P Q hn hb s⟩
  refine ⟨nativeCyclicLocalQuotientProjection W n hu P Q hn hb (1 : Fin 2) z,?_⟩
  have h := congrArg (fun k : (nativeCyclicChartOpen W n hu P Q ((1 : Fin 2).val : ZMod n)).toScheme ⟶
      nativeCyclicGluedQuotient W n hu P Q hn hb => k z)
    (nativeCyclicGluedQuotientProjection_chart W n hu P Q hn hb (1 : Fin 2))
  exact h.symm

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicSourceOne_mem_chartOne
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicQuotientOne_range_chartOne
