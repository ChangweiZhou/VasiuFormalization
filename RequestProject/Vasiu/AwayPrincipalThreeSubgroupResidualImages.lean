import RequestProject.Vasiu.AwayPrincipalThreeCompatibleKernelHom

/-! Literal finite residual images of an actual subgroup of the represented
principal-three group. Reduction compatibility and image-surjectivity follow
from the SAME represented element; no global residue-surjectivity is assumed. -/
noncomputable section
namespace VasiuICM
open ModularCurveLiteralSemantics StandardModularUniversalProjectiveCurve
variable (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p)
variable (U : Subgroup (GeneralLinearTwoAwayFromPGroup.Points
  (RationalAwayFromPAdeleRing p hp)))
  (hU : U ≤ generalLinearTwoAwayFromPPrincipalLevel p hp 3)

def awaySubgroupOriginalResidualHom
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    U →* OriginalThreeKernel ((basePrime p hp).localRing) i :=
  (awayPrincipalThreeOriginalIndexResidue p hp hp5 i).comp (Subgroup.inclusion hU)

def awaySubgroupOriginalResidualImage
    (i : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)) :
    Subgroup (OriginalThreeKernel ((basePrime p hp).localRing) i) :=
  (awaySubgroupOriginalResidualHom p hp hp5 U hU i).range

theorem awaySubgroupOriginalResidualHom_reduce
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)}
    (hij : i ≤ j) (g : U) :
    originalThreeKernelReduce ((basePrime p hp).localRing) hij
      (awaySubgroupOriginalResidualHom p hp hp5 U hU j g) =
        awaySubgroupOriginalResidualHom p hp hp5 U hU i g :=
  awayPrincipalThreeOriginalIndexResidue_compatible p hp hp5 (Subgroup.inclusion hU g) hij

theorem awaySubgroupOriginalResidualImage_reduce_mem
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (hij : i ≤ j)
    (C : awaySubgroupOriginalResidualImage p hp hp5 U hU j) :
    originalThreeKernelReduce ((basePrime p hp).localRing) hij C.val ∈
      awaySubgroupOriginalResidualImage p hp hp5 U hU i := by
  obtain ⟨g,hg⟩ := C.property
  refine ⟨g,?_⟩
  rw [← hg, awaySubgroupOriginalResidualHom_reduce]

theorem awaySubgroupOriginalResidualImage_reduce_surjective
    {i j : ThreeDivisibleUnitDrinfeldLevel ((basePrime p hp).localRing)} (hij : i ≤ j)
    (C : awaySubgroupOriginalResidualImage p hp hp5 U hU i) :
    ∃ C' : awaySubgroupOriginalResidualImage p hp hp5 U hU j,
      originalThreeKernelReduce ((basePrime p hp).localRing) hij C'.val = C.val := by
  obtain ⟨g,hg⟩ := C.property
  refine ⟨⟨awaySubgroupOriginalResidualHom p hp hp5 U hU j g,⟨g,rfl⟩⟩,?_⟩
  exact (awaySubgroupOriginalResidualHom_reduce p hp hp5 U hU hij g).trans hg

end VasiuICM
#print axioms VasiuICM.awaySubgroupOriginalResidualImage
#print axioms VasiuICM.awaySubgroupOriginalResidualImage_reduce_mem
#print axioms VasiuICM.awaySubgroupOriginalResidualImage_reduce_surjective
