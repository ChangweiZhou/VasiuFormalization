import RequestProject.Vasiu.CyclicThreeTargetSourceSections
import RequestProject.Crystalline.DrinfeldSectionArithmetic
import RequestProject.Vasiu.WeierstrassCubicIntrinsicThreeBasisDisjoint

/-! The literal difference of two target source representatives is the source
full-basis section indexed by their exact upper-index difference. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem cyclicTargetSourceSection_indexHom (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(3*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(3*N) = 1)
    (z : ZMod N × ZMod N) :
    schemeHomOverToOverHom (G.cyclicTargetSourceSection N A B z) =
      G.drinfeldIndexHom (𝟙 S) A B hA hB
        (Multiplicative.ofAdd (DrinfeldIndex.cyclicTargetUpperIndex N z)) := by
  apply Over.OverMorphism.ext
  change (G.cyclicTargetSourceSection N A B z).val = _
  rw [G.drinfeldIndexHom_left, G.cyclicTargetSourceSection_upperIndex]

 theorem cyclicTargetSourceSection_difference (N : ℕ) [NeZero N]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hA : (schemeHomOverToOverHom A)^(3*N) = 1)
    (hB : (schemeHomOverToOverHom B)^(3*N) = 1)
    (z w : ZMod N × ZMod N) :
    (schemeHomOverToOverHom (G.cyclicTargetSourceSection N A B z) *
      (schemeHomOverToOverHom (G.cyclicTargetSourceSection N A B w))⁻¹).left =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv
          (DrinfeldIndex.cyclicTargetUpperIndex N z - DrinfeldIndex.cyclicTargetUpperIndex N w)) := by
  rw [G.cyclicTargetSourceSection_indexHom N A B hA hB,
    G.cyclicTargetSourceSection_indexHom N A B hA hB]
  have hh := (G.drinfeldIndexHom (𝟙 S) A B hA hB).map_div
    (Multiplicative.ofAdd (DrinfeldIndex.cyclicTargetUpperIndex N z))
    (Multiplicative.ofAdd (DrinfeldIndex.cyclicTargetUpperIndex N w))
  simp only [div_eq_mul_inv] at hh
  rw [← hh]
  simpa only [sub_eq_add_neg] using!
    G.drinfeldIndexHom_left (𝟙 S) A B hA hB
      (DrinfeldIndex.cyclicTargetUpperIndex N z - DrinfeldIndex.cyclicTargetUpperIndex N w)

 theorem basis_indices_eq_of_section_intersection {n : ℕ} [NeZero n]
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    [Etale (G.torsion n).hom]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (h : G.IsDrinfeldBasisOver n (𝟙 S) A B)
    (v w : ZMod n × ZMod n) (s t : S)
    (he : G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) A B
        (DrinfeldIndex.pairEquiv v) s =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 S) A B
        (DrinfeldIndex.pairEquiv w) t) : v = w := by
  by_contra hvw
  have hij : DrinfeldIndex.pairEquiv v ≠ DrinfeldIndex.pairEquiv w :=
    fun hh => hvw (DrinfeldIndex.pairEquiv.injective hh)
  exact Set.disjoint_iff_forall_ne.mp (h.section_ranges_disjoint G hij)
    ⟨s, rfl⟩ ⟨t, rfl⟩ he

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetSourceSection_difference
#print axioms VasiuICM.CommGroupSchemeOver.basis_indices_eq_of_section_intersection
