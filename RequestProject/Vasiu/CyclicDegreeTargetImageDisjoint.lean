import RequestProject.Vasiu.NativeSourceDifferenceArbitraryKernelComponent
import RequestProject.Vasiu.CyclicDegreeTargetDifferenceIndex

/-! Actual cyclic-kernel components and the source full basis force pairwise
 disjointness of the target image sections. The proof uses the actual scheme
 pullback of each pair of sections, not only rational points. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
variable (G H : CommGroupSchemeOver (Spec (CommRingCat.of R)))
local notation "S" => Spec (CommRingCat.of R)

 theorem cyclicDegreeTargetImages_disjoint
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (d N : ℕ) [NeZero d] [NeZero N] [Etale (G.torsion (d*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (d*N) (𝟙 S) A B)
    (hbound : 2 ≤ d*N) (I : Type u) (κ : I → ZMod (d*N))
    (e : (∐ fun _ : I => S) ≅ pullback φ.left H.one)
    (he : ∀ i : I, Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0))) :
    Pairwise fun z w : ZMod N × ZMod N =>
      Disjoint (Set.range ((G.cyclicDegreeTargetSourceSection d N A B z).val ≫ φ.left))
        (Set.range ((G.cyclicDegreeTargetSourceSection d N A B w).val ≫ φ.left)) := by
  obtain ⟨hA,hB⟩ := hb.generators_pow_eq_one G (𝟙 S) hbound
  intro z w hzw
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  obtain ⟨i,s,t,hst⟩ := G.sourceImageOverlap_arbitraryKernelComponent H I φ
    (G.cyclicDegreeTargetSourceSection d N A B z) (G.cyclicDegreeTargetSourceSection d N A B w) e
    (fun i => G.toAnthropicRelativeGroupLaw.basisTupleOver (d*N) (𝟙 S) A B
      (DrinfeldIndex.pairEquiv ((N : ZMod (d*N)) * (κ i), 0))) he x y hxy
  rw [G.cyclicDegreeTargetSourceSection_difference d N A B hA hB] at hst
  have hi := G.basis_indices_eq_of_section_intersection A B hb _ _ s t hst
  exact hzw (DrinfeldIndex.cyclicDegreeUpperIndex_eq_of_kernel_difference d N z w
    (κ i) hi)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicDegreeTargetImages_disjoint
