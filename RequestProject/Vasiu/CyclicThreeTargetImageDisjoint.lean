import RequestProject.Vasiu.NativeSourceDifferenceKernelComponent
import RequestProject.Vasiu.CyclicThreeTargetDifferenceIndex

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

 theorem cyclicTargetImages_disjoint
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (N : ℕ) [NeZero N] [Etale (G.torsion (3*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (e : (∐ fun _ : Fin 3 => S) ≅ pullback φ.left H.one)
    (he : ∀ i : Fin 3, Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0))) :
    Pairwise fun z w : ZMod N × ZMod N =>
      Disjoint (Set.range ((G.cyclicTargetSourceSection N A B z).val ≫ φ.left))
        (Set.range ((G.cyclicTargetSourceSection N A B w).val ≫ φ.left)) := by
  obtain ⟨hA,hB⟩ := hb.generators_pow_eq_one G (𝟙 S) (by have := NeZero.pos N; omega)
  intro z w hzw
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  obtain ⟨i,s,t,hst⟩ := G.sourceImageOverlap_kernelComponent H φ
    (G.cyclicTargetSourceSection N A B z) (G.cyclicTargetSourceSection N A B w) e
    (fun i => G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
      (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0))) he x y hxy
  rw [G.cyclicTargetSourceSection_difference N A B hA hB] at hst
  have hi := G.basis_indices_eq_of_section_intersection A B hb _ _ s t hst
  exact hzw (DrinfeldIndex.cyclicTargetUpperIndex_eq_of_kernel_difference N z w
    (i.val : ZMod (3*N)) hi)

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetImages_disjoint
