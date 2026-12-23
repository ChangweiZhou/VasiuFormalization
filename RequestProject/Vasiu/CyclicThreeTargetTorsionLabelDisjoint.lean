import RequestProject.Vasiu.CyclicThreeTargetImageDisjoint
import RequestProject.Vasiu.CyclicThreeTargetTorsionLabelOpen

/-! The actual target torsion labels are disjoint, hence their coproduct map
is open, using the genuine cyclic kernel scheme and the source full basis.
Surjectivity remains the separate actual preimage-cover argument. -/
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

 theorem cyclicTargetSourceSection_image_basisTuple
    (N : ℕ) [NeZero N] (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom) (z : ZMod N × ZMod N) :
    (G.cyclicTargetSourceSection N A B z).val ≫ φ.left =
      H.toAnthropicRelativeGroupLaw.basisTupleOver N (𝟙 S)
        (G.cyclicImageFirst H φ A) (G.cyclicImageSecond H φ B)
        (DrinfeldIndex.pairEquiv z) := by
  have he := congrArg (fun q : Over.mk (𝟙 S) ⟶ H.overObj => q.left)
    (G.cyclicTargetSourceSection_image H φ N A B z)
  simpa only [RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
    DrinfeldIndex.pairEquiv_val_mod] using! he

 theorem cyclicTargetTorsionLabels_disjoint
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (N : ℕ) [NeZero N] [Etale (G.torsion (3*N)).hom]
    (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (hb : G.IsDrinfeldBasisOver (3*N) (𝟙 S) A B)
    (e : (∐ fun _ : Fin 3 => S) ≅ pullback φ.left H.one)
    (he : ∀ i : Fin 3, Sigma.ι (fun _ : Fin 3 => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one =
      G.toAnthropicRelativeGroupLaw.basisTupleOver (3*N) (𝟙 S) A B
        (DrinfeldIndex.pairEquiv ((N : ZMod (3*N)) * (i.val : ZMod (3*N)), 0)))
    (hU : (schemeHomOverToOverHom (G.cyclicImageFirst H φ A))^N = 1)
    (hV : (schemeHomOverToOverHom (G.cyclicImageSecond H φ B))^N = 1) :
    Pairwise fun i j : Fin (N*N) =>
      Disjoint (Set.range (H.torsionLabelLift N (G.cyclicImageFirst H φ A)
        (G.cyclicImageSecond H φ B) hU hV i))
        (Set.range (H.torsionLabelLift N (G.cyclicImageFirst H φ A)
          (G.cyclicImageSecond H φ B) hU hV j)) := by
  intro i j hij
  apply Set.disjoint_iff_forall_ne.mpr
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
  let z : ZMod N × ZMod N := DrinfeldIndex.pairEquiv.symm i
  let w : ZMod N × ZMod N := DrinfeldIndex.pairEquiv.symm j
  have hzw : z ≠ w := fun hh => hij (DrinfeldIndex.pairEquiv.symm.injective hh)
  apply Set.disjoint_iff_forall_ne.mp (G.cyclicTargetImages_disjoint H N φ A B hb e he hzw)
    ⟨x,rfl⟩ ⟨y,rfl⟩
  have hh := congrArg (fun q => H.torsionIncl N q) hxy
  change (H.torsionLabelLift N _ _ hU hV i ≫ H.torsionIncl N) x =
    (H.torsionLabelLift N _ _ hU hV j ≫ H.torsionIncl N) y at hh
  rw [H.torsionLabelLift_incl, H.torsionLabelLift_incl] at hh
  rw [G.cyclicTargetSourceSection_image_basisTuple H N φ A B z,
    G.cyclicTargetSourceSection_image_basisTuple H N φ A B w]
  simpa only [z, w, Equiv.apply_symm_apply] using! hh

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetSourceSection_image_basisTuple
#print axioms VasiuICM.CommGroupSchemeOver.cyclicTargetTorsionLabels_disjoint
