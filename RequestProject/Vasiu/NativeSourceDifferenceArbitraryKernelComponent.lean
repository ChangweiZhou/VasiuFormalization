import RequestProject.Vasiu.NativeSourceDifferenceKernelConstant
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! An intersection of actual image-section ranges lifts to the actual scheme
kernel. Its arbitrary-index coproduct decomposition then detects an intersection with one
literal kernel component. No field-valued-point replacement is used. -/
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

 theorem sourceImageOverlap_arbitraryKernelComponent
    (I : Type u) (φ : G.overObj ⟶ H.overObj) [IsMonHom φ]
    (A B : SchemeHomOver (𝟙 S) G.hom)
    (e : (∐ fun _ : I => S) ≅ pullback φ.left H.one)
    (L : I → (S ⟶ G.carrier))
    (hL : ∀ i, Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
      pullback.fst φ.left H.one = L i)
    (x y : S) (hxy : (A.val ≫ φ.left) x = (B.val ≫ φ.left) y) :
    ∃ (i : I) (s t : S),
      (schemeHomOverToOverHom A * (schemeHomOverToOverHom B)⁻¹).left s = L i t := by
  obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  let k := G.sourceImageOverlapDifferenceKernelLift H φ A B
  let C := sigmaOpenCover (fun _ : I => S)
  let i : I := C.idx (e.inv (k z))
  obtain ⟨t, ht⟩ := C.covers (e.inv (k z))
  change Sigma.ι (fun _ : I => S) i t = e.inv (k z) at ht
  have hkt : (Sigma.ι (fun _ : I => S) i ≫ e.hom) t = k z := by
    change e.hom (Sigma.ι (fun _ : I => S) i t) = k z
    rw [ht]
    change (e.inv ≫ e.hom) (k z) = k z
    rw [e.inv_hom_id]
    rfl
  refine ⟨i, x, t, ?_⟩
  have hc := congrArg (fun f => f z)
    (G.sourceImageOverlapDifferenceKernelLift_constant H φ A B)
  change pullback.fst φ.left H.one (k z) =
    (schemeHomOverToOverHom A * (schemeHomOverToOverHom B)⁻¹).left
      (pullback.fst (A.val ≫ φ.left) (B.val ≫ φ.left) z) at hc
  rw [hz] at hc
  rw [← hc, ← hkt]
  change (Sigma.ι (fun _ : I => S) i ≫ e.hom ≫
    pullback.fst φ.left H.one) t = L i t
  rw [hL]
  rfl

end VasiuICM.CommGroupSchemeOver
#print axioms VasiuICM.CommGroupSchemeOver.sourceImageOverlap_arbitraryKernelComponent
