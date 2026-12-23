import RequestProject.Vasiu.NativeCubicCyclicSchemeKernel
import RequestProject.Vasiu.CyclicInverseKernelUpperIndexReadback
import RequestProject.Vasiu.CyclicInverseLabelFirstSection

/-! Actual cyclic inverse-labelled sections map to the image of the original
zero under the same global quotient. This is obtained solely from the
proved translation invariance, without a target group or upper-basis claim. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
open MonoidalCategory
namespace VasiuICM.CommGroupSchemeOver
variable {T : Scheme} (E : CommGroupSchemeOver T)
def sectionImageZero {I : Type} [Group I]
    (a : I →* (𝟙_ (Over T) ⟶ E.overObj))
    {Y : Scheme} (q : E.carrier ⟶ Y) (i : I) : Prop :=
  (a i).left ≫ q = E.one ≫ q

theorem quotientInvariantSection_image_zero {I : Type} [Group I]
    (a : I →* (𝟙_ (Over T) ⟶ E.overObj))
    {Y : Scheme} (q : E.carrier ⟶ Y)
    (hi : ∀ i, E.quotientLabelTranslation a i ≫ q = q) (i : I) :
    E.sectionImageZero a q i := by
  change (a i).left ≫ q = E.one ≫ q
  have h := congrArg (fun f : E.carrier ⟶ Y => E.one ≫ f) (hi i)
  try dsimp only at h
  rw [← Category.assoc] at h
  unfold quotientLabelTranslation at h
  rw [E.one_nativeTranslation] at h
  exact h
end VasiuICM.CommGroupSchemeOver
namespace VasiuICM.WeierstrassCubic
theorem nativeCyclicInverseSection_image_sourceZero
    {R : Type} [CommRing R] (W : WeierstrassCurve R) [W.IsElliptic]
    (d : ℕ) [NeZero d] (hu : IsUnit (d : R))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R)))
      (projectiveCommGroupScheme W).hom)
    (hd : 2 ≤ d)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver d
      (𝟙 (Spec (CommRingCat.of R))) P Q)
    (c : Multiplicative (ZMod d)) :
    CommGroupSchemeOver.sectionImageZero (projectiveCommGroupScheme W)
      (nativeCyclicInverseSectionHom W d P Q hd hb)
      (nativeCyclicGluedQuotientProjection W d hu P Q hd hb) c :=
  CommGroupSchemeOver.quotientInvariantSection_image_zero
    (projectiveCommGroupScheme W)
    (nativeCyclicInverseSectionHom W d P Q hd hb)
    (nativeCyclicGluedQuotientProjection W d hu P Q hd hb)
    (nativeCyclicInverseSectionHom_quotient_invariant W d hu P Q hd hb) c

end VasiuICM.WeierstrassCubic
#print VasiuICM.WeierstrassCubic.nativeCyclicInverseSection_image_sourceZero
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicInverseSection_image_sourceZero
