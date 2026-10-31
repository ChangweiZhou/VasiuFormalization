import RequestProject.Vasiu.NativeCubicRegularShiftExistence

/-! Global readback for an actual native group-scheme morphism from agreement
on a produced nonempty regular open. Cancellation uses the ORIGINAL Over
hom-group, not a transported analytic group law. -/
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (W V : WeierstrassCurve ℂ) [W.IsElliptic] [V.IsElliptic]

def nativeAffineSectionOverHom (P : W.toAffine.Point) :
    Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ (projectiveCommGroupScheme W).overObj :=
  schemeHomOverToOverHom (affinePointToSection W P)

 theorem affinePointOverHom_add (P Q : W.toAffine.Point) :
    nativeAffineSectionOverHom W (P+Q) =
      nativeAffineSectionOverHom W P *
      nativeAffineSectionOverHom W Q := by
  apply Over.OverMorphism.ext
  exact (affinePointTranslationIso_on_point W Q P).symm.trans
    ((projectiveCommGroupScheme W).sectionTranslationIso_on_section
      (affinePointToSection W Q) (affinePointToSection W P))

 theorem nativeGroupMorphism_readback_of_regular_open
    (g : projectiveScheme W ⟶ projectiveScheme V)
    (hover : g ≫ structureMorphism V = structureMorphism W)
    [IsMonHom (Over.homMk g hover : (projectiveCommGroupScheme W).overObj ⟶
      (projectiveCommGroupScheme V).overObj)]
    (Φ : W.toAffine.Point →+ V.toAffine.Point)
    {A : Type} [CommRing A]
    (j : Spec (CommRingCat.of A) ⟶ projectiveScheme W) [IsOpenImmersion j]
    [Nonempty (Spec (CommRingCat.of A))]
    (hopen : ∀ Q : W.toAffine.Point,
      Set.range (affinePointToSection W Q).val ⊆ Set.range j →
      (affinePointToSection W Q).val ≫ g = (affinePointToSection V (Φ Q)).val)
    (P : W.toAffine.Point) :
    (affinePointToSection W P).val ≫ g = (affinePointToSection V (Φ P)).val := by
  classical
  let F : (projectiveCommGroupScheme W).overObj ⟶
      (projectiveCommGroupScheme V).overObj := Over.homMk g hover
  letI : IsMonHom F := inferInstanceAs (IsMonHom
    (Over.homMk g hover : (projectiveCommGroupScheme W).overObj ⟶ (projectiveCommGroupScheme V).overObj))
  obtain ⟨Q,hQ,hQP⟩ := exists_point_and_translate_in_regular_open W j P
  have hQover : nativeAffineSectionOverHom W Q ≫ F =
      nativeAffineSectionOverHom V (Φ Q) := by
    apply Over.OverMorphism.ext
    exact hopen Q hQ
  have hQPover : nativeAffineSectionOverHom W (Q+P) ≫ F =
      nativeAffineSectionOverHom V (Φ (Q+P)) := by
    apply Over.OverMorphism.ext
    exact hopen (Q+P) hQP
  have he : nativeAffineSectionOverHom W P ≫ F =
      nativeAffineSectionOverHom V (Φ P) := by
    apply mul_left_cancel (a := nativeAffineSectionOverHom W Q ≫ F)
    rw [← MonObj.mul_comp,← affinePointOverHom_add W,hQPover,Φ.map_add,
      affinePointOverHom_add V,hQover]
  exact congrArg (fun f : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶
      (projectiveCommGroupScheme V).overObj => f.left) he

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeGroupMorphism_readback_of_regular_open
