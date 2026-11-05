import RequestProject.Crystalline.TorsionScheme

/-! Actual pullback kernels of morphisms of commutative group schemes. -/
noncomputable section
universe u
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open AlgebraicGeometry
open scoped MonObj
namespace VasiuICM
namespace CommGroupSchemeOver
variable {S : Scheme.{u}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]

def morphismKernelCarrier : Scheme.{u} := pullback f.left H.one

def morphismKernelIncl : morphismKernelCarrier G H f ⟶ G.carrier := pullback.fst _ _

def morphismKernelStruct : morphismKernelCarrier G H f ⟶ S := pullback.snd _ _

lemma morphismKernelIncl_comp_map :
    morphismKernelIncl G H f ≫ f.left = morphismKernelStruct G H f ≫ H.one :=
  pullback.condition

lemma morphismKernelIncl_comp_hom :
    morphismKernelIncl G H f ≫ G.hom = morphismKernelStruct G H f := by
  have h : morphismKernelIncl G H f ≫ f.left ≫ H.hom =
      morphismKernelStruct G H f ≫ H.one ≫ H.hom := by
    rw [← Category.assoc, ← Category.assoc, morphismKernelIncl_comp_map]
  have hw : f.left ≫ H.hom = G.hom := Over.w f
  rwa [hw, H.one_hom, Category.comp_id] at h

abbrev morphismKernelOver : Over S := Over.mk (morphismKernelStruct G H f)

def morphismKernelRepresentableBy :
    (kerFunctor (f) ⋙ forget _).RepresentableBy (morphismKernelOver G H f) where
  homEquiv {Y} :=
    { toFun h := ⟨Over.homMk (h.left ≫ morphismKernelIncl G H f)
        (by
          show h.left ≫ morphismKernelIncl G H f ≫ G.hom = Y.hom
          rw [morphismKernelIncl_comp_hom]
          exact Over.w h), by
          show (Over.homMk (h.left ≫ morphismKernelIncl G H f) _ : Y ⟶ G.overObj)
            ≫ f = 1
          apply Over.OverMorphism.ext
          rw [Over.comp_left, one_over_left]
          show (h.left ≫ morphismKernelIncl G H f) ≫ f.left = Y.hom ≫ H.one
          rw [Category.assoc, morphismKernelIncl_comp_map, ← Category.assoc]
          exact congrArg (· ≫ H.one) (Over.w h)⟩
      invFun a := Over.homMk
        (pullback.lift a.1.left Y.hom (by
          have h := congrArg CommaMorphism.left a.2
          rw [Over.comp_left, one_over_left] at h
          exact h))
        (by
          show pullback.lift a.1.left Y.hom _ ≫ pullback.snd _ _ = Y.hom
          exact pullback.lift_snd _ _ _)
      left_inv h := by
        apply Over.OverMorphism.ext
        show pullback.lift (h.left ≫ morphismKernelIncl G H f) Y.hom _ = h.left
        apply pullback.hom_ext
        · exact pullback.lift_fst _ _ _
        · rw [pullback.lift_snd]
          exact (Over.w h).symm
      right_inv a := by
        apply Subtype.ext
        apply Over.OverMorphism.ext
        show pullback.lift a.1.left Y.hom _ ≫ morphismKernelIncl G H f = a.1.left
        exact pullback.lift_fst _ _ _ }
  homEquiv_comp {Y Z} g h := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact (Category.assoc g.left h.left (morphismKernelIncl G H f)).symm

def morphismKernelGrpObj : GrpObj (morphismKernelOver G H f) :=
  grpObjOfKernelRepresentableBy _ _ (morphismKernelRepresentableBy G H f)

lemma morphismKernelIsCommMonObj :
    letI := morphismKernelGrpObj G H f
    IsCommMonObj (morphismKernelOver G H f) := by
  letI := morphismKernelGrpObj G H f
  exact isCommMonObj_of_kernel_representableBy (morphismKernelOver G H f) (f)
    (morphismKernelRepresentableBy G H f)

def morphismKernel : CommGroupSchemeOver S :=
  letI := morphismKernelGrpObj G H f
  haveI := morphismKernelIsCommMonObj G H f
  ofOverComm (morphismKernelOver G H f)

@[simp] lemma morphismKernel_carrier : (morphismKernel G H f).carrier = morphismKernelCarrier G H f := rfl

@[simp] lemma morphismKernel_hom : (morphismKernel G H f).hom = morphismKernelStruct G H f := rfl


/-- The inclusion is an actual homomorphism for the constructed group structure. -/
theorem morphismKernelIncl_isMonHom :
    letI := morphismKernelGrpObj G H f
    IsMonHom (Over.homMk (morphismKernelIncl G H f)
      (morphismKernelIncl_comp_hom G H f) : morphismKernelOver G H f ⟶ G.overObj) := by
  exact isMonHom_of_kernel_representableBy _ f
    (morphismKernelRepresentableBy G H f) _ (fun _ => rfl)

/-- The literal pullback universal property, without a supplied kernel object. -/
theorem morphismKernel_existsUnique_lift (Y : Scheme.{u})
    (a : Y ⟶ G.carrier) (b : Y ⟶ S)
    (h : a ≫ f.left = b ≫ H.one) :
    ∃! l : Y ⟶ morphismKernelCarrier G H f,
      l ≫ morphismKernelIncl G H f = a ∧
      l ≫ morphismKernelStruct G H f = b := by
  refine ⟨pullback.lift a b h, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
  intro l hl
  apply pullback.hom_ext
  · exact hl.1.trans (pullback.lift_fst _ _ _).symm
  · exact hl.2.trans (pullback.lift_snd _ _ _).symm

end CommGroupSchemeOver
end VasiuICM
