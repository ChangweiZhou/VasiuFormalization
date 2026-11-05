import RequestProject.Reuse.CommGroupSchemeKernel
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MonObj
open VasiuICM VasiuICM.CommGroupSchemeOver
universe uConsumer
variable {S : Scheme.{uConsumer}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [CategoryTheory.IsMonHom f]
example : (kerFunctor f ⋙ forget _).RepresentableBy (morphismKernelOver G H f) :=
  morphismKernelRepresentableBy G H f
example : CommGroupSchemeOver S := morphismKernel G H f
example : (morphismKernel G H f).carrier = CategoryTheory.Limits.pullback f.left H.one := rfl
example : (morphismKernel G H f).hom = morphismKernelStruct G H f := rfl
example : morphismKernelIncl G H f ≫ f.left = morphismKernelStruct G H f ≫ H.one :=
  morphismKernelIncl_comp_map G H f
example : morphismKernelIncl G H f ≫ G.hom = morphismKernelStruct G H f :=
  morphismKernelIncl_comp_hom G H f
example : letI := morphismKernelGrpObj G H f
    IsMonHom (Over.homMk (morphismKernelIncl G H f)
      (morphismKernelIncl_comp_hom G H f) : morphismKernelOver G H f ⟶ G.overObj) :=
  morphismKernelIncl_isMonHom G H f
example (Y : Scheme.{uConsumer}) (a : Y ⟶ G.carrier) (b : Y ⟶ S)
    (h : a ≫ f.left = b ≫ H.one) :
    ∃! l : Y ⟶ morphismKernelCarrier G H f,
      l ≫ morphismKernelIncl G H f = a ∧ l ≫ morphismKernelStruct G H f = b :=
  morphismKernel_existsUnique_lift G H f Y a b h
