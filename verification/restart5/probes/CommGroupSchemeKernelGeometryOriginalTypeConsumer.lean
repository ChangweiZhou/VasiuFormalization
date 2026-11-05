import RequestProject.Reuse.CommGroupSchemeKernelGeometry
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]
example [IsSeparated H.hom] : IsClosedImmersion (morphismKernelIncl G H f) :=
  morphismKernelIncl_isClosedImmersion G H f
example [Flat f.left] : Flat (morphismKernel G H f).hom :=
  morphismKernel_flat G H f
example [LocallyOfFinitePresentation f.left] :
    LocallyOfFinitePresentation (morphismKernel G H f).hom :=
  morphismKernel_locallyOfFinitePresentation G H f
variable (h : H.overObj ⟶ G.overObj) [IsMonHom h]
variable (p n : ℕ) (hcomp : f ≫ h = G.mulByNOver (p ^ n))
include h hcomp
example [IsSeparated H.hom] :
    IsClosedImmersion (morphismKernelToPrimePowerTorsion G H f h p n hcomp) :=
  morphismKernelToPrimePowerTorsion_isClosedImmersion G H f h p n hcomp
example [IsSeparated H.hom] [IsFinite (G.torsion (p ^ n)).hom] :
    IsFinite (morphismKernel G H f).hom :=
  morphismKernel_isFinite_of_finite_primePowerTorsion G H f h p n hcomp
example [IsSeparated H.hom] [IsFinite (G.torsion (p ^ n)).hom]
    [Flat f.left] [LocallyOfFinitePresentation f.left] :
    IsFinite (morphismKernel G H f).hom ∧ Flat (morphismKernel G H f).hom ∧
      LocallyOfFinitePresentation (morphismKernel G H f).hom :=
  ⟨morphismKernel_isFinite_of_finite_primePowerTorsion G H f h p n hcomp,
    morphismKernel_flat G H f, morphismKernel_locallyOfFinitePresentation G H f⟩
