import RequestProject.Reuse.CommGroupSchemeKernelPrimePowerTorsion
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}} (G H : CommGroupSchemeOver S)
variable (f : G.overObj ⟶ H.overObj) [IsMonHom f]
variable (h : H.overObj ⟶ G.overObj) [IsMonHom h]
variable (p n : ℕ) (hcomp : f ≫ h = G.mulByNOver (p ^ n))
example : morphismKernelIncl G H f ≫ G.mulByN (p ^ n) =
    morphismKernelStruct G H f ≫ G.one :=
  morphismKernelIncl_comp_primePower G H f h p n hcomp
example : morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ G.torsionIncl (p ^ n) =
    morphismKernelIncl G H f := morphismKernelToPrimePowerTorsion_incl G H f h p n hcomp
example : morphismKernelToPrimePowerTorsion G H f h p n hcomp ≫ (G.torsion (p ^ n)).hom =
    morphismKernelStruct G H f := morphismKernelToPrimePowerTorsion_over G H f h p n hcomp
example (a : morphismKernelCarrier G H f ⟶ (G.torsion (p ^ n)).carrier)
    (ha : a ≫ G.torsionIncl (p ^ n) = morphismKernelIncl G H f) :
    a = morphismKernelToPrimePowerTorsion G H f h p n hcomp :=
  morphismKernelToPrimePowerTorsion_unique G H f h p n hcomp a ha
example : ∃! a : morphismKernelCarrier G H f ⟶ (G.torsion (p ^ n)).carrier,
    a ≫ G.torsionIncl (p ^ n) = morphismKernelIncl G H f :=
  morphismKernel_existsUnique_primePowerTorsionFactor G H f h p n hcomp
