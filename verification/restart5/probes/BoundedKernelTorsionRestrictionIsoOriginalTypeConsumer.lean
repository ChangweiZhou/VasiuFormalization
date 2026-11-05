import RequestProject.Reuse.BoundedKernelTorsionRestrictionIso
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry
open VasiuICM VasiuICM.CommGroupSchemeOver
variable {S : Scheme.{uConsumer}}
example
    (G H : CommGroupSchemeOver S)
    (f : G.overObj ⟶ H.overObj) [IsMonHom f]
    (h : H.overObj ⟶ G.overObj) [IsMonHom h]
    (p r k : ℕ) (hrk : r ≤ k) (hf : f ≫ h = G.mulByNOver (p ^ r)) :
    let fn := intrinsicTorsionHomOver G H f (p ^ k)
    letI : IsMonHom fn := intrinsicTorsionHomOver_isMonHom G H f (p ^ k)
    ∃ e : morphismKernelCarrier (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≅
        morphismKernelCarrier G H f,
      e.hom ≫ morphismKernelIncl G H f =
        morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≫ G.torsionIncl (p ^ k) ∧
      e.hom ≫ morphismKernelStruct G H f =
        morphismKernelStruct (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ∧
      e.inv ≫ morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelToPrimePowerTorsion G H f h p r hf ≫
          G.torsionInclusionOfDvd (Nat.pow_dvd_pow p hrk) ∧
      e.inv ≫ morphismKernelStruct (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelStruct G H f := boundedKernel_exists_torsionRestrictionIso G H f h p r k hrk hf
