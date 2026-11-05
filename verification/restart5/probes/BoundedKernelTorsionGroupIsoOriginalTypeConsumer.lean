import RequestProject.Reuse.BoundedKernelTorsionGroupIso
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
    let K0 := morphismKernel G H f
    let K1 := morphismKernel (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn
    ∃ (e : K1.carrier ≅ K0.carrier) (he : e.hom ≫ K0.hom = K1.hom),
      e.hom ≫ morphismKernelIncl G H f =
        morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn ≫ G.torsionIncl (p ^ k) ∧
      e.inv ≫ morphismKernelIncl (G.torsion (p ^ k)) (H.torsion (p ^ k)) fn =
        morphismKernelToPrimePowerTorsion G H f h p r hf ≫
          G.torsionInclusionOfDvd (Nat.pow_dvd_pow p hrk) ∧
      e.inv ≫ K1.hom = K0.hom ∧
      (let eS : K1.overObj ≅ K0.overObj := Over.isoMk e he
       IsMonHom eS.hom ∧ IsMonHom eS.inv) ∧
      (IsFinite K1.hom ↔ IsFinite K0.hom) ∧
      (Flat K1.hom ↔ Flat K0.hom) ∧
      (LocallyOfFinitePresentation K1.hom ↔ LocallyOfFinitePresentation K0.hom) := boundedKernel_exists_torsionRestrictionGroupIso G H f h p r k hrk hf
