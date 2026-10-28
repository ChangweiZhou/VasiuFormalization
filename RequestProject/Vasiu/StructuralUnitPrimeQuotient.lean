import RequestProject.Vasiu.StructuralUnitReducedTargetExact
import RequestProject.Vasiu.AffineCoefficientSpecMap
import Mathlib.AlgebraicGeometry.Noetherian

/-! Actual prime-quotient coefficient case.
The quotient scheme and ΓSpec scalar transport are produced. Only flatness
of the two original Cech modules remains explicit here; the separate actual
flat-chart producer will discharge it. No flatness of the quotient is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules ActualCech
variable {S : Scheme.{u}} [IsAffine S] [IsNoetherianRing Γ(S,⊤)]
    (A : AbelianSchemeCore S) {ι : Type u} [Fintype ι]

theorem structuralUnit_coefficientH0Exact_primeQuotient
    (U : ι → A.carrier.affineOpens) (hcover : (⨆ i, (U i).1) = ⊤)
    (haff : ∀ i j, IsAffineOpen ((U i).1 ⊓ (U j).1))
    (p : PrimeSpectrum Γ(S,⊤)) :
    let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
    let Ui := fun i => (U i).1
    let c : C0 A.hom M Ui := fun i => unitSection (U i).1
    Module.Flat Γ(S,⊤) (C0 A.hom M Ui) →
    Module.Flat Γ(S,⊤) (C1 A.hom M Ui) →
    CoefficientH0Exact (R := Γ(S,⊤)) c (differential A.hom M Ui) (Γ(S,⊤) ⧸ p.1) := by
  classical
  dsimp only
  intro hflat0 hflat1
  let R : Type u := Γ(S,⊤)
  let D := R ⧸ p.1
  let M : A.carrier.Modules := SheafOfModules.unit A.carrier.ringCatSheaf
  let Ui := fun i => (U i).1
  let c : C0 A.hom M Ui := fun i => unitSection (U i).1
  let δ := differential A.hom M Ui
  letI : Module.Flat R (C0 A.hom M Ui) := hflat0
  letI : Module.Flat R (C1 A.hom M Ui) := hflat1
  let φ : Γ(S,⊤) ⟶ CommRingCat.of D := CommRingCat.ofHom (Ideal.Quotient.mk p.1)
  let g := affineCoefficientSpecMap S φ
  letI : p.1.IsPrime := p.2
  letI : IsDomain D := inferInstance
  letI : IsNoetherianRing D := inferInstance
  letI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of D)) := inferInstance
  letI : IsLocallyNoetherian (Spec (CommRingCat.of D)) := inferInstance
  letI : Algebra R D := φ.hom.toAlgebra
  letI : Algebra R Γ(Spec (CommRingCat.of D),⊤) :=
    (g.appLE ⊤ ⊤ (by exact le_top)).hom.toAlgebra
  have hc : δ c = 0 := by
    funext ij
    change M.presheaf.map (homOfLE inf_le_left).op (unitSection (U ij.1).1) -
      M.presheaf.map (homOfLE inf_le_right).op (unitSection (U ij.2).1) = 0
    rw [map_unitSection,map_unitSection,sub_self]
  have hD := A.structuralUnit_coefficientH0Exact_reducedTarget g U hcover haff
  exact coefficientH0Exact_of_linearEquiv c δ hc
    (affineCoefficientSpecSectionsEquiv S φ).symm hD

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.structuralUnit_coefficientH0Exact_primeQuotient
