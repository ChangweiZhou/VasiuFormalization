import RequestProject.Vasiu.SplitAugmentationConormal
import RequestProject.Vasiu.SplitPrincipalAugmentationBaseChange
import Mathlib.RingTheory.Kaehler.TensorProduct

/-! Augmentation-specific composite of existing conormal and Kähler base-change
 equivalences. UNCOMPILED. No flatness, finiteness, or principal-kernel premise. -/
noncomputable section
open scoped TensorProduct
open TensorProduct
attribute [local instance] SMulCommClass.of_commMonoid
namespace VasiuICM
universe uR uH uS
variable {R : Type uR} {H : Type uH} {S : Type uS}
  [CommRing R] [CommRing H] [CommRing S] [Algebra R H] [Algebra R S]

/-- Base change of the actual augmentation conormal module. -/
def splitAugmentationCotangentBaseChange (ε : H →ₐ[R] R) :
    S ⊗[R] (RingHom.ker ε.toRingHom).Cotangent ≃ₗ[S]
      (RingHom.ker (baseChangedPrincipalAugmentation (D := S) ε).toRingHom).Cotangent := by
  let T := S ⊗[R] H
  letI tensorCommRing : CommRing T := inferInstance
  letI : CommSemiring T := tensorCommRing.toCommSemiring
  letI : Semiring T := tensorCommRing.toCommSemiring.toSemiring
  letI : Module T T := @Semiring.toModule T tensorCommRing.toCommSemiring.toSemiring
  let εS : T →ₐ[S] S := baseChangedPrincipalAugmentation ε
  letI : Algebra H T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra H R := ε.toRingHom.toAlgebra
  letI : Algebra H S := ((algebraMap R S).comp ε.toRingHom).toAlgebra
  letI : Algebra T S := εS.toRingHom.toAlgebra
  letI : SMul H T := (Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := H)).toSMul
  letI : Module H T := @Algebra.toModule H T _ _
    (Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := H))
  letI : IsScalarTower R H R := IsScalarTower.of_algHom ε
  letI : IsScalarTower H R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower S T S := IsScalarTower.of_algHom εS
  letI : IsScalarTower H T S := IsScalarTower.of_algebraMap_eq fun h => by
    change algebraMap R S (ε h) = εS (1 ⊗ₜ[R] h)
    exact (one_mul (algebraMap R S (ε h))).symm.trans
      (baseChangedPrincipalAugmentation_tmul (D := S) ε 1 h).symm
  exact ((splitAugmentationConormalEquiv ε).baseChange R S _ _).trans
    ((AlgebraTensorModule.cancelBaseChange H R S S Ω[H⁄R]).trans
      ((AlgebraTensorModule.cancelBaseChange H T S S Ω[H⁄R]).symm.trans
        ((AlgebraTensorModule.congr (LinearEquiv.refl S S)
          (KaehlerDifferential.tensorKaehlerEquiv R S H T)).trans
          (splitAugmentationConormalEquiv εS).symm)))

/-- Literal class formula, using the actual tensor augmentation kernel. -/
theorem splitAugmentationCotangentBaseChange_tmul_toCotangent
    (ε : H →ₐ[R] R) (s : S) (x : RingHom.ker ε.toRingHom) :
    splitAugmentationCotangentBaseChange (S := S) ε
      (s ⊗ₜ[R] (RingHom.ker ε.toRingHom).toCotangent x) =
      s • (RingHom.ker (baseChangedPrincipalAugmentation (D := S) ε).toRingHom).toCotangent
        ⟨1 ⊗ₜ[R] x.1, by
          change baseChangedPrincipalAugmentation ε (1 ⊗ₜ[R] x.1) = 0
          have hx : ε x.1 = 0 := x.property
          rw [baseChangedPrincipalAugmentation_tmul, hx, map_zero, mul_zero]⟩ := by
  let T := S ⊗[R] H
  letI tensorCommRing : CommRing T := inferInstance
  letI : CommSemiring T := tensorCommRing.toCommSemiring
  letI : Semiring T := tensorCommRing.toCommSemiring.toSemiring
  letI : Module T T := @Semiring.toModule T tensorCommRing.toCommSemiring.toSemiring
  let εS : T →ₐ[S] S := baseChangedPrincipalAugmentation ε
  letI : Algebra H T := Algebra.TensorProduct.rightAlgebra
  letI : Algebra H R := ε.toRingHom.toAlgebra
  letI : Algebra H S := ((algebraMap R S).comp ε.toRingHom).toAlgebra
  letI : Algebra T S := εS.toRingHom.toAlgebra
  letI : SMul H T := (Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := H)).toSMul
  letI : Module H T := @Algebra.toModule H T _ _
    (Algebra.TensorProduct.rightAlgebra (R := R) (A := S) (B := H))
  letI : IsScalarTower R H R := IsScalarTower.of_algHom ε
  letI : IsScalarTower H R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower S T S := IsScalarTower.of_algHom εS
  letI : IsScalarTower H T S := IsScalarTower.of_algebraMap_eq fun h => by
    change algebraMap R S (ε h) = εS (1 ⊗ₜ[R] h)
    exact (one_mul (algebraMap R S (ε h))).symm.trans
      (baseChangedPrincipalAugmentation_tmul (D := S) ε 1 h).symm
  let xS : RingHom.ker εS.toRingHom := ⟨1 ⊗ₜ[R] x.1, by
    change baseChangedPrincipalAugmentation ε (1 ⊗ₜ[R] x.1) = 0
    have hx : ε x.1 = 0 := x.property
    rw [baseChangedPrincipalAugmentation_tmul, hx, map_zero, mul_zero]⟩
  change splitAugmentationCotangentBaseChange (S := S) ε
    (s ⊗ₜ[R] (RingHom.ker ε.toRingHom).toCotangent x) =
    s • (RingHom.ker εS.toRingHom).toCotangent xS
  apply (splitAugmentationConormalEquiv εS).injective
  simp only [splitAugmentationCotangentBaseChange, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, map_smul]
  rw [LinearEquiv.baseChange_tmul,
    splitAugmentationConormalEquiv_toCotangent ε x,
    AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
    AlgebraTensorModule.cancelBaseChange_symm_tmul,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    KaehlerDifferential.tensorKaehlerEquiv_tmul_D, one_smul,
    splitAugmentationConormalEquiv_toCotangent εS xS]
  dsimp only [εS]
  rw [LinearEquiv.apply_symm_apply]
  change s ⊗ₜ[T] KaehlerDifferential.D S T (1 ⊗ₜ[R] x.1) =
    s • ((1 : S) ⊗ₜ[T] KaehlerDifferential.D S T (1 ⊗ₜ[R] x.1))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end VasiuICM
#print axioms VasiuICM.splitAugmentationCotangentBaseChange
#print axioms VasiuICM.splitAugmentationCotangentBaseChange_tmul_toCotangent
