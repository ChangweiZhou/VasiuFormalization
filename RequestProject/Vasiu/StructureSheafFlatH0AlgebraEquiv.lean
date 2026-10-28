import RequestProject.Vasiu.StructureSheafFlatH0RingReadback
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Equiv

/-! Actual flat scalar extension of the original global SECTION ALGEBRA.
The scalar structures are exactly the original appLE maps used by
baseSections. Multiplication and the unit are checked on pure tensors. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.ActualCech
variable {X S T : Scheme.{u}} [IsAffine S] [IsAffine T]

def structureGlobalSectionsAlgebra {Y Z : Scheme.{u}} (p : Y ⟶ Z) :
    Algebra Γ(Z,⊤) Γ(Y,⊤) := (p.appLE ⊤ ⊤ (by simp)).hom.toAlgebra

theorem structureSheaf_flat_H0_algebraEquiv
    (p : X ⟶ S) [QuasiCompact p] [IsSeparated p] (g : T ⟶ S) :
    let f := pullback.fst p g
    let q := pullback.snd p g
    letI : Algebra Γ(S,⊤) Γ(T,⊤) := structureGlobalSectionsAlgebra g
    letI : Algebra Γ(S,⊤) Γ(X,⊤) := structureGlobalSectionsAlgebra p
    letI : Algebra Γ(T,⊤) Γ(pullback p g,⊤) := structureGlobalSectionsAlgebra q
    Module.Flat Γ(S,⊤) Γ(T,⊤) →
      ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ(X,⊤) ≃ₐ[Γ(T,⊤)] Γ(pullback p g,⊤),
        ∀ (d : Γ(T,⊤)) (s : Γ(X,⊤)),
          E (d ⊗ₜ[Γ(S,⊤)] s) = q.appTop.hom d * f.appTop.hom s := by
  dsimp only
  let f := pullback.fst p g
  let q := pullback.snd p g
  let R := Γ(S,⊤)
  let D := Γ(T,⊤)
  let B := Γ(X,⊤)
  let C := Γ(pullback p g,⊤)
  letI : Algebra R D := structureGlobalSectionsAlgebra g
  letI : Algebra R B := structureGlobalSectionsAlgebra p
  letI : Algebra D C := structureGlobalSectionsAlgebra q
  intro hflat
  obtain ⟨E,hE⟩ := structureModule_flat_H0_baseChange_ringReadback p g hflat
  let L : D ⊗[R] B ≃ₗ[D] C := E
  have hL (d : D) (s : B) : L (d ⊗ₜ[R] s) = q.appTop.hom d * f.appTop.hom s :=
    hE d s
  have hone : L 1 = 1 := by
    change L ((1 : D) ⊗ₜ[R] (1 : B)) = 1
    rw [hL,map_one,map_one,mul_one]
  have hmul : ∀ x y : D ⊗[R] B, L (x * y) = L x * L y := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => intro y; simp only [zero_mul,map_zero,zero_mul]
    | add x x' hx hx' =>
        intro y
        rw [add_mul,map_add,hx,hx',map_add,add_mul]
    | tmul d s =>
        intro y
        induction y using TensorProduct.induction_on with
        | zero => simp only [mul_zero,map_zero,mul_zero]
        | add y y' hy hy' => rw [mul_add,map_add,hy,hy',map_add,mul_add]
        | tmul e t =>
            rw [Algebra.TensorProduct.tmul_mul_tmul,hL,hL,hL,map_mul,map_mul]
            ac_rfl
  exact ⟨AlgEquiv.ofLinearEquiv L hone hmul,hL⟩

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.structureSheaf_flat_H0_algebraEquiv
