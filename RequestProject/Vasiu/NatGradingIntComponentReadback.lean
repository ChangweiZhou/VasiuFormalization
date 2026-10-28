import RequestProject.Vasiu.NatGradingIntExtension
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

noncomputable section
universe u v
open DirectSum
namespace VasiuICM
variable {A : Type u} [AddCommGroup A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [DirectSum.Decomposition 𝒜]

theorem natGradingInt_decompose_nat (n : ℕ) (x : A) :
    (DirectSum.decompose (natGradingIntPiece 𝒜) x (n : ℤ) : A) =
      (DirectSum.decompose 𝒜 x n : A) := by
  classical
  revert x
  refine DirectSum.Decomposition.inductionOn 𝒜 ?_ ?_ ?_
  · simp
  · intro k z
    rw [DirectSum.decompose_of_mem (natGradingIntPiece 𝒜)
      (show (z : A) ∈ natGradingIntPiece 𝒜 (k : ℤ) from z.property),
      DirectSum.decompose_coe]
    simp only [DirectSum.coe_of_apply,Int.natCast_inj]
    split_ifs <;> rfl
  · intro x y hx hy
    simpa only [DirectSum.decompose_add,DirectSum.add_apply,AddMemClass.coe_add]
      using congrArg₂ (· + ·) hx hy

theorem natGradingInt_decompose_negSucc (n : ℕ) (x : A) :
    (DirectSum.decompose (natGradingIntPiece 𝒜) x (Int.negSucc n) : A) = 0 :=
  (DirectSum.decompose (natGradingIntPiece 𝒜) x (Int.negSucc n)).property

theorem homogeneousSubmodule_natGradingInt {R : Type*} [Semiring R] [Module R A]
    (P : Submodule R A) (hP : P.IsHomogeneous 𝒜) :
    P.IsHomogeneous (natGradingIntPiece 𝒜) := by
  intro n x hx
  cases n with
  | ofNat n =>
      exact (congrArg (fun a : A => a ∈ P)
        (natGradingInt_decompose_nat 𝒜 n x)).mpr (hP n hx)
  | negSucc n =>
      exact (congrArg (fun a : A => a ∈ P)
        (natGradingInt_decompose_negSucc 𝒜 n x)).mpr P.zero_mem

end VasiuICM
#print axioms VasiuICM.natGradingInt_decompose_nat
#print axioms VasiuICM.homogeneousSubmodule_natGradingInt
