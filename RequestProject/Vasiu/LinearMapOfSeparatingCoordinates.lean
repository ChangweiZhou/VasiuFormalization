import Mathlib.LinearAlgebra.Pi
noncomputable section
universe u
namespace VasiuICM

def linearMapOfSeparatingCoordinates {R A B : Type u} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    {D : ℕ → Type u} [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (e : ∀ n, B →ₗ[R] D n)
    (he : ∀ x y : B, (∀ n, e n x = e n y) → x = y)
    (F : A → B) (L : ∀ n, A →ₗ[R] D n)
    (h : ∀ n x, e n (F x) = L n x) : A →ₗ[R] B where
  toFun := F
  map_add' x y := by
    apply he
    intro n
    rw [map_add,h,h,h,map_add]
  map_smul' r x := by
    apply he
    intro n
    rw [map_smul,h,h,map_smul]
    rfl

end VasiuICM
#print axioms VasiuICM.linearMapOfSeparatingCoordinates
