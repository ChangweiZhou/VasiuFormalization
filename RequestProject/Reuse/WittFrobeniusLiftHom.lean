import RequestProject.Reuse.WittFrobeniusGhostExists

noncomputable section
namespace VasiuICM
variable (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A] (σ : A →+* A)
variable (hp : IsRegular (p : A)) (hσ : ∀ a : A, (p : A) ∣ σ a - a^p)

def wittFrobeniusLiftFun (x : A) : WittVector p A :=
  Classical.choose (wittFrobeniusGhost_exists p A σ hp hσ x)

theorem wittFrobeniusLiftFun_ghost (x : A) (n : ℕ) :
    WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ x) = σ^[n] x :=
  Classical.choose_spec (wittFrobeniusGhost_exists p A σ hp hσ x) n

def wittFrobeniusLiftHom : A →+* WittVector p A where
  toFun := wittFrobeniusLiftFun p A σ hp hσ
  map_zero' := by
    apply wittGhost_injective_of_regular p A hp
    funext n
    change WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ 0) =
      WittVector.ghostComponent n 0
    rw [wittFrobeniusLiftFun_ghost, map_zero]
    exact (σ^n).map_zero
  map_one' := by
    apply wittGhost_injective_of_regular p A hp
    funext n
    change WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ 1) =
      WittVector.ghostComponent n 1
    rw [wittFrobeniusLiftFun_ghost, map_one]
    exact (σ^n).map_one
  map_add' x y := by
    apply wittGhost_injective_of_regular p A hp
    funext n
    change WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ (x+y)) =
      WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ x +
        wittFrobeniusLiftFun p A σ hp hσ y)
    rw [map_add, wittFrobeniusLiftFun_ghost, wittFrobeniusLiftFun_ghost,
      wittFrobeniusLiftFun_ghost]
    exact (σ^n).map_add x y
  map_mul' x y := by
    apply wittGhost_injective_of_regular p A hp
    funext n
    change WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ (x*y)) =
      WittVector.ghostComponent n (wittFrobeniusLiftFun p A σ hp hσ x *
        wittFrobeniusLiftFun p A σ hp hσ y)
    rw [map_mul, wittFrobeniusLiftFun_ghost, wittFrobeniusLiftFun_ghost,
      wittFrobeniusLiftFun_ghost]
    exact (σ^n).map_mul x y

theorem wittFrobeniusLiftHom_ghost (x : A) (n : ℕ) :
    WittVector.ghostComponent n (wittFrobeniusLiftHom p A σ hp hσ x) = σ^[n] x :=
  wittFrobeniusLiftFun_ghost p A σ hp hσ x n

end VasiuICM
