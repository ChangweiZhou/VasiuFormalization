import Mathlib.Algebra.Module.GradedModule

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [AddCommGroup A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) [DirectSum.Decomposition 𝒜]
variable {J : Type w} (d : J → ℤ)

/-- Degree n in the finite free module with basis vector j of degree d j. -/
def shiftedFreePiece (n : ℤ) : AddSubgroup (J → A) where
  carrier := {x | ∀ j, x j ∈ 𝒜 (n-d j)}
  zero_mem' := fun j => zero_mem _
  add_mem' hx hy j := add_mem (hx j) (hy j)
  neg_mem' hx j := neg_mem (hx j)

def shiftedFreeProjection (n : ℤ) : (J → A) →+ (J → A) where
  toFun x j := DirectSum.decompose 𝒜 (x j) (n-d j)
  map_zero' := by ext j; simp
  map_add' x y := by ext j; simp

@[simp] theorem shiftedFreeProjection_apply (n : ℤ) (x : J → A) (j : J) :
    shiftedFreeProjection 𝒜 d n x j =
      (DirectSum.decompose 𝒜 (x j) (n-d j) : A) := rfl

theorem shiftedFreeProjection_of_mem {m : ℤ} (x : J → A)
    (hx : x ∈ shiftedFreePiece 𝒜 d m) (n : ℤ) :
    shiftedFreeProjection 𝒜 d n x = if n = m then x else 0 := by
  classical
  ext j
  by_cases h : n = m
  · subst n
    simpa using! DirectSum.decompose_of_mem_same 𝒜 (hx j)
  · have h' : m-d j ≠ n-d j := by
      intro he
      apply h
      have hh := congrArg (fun z : ℤ => z + d j) he
      simpa using! hh.symm
    simpa [h] using! DirectSum.decompose_of_mem_ne 𝒜 (hx j) h'

/-- The degree-n projection of an actual direct sum is its n-th component. -/
theorem shiftedFreeProjection_coe (n : ℤ)
    (x : ⨁ m : ℤ, shiftedFreePiece 𝒜 d m) :
    shiftedFreeProjection 𝒜 d n (DirectSum.coeAddMonoidHom (shiftedFreePiece 𝒜 d) x) =
      (x n : J → A) := by
  classical
  let ev : (⨁ m : ℤ, shiftedFreePiece 𝒜 d m) →+ (J → A) :=
    { toFun := fun z => (z n : J → A)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h : (shiftedFreeProjection 𝒜 d n).comp
      (DirectSum.coeAddMonoidHom (shiftedFreePiece 𝒜 d)) = ev := by
    apply DirectSum.addHom_ext
    intro m z
    change shiftedFreeProjection 𝒜 d n
      (DirectSum.coeAddMonoidHom (shiftedFreePiece 𝒜 d) (DirectSum.of (fun m => ↥(shiftedFreePiece 𝒜 d m)) m z)) =
        (DirectSum.of (fun m => ↥(shiftedFreePiece 𝒜 d m)) m z n : J → A)
    rw [DirectSum.coeAddMonoidHom_of,
      shiftedFreeProjection_of_mem 𝒜 d z z.property n, DirectSum.coe_of_apply]
    simp only [eq_comm]
    split_ifs <;> rfl
  exact DFunLike.congr_fun h x

end VasiuICM
#print axioms VasiuICM.shiftedFreeProjection_coe
