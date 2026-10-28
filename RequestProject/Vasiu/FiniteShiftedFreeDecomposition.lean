import RequestProject.Vasiu.FiniteShiftedFreeComponents

noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [AddCommGroup A]
variable {σ : Type v} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) [DirectSum.Decomposition 𝒜]
variable {J : Type w} [Fintype J] (d : J → ℤ)

/-- The actual finite-support decomposition of a shifted finite free vector. -/
def shiftedFreeDecompose (x : J → A) : ⨁ n : ℤ, shiftedFreePiece 𝒜 d n := by
  classical
  let s : Finset ℤ := Finset.univ.biUnion fun j =>
    (DirectSum.decompose 𝒜 (x j)).support.image (fun k => k + d j)
  refine ⟨fun n => ⟨shiftedFreeProjection 𝒜 d n x,
    fun j => (DirectSum.decompose 𝒜 (x j) (n-d j)).property⟩,
    Trunc.mk ⟨s.val,?_⟩⟩
  intro n
  by_cases hn : n ∈ s
  · exact Or.inl hn
  · right
    apply Subtype.ext
    funext j
    change (DirectSum.decompose 𝒜 (x j) (n-d j) : A) = 0
    have hnot : n-d j ∉ (DirectSum.decompose 𝒜 (x j)).support := by
      intro hk
      apply hn
      apply Finset.mem_biUnion.mpr
      refine ⟨j,Finset.mem_univ j,?_⟩
      exact Finset.mem_image.mpr ⟨n-d j,hk,sub_add_cancel n (d j)⟩
    have hz : DirectSum.decompose 𝒜 (x j) (n-d j) = 0 :=
      (DFinsupp.notMem_support_iff
        (f := DirectSum.decompose 𝒜 (x j)) (i := n-d j)).mp hnot
    exact congrArg (fun z : 𝒜 (n-d j) => (z : A)) hz

@[simp] theorem shiftedFreeDecompose_apply (x : J → A) (n : ℤ) :
    (shiftedFreeDecompose 𝒜 d x n : J → A) = shiftedFreeProjection 𝒜 d n x := rfl

/-- Native decomposition instance, with arbitrary integral basis shifts. -/
instance shiftedFreePiece_decomposition :
    DirectSum.Decomposition (shiftedFreePiece 𝒜 d) where
  decompose' := shiftedFreeDecompose 𝒜 d
  left_inv x := by
    funext j
    apply (DirectSum.decompose 𝒜).injective
    apply DFinsupp.ext
    intro k
    apply Subtype.ext
    have hh := congrArg (fun z : J → A => z j)
      (shiftedFreeProjection_coe 𝒜 d (k+d j) (shiftedFreeDecompose 𝒜 d x))
    change (DirectSum.decompose 𝒜
      (DirectSum.coeAddMonoidHom (shiftedFreePiece 𝒜 d)
        (shiftedFreeDecompose 𝒜 d x) j) (k+d j-d j) : A) =
      (DirectSum.decompose 𝒜 (x j) (k+d j-d j) : A) at hh
    have hk : k+d j-d j = k := by
      rw [add_sub_assoc,sub_self,add_zero]
    exact (congrArg (fun t : ℤ =>
      (DirectSum.decompose 𝒜
        (DirectSum.coeAddMonoidHom (shiftedFreePiece 𝒜 d)
          (shiftedFreeDecompose 𝒜 d x) j) t : A) =
        (DirectSum.decompose 𝒜 (x j) t : A)) hk).mp hh
  right_inv x := by
    apply DFinsupp.ext
    intro n
    apply Subtype.ext
    exact shiftedFreeProjection_coe 𝒜 d n x

/-- Literal readback of the native homogeneous component. -/
@[simp] theorem shiftedFree_decompose_component (x : J → A) (n : ℤ) (j : J) :
    (DirectSum.decompose (shiftedFreePiece 𝒜 d) x n : J → A) j =
      (DirectSum.decompose 𝒜 (x j) (n-d j) : A) := rfl

end VasiuICM
#print axioms VasiuICM.shiftedFreePiece_decomposition
