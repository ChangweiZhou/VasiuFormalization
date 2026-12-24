import RequestProject.Vasiu.HomogeneousMapComponentCommutation
import Mathlib.Algebra.Exact.Basic

/-! Exact extraction of one homogeneous degree from actual exact maps.
No localization or existence of a localized grading is assumed or asserted. -/
noncomputable section
universe u v w z
namespace VasiuICM
variable {M : Type u} [AddCommMonoid M] {N : Type v} [AddCommMonoid N]
variable {P : Type w} [AddCommMonoid P]
variable {ι : Type z} [DecidableEq ι]
variable {σ : Type*} [SetLike σ M] [AddSubmonoidClass σ M]
variable {τ : Type*} [SetLike τ N] [AddSubmonoidClass τ N]
variable {υ : Type*} [SetLike υ P] [AddSubmonoidClass υ P]
variable (ℳ : ι → σ) [DirectSum.Decomposition ℳ]
variable (𝒩 : ι → τ) [DirectSum.Decomposition 𝒩]
variable (gradP : ι → υ) [DirectSum.Decomposition gradP]

def homogeneousAddComponentMap (f : M →+ N)
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i) (n : ι) : ℳ n →+ 𝒩 n where
  toFun x := ⟨f x,hf n x x.property⟩
  map_zero' := Subtype.ext f.map_zero
  map_add' x y := Subtype.ext (f.map_add x y)

theorem homogeneous_fixedDegree_exact (f : M →+ N) (g : N →+ P)
    (hf : ∀ i x, x ∈ ℳ i → f x ∈ 𝒩 i)
    (hg : ∀ i y, y ∈ 𝒩 i → g y ∈ gradP i)
    (hex : Function.Exact f g) (n : ι) :
    Function.Exact (homogeneousAddComponentMap ℳ 𝒩 f hf n)
      (homogeneousAddComponentMap 𝒩 gradP g hg n) := by
  intro y
  constructor
  · intro hy
    have hy0 : g (y : N) = 0 := congrArg (fun z : gradP n => (z : P)) hy
    obtain ⟨x,hx⟩ := (hex (y : N)).mp hy0
    refine ⟨DirectSum.decompose ℳ x n,?_⟩
    apply Subtype.ext
    change f (DirectSum.decompose ℳ x n : M) = (y : N)
    calc
      f (DirectSum.decompose ℳ x n : M) =
          (DirectSum.decompose 𝒩 (f x) n : N) :=
        homogeneousMap_decompose ℳ 𝒩 f hf n x
      _ = (DirectSum.decompose 𝒩 (y : N) n : N) :=
        congrArg (fun z : N => (DirectSum.decompose 𝒩 z n : N)) hx
      _ = (y : N) := DirectSum.decompose_of_mem_same 𝒩 y.property
  · rintro ⟨x,rfl⟩
    apply Subtype.ext
    exact hex.apply_apply_eq_zero (x : M)

end VasiuICM
#print axioms VasiuICM.homogeneous_fixedDegree_exact
