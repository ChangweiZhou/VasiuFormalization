import RequestProject.Vasiu.FiniteShiftedFreeGeneratingMap
import RequestProject.Vasiu.FiniteShiftedFreeGradedAction
import RequestProject.Vasiu.HomogeneousKernelFiniteGenerators

/-! One actual finite shifted-free syzygy step over a noetherian graded ring.
The kernel is finite and homogeneous, not assumed free or projective. -/
noncomputable section
universe u v w
open DirectSum
namespace VasiuICM
variable {A : Type u} [Ring A]
variable {M : Type v} [AddCommGroup M] [Module A M]

/-- The literal finite linear combination map attached to a finite set of vectors. -/
def homogeneousFinsetMap (s : Finset M) : (s → A) →ₗ[A] M :=
  Fintype.linearCombination A (fun x : s => (x : M))

variable {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℤ → σ) [DirectSum.Decomposition 𝒜] [SetLike.GradedMul 𝒜]
variable {τ : Type*} [SetLike τ M] [AddSubgroupClass τ M]
variable (ℳ : ℤ → τ) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]

theorem homogeneousSubmodule_exists_finite_shifted_step [IsNoetherianRing A]
    (P : Submodule A M) (hP : P.IsHomogeneous ℳ) (hfg : P.FG) :
    ∃ (s : Finset M) (d : s → ℤ),
      (∀ x : s, (x : M) ∈ ℳ (d x)) ∧
      LinearMap.range (homogeneousFinsetMap (A := A) s) = P ∧
      (homogeneousFinsetMap (A := A) s).ker.IsHomogeneous (shiftedFreePiece 𝒜 d) ∧
      (homogeneousFinsetMap (A := A) s).ker.FG ∧
      (∀ (n : ℤ) (x : s → A),
        homogeneousFinsetMap s
          (DirectSum.decompose (shiftedFreePiece 𝒜 d) x n : s → A) =
        (DirectSum.decompose ℳ (homogeneousFinsetMap s x) n : M)) := by
  classical
  obtain ⟨s,hs,hsh⟩ := homogeneousSubmodule_exists_finset_generators ℳ P hP hfg
  choose d hd using (fun x : s => hsh (x : M) x.property)
  have hcomp : ∀ (n : ℤ) (x : s → A),
      homogeneousFinsetMap s
        (DirectSum.decompose (shiftedFreePiece 𝒜 d) x n : s → A) =
        (DirectSum.decompose ℳ (homogeneousFinsetMap s x) n : M) :=
    shiftedFreeGeneratingMap_decompose 𝒜 ℳ d (fun x : s => (x : M)) hd
  refine ⟨s,d,hd,?_,?_,?_,hcomp⟩
  · rw [homogeneousFinsetMap,Fintype.range_linearCombination]
    simpa only [Subtype.range_coe_subtype,Set.setOf_mem_eq] using! hs
  · exact linearMap_kernel_isHomogeneous_of_components
      (shiftedFreePiece 𝒜 d) ℳ (homogeneousFinsetMap s) hcomp
  · exact IsNoetherian.noetherian _

end VasiuICM
#print axioms VasiuICM.homogeneousSubmodule_exists_finite_shifted_step
