import RequestProject.Vasiu.OriginalDivisorLocalTrivialization
import RequestProject.Vasiu.TrivializedSheafTensorSections
import RequestProject.Vasiu.OriginalPrincipalPartsOpenSections

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Produced local source-of-base-change comparison
for the ORIGINAL positive-divisor pushforward. Not yet a pushforward BC iso. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
open Scheme.Modules

/-- Names the canonical section comparison including its literal readback. -/
def NativePullbackTopComparison {S T : Scheme.{u}} (g : T ⟶ S) (M : S.Modules) : Prop :=
  letI : Algebra Γ(S,⊤) Γ(T,⊤) := g.appTop.hom.toAlgebra
  ∃ E : Γ(T,⊤) ⊗[Γ(S,⊤)] Γ(M,⊤) ≃ₗ[Γ(T,⊤)]
      Γ((Scheme.Modules.pullback g).obj M,⊤),
    ∀ d s, E (d ⊗ₜ[Γ(S,⊤)] s) = d •
      (show Γ((Scheme.Modules.pullback g).obj M,⊤) from
        pullbackLocalSection g (L := M) (U := ⊤) s)

attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Exact relation to ORIGINAL sections over W; the coefficient ring iso is
explicit, and the target carries its native Γ(S,W) module structure. -/
def restrictionTopSectionsSemilinearEquiv {S : Scheme.{u}}
    (F : S.Modules) (W : S.Opens) :
    Γ(F.restrict W.ι,⊤)
      ≃ₛₗ[RingHomClass.toRingHom (openRestrictionCoefficientIso W).commRingCatIsoToRingEquiv]
    Γ(F,W) := by
  letI := openRestrictionSectionModule F W
  let e := openRestrictionTopLinearEquiv F W
  exact
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun r x => e.map_smul r x }

namespace AbelianSchemeCore
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- One produced affine W around s works for EVERY target scheme and morphism
into W, for the specified positive pole order. No target flatness is assumed. -/
theorem exists_identityDivisor_original_local_pullbackTop_comparison
    (s : Spec (.of R)) (n : ℕ) :
    ∃ W : (Spec (.of R)).Opens, IsAffineOpen W ∧ s ∈ W ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ W.toScheme),
        NativePullbackTopComparison g
          (((pushforward A.hom).obj (A.identityDivisorModule (n+1))).restrict W.ι) := by
  obtain ⟨W,hW,hs,⟨J⟩⟩ := A.exists_identityDivisor_positive_original_local_trivialization s n
  refine ⟨W,hW,hs,?_⟩
  intro T g
  exact exists_trivializedSheaf_tensor_sections g _ J

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.restrictionTopSectionsSemilinearEquiv
#print axioms VasiuICM.AbelianSchemeCore.exists_identityDivisor_original_local_pullbackTop_comparison
