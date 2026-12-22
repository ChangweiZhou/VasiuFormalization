import RequestProject.Reuse.AnthropicKaehlerModule

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Equality transport with the ORIGINAL structural K-actions on sections. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

def originalSectionsEqLinearEquiv {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) (U V : X.Opens) (h : U = V) :
    letI := sX.sectionsAlgebra U
    letI := sX.sectionsAlgebra V
    letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
    letI : Module K Γ(M,V) := Module.compHom _ (algebraMap K Γ(X,V))
    Γ(M,U) ≃ₗ[K] Γ(M,V) := by
  subst V
  letI := sX.sectionsAlgebra U
  letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
  exact LinearEquiv.refl K Γ(M,U)

theorem originalSectionsEqLinearEquiv_apply {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) (U V : X.Opens) (h : U = V)
    (s : Γ(M,U)) :
    originalSectionsEqLinearEquiv sX M U V h s = M.presheaf.map (eqToHom h.symm).op s := by
  subst V
  change s = M.presheaf.map (𝟙 (op U)) s
  rw [CategoryTheory.Functor.map_id]
  rfl

end VasiuICM
#print axioms VasiuICM.originalSectionsEqLinearEquiv_apply
