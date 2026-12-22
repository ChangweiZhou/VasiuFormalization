import RequestProject.Reuse.AnthropicKaehlerModule

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal restrictions with the original structural scalar action. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

def originalSectionsRestrictionLinear {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) {U V : X.Opens} (h : V ≤ U) :
    letI := sX.sectionsAlgebra U
    letI := sX.sectionsAlgebra V
    letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
    letI : Module K Γ(M,V) := Module.compHom _ (algebraMap K Γ(X,V))
    Γ(M,U) →ₗ[K] Γ(M,V) := by
  letI := sX.sectionsAlgebra U
  letI := sX.sectionsAlgebra V
  letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
  letI : Module K Γ(M,V) := Module.compHom _ (algebraMap K Γ(X,V))
  refine { toFun := fun z => M.presheaf.map (homOfLE h).op z
           map_add' := fun a b => map_add _ a b
           map_smul' := ?_ }
  intro k z
  change M.presheaf.map (homOfLE h).op (algebraMap K Γ(X,U) k • z) =
    algebraMap K Γ(X,V) k • (show Γ(M,V) from M.presheaf.map (homOfLE h).op z)
  rw [M.map_smul]
  have hc := congrArg (fun φ => φ.hom k)
    (sX.constToPresheaf.naturality (homOfLE h).op)
  exact congrArg (fun a : Γ(X,V) => a •
    (show Γ(M,V) from M.presheaf.map (homOfLE h).op z)) hc.symm

theorem originalSectionsRestrictionLinear_apply
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) {U V : X.Opens} (h : V ≤ U)
    (z : Γ(M,U)) :
    originalSectionsRestrictionLinear sX M h z = M.presheaf.map (homOfLE h).op z := rfl

end VasiuICM
#print axioms VasiuICM.originalSectionsRestrictionLinear
