import RequestProject.Vasiu.ModuleGlobalFrameIso
import RequestProject.Reuse.AnthropicKaehlerModule
import RequestProject.Vasiu.AffineH1RingRestrictions

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Multiplication by the SAME supplied global section is K-linear for the
original structural action and commutes with literal original restrictions.
No replacement frame or coordinate-compatibility premise is used. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite ArithCoh.Geom
namespace VasiuICM

def originalGlobalFrameScalarSections {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) (ω : Γ(M,⊤)) (U : X.Opens) :
    letI := sX.sectionsAlgebra U
    letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
    Γ(X,U) →ₗ[K] Γ(M,U) := by
  letI := sX.sectionsAlgebra U
  letI : Module K Γ(M,U) := Module.compHom _ (algebraMap K Γ(X,U))
  refine { toFun := fun c => c • M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω
           map_add' := fun c d => add_smul c d _
           map_smul' := ?_ }
  intro k c
  change (algebraMap K Γ(X,U) k * c) •
      (show Γ(M,U) from M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω) =
    algebraMap K Γ(X,U) k • (c •
      (show Γ(M,U) from M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω))
  exact mul_smul _ _ _

theorem originalGlobalFrameScalarSections_restrict
    {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of K)) (M : X.Modules) (ω : Γ(M,⊤))
    {U V : X.Opens} (h : V ≤ U) (c : Γ(X,U)) :
    originalGlobalFrameScalarSections sX M ω V (resO h c) =
      M.presheaf.map (homOfLE h).op (originalGlobalFrameScalarSections sX M ω U c) := by
  change resO h c • M.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op ω =
    M.presheaf.map (homOfLE h).op
      (c • M.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ω)
  rw [M.map_smul]
  congr 1
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp]
  rfl

end VasiuICM
#print axioms VasiuICM.originalGlobalFrameScalarSections_restrict
