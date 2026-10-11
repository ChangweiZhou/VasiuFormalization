import RequestProject.Vasiu.IdentityChartAugmentation
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Base-linear restriction of actual pushforward sections

The map is literal sheaf restriction, with the base scalar action induced
by the actual scheme morphism on functions.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace VasiuICM.IdentityChart

variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
  (U : X.affineOpens) (V : S.affineOpens) (hUV : U.1 ≤ p ⁻¹ᵁ V.1)

def pushforwardChartRestriction :
    letI := coefficientAlgebra p U V hUV
    letI : Module Γ(S, V.1) Γ(M, U.1) :=
      Module.compHom _ (algebraMap Γ(S, V.1) Γ(X, U.1))
    Γ((Scheme.Modules.pushforward p).obj M, V.1) →ₗ[Γ(S, V.1)] Γ(M, U.1) := by
  letI := coefficientAlgebra p U V hUV
  letI : Module Γ(S, V.1) Γ(M, U.1) :=
    Module.compHom _ (algebraMap Γ(S, V.1) Γ(X, U.1))
  refine
    { toFun := M.presheaf.map (homOfLE hUV).op
      map_add' := fun x y => map_add _ x y
      map_smul' := ?_ }
  intro a x
  exact M.map_smul (homOfLE hUV) ((p.app V.1).hom a) x

end VasiuICM.IdentityChart

#print axioms VasiuICM.IdentityChart.pushforwardChartRestriction
