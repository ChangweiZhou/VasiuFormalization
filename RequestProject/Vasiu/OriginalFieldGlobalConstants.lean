import RequestProject.Vasiu.ProperReducedConnectedGlobalSections
import RequestProject.Vasiu.AbelianSchemeFieldConnected
import RequestProject.Reuse.AnthropicKaehlerModule

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! All original global functions are constants under the LITERAL original
structural K-action. Properness, reducedness and connectedness are derived
from the original abelian scheme, not supplied as H0/rank hypotheses. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore

 theorem original_globalConstants_bijective
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K))) :
    Function.Bijective (A.hom.constToPresheaf.app (op ⊤)).hom := by
  letI := A.carrier_isReduced_of_field
  letI := A.carrier_connectedSpace_of_field
  have h := globalSections_scalarMap_bijective A.hom A.one A.one_hom
  change Function.Bijective
    ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appLE ⊤ ⊤ le_top).hom
  have he : A.hom.appLE ⊤ ⊤ le_top = A.hom.appTop :=
    A.hom.appLE_eq_app
  rw [he]
  change Function.Bijective (fun a : K =>
    ((Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop).hom a) at h ⊢
  exact h

 theorem original_sectionsAlgebra_global_bijective
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K))) :
    letI := A.hom.sectionsAlgebra ⊤
    Function.Bijective (algebraMap K Γ(A.carrier,⊤)) := by
  letI := A.hom.sectionsAlgebra ⊤
  exact A.original_globalConstants_bijective

 theorem exists_original_global_constant
    {K : Type u} [Field K] (A : AbelianSchemeCore (Spec (.of K)))
    (q : Γ(A.carrier,⊤)) :
    letI := A.hom.sectionsAlgebra ⊤
    ∃ a : K, algebraMap K Γ(A.carrier,⊤) a = q := by
  letI := A.hom.sectionsAlgebra ⊤
  exact A.original_sectionsAlgebra_global_bijective.surjective q

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.original_globalConstants_bijective
#print axioms VasiuICM.AbelianSchemeCore.exists_original_global_constant
