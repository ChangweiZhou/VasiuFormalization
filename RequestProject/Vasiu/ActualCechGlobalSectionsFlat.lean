import RequestProject.Vasiu.ActualCechH0Kernel
import RequestProject.Vasiu.FlatCokernelKernelTensor

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
  {ι : Type u} (U : ι → X.Opens) (hcover : iSup U = ⊤)

include hcover in
/-- Literal global sections are flat when the actual Cech terms and first
cokernel are flat. No sheaf-cohomology comparison is assumed. -/
theorem globalSections_flat_of_flat_cokernel
    [Module.Flat Γ(S,⊤) (C0 p M U)] [Module.Flat Γ(S,⊤) (C1 p M U)]
    [Module.Flat Γ(S,⊤) ((C1 p M U) ⧸ LinearMap.range (differential p M U))] :
    Module.Flat Γ(S,⊤) (baseSections p M ⊤) := by
  letI : Module.Flat Γ(S,⊤) (LinearMap.ker (differential p M U)) :=
    flat_kernel_of_flat_cokernel (differential p M U)
  exact Module.Flat.of_linearEquiv (globalSectionsKernelEquiv p M U hcover)

end VasiuICM.ActualCech
#print axioms VasiuICM.ActualCech.globalSections_flat_of_flat_cokernel
