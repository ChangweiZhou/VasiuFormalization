import RequestProject.Vasiu.OriginalPrincipalPartsBoundaryLine
import RequestProject.Vasiu.BoundaryQuotientTensorInjection

/-! Specialize the checked quotient tensor chase to
one ORIGINAL witness, independently of field geometry or base-change chart
construction. The comparison target remains abstract; no new cohomological
claim is assumed or concluded beyond the stated kernel comparison. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM.AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom]
    {n : ℕ} {W : A.carrier.Opens} {ι : Type u}
    {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
    {z : Γ(A.identityPrincipalPartsModule n,W)}

theorem PrincipalPartsCechWitness.boundaryQuotient_rTensor_injective_of_comparison
    (w : A.PrincipalPartsCechWitness n W U hUW z)
    {D Qt Zt : Type u} [CommRing D] [Algebra Γ(S,⊤) D]
    [AddCommGroup Qt] [Module D Qt] [AddCommGroup Zt] [Module D Zt]
    (ct : Qt) (ψt : Qt →ₗ[D] Zt)
    (EQ : D ⊗[Γ(S,⊤)] firstCokernel A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U ≃ₗ[D] Qt)
    (E2 : D ⊗[Γ(S,⊤)] C2 A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U ≃ₗ[D] Zt)
    (hEQ : ∀ d : D, EQ (d ⊗ₜ[Γ(S,⊤)]
      PrincipalPartsCechWitness.boundaryClass A w) = d • ct)
    (hsquare : ∀ y, E2 ((firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U).baseChange D y) =
        ψt (EQ y))
    (hkernel : ∀ y : Qt, ψt y = 0 → ∃ d : D, y = d • ct) :
    Function.Injective ((PrincipalPartsCechWitness.boundaryQuotientDifferential A w).rTensor D) := by
  exact boundaryQuotient_rTensor_injective
    (PrincipalPartsCechWitness.boundaryClass A w) ct
    (firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U)
    ψt EQ E2 hEQ hsquare hkernel
    (PrincipalPartsCechWitness.boundaryQuotientDifferential A w)
    (by apply LinearMap.ext; intro q; rfl)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryQuotient_rTensor_injective_of_comparison
