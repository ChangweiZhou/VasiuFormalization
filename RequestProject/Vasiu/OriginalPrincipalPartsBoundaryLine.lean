import RequestProject.Vasiu.OriginalPrincipalPartsCechWitness
import Mathlib.LinearAlgebra.Quotient.Basic

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual original witness boundary class in the first Cech cokernel and
literal descending d1 maps. Q is NOT H1; neither Q nor its second quotient
is asserted finite, flat, or identified with a derived group here. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
namespace ActualCech
variable {X S : Scheme.{u}} (p : X ⟶ S) (M : X.Modules)
    {ι : Type u} (U : ι → X.Opens)

abbrev firstCokernel := C1 p M U ⧸ LinearMap.range (differential p M U)

/-- d1 factors through the actual first cokernel because d1d0=0. -/
def firstCokernelDifferential : firstCokernel p M U →ₗ[Γ(S,⊤)] C2 p M U :=
  (LinearMap.range (differential p M U)).liftQ (differentialOne p M U) (by
    rintro z ⟨x,rfl⟩
    exact differentialOne_differential p M U x)

@[simp] theorem firstCokernelDifferential_mkQ (z : C1 p M U) :
    firstCokernelDifferential p M U
      ((LinearMap.range (differential p M U)).mkQ z) =
    differentialOne p M U z := rfl

end ActualCech
namespace AbelianSchemeCore
open ActualCech
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]
  {n : ℕ} {W : A.carrier.Opens} {ι : Type u}
  {U : ι → A.carrier.Opens} {hUW : ∀ i, U i ≤ W}
  {z : Γ(A.identityPrincipalPartsModule n,W)}

/-- Class of the literal chosen overlap cocycle. -/
def PrincipalPartsCechWitness.boundaryClass
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    firstCokernel A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U :=
  (LinearMap.range (differential A.hom
    (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U)).mkQ
      (PrincipalPartsCechWitness.cochain A w)

/-- Concrete base-linear line map. For n=1 and a chosen principal-parts
basis generator this is the intended order-one boundary line. -/
def PrincipalPartsCechWitness.boundaryLine
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    Γ(S,⊤) →ₗ[Γ(S,⊤)] firstCokernel A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U :=
  LinearMap.toSpanSingleton Γ(S,⊤) _ (PrincipalPartsCechWitness.boundaryClass A w)

@[simp] theorem PrincipalPartsCechWitness.boundaryLine_apply
    (w : A.PrincipalPartsCechWitness n W U hUW z) (r : Γ(S,⊤)) :
    PrincipalPartsCechWitness.boundaryLine A w r =
      r • PrincipalPartsCechWitness.boundaryClass A w := rfl

theorem PrincipalPartsCechWitness.firstCokernelDifferential_boundaryClass
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U
      (PrincipalPartsCechWitness.boundaryClass A w) = 0 :=
  PrincipalPartsCechWitness.cochain_cycle A w

theorem PrincipalPartsCechWitness.firstCokernelDifferential_boundaryLine
    (w : A.PrincipalPartsCechWitness n W U hUW z) (r : Γ(S,⊤)) :
    firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U
      (PrincipalPartsCechWitness.boundaryLine A w r) = 0 := by
  rw [PrincipalPartsCechWitness.boundaryLine_apply,map_smul,
    PrincipalPartsCechWitness.firstCokernelDifferential_boundaryClass,smul_zero]

/-- Literal Q/image(boundaryLine) -> C2. No kernel or fibre-injectivity
claim is supplied; this is precisely the next map to test geometrically. -/
def PrincipalPartsCechWitness.boundaryQuotientDifferential
    (w : A.PrincipalPartsCechWitness n W U hUW z) :
    (firstCokernel A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U ⧸
        LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w))
      →ₗ[Γ(S,⊤)] C2 A.hom
        (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U :=
  (LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w)).liftQ
    (firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U) (by
        rintro q ⟨r,rfl⟩
        exact PrincipalPartsCechWitness.firstCokernelDifferential_boundaryLine A w r)

@[simp] theorem PrincipalPartsCechWitness.boundaryQuotientDifferential_mkQ
    (w : A.PrincipalPartsCechWitness n W U hUW z)
    (q : firstCokernel A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U) :
    PrincipalPartsCechWitness.boundaryQuotientDifferential A w
      ((LinearMap.range (PrincipalPartsCechWitness.boundaryLine A w)).mkQ q) =
    firstCokernelDifferential A.hom
      (SheafOfModules.unit A.carrier.ringCatSheaf : A.carrier.Modules) U q := rfl

end AbelianSchemeCore
end VasiuICM

#print axioms VasiuICM.ActualCech.firstCokernelDifferential
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryLine
#print axioms VasiuICM.AbelianSchemeCore.PrincipalPartsCechWitness.boundaryQuotientDifferential
