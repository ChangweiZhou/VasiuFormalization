import RequestProject.Reuse.NativePairGlobalScalarRecovery
import RequestProject.Reuse.FlatRegularPair
import Mathlib.RingTheory.Flat.Stability
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
namespace VasiuICM
variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]
variable (x y : A) (hx : IsSMulRegular A x) (hy : IsSMulRegular (QuotSMulTop x A) y)

/-- The preimage of the actual two-open base is the literal two-open of the scalar images. -/
theorem flatPairOpen_preimage :
    (Spec.map (CommRingCat.ofHom (algebraMap A B))) ⁻¹ᵁ
      pairOpen (CommRingCat.of A) x y =
      pairOpen (CommRingCat.of B) (algebraMap A B x) (algebraMap A B y) := rfl

/-- Canonical native scalar recovery for any flat algebra; no finite-basis premise. -/
def flatAlgebraPairGlobalSectionEquiv :
    B ≃+* Γ(pairOpen (CommRingCat.of B) (algebraMap A B x) (algebraMap A B y),⊤) :=
  pairGlobalSectionEquiv (CommRingCat.of B) _ _
    (flat_regularPair A B x y hx hy).1 (flat_regularPair A B x y hx hy).2

theorem flatAlgebraPairGlobalSectionEquiv_apply (b : B) :
    flatAlgebraPairGlobalSectionEquiv A B x y hx hy b =
      pairGlobalSectionMap (CommRingCat.of B) (algebraMap A B x) (algebraMap A B y) b := rfl

/-- The tensor-square case uses produced tensor flatness, not a new flatness assumption. -/
def flatTensorPairGlobalSectionEquiv :
    (B ⊗[A] B) ≃+* Γ(pairOpen (CommRingCat.of (B ⊗[A] B))
      (algebraMap A (B ⊗[A] B) x) (algebraMap A (B ⊗[A] B) y),⊤) := by
  letI : Module.Flat A (B ⊗[A] B) := Module.Flat.trans A B (B ⊗[A] B)
  exact flatAlgebraPairGlobalSectionEquiv A (B ⊗[A] B) x y hx hy

theorem flatTensorPairGlobalSectionEquiv_apply (b : B ⊗[A] B) :
    flatTensorPairGlobalSectionEquiv A B x y hx hy b =
      pairGlobalSectionMap (CommRingCat.of (B ⊗[A] B))
        (algebraMap A (B ⊗[A] B) x) (algebraMap A (B ⊗[A] B) y) b := rfl

include hx hy in
theorem flatTensorPairGlobalSectionMap_bijective :
    Function.Bijective (pairGlobalSectionMap (CommRingCat.of (B ⊗[A] B))
      (algebraMap A (B ⊗[A] B) x) (algebraMap A (B ⊗[A] B) y)) :=
  (flatTensorPairGlobalSectionEquiv A B x y hx hy).bijective

end VasiuICM
#print axioms VasiuICM.flatPairOpen_preimage
#print axioms VasiuICM.flatAlgebraPairGlobalSectionEquiv
#print axioms VasiuICM.flatAlgebraPairGlobalSectionEquiv_apply
#print axioms VasiuICM.flatTensorPairGlobalSectionEquiv
#print axioms VasiuICM.flatTensorPairGlobalSectionEquiv_apply

#print axioms VasiuICM.flatTensorPairGlobalSectionMap_bijective
