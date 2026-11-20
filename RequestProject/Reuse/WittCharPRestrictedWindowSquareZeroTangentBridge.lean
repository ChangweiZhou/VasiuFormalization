import RequestProject.Reuse.AugmentationNilAlgebraSquareZeroBridge
import RequestProject.Reuse.WittCharPRestrictedWindowNilFunctor
import RequestProject.Reuse.WittCharPModuleChosenTangentTensorAtBase
import RequestProject.Reuse.WittCharPAugmentationNilFunctorReadback

/-!
Status: accepted M1910–M1916 source; see
verification/publication-20261107-M1916/STATUS_ERRATUM.json. The original
drafting-status header was replaced comment-only after publication; the
recorded accepted_sha256 refers to the pre-edit bytes at commit de0c8c21.

The actual window functor maps give G(X) ≃+ t_G(X), where t_G is the
EXISTING chosen tangent functor on the native underlying A-module of X.
The optional tensor readback uses exactly the existing chosen tangent
Module actions and alpha_X; no Module structure is put on arbitrary G(X).
There is no coordinate bijection, representation, basis, or assertion
that G is additive on sets of algebra morphisms.
-/
noncomputable section
open CategoryTheory TensorProduct

namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ) ^ n = ⊥)
variable (W : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))
-- Deliberately common uA, matching the derivative and rank-one donors.
variable (X : AugmentationNilAlgebra.{uA,uA} A)
  (hmul : ∀ x y : X, x * y = 0)
local instance charXSquareZeroTangentBridge : CharP (Unitization A X) p :=
  VasiuNilpotentSplitTest.characteristic A X p
local instance charWrappedXSquareZeroTangentBridge :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier X)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier X) p
local instance charASquareZeroTangentBridge :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

/-- Actual G(X) to the existing chosen tangent carrier, with no ring transport. -/
def wittCharPRestrictedWindowSquareZeroTangentEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X ≃+ (wittCharPModuleChosenTangent p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      X W.quotient_projective) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  exact AugmentationNilAlgebra.squareZeroFunctorAddEquiv A X hmul
    ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W)

/-- Forward readback is the actual map on the identity-on-carrier hom. -/
theorem wittCharPRestrictedWindowSquareZeroTangentEquiv_toAddMonoidHom :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).toAddMonoidHom =
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
      (X := X) (Y := squareZeroModuleNilObject A X)
      (AugmentationNilAlgebra.toSquareZero A X hmul)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

/-- Reverse readback is the actual map on the reverse native algebra hom. -/
theorem wittCharPRestrictedWindowSquareZeroTangentEquiv_symm_toAddMonoidHom :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).symm.toAddMonoidHom =
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
      (X := squareZeroModuleNilObject A X) (Y := X)
      (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

/-- Native chosen-cokernel readback, retaining X.nilpotent on the source
and the wrapper's existing chosen bound on the target. -/
theorem wittCharPRestrictedWindowSquareZeroTangentEquiv_native :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).toAddMonoidHom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X X.nilpotent
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      (VasiuSquareZeroModule.Carrier X) (squareZeroModuleNilObject A X).nilpotent
      (AugmentationNilAlgebra.toSquareZero A X hmul) W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  exact wittCharPAugmentationNilFunctor_map_hom p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X (squareZeroModuleNilObject A X)
    (AugmentationNilAlgebra.toSquareZero A X hmul) W.quotient_projective

/-- This is additive, not an invented linear equivalence on G(X).
Only t_G(X), t_G(A), and the tensor product use Module structures, and the
two tangent structures below are exactly the existing chosen ones. -/
def wittCharPRestrictedWindowSquareZeroTensorAddEquiv :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X ≃+ X ⊗[A] (wittCharPModuleChosenTangent p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      A W.quotient_projective) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  exact (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).trans
    (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      X W.quotient_projective).toAddEquiv

/-- Exact alpha_X-after-G(toSquareZero) readback, under native chosen actions. -/
theorem wittCharPRestrictedWindowSquareZeroTensorAddEquiv_apply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective;
  ∀ z : ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X,
    wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul z =
      (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      X W.quotient_projective)
        ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
          (X := X) (Y := squareZeroModuleNilObject A X)
          (AugmentationNilAlgebra.toSquareZero A X hmul)).hom z) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective
  intro z
  rfl

end VasiuICM

-- Commands for later focused checking, not evidence of a run.
set_option pp.universes true
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_toAddMonoidHom
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_toAddMonoidHom
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_symm_toAddMonoidHom
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_symm_toAddMonoidHom
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_native
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTangentEquiv_native
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTensorAddEquiv
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTensorAddEquiv
#check @VasiuICM.wittCharPRestrictedWindowSquareZeroTensorAddEquiv_apply
#print axioms VasiuICM.wittCharPRestrictedWindowSquareZeroTensorAddEquiv_apply
