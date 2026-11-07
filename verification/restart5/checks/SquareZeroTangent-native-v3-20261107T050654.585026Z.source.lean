import RequestProject.Reuse.WittCharPRestrictedWindowSquareZeroTangentBridge

/- SOURCE-ONLY ORIGINAL-TYPE CONSUMER. Not compiled.
Every native exported signature is restated in full; no stand-in functor,
substitute tangent carrier, assumed inverse, or arbitrary Module structure.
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
local instance charXSquareZeroTangentConsumer : CharP (Unitization A X) p :=
  VasiuNilpotentSplitTest.characteristic A X p
local instance charWrappedXSquareZeroTangentConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier X)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier X) p
local instance charASquareZeroTangentConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  ((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X ≃+ (wittCharPModuleChosenTangent p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      X W.quotient_projective) := by
  exact wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).toAddMonoidHom =
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
      (X := X) (Y := squareZeroModuleNilObject A X)
      (AugmentationNilAlgebra.toSquareZero A X hmul)).hom := by
  exact wittCharPRestrictedWindowSquareZeroTangentEquiv_toAddMonoidHom p A k ρ hρ n hn W X hmul

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).symm.toAddMonoidHom =
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).map
      (X := squareZeroModuleNilObject A X) (Y := X)
      (AugmentationNilAlgebra.fromSquareZero A X hmul)).hom := by
  exact wittCharPRestrictedWindowSquareZeroTangentEquiv_symm_toAddMonoidHom p A k ρ hρ n hn W X hmul

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).toAddMonoidHom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn X X.nilpotent
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
      (VasiuSquareZeroModule.Carrier X) (squareZeroModuleNilObject A X).nilpotent
      (AugmentationNilAlgebra.toSquareZero A X hmul) W.quotient_projective := by
  exact wittCharPRestrictedWindowSquareZeroTangentEquiv_native p A k ρ hρ n hn W X hmul

example :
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
  exact wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul

example :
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
  exact wittCharPRestrictedWindowSquareZeroTensorAddEquiv_apply p A k ρ hρ n hn W X hmul

end VasiuICM

namespace VasiuICM.SquareZeroTangentNativeBoundary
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
local instance charXSquareZeroNativeReadback : CharP (Unitization A X) p :=
  VasiuNilpotentSplitTest.characteristic A X p
local instance charWrappedXSquareZeroNativeReadback :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier X)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier X) p
local instance charASquareZeroNativeReadback :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

/-- Actual G_W on native X retains its original chosen-bound cokernel. -/
theorem native_functor_object_carrier :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj X : Type (max uA uP)) =
    wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

/-- The chosen bound and proof in the actual native carrier are precisely
Classical.choose and Classical.choose_spec of X.nilpotent. -/
theorem native_chosen_cokernel_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  wittCharPUnitizationChosenCokernel p A k ρ hρ n hn X X.nilpotent
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective =
  wittCharPUnitizationRelativeCokernel p A k ρ hρ n hn
    X (Classical.choose X.nilpotent) (Classical.choose_spec X.nilpotent)
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

/-- The wrapper-side actual functor carrier is the EXISTING chosen tangent. -/
theorem tangent_functor_object_carrier :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj W).obj (squareZeroModuleNilObject A X) : Type (max uA uP)) =
    wittCharPModuleChosenTangent p A k ρ hρ n hn
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  rfl

/-- Forward native chosen-cokernel map with both original nilpotence proofs. -/
theorem forward_chosen_cokernel_map :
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
  exact wittCharPRestrictedWindowSquareZeroTangentEquiv_native p A k ρ hρ n hn W X hmul

/-- Reverse readback lands in X's ORIGINAL chosen-bound cokernel, through
G_W of the actual reverse nonunital algebra homomorphism. -/
theorem reverse_chosen_cokernel_map :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).symm.toAddMonoidHom =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn
      (VasiuSquareZeroModule.Carrier X) (squareZeroModuleNilObject A X).nilpotent
      W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X X.nilpotent
      (AugmentationNilAlgebra.fromSquareZero A X hmul) W.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  exact wittCharPAugmentationNilFunctor_map_hom p A k ρ hρ n hn
    W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    (squareZeroModuleNilObject A X) X
    (AugmentationNilAlgebra.fromSquareZero A X hmul) W.quotient_projective

theorem chosen_module_bodies :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective)).module A ∧
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective)).module A := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact ⟨rfl, rfl⟩

theorem chosen_module_instances :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) ∧
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  exact ⟨rfl, rfl⟩

theorem chosen_target_scalar_action :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective),
  a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X X (a • (LinearMap.id : X →ₗ[A] X)) W.quotient_projective z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  intro a z
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    X W.quotient_projective a z

theorem chosen_source_scalar_action :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective),
  a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A A (a • (LinearMap.id : A →ₗ[A] A)) W.quotient_projective z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  intro a z
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span
    A W.quotient_projective a z

theorem chosen_alpha_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective;
  (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective) =
    (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective).symm.lTensor X) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    W (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    W.hodge W.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span A W.quotient_projective
  rfl

/-- Entire tensor comparison body, exposing the native alpha_X trans/lTensor
construction under both exact chosen tangent Module instances. -/
theorem tensor_comparison_body :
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
  wittCharPRestrictedWindowSquareZeroTensorAddEquiv p A k ρ hρ n hn W X hmul =
    (wittCharPRestrictedWindowSquareZeroTangentEquiv p A k ρ hρ n hn W X hmul).trans
      ((wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn
        W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span X W.quotient_projective).trans
        ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn
          W W.hodge W.ideal_hodge W.divided W.frobenius W.ideal_action W.divided_span W.quotient_projective).symm.lTensor X)).toAddEquiv := by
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
  rfl

end VasiuICM.SquareZeroTangentNativeBoundary

-- Established proof-inclusive compact printer settings. Not executed here.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.SquareZeroTangentNativeBoundary.native_functor_object_carrier
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.native_functor_object_carrier
#check @VasiuICM.SquareZeroTangentNativeBoundary.native_chosen_cokernel_body
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.native_chosen_cokernel_body
#check @VasiuICM.SquareZeroTangentNativeBoundary.tangent_functor_object_carrier
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.tangent_functor_object_carrier
#check @VasiuICM.SquareZeroTangentNativeBoundary.forward_chosen_cokernel_map
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.forward_chosen_cokernel_map
#check @VasiuICM.SquareZeroTangentNativeBoundary.reverse_chosen_cokernel_map
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.reverse_chosen_cokernel_map
#check @VasiuICM.SquareZeroTangentNativeBoundary.chosen_module_bodies
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.chosen_module_bodies
#check @VasiuICM.SquareZeroTangentNativeBoundary.chosen_module_instances
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.chosen_module_instances
#check @VasiuICM.SquareZeroTangentNativeBoundary.chosen_target_scalar_action
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.chosen_target_scalar_action
#check @VasiuICM.SquareZeroTangentNativeBoundary.chosen_source_scalar_action
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.chosen_source_scalar_action
#check @VasiuICM.SquareZeroTangentNativeBoundary.chosen_alpha_body
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.chosen_alpha_body
#check @VasiuICM.SquareZeroTangentNativeBoundary.tensor_comparison_body
#print axioms VasiuICM.SquareZeroTangentNativeBoundary.tensor_comparison_body
