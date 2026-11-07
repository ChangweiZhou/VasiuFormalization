import RequestProject.Reuse.WittCharPRestrictedWindowFirstOrderDerivative

/- SOURCE-ONLY CONSUMER. NOT COMPILED. No acceptance or milestone claim. -/
noncomputable section
open CategoryTheory TensorProduct
open scoped BigOperators

namespace VasiuICM.TruncatedPolynomialNilEvaluation
universe uA uσ uI uN
variable (A : Type uA) [CommRing A] (σ : Type uσ)

example
    (N : AugmentationNilAlgebra.{uA,uN} A) (v : σ → N)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (1 + 1) = ⊥)
    (j : σ) :
    evaluation A σ N v 1 hN (TruncatedPolynomialNilAlgebra.generator A σ j) = v j := by
  exact evaluation_firstOrderGenerator A σ N v hN j

example
    (N : AugmentationNilAlgebra.{uA,uN} A) (v : σ → N)
    (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (1 + 1) = ⊥)
    (j : σ) (a : A) :
    evaluation A σ N v 1 hN
      (TruncatedPolynomialNilAlgebra.coordinateInclusion A σ j
        (VasiuSquareZeroModule.ofModule A a)) = a • v j := by
  exact evaluation_coordinateInclusion_apply A σ N v hN j a

example
    (I : Type uI) [AddCommGroup I] [Module A I] (i : σ → I)
    (hI : (RingHom.ker
      (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier I))) ^
        (1 + 1) = ⊥)
    (j : σ) :
    (evaluation A σ (squareZeroModuleNilObject A I)
      (fun l => VasiuSquareZeroModule.ofModule I (i l)) 1 hI).comp
        (TruncatedPolynomialNilAlgebra.coordinateInclusion A σ j) =
      VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)) := by
  exact evaluation_coordinateInclusion_eq_rankOne A σ I i hI j

end VasiuICM.TruncatedPolynomialNilEvaluation

namespace VasiuICM
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ) ^ n = ⊥)
variable (X : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))

-- Deliberately common uA. M1908's rank-one theorem is not universe-generalized.
variable (I : Type uA) [AddCommGroup I] [Module A I]
local instance charIFirstOrderDerivativeConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charAFirstOrderDerivativeConsumer :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p

example
    (r : ℕ) (i : Fin r → I)
    (b : Fin r → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b) =
    ∑ j, (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := squareZeroModuleNilObject A A) (Y := squareZeroModuleNilObject A I)
        (VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I (i j)))).hom
      (b j) := by
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_functor p A k ρ hρ n hn X I r i b

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let rankOne : I → (source →+ target) := fun v =>
    wittCharPModuleChosenTangentMap p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A I (LinearMap.toSpanSingleton A I v) X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    (show target from
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b)) =
    ∑ j : Fin r, rankOne (i j) (b j) := by
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent p A k ρ hρ n hn X I

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let α : target ≃ₗ[A] I ⊗[A] source :=
    wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      I X.quotient_projective;
  let rankOne : I → (source →+ target) := fun v =>
    wittCharPModuleChosenTangentMap p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      A I (LinearMap.toSpanSingleton A I v) X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    α.toFun (∑ j : Fin r, rankOne (i j) (b j)) =
      ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  exact wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum p A k ρ hρ n hn X I

example :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective;
  let α : target ≃ₗ[A] I ⊗[A] source :=
    wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn
      X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
      I X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
    α.toFun ((((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b)) =
    ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor p A k ρ hρ n hn X I

/-- Empty prescribed family: no rank/basis hypothesis and no nonempty premise. -/
example
    (i : Fin 0 → I)
    (b : Fin 0 → (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).obj (squareZeroModuleNilObject A A))) :
    (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP}
      p A k ρ hρ n hn).obj X).map
        (X := TruncatedPolynomialNilAlgebra.finiteObject A 0 1)
        (Y := squareZeroModuleNilObject A I)
        (TruncatedPolynomialNilEvaluation.evaluation A (Fin 0)
          (squareZeroModuleNilObject A I)
          (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
          (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X 0 b) = 0 := by
  rw [wittCharPRestrictedWindowFirstOrderValue_evaluation_functor]
  simp

end VasiuICM


/-! Native boundary readbacks added before compiler handoff. These are separate
from the seven export/Fin-0 consumers above. Every construction below is an
existing native carrier, body, map, or instance; no substitute functor is built.
All declarations in this file are still UNCOMPILED. -/
namespace VasiuICM.FirstOrderDerivativeNativeBoundary
universe uA
variable (A : Type uA) [CommRing A]
attribute [local instance] NilpotentIdealAugmentation.idealScalarTower
  NilpotentIdealAugmentation.idealCommutingScalars

/-- The finite test carrier is literally the raw image ideal in the quotient. -/
theorem finite_carrier (r : ℕ) :
    ((TruncatedPolynomialNilAlgebra.finiteObject A r 1) : Type uA) =
    ↥(Ideal.map
      (Ideal.Quotient.mk
        ((Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A))) ^ 2))
      (Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A)))) := rfl

/-- Native ideal ring and module instances, including the actual multiplication. -/
theorem finite_instances (r : ℕ) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  (inferInstance : NonUnitalCommRing (TruncatedPolynomialNilAlgebra.finiteObject A r 1)) =
    (inferInstance : NonUnitalCommRing K) ∧
  (inferInstance : Module A (TruncatedPolynomialNilAlgebra.finiteObject A r 1)) =
    (inferInstance : Module A K) := by
  intro J K
  exact ⟨rfl, rfl⟩

/-- Literal inclusion body in the raw image ideal, with its actual representative. -/
theorem inclusion_body (r : ℕ) (j : Fin r) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  (fun a : VasiuSquareZeroModule.Carrier A =>
    (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j a : K)) =
  (fun a : VasiuSquareZeroModule.Carrier A =>
    VasiuSquareZeroModule.linearEquiv A A a •
      (⟨Ideal.Quotient.mk (J ^ 2) (MvPolynomial.X j),
        Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ 2))
          (Ideal.subset_span (Set.mem_range_self j))⟩ : K)) := by
  intro J K
  rfl

/-- All four nonunital algebra hom fields, on the raw source and target types. -/
theorem inclusion_fields (r : ℕ) (j : Fin r) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  let c : VasiuSquareZeroModule.Carrier A →ₙₐ[A] K :=
    TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j;
  c 0 = 0 ∧
  (∀ a b : VasiuSquareZeroModule.Carrier A, c (a + b) = c a + c b) ∧
  (∀ (s : A) (a : VasiuSquareZeroModule.Carrier A), c (s • a) = s • c a) ∧
  (∀ a b : VasiuSquareZeroModule.Carrier A, c (a * b) = c a * c b) := by
  intro J K c
  exact ⟨map_zero c, fun a b => map_add c a b,
    fun s a => map_smul c s a, fun a b => map_mul c a b⟩

variable (I : Type uA) [AddCommGroup I] [Module A I]

/-- Square-zero target identity and the exact native multiplication/bound. -/
theorem square_zero_target :
  ((squareZeroModuleNilObject A I : AugmentationNilAlgebra.{uA,uA} A) : Type uA) =
    VasiuSquareZeroModule.Carrier I ∧
  (∀ a b : VasiuSquareZeroModule.Carrier I, a * b = 0) ∧
  (RingHom.ker
    (VasiuNilpotentSplitTest.augmentation A (VasiuSquareZeroModule.Carrier I))) ^ 2 = ⊥ := by
  exact ⟨rfl, VasiuSquareZeroModule.mul_eq_zero I,
    VasiuSquareZeroModule.augmentation_square_zero A I⟩

/-- Literal evaluation body: actual quotient lift of polynomial evaluation,
followed by snd. The bound is the proved square-zero bound, not a supplied premise. -/
theorem evaluation_body (r : ℕ) (i : Fin r → I) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  (fun z : K => TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
    (squareZeroModuleNilObject A I)
    (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
    (VasiuSquareZeroModule.augmentation_square_zero A I) z) =
  (fun z : K =>
    ((Ideal.Quotient.liftₐ (J ^ 2)
      (MvPolynomial.aeval
        (fun j => (VasiuSquareZeroModule.ofModule I (i j) :
          Unitization A (VasiuSquareZeroModule.Carrier I))))
      (TruncatedPolynomialNilEvaluation.polynomialEval_power_zero A (Fin r)
        (squareZeroModuleNilObject A I)
        (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
        (VasiuSquareZeroModule.augmentation_square_zero A I)))
      (z : MvPolynomial (Fin r) A ⧸ J ^ 2)).snd) := by
  intro J K
  rfl

/-- All four fields of that same evaluation, with the raw image ideal domain. -/
theorem evaluation_fields (r : ℕ) (i : Fin r → I) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  let e : K →ₙₐ[A] VasiuSquareZeroModule.Carrier I :=
    TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
      (squareZeroModuleNilObject A I)
      (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
      (VasiuSquareZeroModule.augmentation_square_zero A I);
  e 0 = 0 ∧
  (∀ a b : K, e (a + b) = e a + e b) ∧
  (∀ (s : A) (a : K), e (s • a) = s • e a) ∧
  (∀ a b : K, e (a * b) = e a * e b) := by
  intro J K e
  exact ⟨map_zero e, fun a b => map_add e a b,
    fun s a => map_smul e s a, fun a b => map_mul e a b⟩

/-- Raw representative readback of the new scalar derivative lemma. -/
theorem evaluation_scalar_generator (r : ℕ) (i : Fin r → I) (j : Fin r) (a : A) :
  let J : Ideal (MvPolynomial (Fin r) A) :=
    Ideal.span (Set.range (MvPolynomial.X : Fin r → MvPolynomial (Fin r) A));
  let K : Ideal (MvPolynomial (Fin r) A ⧸ J ^ 2) :=
    Ideal.map (Ideal.Quotient.mk (J ^ 2)) J;
  TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
    (squareZeroModuleNilObject A I)
    (fun l => VasiuSquareZeroModule.ofModule I (i l)) 1
    (VasiuSquareZeroModule.augmentation_square_zero A I)
    (a • (⟨Ideal.Quotient.mk (J ^ 2) (MvPolynomial.X j),
      Ideal.mem_map_of_mem (Ideal.Quotient.mk (J ^ 2))
        (Ideal.subset_span (Set.mem_range_self j))⟩ : K)) =
    VasiuSquareZeroModule.ofModule I (a • i j) := by
  intro J K
  exact TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_apply
    A (Fin r) (squareZeroModuleNilObject A I)
    (fun l => VasiuSquareZeroModule.ofModule I (i l))
    (VasiuSquareZeroModule.augmentation_square_zero A I) j a

/-- The rank-one nonunital map has the literal scalar-multiplication body. -/
theorem rank_one_body (i : I) :
  (fun a : VasiuSquareZeroModule.Carrier A =>
    VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I i) a) =
  (fun a : VasiuSquareZeroModule.Carrier A =>
    VasiuSquareZeroModule.ofModule I ((VasiuSquareZeroModule.linearEquiv A A a) • i)) := rfl

end VasiuICM.FirstOrderDerivativeNativeBoundary

namespace VasiuICM.FirstOrderDerivativeNativeBoundary
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ) ^ n = ⊥)
variable (X : WeakFrameWindow.{uA,uP}
  (wittCharPRestrictedSubring p A k ρ hρ n hn)
  (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
  (wittCharPRestrictedFrobenius p A k ρ hρ n hn)
  (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn))

-- Deliberately common uA. M1908's rank-one theorem is not universe-generalized.
variable (I : Type uA) [AddCommGroup I] [Module A I]
local instance charINativeBoundary :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier I)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier I) p
local instance charANativeBoundary :
    CharP (Unitization A (VasiuSquareZeroModule.Carrier A)) p :=
  VasiuNilpotentSplitTest.characteristic A (VasiuSquareZeroModule.Carrier A) p


/-- The window G is literally the existing augmentation-nil functor. -/
theorem window_functor_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  (wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X =
    wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  rfl

/-- The actual tangent carrier is the native chosen relative cokernel. -/
theorem tangent_carrier_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  (((wittCharPRestrictedWindowNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn).obj X).obj
    (squareZeroModuleNilObject A I) : Type (max uA uP)) =
  wittCharPUnitizationChosenCokernel p A k ρ hρ n hn
    (VasiuSquareZeroModule.Carrier I)
    (squareZeroModuleNilObject A I).nilpotent
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    X.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  rfl

/-- The rank-one tangent map is the native chosen-cokernel map, not a map
transported across an unproved carrier identification. -/
theorem tangent_rank_one_body (i : I) :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  wittCharPModuleChosenTangentMap p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A I (LinearMap.toSpanSingleton A I i) X.quotient_projective =
  wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn
    (VasiuSquareZeroModule.Carrier A) (squareZeroModuleNilObject A A).nilpotent
    X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    (VasiuSquareZeroModule.Carrier I) (squareZeroModuleNilObject A I).nilpotent
    (VasiuSquareZeroModule.map A A I (LinearMap.toSpanSingleton A I i))
    X.quotient_projective := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  rfl

/-- Literal M1906 sum, with G itself read back to the actual native functor. -/
theorem prescribed_sum_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  ∀ (r : ℕ) (b : Fin r → wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective),
  wittCharPRestrictedWindowFirstOrderValue p A k ρ hρ n hn X r b =
    ∑ j, ((wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective).map
      (X := squareZeroModuleNilObject A A)
      (Y := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
      (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j)).hom (b j) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  intro r b
  rfl

/-- The chosen actions at both tangent carriers are precisely the accepted
transported Module structures, with no independent action variable. -/
theorem chosen_module_bodies :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective)).module A ∧
  (wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective) = ((wittCharPModuleChosenTangentEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective).trans (wittCharPModuleTangentEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective)).module A := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  exact ⟨rfl, rfl⟩

/-- The two inferred actions in the exact alpha_I letI stack are those actions. -/
theorem chosen_module_instances :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective) ∧
  (inferInstance : Module A (wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective)) = (wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  exact ⟨rfl, rfl⟩

/-- Scalar readback at the target tangent carrier under its exact chosen action. -/
theorem chosen_target_scalar_action :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective),
  a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I I (a • (LinearMap.id : I →ₗ[A] I)) X.quotient_projective z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  intro a z
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    I X.quotient_projective a z

/-- Scalar readback at t_G(A) under the very same source action used in alpha_I. -/
theorem chosen_source_scalar_action :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  ∀ (a : A) (z : wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective),
  a • z = wittCharPModuleChosenTangentMap p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A A (a • (LinearMap.id : A →ₗ[A] A)) X.quotient_projective z := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  intro a z
  exact wittCharPModuleChosenTangentModule_smul p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span
    A X.quotient_projective a z

/-- Exact existing alpha_I body, including both chosen actions and the base
comparison inverse tensored on the left by I. -/
theorem chosen_alpha_body :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  (wittCharPModuleChosenTangentTensorAtBaseEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective) =
    (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective).trans ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective).symm.lTensor I) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  rfl

/-- The new derivative with M1906's prescribed value expanded to its literal
sum and alpha_I expanded to its exact existing body. -/
theorem derivative_literal_sum :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge;
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective;
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  let source := wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective;
  let target := wittCharPModuleChosenTangent p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective;
  let α : target ≃ₗ[A] I ⊗[A] source :=
    (wittCharPModuleChosenTangentLinearEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective).trans
      ((wittCharPModuleChosenTangentAtBaseEquiv p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective).symm.lTensor I);
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} :=
    wittCharPAugmentationNilFunctor.{uA,uk,uA,uP} p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span X.quotient_projective;
  ∀ (r : ℕ) (i : Fin r → I) (b : Fin r → source),
  α.toFun ((G.map
      (X := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
      (Y := squareZeroModuleNilObject A I)
      (TruncatedPolynomialNilEvaluation.evaluation A (Fin r)
        (squareZeroModuleNilObject A I)
        (fun j => VasiuSquareZeroModule.ofModule I (i j)) 1
        (VasiuSquareZeroModule.augmentation_square_zero A I))).hom
      (∑ j : Fin r, (G.map
        (X := squareZeroModuleNilObject A A)
        (Y := TruncatedPolynomialNilAlgebra.finiteObject A r 1)
        (TruncatedPolynomialNilAlgebra.coordinateInclusion A (Fin r) j)).hom (b j))) =
    ∑ j : Fin r, i j ⊗ₜ[A] b j := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn)
    X (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))
    X.hodge X.ideal_hodge
  letI := (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn).toAlgebra
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span I X.quotient_projective
  letI := wittCharPModuleChosenTangentModule p A k ρ hρ n hn X X.hodge X.ideal_hodge X.divided X.frobenius X.ideal_action X.divided_span A X.quotient_projective
  intro source target α G r i b
  exact wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor
    p A k ρ hρ n hn X I r i b

end VasiuICM.FirstOrderDerivativeNativeBoundary

-- Compact proof-inclusive signatures. The source and explicit consumers remain
-- the native evidence; these print options do not change compiler resource caps.
set_option pp.universes true
set_option pp.explicit false
set_option pp.maxSteps 100000
set_option pp.proofs true
set_option pp.fullNames true
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.finite_carrier
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.finite_carrier
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.finite_instances
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.finite_instances
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.inclusion_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.inclusion_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.inclusion_fields
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.inclusion_fields
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.square_zero_target
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.square_zero_target
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_fields
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_fields
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_scalar_generator
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.evaluation_scalar_generator
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.rank_one_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.rank_one_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.window_functor_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.window_functor_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.tangent_carrier_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.tangent_carrier_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.tangent_rank_one_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.tangent_rank_one_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.prescribed_sum_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.prescribed_sum_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_module_bodies
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_module_bodies
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_module_instances
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_module_instances
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_target_scalar_action
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_target_scalar_action
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_source_scalar_action
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_source_scalar_action
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_alpha_body
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.chosen_alpha_body
#check @VasiuICM.FirstOrderDerivativeNativeBoundary.derivative_literal_sum
#print axioms VasiuICM.FirstOrderDerivativeNativeBoundary.derivative_literal_sum
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderGenerator
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_firstOrderGenerator
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_apply
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_apply
#check @VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_eq_rankOne
#print axioms VasiuICM.TruncatedPolynomialNilEvaluation.evaluation_coordinateInclusion_eq_rankOne
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_functor
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tangent
#check @VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor
#print axioms VasiuICM.wittCharPRestrictedWindowFirstOrderValue_evaluation_tensor

#check @VasiuICM.wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum
#print axioms VasiuICM.wittCharPRestrictedWindowChosenTangentTensor_rankOne_sum
