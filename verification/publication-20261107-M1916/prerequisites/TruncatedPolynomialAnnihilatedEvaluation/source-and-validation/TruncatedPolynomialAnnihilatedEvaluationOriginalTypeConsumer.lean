import RequestProject.Reuse.TruncatedPolynomialAnnihilatedEvaluation

noncomputable section
namespace TruncatedPolynomialAnnihilatedEvaluationOriginalTypeConsumer
open VasiuICM VasiuICM.TruncatedPolynomialNilAlgebra
  VasiuICM.TruncatedPolynomialNilEvaluation VasiuICM.AugmentationNilAlgebra
universe uA uσ uN uI
variable (A : Type uA) [CommRing A] (σ : Type uσ)
  (N : Type uN) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (I : Type uI) [NonUnitalCommRing I] [Module A I]
  [IsScalarTower A I I] [SMulCommClass A I I]
  (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0)
  (x : σ → N) (i : σ → I) (n : ℕ)
  (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (n + 1) = ⊥)
  (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (n + 1) = ⊥)

abbrev nativeN : AugmentationNilAlgebra.{uA,uN} A :=
  AugmentationNilAlgebra.of A N ⟨n + 1, hN⟩
abbrev nativeI : AugmentationNilAlgebra.{uA,uI} A :=
  AugmentationNilAlgebra.of A I ⟨n + 1, hI⟩
abbrev nativeProduct : AugmentationNilAlgebra.{uA,max uN uI} A :=
  product (nativeN A N n hN) (nativeI A I n hI)

theorem nativeProductBound :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A
      (nativeProduct A N I n hN hI))) ^ (n + 1) = ⊥ :=
  productBound A (nativeN A N n hN) (nativeI A I n hI) n hN hI

/-- No native action, ring multiplication or carrier changes during bundling. -/
theorem nativeProductCarrier : (nativeProduct A N I n hN hI).carrier = (N × I) := rfl
theorem nativeProductRing : (nativeProduct A N I n hN hI).ringStructure =
    (inferInstance : NonUnitalCommRing (N × I)) := rfl
theorem nativeProductModule : (nativeProduct A N I n hN hI).moduleStructure =
    (inferInstance : Module A (N × I)) := rfl
theorem nativeProductTower : (nativeProduct A N I n hN hI).scalarTower =
    (inferInstance : IsScalarTower A (N × I) (N × I)) := rfl
theorem nativeProductCommuting : (nativeProduct A N I n hN hI).commutingScalars =
    (inferInstance : SMulCommClass A (N × I) (N × I)) := rfl

/-- This consumes the complete original equality with every native let explicit. -/
theorem originalHomEquality :
    let BN : AugmentationNilAlgebra.{uA,uN} A := AugmentationNilAlgebra.of A N ⟨n + 1, hN⟩
    let BI : AugmentationNilAlgebra.{uA,uI} A := AugmentationNilAlgebra.of A I ⟨n + 1, hI⟩
    let BP : AugmentationNilAlgebra.{uA,max uN uI} A := product BN BI
    let hP : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A BP)) ^ (n + 1) = ⊥ :=
      productBound A BN BI n hN hI
    evaluation A σ BN (fun j => x j + ι (i j)) n hN =
      (annihilatedIdealAddition A N I ι h).comp
        (evaluation A σ BP (fun j => (x j, i j)) n hP) :=
  evaluation_annihilated_addition_commonBound A σ
    (nativeN A N n hN) (nativeI A I n hI) x i n hN hI ι h

/-- Actual composite, not an abstract hom supplied as a hypothesis. -/
def originalCombinedHom : object A σ n →ₙₐ[A] N :=
  (annihilatedIdealAddition A N I ι h).comp
    (evaluation A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
      (nativeProductBound A N I n hN hI))

/-- Literal ambient-evaluation body, with both native product coordinates. -/
theorem originalCombinedBody (p : object A σ n) :
    originalCombinedHom A σ N I ι h x i n hN hI p =
      (ambientEval A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
        (nativeProductBound A N I n hN hI) (p : quotient A σ n)).snd.1 +
      ι (ambientEval A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
        (nativeProductBound A N I n hN hI) (p : quotient A σ n)).snd.2 := rfl

/-- Reconstruct all hom fields with the actual body fixed, not a weakened map. -/
def fullConstructor : object A σ n →ₙₐ[A] N where
  toFun p :=
    (ambientEval A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
      (nativeProductBound A N I n hN hI) (p : quotient A σ n)).snd.1 +
    ι (ambientEval A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
      (nativeProductBound A N I n hN hI) (p : quotient A σ n)).snd.2
  map_zero' := (originalCombinedHom A σ N I ι h x i n hN hI).map_zero
  map_add' p q := (originalCombinedHom A σ N I ι h x i n hN hI).map_add p q
  map_smul' a p := (originalCombinedHom A σ N I ι h x i n hN hI).map_smul a p
  map_mul' p q := (originalCombinedHom A σ N I ι h x i n hN hI).map_mul p q

theorem fullConstructor_eq :
    fullConstructor A σ N I ι h x i n hN hI =
      originalCombinedHom A σ N I ι h x i n hN hI := by
  apply NonUnitalAlgHom.ext
  intro p
  rfl

theorem originalFstHom :
    (NonUnitalAlgHom.fst A N I).comp
      (evaluation A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
        (nativeProductBound A N I n hN hI)) =
      evaluation A σ (nativeN A N n hN) x n hN :=
  evaluation_product_fst A σ (nativeN A N n hN) (nativeI A I n hI) x i n
    (nativeProductBound A N I n hN hI) hN

theorem originalSndHom :
    (NonUnitalAlgHom.snd A N I).comp
      (evaluation A σ (nativeProduct A N I n hN hI) (fun j => (x j, i j)) n
        (nativeProductBound A N I n hN hI)) =
      evaluation A σ (nativeI A I n hI) i n hI :=
  evaluation_product_snd A σ (nativeN A N n hN) (nativeI A I n hI) x i n
    (nativeProductBound A N I n hN hI) hI

include h in
theorem originalComponents (p : object A σ n) :
    evaluation A σ (nativeN A N n hN) (fun j => x j + ι (i j)) n hN p =
      evaluation A σ (nativeN A N n hN) x n hN p +
      ι (evaluation A σ (nativeI A I n hI) i n hI p) :=
  evaluation_annihilated_addition_components A σ
    (nativeN A N n hN) (nativeI A I n hI) x i n
    (nativeProductBound A N I n hN hI) hN hI ι h p

theorem originalGenerator (j : σ) :
    originalCombinedHom A σ N I ι h x i n hN hI (generator A σ n j) = x j + ι (i j) := by
  change annihilatedIdealAddition A N I ι h
    (evaluation A σ (nativeProduct A N I n hN hI) (fun k => (x k, i k)) n
      (nativeProductBound A N I n hN hI) (generator A σ n j)) = _
  rw [evaluation_generator]
  rfl

example : Type (max uA uσ) := object A σ n
example : Type (max uN uI) := nativeProduct A N I n hN hI
example (p q : nativeProduct A N I n hN hI) : p * q = (p.1 * q.1, p.2 * q.2) := rfl
example (a : A) (p : nativeProduct A N I n hN hI) : a • p = (a • p.1, a • p.2) := rfl
example (p q : object A σ n) :
    originalCombinedHom A σ N I ι h x i n hN hI (p * q) =
      originalCombinedHom A σ N I ι h x i n hN hI p *
      originalCombinedHom A σ N I ι h x i n hN hI q := map_mul _ _ _
example (a : A) (p : object A σ n) :
    originalCombinedHom A σ N I ι h x i n hN hI (a • p) =
      a • originalCombinedHom A σ N I ι h x i n hN hI p := map_smul _ _ _

set_option pp.universes true
set_option pp.explicit true
#check @originalHomEquality
#print axioms originalHomEquality
#check @originalCombinedHom
#print axioms originalCombinedHom
#check @originalCombinedBody
#print axioms originalCombinedBody
#check @fullConstructor
#print axioms fullConstructor
#check @fullConstructor_eq
#print axioms fullConstructor_eq
#check @originalFstHom
#print axioms originalFstHom
#check @originalSndHom
#print axioms originalSndHom
#check @originalComponents
#print axioms originalComponents
#check @originalGenerator
#print axioms originalGenerator
end TruncatedPolynomialAnnihilatedEvaluationOriginalTypeConsumer
