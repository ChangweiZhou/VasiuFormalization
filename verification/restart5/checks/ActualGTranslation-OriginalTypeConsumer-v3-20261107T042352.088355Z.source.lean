import RequestProject.Reuse.WittCharPAugmentationNilFunctorAnnihilatedEvaluation

/-! Exact original-type consumer. Native test carriers are all in
uA, matching the actual G-product theorem. Every weak-window hypothesis and
quotient-module let is explicit. No product-preservation, zero-map, compatible
universal value, derivative, coordinate bijection or representation is supplied. -/
noncomputable section
open TensorProduct CategoryTheory VasiuICM
namespace WittCharPAugmentationNilFunctorAnnihilatedEvaluationOriginalTypeConsumer
universe uA uk uP
variable (p : ℕ) [Fact p.Prime]
  (A : Type uA) [CommRing A] [CharP A p]
  (k : Type uk) [Field k] [CharP k p] [PerfectRing k p]
  (ρ : A →+* k) (hρ : Function.Surjective ρ)
  (n : ℕ) (hn : (RingHom.ker ρ)^n = ⊥)
variable (P : Type uP) [AddCommGroup P] [Module (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  [Module.Finite (wittCharPRestrictedSubring p A k ρ hρ n hn) P] [Module.Projective (wittCharPRestrictedSubring p A k ρ hρ n hn) P]
  (Q : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) (hIP : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) • (⊤ : Submodule (wittCharPRestrictedSubring p A k ρ hρ n hn) P) ≤ Q)
  (D : Q →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P) (F : P →ₛₗ[(wittCharPRestrictedFrobenius p A k ρ hρ n hn)] P)
  (hact : ∀ (a : (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (v : P) (q : Q), (q:P) = (a:(wittCharPRestrictedSubring p A k ρ hρ n hn)) • v → D q = (wittCharPRestrictedDividedFrobenius p A k ρ hρ n hn) a • F v)
  (hD : Submodule.span (wittCharPRestrictedSubring p A k ρ hρ n hn) (Set.range D) = ⊤)

open AugmentationNilAlgebra TruncatedPolynomialNilAlgebra TruncatedPolynomialNilEvaluation

variable (σ : Type uA)
  (N : Type uA) [NonUnitalCommRing N] [Module A N]
  [IsScalarTower A N N] [SMulCommClass A N N]
  (I : Type uA) [NonUnitalCommRing I] [Module A I]
  [IsScalarTower A I I] [SMulCommClass A I I]
  (ι : I →ₙₐ[A] N) (h : ∀ a b, a * ι b = 0)
  (x : σ → N) (i : σ → I) (d : ℕ)
  (hN : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A N)) ^ (d + 1) = ⊥)
  (hI : (RingHom.ker (VasiuNilpotentSplitTest.augmentation A I)) ^ (d + 1) = ⊥)

abbrev nativeN : AugmentationNilAlgebra.{uA,uA} A :=
  AugmentationNilAlgebra.of A N ⟨d + 1, hN⟩
abbrev nativeI : AugmentationNilAlgebra.{uA,uA} A :=
  AugmentationNilAlgebra.of A I ⟨d + 1, hI⟩
abbrev nativeProduct : AugmentationNilAlgebra.{uA,uA} A :=
  product (nativeN A N d hN) (nativeI A I d hI)

/-- All native carriers and structures are retained. -/
theorem nativeProductCarrier : (nativeProduct A N I d hN hI).carrier = (N × I) := rfl
theorem nativeProductRing : (nativeProduct A N I d hN hI).ringStructure =
    (inferInstance : NonUnitalCommRing (N × I)) := rfl
theorem nativeProductModule : (nativeProduct A N I d hN hI).moduleStructure =
    (inferInstance : Module A (N × I)) := rfl
theorem nativeProductTower : (nativeProduct A N I d hN hI).scalarTower =
    (inferInstance : IsScalarTower A (N × I) (N × I)) := rfl
theorem nativeProductCommuting : (nativeProduct A N I d hN hI).commutingScalars =
    (inferInstance : SMulCommClass A (N × I) (N × I)) := rfl

theorem nativeProductBound :
    (RingHom.ker (VasiuNilpotentSplitTest.augmentation A
      (nativeProduct A N I d hN hI))) ^ (d + 1) = ⊥ :=
  productBound A (nativeN A N d hN) (nativeI A I d hI) d hN hI

def nativeAdditionFullConstructor : N × I →ₙₐ[A] N where
  toFun z := z.1 + ι z.2
  map_zero' := (annihilatedIdealAddition A N I ι h).map_zero
  map_add' z z' := (annihilatedIdealAddition A N I ι h).map_add z z'
  map_smul' a z := (annihilatedIdealAddition A N I ι h).map_smul a z
  map_mul' z z' := (annihilatedIdealAddition A N I ι h).map_mul z z'

theorem nativeAdditionFullConstructor_eq :
    nativeAdditionFullConstructor A N I ι h = annihilatedIdealAddition A N I ι h := by
  apply NonUnitalAlgHom.ext
  intro z
  rfl

def nativeEvaluationFullConstructor : object A σ d →ₙₐ[A] N where
  toFun z := (ambientEval A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN
    (z : quotient A σ d)).snd
  map_zero' := (evaluation A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN).map_zero
  map_add' z z' := (evaluation A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN).map_add z z'
  map_smul' a z := (evaluation A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN).map_smul a z
  map_mul' z z' := (evaluation A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN).map_mul z z'

theorem nativeEvaluationFullConstructor_eq :
    nativeEvaluationFullConstructor A σ N I ι x i d hN =
      evaluation A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN := by
  apply NonUnitalAlgHom.ext
  intro z
  rfl

theorem nativeEvaluationGenerator (j : σ) :
    nativeEvaluationFullConstructor A σ N I ι x i d hN (generator A σ d j) = x j + ι (i j) :=
  evaluation_generator A σ (nativeN A N d hN) (fun j => x j + ι (i j)) d hN j

theorem nativeProductMultiplication (z z' : nativeProduct A N I d hN hI) :
    z * z' = (z.1 * z'.1, z.2 * z'.2) := rfl
theorem nativeProductScalar (a : A) (z : nativeProduct A N I d hN hI) :
    a • z = (a • z.1, a • z.2) := rfl


include hact hD in
theorem exactOriginalAdditionType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (X := product BN BI) (Y := BN) (annihilatedIdealAddition A N I ι h : product BN BI ⟶ BN)).hom =
    (G.map (X := product BN BI) (Y := BN) (NonUnitalAlgHom.fst A N I : product BN BI ⟶ BN)).hom +
      (G.map (X := BI) (Y := BN) (ι : BI ⟶ BN)).hom.comp
        (G.map (X := product BN BI) (Y := BI) (NonUnitalAlgHom.snd A N I : product BN BI ⟶ BI)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  exact wittCharPAugmentationNilFunctor_map_annihilatedIdealAddition
    p A k ρ hρ n hn P Q hIP D F hact hD BN BI ι h hproj

include hact hD h in
theorem exactOriginalTranslationType :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (G.map (X := J) (Y := BN) (evaluation A σ BN (fun j => x j + ι (i j)) d hN : J ⟶ BN)).hom =
    (G.map (X := J) (Y := BN) (evaluation A σ BN x d hN : J ⟶ BN)).hom +
      (G.map (X := BI) (Y := BN) (ι : BI ⟶ BN)).hom.comp
        (G.map (X := J) (Y := BI) (evaluation A σ BI i d hI : J ⟶ BI)).hom := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  exact wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
    p A k ρ hρ n hn P Q hIP D F hact hD σ BN BI x i d hN hI ι h hproj

include hact hD h in
theorem exactOriginalTranslationApply :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  (u : G.obj J) →
  (G.map (X := J) (Y := BN) (evaluation A σ BN (fun j => x j + ι (i j)) d hN : J ⟶ BN)).hom u =
    (G.map (X := J) (Y := BN) (evaluation A σ BN x d hN : J ⟶ BN)).hom u +
      (G.map (X := BI) (Y := BN) (ι : BI ⟶ BN)).hom ((G.map (X := J) (Y := BI) (evaluation A σ BI i d hI : J ⟶ BI)).hom u) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  intro u
  exact wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition_apply
    p A k ρ hρ n hn P Q hIP D F hact hD σ BN BI x i d hN hI ι h hproj u

include hact hD in
/-- Reconstruct every additive-hom field of the actual bounded G-evaluation. -/
def actualEvaluationFullConstructor :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  G.obj J →+ G.obj BN := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  let actual : G.obj J →+ G.obj BN := (G.map (X := J) (Y := BN) (evaluation A σ BN (fun j => x j + ι (i j)) d hN : J ⟶ BN)).hom
  exact {
    toFun := fun u => actual u
    map_zero' := actual.map_zero
    map_add' := fun u v => actual.map_add u v }

include hact hD in
/-- The reconstructed function is literally the original chosen-cokernel map. -/
theorem actualEvaluationChosenMapReadback :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  actualEvaluationFullConstructor p A k ρ hρ n hn P Q hIP D F hact hD σ N I ι x i d hN hI hproj =
    wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn J J.nilpotent
      P Q hIP D F hact hD BN BN.nilpotent
        (evaluation A σ BN (fun j => x j + ι (i j)) d hN) hproj := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  rfl

include hact hD in
/-- The actual G-object is the original chosen relative cokernel. -/
theorem actualSourceObjectReadback :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  G.obj J = AddCommGrpCat.of
    (wittCharPUnitizationChosenCokernel p A k ρ hρ n hn J J.nilpotent
      P Q hIP D F hact hD hproj) := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  rfl

include hact hD h in
/-- Fully native chosen-cokernel formulation with every map named explicitly. -/
theorem exactChosenCokernelTranslation :
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP;
  (hproj : Module.Projective ((wittCharPRestrictedSubring p A k ρ hρ n hn) ⧸ (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn))) (P ⧸ Q)) →
  let BN : AugmentationNilAlgebra.{uA,uA} A := nativeN A N d hN;
  let BI : AugmentationNilAlgebra.{uA,uA} A := nativeI A I d hI;
  let J : AugmentationNilAlgebra.{uA,uA} A := object A σ d;
  letI : IsScalarTower A BN BN := BN.scalarTower;
  letI : SMulCommClass A BN BN := BN.commutingScalars;
  letI : IsScalarTower A BI BI := BI.scalarTower;
  letI : SMulCommClass A BI BI := BI.commutingScalars;
  letI : IsScalarTower A J J := J.scalarTower;
  letI : SMulCommClass A J J := J.commutingScalars;
  let G : AugmentationNilAlgebra.{uA,uA} A ⥤ AddCommGrpCat.{max uA uP} := wittCharPAugmentationNilFunctor p A k ρ hρ n hn P Q hIP D F hact hD hproj;
  let translated := wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn J J.nilpotent
    P Q hIP D F hact hD BN BN.nilpotent
      (evaluation A σ BN (fun j => x j + ι (i j)) d hN) hproj;
  let atX := wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn J J.nilpotent
    P Q hIP D F hact hD BN BN.nilpotent (evaluation A σ BN x d hN) hproj;
  let atI := wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn J J.nilpotent
    P Q hIP D F hact hD BI BI.nilpotent (evaluation A σ BI i d hI) hproj;
  let incl := wittCharPUnitizationChosenCokernelMap p A k ρ hρ n hn BI BI.nilpotent
    P Q hIP D F hact hD BN BN.nilpotent ι hproj;
  translated = atX + incl.comp atI := by
  letI := originalSubmoduleQuotientModule (wittCharPRestrictedSubring p A k ρ hρ n hn) P (RingHom.ker (wittCharPRestrictedConstantCoeff p A k ρ hρ n hn)) Q hIP
  intro hproj BN BI J G
  letI : IsScalarTower A BN BN := BN.scalarTower
  letI : SMulCommClass A BN BN := BN.commutingScalars
  letI : IsScalarTower A BI BI := BI.scalarTower
  letI : SMulCommClass A BI BI := BI.commutingScalars
  letI : IsScalarTower A J J := J.scalarTower
  letI : SMulCommClass A J J := J.commutingScalars
  intro translated atX atI incl
  exact wittCharPAugmentationNilFunctor_map_evaluation_annihilated_addition
    p A k ρ hρ n hn P Q hIP D F hact hD σ BN BI x i d hN hI ι h hproj

set_option pp.universes true
set_option pp.explicit true
#check @nativeProductCarrier
#print axioms nativeProductCarrier
#check @nativeProductRing
#print axioms nativeProductRing
#check @nativeProductModule
#print axioms nativeProductModule
#check @nativeProductTower
#print axioms nativeProductTower
#check @nativeProductCommuting
#print axioms nativeProductCommuting
#check @nativeProductBound
#print axioms nativeProductBound
#check @nativeAdditionFullConstructor
#print axioms nativeAdditionFullConstructor
#check @nativeAdditionFullConstructor_eq
#print axioms nativeAdditionFullConstructor_eq
#check @nativeEvaluationFullConstructor
#print axioms nativeEvaluationFullConstructor
#check @nativeEvaluationFullConstructor_eq
#print axioms nativeEvaluationFullConstructor_eq
#check @nativeEvaluationGenerator
#print axioms nativeEvaluationGenerator
#check @nativeProductMultiplication
#print axioms nativeProductMultiplication
#check @nativeProductScalar
#print axioms nativeProductScalar
#check @exactOriginalAdditionType
#print axioms exactOriginalAdditionType
#check @exactOriginalTranslationType
#print axioms exactOriginalTranslationType
#check @exactOriginalTranslationApply
#print axioms exactOriginalTranslationApply
#check @actualEvaluationFullConstructor
#print axioms actualEvaluationFullConstructor
#check @actualEvaluationChosenMapReadback
#print axioms actualEvaluationChosenMapReadback
#check @actualSourceObjectReadback
#print axioms actualSourceObjectReadback
#check @exactChosenCokernelTranslation
#print axioms exactChosenCokernelTranslation
end WittCharPAugmentationNilFunctorAnnihilatedEvaluationOriginalTypeConsumer
