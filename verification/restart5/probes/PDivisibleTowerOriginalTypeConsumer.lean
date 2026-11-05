import RequestProject.Crystalline.PDivisibleTower
noncomputable section
universe uConsumer
open CategoryTheory AlgebraicGeometry VasiuICM
variable {S : Scheme.{uConsumer}} (G : CommGroupSchemeOver S)
example (n : ℕ) : G.one ≫ G.mulByN n = G.one := G.one_comp_mulByN n
example {m n : ℕ} (h : m ∣ n) : G.torsionCarrier m ⟶ G.torsionCarrier n := G.torsionMap h
example {m n : ℕ} (h : m ∣ n) : G.torsionMap h ≫ G.torsionIncl n = G.torsionIncl m := G.torsionMap_comp_incl h
example {m n : ℕ} (h : m ∣ n) : G.torsionMap h ≫ G.torsionStruct n = G.torsionStruct m := G.torsionMap_comp_struct h
example [IsSeparated G.hom] {m n : ℕ} (h : m ∣ n) : IsClosedImmersion (G.torsionMap h) := G.isClosedImmersion_torsionMap h
example (k : ℕ) {m n : ℕ} (h : n = m*k) : G.torsionCarrier n ⟶ G.torsionCarrier m := G.torsionMulBy k h
example (k : ℕ) {m n : ℕ} (h : n = m*k) : G.torsionMulBy k h ≫ G.torsionIncl m = G.torsionIncl n ≫ G.mulByN k := G.torsionMulBy_comp_incl k h
example (k : ℕ) {m n : ℕ} (h : n = m*k) : G.torsionMulBy k h ≫ G.torsionStruct m = G.torsionStruct n := G.torsionMulBy_comp_struct k h
example (k : ℕ) : G.torsionIncl k ≫ G.mulByN k = G.torsionStruct k ≫ G.one := G.torsionIncl_comp_mulByN_self k
example (stage : ℕ → CommGroupSchemeOver S)
    (transition : ∀ n, (stage n).carrier ⟶ (stage (n+1)).carrier)
    (over : ∀ n, transition n ≫ (stage (n+1)).hom = (stage n).hom)
    (closed : ∀ n, IsClosedImmersion (transition n)) : TorsionTowerData S :=
  ⟨stage, transition, over, closed⟩
variable (A : AbelianSchemeCore S) (p n : ℕ)
example : CommGroupSchemeOver S := A.torsionStage p n
example : (A.torsionStage p n).carrier = A.toCommGroupSchemeOver.torsionCarrier (p^n) := A.torsionStage_carrier p n
example : (A.torsionStage p n).hom = A.toCommGroupSchemeOver.torsionStruct (p^n) := A.torsionStage_hom p n
example : (A.torsionStage p n).carrier ⟶ (A.torsionStage p (n+1)).carrier := A.torsionTransition p n
example : (A.torsionStage p (n+1)).carrier ⟶ (A.torsionStage p n).carrier := A.torsionMulByP p n
example : A.torsionTransition p n ≫ A.toCommGroupSchemeOver.torsionIncl (p^(n+1)) = A.toCommGroupSchemeOver.torsionIncl (p^n) := A.torsionTransition_comp_incl p n
example : A.torsionMulByP p n ≫ A.toCommGroupSchemeOver.torsionIncl (p^n) = A.toCommGroupSchemeOver.torsionIncl (p^(n+1)) ≫ A.toCommGroupSchemeOver.mulByN p := A.torsionMulByP_comp_incl p n
example : A.torsionMulByP p n ≫ (A.torsionStage p n).hom = (A.torsionStage p (n+1)).hom := A.torsionMulByP_comp_hom p n
example : TorsionTowerData S := A.pDivisibleTorsionTower p
example : (A.pDivisibleTorsionTower p).stage n = A.torsion (p^n) := A.pDivisibleTorsionTower_stage p n
example : (A.pDivisibleTorsionTower p).transition n = A.torsionTransition p n := A.pDivisibleTorsionTower_transition p n
