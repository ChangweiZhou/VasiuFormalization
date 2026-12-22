import RequestProject.Vasiu.SelectedJetDifferentialTrace
import RequestProject.Vasiu.SelectedJetAugmentation
import RequestProject.Vasiu.KaehlerScalarGeneratorExtension

/-! Universal original differential form version of the selected finite-jet
trace comparison. The local differential map is the genuine universal lift
of jetDerivative composed with the actual selected augmentation. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace
open PolynomialJet
variable (K : Type*) {B : Type*} [CommRing K] [CommRing B]
  [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
  {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem polynomialCoefficient_differentialTrace_selectedJet_allForms
    (N : ℕ) (b : Module.Basis ι (Polynomial K) B)
    (ε : B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    (hε : IsIdempotentElem ε)
    (F : ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-ε}) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N + 1)]
        (Polynomial K ⧸ xPowerIdeal K (N + 1)))
    (lift : B)
    (hlift : Ideal.Quotient.mk
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) lift = ε) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    letI := jetReduction_scalarTower K N
    let α := selectedJetAugmentation K N ε F
    letI : Module B (Polynomial K ⧸ xPowerIdeal K N) :=
      Module.compHom _ α.toRingHom
    letI := derivationAlongAlgHom_scalarTower
      (M := Polynomial K ⧸ xPowerIdeal K N) α
    ∀ ω : Ω[B⁄K],
      Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K
          (differentialTrace K b (lift • ω))) =
        (derivationAlongAlgHom α (jetDerivative K N)).liftKaehlerDifferential ω := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  letI := jetReduction_scalarTower K N
  let α := selectedJetAugmentation K N ε F
  letI : Module B (Polynomial K ⧸ xPowerIdeal K N) :=
    Module.compHom _ α.toRingHom
  letI := derivationAlongAlgHom_scalarTower
    (M := Polynomial K ⧸ xPowerIdeal K N) α
  dsimp only
  let D := derivationAlongAlgHom α (jetDerivative K N)
  let f : Ω[B⁄K] →+ (Polynomial K ⧸ xPowerIdeal K N) :=
    { toFun := fun ω => Ideal.Quotient.mk (xPowerIdeal K N)
        (KaehlerDifferential.polynomialEquiv K (differentialTrace K b (lift • ω)))
      map_zero' := by simp
      map_add' := by intro ω η; simp [smul_add] }
  have hgen (c d : B) :
      f (c • KaehlerDifferential.D K B d) = c • D d := by
    have h := polynomialCoefficient_differentialTrace_selectedJetFactor
      K N b ε hε F lift c d hlift
    change Ideal.Quotient.mk (xPowerIdeal K N)
      (KaehlerDifferential.polynomialEquiv K
        (differentialTrace K b (lift • (c • KaehlerDifferential.D K B d)))) =
      jetReduction K N (α c) * jetDerivative K N (α d)
    rw [smul_smul]
    convert h using 1
    all_goals try rfl
  intro ω
  exact additive_kaehler_eq_of_smul_D D f hgen ω

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_selectedJet_allForms

