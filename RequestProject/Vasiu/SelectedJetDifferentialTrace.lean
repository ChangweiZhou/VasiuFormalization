import RequestProject.Vasiu.SelectedFactorAugmentation
import RequestProject.Vasiu.MatrixIdempotentDifferentialTrace
import RequestProject.Vasiu.ActualJetMatrixDifferentialTrace

/-! A genuine rank-one factor of the actual finite jet algebra computes the
selected contribution to the REAL regular differential trace.
The idempotent, factor equivalence and literal lift are honest intermediate
data; no matrix-block equation or trace-comparison premise is supplied. -/
noncomputable section
universe v
namespace VasiuICM.MatrixDifferentialTrace

theorem tracePair_selectedFactor
    {K R S M : Type*} [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (D : Derivation K R M) (b : Module.Basis ι R S)
    (ε : S) (hε : IsIdempotentElem ε)
    (F : (S ⧸ Ideal.span {1-ε}) ≃ₐ[R] R) (c d : S) :
    tracePair (Algebra.leftMulMatrix b (ε*c))
      (entryDerivative D (Algebra.leftMulMatrix b d)) =
        selectedFactorAugmentation ε F c • D (selectedFactorAugmentation ε F d) := by
  let L := Algebra.leftMulMatrix b
  let σ := selectedFactorAugmentation ε F
  have hEE : L ε * L ε = L ε := by rw [← map_mul, hε.eq]
  have hCE : L c * L ε = L ε * L c := by rw [← map_mul, ← map_mul, mul_comm c ε]
  have hDE : L d * L ε = L ε * L d := by rw [← map_mul, ← map_mul, mul_comm d ε]
  have hED : L ε * L d = σ d • L ε := by
    rw [← map_mul]
    exact (congrArg L (selectedFactorAugmentation_mul ε hε F d)).trans
      (L.toLinearMap.map_smul (σ d) ε)
  have h := tracePair_idempotent_scalar_block D (L ε) (L c) (L d)
    (σ d) hEE hCE hDE hED
  letI : Module.Free R S := Module.Free.of_basis b
  letI : Module.Finite R S := Module.Finite.of_basis b
  have ht : Matrix.trace (L ε * L c) = σ c := by
    rw [← map_mul]
    change Matrix.trace (Algebra.leftMulMatrix b (ε*c)) = _
    rw [← Algebra.trace_eq_matrix_trace b]
    exact algebraTrace_of_selectedFactorEquiv R S ε hε F c
  rw [ht] at h
  simpa only [← map_mul] using! h

/-- Ring-valued target form, normalizing scalar multiplication before any jet specialization. -/
theorem tracePair_selectedFactor_ringTarget
    {K R S M : Type*} [CommRing K] [CommRing R] [CommRing S] [CommRing M]
    [Algebra K R] [Algebra R S] [Algebra R M]
    [Module K M] [IsScalarTower K R M]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (D : Derivation K R M) (b : Module.Basis ι R S)
    (ε : S) (hε : IsIdempotentElem ε)
    (F : (S ⧸ Ideal.span {1-ε}) ≃ₐ[R] R) (c d : S) :
    tracePair (Algebra.leftMulMatrix b (ε*c))
      (entryDerivative D (Algebra.leftMulMatrix b d)) =
        algebraMap R M (selectedFactorAugmentation ε F c) *
          D (selectedFactorAugmentation ε F d) := by
  have h := tracePair_selectedFactor D b ε hε F c d
  simpa only [Algebra.smul_def] using! h

open PolynomialJet

theorem polynomialCoefficient_differentialTrace_selectedJetFactor
    (K : Type*) {B : Type*} [CommRing K] [CommRing B]
    [Algebra K B] [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    (N : ℕ) (b : Module.Basis ι (Polynomial K) B)
    (ε : B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    (hε : IsIdempotentElem ε)
    (F : ((B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) ⧸
      Ideal.span {1-ε}) ≃ₐ[Polynomial K ⧸ xPowerIdeal K (N + 1)]
        (Polynomial K ⧸ xPowerIdeal K (N + 1)))
    (lift c d : B)
    (hlift : Ideal.Quotient.mk
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)) lift = ε) :
    letI := (jetReduction K N).toRingHom.toAlgebra
    letI := jetReduction_scalarTower K N
    let q := Ideal.Quotient.mk
      ((xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B))
    Ideal.Quotient.mk (xPowerIdeal K N)
      (KaehlerDifferential.polynomialEquiv K
        (differentialTrace K b ((lift*c) • KaehlerDifferential.D K B d))) =
      jetReduction K N (selectedFactorAugmentation ε F (q c)) *
        jetDerivative K N (selectedFactorAugmentation ε F (q d)) := by
  letI := (jetReduction K N).toRingHom.toAlgebra
  letI := jetReduction_scalarTower K N
  dsimp only
  rw [polynomialCoefficient_differentialTrace_actualJetMatrices, map_mul, hlift]
  let R := Polynomial K ⧸ xPowerIdeal K (N + 1)
  let S := B ⧸ (xPowerIdeal K (N + 1)).map (algebraMap (Polynomial K) B)
  let M := Polynomial K ⧸ xPowerIdeal K N
  let q : B →+* S := Ideal.Quotient.mk _
  let β : Module.Basis ι R S := quotientAlgebraBasis (xPowerIdeal K (N + 1)) b
  let σ : S →ₐ[R] R := selectedFactorAugmentation ε F
  let D : Derivation K R M := jetDerivative K N
  have core : ∀ (D' : Derivation K R M) (β' : Module.Basis ι R S)
      (ε' : S) (hε' : IsIdempotentElem ε')
      (F' : (S ⧸ Ideal.span {1-ε'}) ≃ₐ[R] R) (c' d' : S),
      tracePair (Algebra.leftMulMatrix β' (ε'*c'))
        (entryDerivative D' (Algebra.leftMulMatrix β' d')) =
      algebraMap R M (selectedFactorAugmentation ε' F' c') *
        D' (selectedFactorAugmentation ε' F' d') :=
    @tracePair_selectedFactor_ringTarget K R S M
      (inferInstance : CommRing K) (inferInstance : CommRing R)
      (inferInstance : CommRing S) (inferInstance : CommRing M)
      (inferInstance : Algebra K R) (inferInstance : Algebra R S)
      (jetReduction K N).toRingHom.toAlgebra
      (inferInstance : Module K M) (jetReduction_scalarTower K N)
      ι inferInstance inferInstance
  have h := core D β ε hε F (q c) (q d)
  have hmap : algebraMap R M = (jetReduction K N).toRingHom := rfl
  rw [hmap] at h
  convert h using 1
  all_goals rfl

end VasiuICM.MatrixDifferentialTrace
#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_selectedFactor
#print axioms VasiuICM.MatrixDifferentialTrace.polynomialCoefficient_differentialTrace_selectedJetFactor


#print axioms VasiuICM.MatrixDifferentialTrace.tracePair_selectedFactor_ringTarget

