import RequestProject.Vasiu.AwayAdelicFiniteDiagonalData
import RequestProject.Vasiu.AwayFieldFiniteSupportRational
import RequestProject.Vasiu.TwoDiagonalUnitNormalization

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

noncomputable section
namespace VasiuICM
variable (p : ℕ) (hp : p.Prime)
variable (g : GeneralLinearTwoAwayFromPMatrixGroup (q:=p) (hq:=hp))

theorem awayAdelicMatrix_local_rational_diagonal :
    ∃ a b d : ℕ, 0<a ∧ 0<b ∧ 0<d ∧
      Nat.Coprime a p ∧ Nat.Coprime b p ∧ Nat.Coprime d p ∧
      ∃ L U : ∀ v : RationalAwayFromPPlaces p,
        Matrix.GeneralLinearGroup (Fin 2) (v.1.adicCompletionIntegers ℚ),
      ∀ v, (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype (L v)).val *
        (awayAdelicLocalMatrix p hp g v).val *
        (Matrix.GeneralLinearGroup.map (v.1.adicCompletionIntegers ℚ).subtype (U v)).val =
        Matrix.diagonal ![(a : v.1.adicCompletion ℚ)/(b : v.1.adicCompletion ℚ),
          (d : v.1.adicCompletion ℚ)*((a : v.1.adicCompletion ℚ)/(b : v.1.adicCompletion ℚ))] := by
  classical
  obtain ⟨L,U,x,t,hlocal,h1⟩ := awayAdelicMatrix_exists_finiteDiagonalData p hp g
  obtain ⟨d,hd,hdp,hw⟩ := awayIntegralFiniteSupport_degree p hp t
    (fun v => (hlocal v).2.1) (h1.mono (fun v h => h.2))
  obtain ⟨a,b,ha,hb,hap,hbp,hu⟩ := awayFieldFiniteSupport_rational p hp x
    (fun v => (hlocal v).1) (h1.mono (fun v h => h.1))
  choose w hw using hw
  choose u hu using hu
  refine ⟨a,b,d,ha,hb,hd,hap,hbp,hdp,
    (fun v => twoDiagonalUnit (u v)⁻¹ (u v*w v)⁻¹ * L v), U, ?_⟩
  intro v
  rw [map_mul, Units.val_mul, mul_assoc, mul_assoc, ← mul_assoc _ (awayAdelicLocalMatrix p hp g v).val,
    (hlocal v).2.2]
  rw [twoDiagonalUnit_map,hu v,hw v]
  push_cast
  exact twoDiagonalUnit_normalize
    (Units.map (v.1.adicCompletionIntegers ℚ).subtype.toMonoidHom (u v))
    (Units.map (v.1.adicCompletionIntegers ℚ).subtype.toMonoidHom (w v)) _ _

end VasiuICM
#print axioms VasiuICM.awayAdelicMatrix_local_rational_diagonal
