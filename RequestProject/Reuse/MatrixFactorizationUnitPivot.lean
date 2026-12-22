import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! UNCOMPILED single actual unit pivot. No induction or cokernel freeness. -/
namespace VasiuICM
universe uA

theorem matrixFactorization_unitPivot_blocks :
    ∀ (A : Type uA) [CommRing A] (n : ℕ) (E : A)
      (Φ Ψ : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A),
      IsUnit (Φ (Sum.inl PUnit.unit) (Sum.inl PUnit.unit)) →
      Φ * Ψ = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) →
      Ψ * Φ = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) →
      ∃ L R Li Ri : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A,
      ∃ Φ₁ Ψ₁ : Matrix (Fin n) (Fin n) A,
        L * Li = 1 ∧ Li * L = 1 ∧ R * Ri = 1 ∧ Ri * R = 1 ∧
        L * Φ * R = Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 Φ₁ ∧
        Ri * Ψ * Li = Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0 Ψ₁ ∧
        Φ₁ * Ψ₁ = E • (1 : Matrix (Fin n) (Fin n) A) ∧
        Ψ₁ * Φ₁ = E • (1 : Matrix (Fin n) (Fin n) A) := by
  intro A _ n E Φ Ψ hu hprod hprod'
  classical
  obtain ⟨u, hu⟩ := hu
  let a := Φ.toBlocks₁₁
  let b := Φ.toBlocks₁₂
  let c := Φ.toBlocks₂₁
  let d := Φ.toBlocks₂₂
  let ai : Matrix PUnit PUnit A := (↑(u⁻¹) : A) • 1
  have ha : a = (↑u : A) • (1 : Matrix PUnit PUnit A) := by
    ext i j
    cases i
    cases j
    simpa [a, Matrix.toBlocks₁₁] using! hu.symm
  have haa : a * ai = 1 := by
    rw [ha]
    simp [ai, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have haia : ai * a = 1 := by
    rw [ha]
    simp [ai, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  let Φ₁ := d - c * ai * b
  let D := Matrix.fromBlocks (1 : Matrix PUnit PUnit A) 0 0 Φ₁
  let L := Matrix.fromBlocks ai 0 (-c * ai) (1 : Matrix (Fin n) (Fin n) A)
  let Li := Matrix.fromBlocks a 0 c (1 : Matrix (Fin n) (Fin n) A)
  let R := Matrix.fromBlocks (1 : Matrix PUnit PUnit A) (-ai * b) 0
    (1 : Matrix (Fin n) (Fin n) A)
  let Ri := Matrix.fromBlocks (1 : Matrix PUnit PUnit A) (ai * b) 0
    (1 : Matrix (Fin n) (Fin n) A)
  have hLLi : L * Li = 1 := by
    simp [L, Li, Matrix.fromBlocks_multiply, Matrix.mul_assoc, haia]
  have hLiL : Li * L = 1 := by
    simp [L, Li, Matrix.fromBlocks_multiply, Matrix.mul_assoc, haa]
  have hRRi : R * Ri = 1 := by
    simp [R, Ri, Matrix.fromBlocks_multiply]
  have hRiR : Ri * R = 1 := by
    simp [R, Ri, Matrix.fromBlocks_multiply]
  have hdecomp : Li * D * Ri = Φ := by
    have hΦ : Matrix.fromBlocks a b c d = Φ := Matrix.fromBlocks_toBlocks Φ
    have hab : a * (ai * b) = b := by
      rw [← Matrix.mul_assoc, haa, Matrix.one_mul]
    rw [← hΦ]
    simp [Li, D, Ri, Φ₁, Matrix.fromBlocks_multiply, Matrix.mul_assoc, hab]
  have hD : L * Φ * R = D := by
    rw [← hdecomp]
    calc
      L * (Li * D * Ri) * R = (L * Li) * D * (Ri * R) := by
        simp only [Matrix.mul_assoc]
      _ = D := by rw [hLLi, hRiR, Matrix.one_mul, Matrix.mul_one]
  let Ψ' := Ri * Ψ * Li
  have hp : D * Ψ' = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) := by
    rw [← hD]
    change (L * Φ * R) * (Ri * Ψ * Li) = _
    calc
      (L * Φ * R) * (Ri * Ψ * Li) = L * (Φ * (R * Ri) * Ψ) * Li := by
        simp only [Matrix.mul_assoc]
      _ = E • 1 := by
        rw [hRRi, Matrix.mul_one, hprod]
        simp [Matrix.mul_smul, Matrix.smul_mul, hLLi]
  have hp' : Ψ' * D = E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) := by
    rw [← hD]
    change (Ri * Ψ * Li) * (L * Φ * R) = _
    calc
      (Ri * Ψ * Li) * (L * Φ * R) = Ri * (Ψ * (Li * L) * Φ) * R := by
        simp only [Matrix.mul_assoc]
      _ = E • 1 := by
        rw [hLiL, Matrix.mul_one, hprod']
        simp [Matrix.mul_smul, Matrix.smul_mul, hRiR]
  have hEscalar : E • (1 : Matrix (PUnit ⊕ Fin n) (PUnit ⊕ Fin n) A) =
      Matrix.fromBlocks (E • (1 : Matrix PUnit PUnit A)) 0 0
        (E • (1 : Matrix (Fin n) (Fin n) A)) := by
    simpa only [Matrix.fromBlocks_one, smul_zero] using!
      (Matrix.fromBlocks_smul E (1 : Matrix PUnit PUnit A)
        (0 : Matrix PUnit (Fin n) A) (0 : Matrix (Fin n) PUnit A)
        (1 : Matrix (Fin n) (Fin n) A))
  rw [hEscalar, ← Matrix.fromBlocks_toBlocks Ψ'] at hp hp'
  have h11 := congrArg Matrix.toBlocks₁₁ hp
  have h12 := congrArg Matrix.toBlocks₁₂ hp
  have h21 := congrArg Matrix.toBlocks₂₁ hp'
  have h22 := congrArg Matrix.toBlocks₂₂ hp
  have h22' := congrArg Matrix.toBlocks₂₂ hp'
  simp only [D, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂, Matrix.toBlocks_fromBlocks₂₁,
    Matrix.toBlocks_fromBlocks₂₂, Matrix.one_mul, Matrix.mul_one,
    Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at h11 h12 h21 h22 h22'
  refine ⟨L, R, Li, Ri, Φ₁, Ψ'.toBlocks₂₂, hLLi, hLiL, hRRi, hRiR, hD, ?_, h22, h22'⟩
  change Ψ' = _
  rw [← Matrix.fromBlocks_toBlocks Ψ', h11, h12, h21]
  simp only [Matrix.toBlocks_fromBlocks₂₂]

end VasiuICM
#print axioms VasiuICM.matrixFactorization_unitPivot_blocks
