import RequestProject.Vasiu.IntegralMatrixResidueThreeBridge
import RequestProject.Vasiu.GL2AdjointFppfCharts

noncomputable section
namespace VasiuICM
open GeneralLinearTwoFiniteAdeleCompactness

private theorem matrixUnit_map_neg {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Matrix.GeneralLinearGroup (Fin 2) R) :
    Matrix.GeneralLinearGroup.map f (-z) = -Matrix.GeneralLinearGroup.map f z := by
  apply Units.ext
  ext i j
  change f (-(z i j)) = -(f (z i j))
  exact map_neg f _

/-- A global scalar sign does not alter the actual adjoint representation. -/
theorem GL2Adjoint.representation_neg {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    GL2Adjoint.representation R (-g) = GL2Adjoint.representation R g := by
  have hs : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Rˣ) =
      (-1 : Matrix.GeneralLinearGroup (Fin 2) R) := by
    apply Units.ext
    ext i j
    by_cases hij : i = j <;>
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.one_apply, hij]
  have he : -g = Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : Rˣ) * g := by
    rw [hs, neg_one_mul]
  rw [he, map_mul, GL2Adjoint.representation_scalar, one_mul]

/-- Native residue identity implies the actual full finite-adelic principal
condition, with integrality of both the matrix and its inverse. -/
theorem integralProductMatrix_principalThree
    (z : Matrix.GeneralLinearGroup (Fin 2) RationalFiniteAdeleIntegralProduct)
    (hz : Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree z = 1) :
    Matrix.GeneralLinearGroup.map integralRingHom z ∈ generalLinearTwoMatrixPrincipalLevel 3 := by
  constructor
  · constructor
    · intro i j
      exact ⟨z i j, rfl⟩
    · intro i j
      refine ⟨(z⁻¹) i j, ?_⟩
      exact congrArg (fun g : GeneralLinearTwoFiniteAdeleMatrixGroup => g i j)
        (map_inv (Matrix.GeneralLinearGroup.map integralRingHom) z)
  · intro i j
    let x : RationalFiniteAdeleIntegralProduct := z i j - if i = j then 1 else 0
    have hr := congrArg (fun g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) => g i j) hz
    have hx : integralFiniteAdeleModThree x = 0 := by
      change integralFiniteAdeleModThree (z i j) =
        (1 : Matrix (Fin 2) (Fin 2) (ZMod 3)) i j at hr
      rw [Matrix.one_apply] at hr
      dsimp only [x]
      split_ifs at hr ⊢ <;> simp only [map_sub, map_one, map_zero, hr, sub_self]
    have hm := (integralFiniteAdeleModThree_eq_zero_iff_multiple x).mp hx
    change finiteAdeleIntegralMultiple 3 (integralRingHom x) at hm
    dsimp only [x] at hm
    change finiteAdeleIntegralMultiple 3 (integralRingHom (z i j) - if i = j then 1 else 0)
    split_ifs at hm ⊢ <;> simpa only [map_sub, map_one, map_zero] using! hm

/-- An actual integral GL₂ lift with actual adjoint congruence away from p
admits a principal-three lift of the very same adjoint matrix. -/
theorem exists_principalThreeMatrix_same_adjoint
    (p : ℕ) (hp : p.Prime) (hp3 : p.Coprime 3)
    (g : GeneralLinearTwoFiniteAdeleMatrixGroup)
    (hg : generalLinearTwoMatrixIntegral g)
    (hAd : ∀ i j, awayFromPIntegralMultiple p hp 3
      (rationalFiniteAdeleAwayRestriction p hp
        ((GL2Adjoint.representation RationalFiniteAdeleRing g) i j -
          if i = j then 1 else 0))) :
    ∃ h : GeneralLinearTwoFiniteAdeleMatrixGroup,
      h ∈ generalLinearTwoMatrixPrincipalLevel 3 ∧
      GL2Adjoint.representation RationalFiniteAdeleRing h =
        GL2Adjoint.representation RationalFiniteAdeleRing g := by
  obtain ⟨z, hz⟩ := exists_integralProductMatrix_lift g hg
  have hrep := GL2Adjoint.representation_map integralRingHom z
  rw [hz] at hrep
  have hentry (i j : Fin 3) :
      integralRingHom ((GL2Adjoint.representation RationalFiniteAdeleIntegralProduct z) i j) =
      (GL2Adjoint.representation RationalFiniteAdeleRing g) i j :=
    (congrArg (fun a : Matrix.GeneralLinearGroup (Fin 3) RationalFiniteAdeleRing => a i j) hrep).symm
  have hc := integralProductMatrix_sign_of_adjoint_away p hp hp3 z
    (fun i j => by rw [hentry]; exact hAd i j)
  rcases hc with hc | hc
  · exact ⟨_, integralProductMatrix_principalThree z hc, congrArg (GL2Adjoint.representation _) hz⟩
  · have hc' : Matrix.GeneralLinearGroup.map integralFiniteAdeleModThree (-z) = 1 := by
      rw [matrixUnit_map_neg]
      exact hc
    refine ⟨_, integralProductMatrix_principalThree (-z) hc', ?_⟩
    rw [matrixUnit_map_neg, hz, GL2Adjoint.representation_neg]

#print axioms GL2Adjoint.representation_neg
#print axioms integralProductMatrix_principalThree
#print axioms exists_principalThreeMatrix_same_adjoint
end VasiuICM
