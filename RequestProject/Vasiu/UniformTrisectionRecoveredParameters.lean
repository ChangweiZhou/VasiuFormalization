import RequestProject.Vasiu.UniformTrisectionLiftCoordinates
import RequestProject.Vasiu.UniformTrisectionCoordinateRecovery

/-! # Actual recovered Kummer parameters in the marked fibre algebra

The displayed degree-nine algebra carries the normalized coordinates and
recovers the first Kummer root and its companion t. These are explicit ring
elements, with cube/unit relations derived from the existing marked data.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open TripleFormula WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

private theorem map_psi {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (a1 a3 x : B) :
    f (psi3 a1 a3 x) = psi3 (f a1) (f a3) (f x) := by
  simp only [psi3, map_add, map_mul, map_pow, map_ofNat]

private theorem map_omega {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (a1 a3 x y : B) :
    f (omegaPoly a1 a3 x y) = omegaPoly (f a1) (f a3) (f x) (f y) :=
  UniformTrisection.ev4_map f a3 a1 x y OMEGA

private theorem map_K {B C : Type} [CommRing B] [CommRing C] (f : B →+* C) (a1 a3 x : B) :
    f (omegaYCoefficient a1 a3 x) = omegaYCoefficient (f a1) (f a3) (f x) := by
  simp only [omegaYCoefficient, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]

def fibreYCoordinate : L.PFibreAlgebra :=
  fibreY L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
    L.markedP_ring_equation L.markedP_D_isUnit

/-- The canonical map also sends the actual recovered Y coordinate to YN/lambda^3. -/
theorem fibreToTrisection_y : L.fibreToTrisection L.fibreYCoordinate = L.liftPy := by
  have h := congrArg L.fibreToTrisection (fibreY_omega L.a1 L.a3 L.markedPx L.markedPy
    L.discriminant_isUnit L.markedP_ring_equation L.markedP_D_isUnit)
  change L.fibreToTrisection.toRingHom
      (omegaPoly (algebraMap L.S L.PFibreAlgebra L.a1) (algebraMap L.S L.PFibreAlgebra L.a3)
        (fibreRoot L.a1 L.a3 L.markedPx) L.fibreYCoordinate) =
    L.fibreToTrisection.toRingHom
      (algebraMap L.S L.PFibreAlgebra L.markedPy *
        psi3 (algebraMap L.S L.PFibreAlgebra L.a1) (algebraMap L.S L.PFibreAlgebra L.a3)
          (fibreRoot L.a1 L.a3 L.markedPx) ^ 3) at h
  rw [map_omega, map_mul, map_pow, map_psi] at h
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, fibreToTrisection_root] at h
  have hk := (fibreRoot_K_isUnit L.a1 L.a3 L.markedPx L.markedPy
    L.discriminant_isUnit L.markedP_ring_equation L.markedP_D_isUnit).map L.fibreToTrisection.toRingHom
  rw [map_K] at hk
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes, fibreToTrisection_root] at hk
  have he := h.trans L.liftPy_numerator.symm
  rw [omega_linear, omega_linear] at he
  exact hk.mul_left_cancel (add_right_cancel he)

def normalizedFibreX : L.PFibreAlgebra :=
  algebraMap L.S L.PFibreAlgebra L.lam ^ 2 * fibreRoot L.a1 L.a3 L.markedPx

def normalizedFibreY : L.PFibreAlgebra :=
  algebraMap L.S L.PFibreAlgebra L.lam ^ 3 * L.fibreYCoordinate

def normalizedFibrePsi : L.PFibreAlgebra :=
  psi3 (3 * algebraMap L.S L.PFibreAlgebra L.al)
    (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) L.normalizedFibreX

@[simp] theorem fibreToTrisection_normalizedX :
    L.fibreToTrisection L.normalizedFibreX = L.xPT := by
  simp only [normalizedFibreX, map_mul, map_pow, AlgHom.commutes, fibreToTrisection_root,
    liftPx_scale]

@[simp] theorem fibreToTrisection_normalizedY :
    L.fibreToTrisection L.normalizedFibreY = L.yPT := by
  simp only [normalizedFibreY, map_mul, map_pow, AlgHom.commutes, fibreToTrisection_y,
    liftPy_scale]

theorem normalizedFibre_curve :
    L.normalizedFibreY ^ 2 + 3 * algebraMap L.S L.PFibreAlgebra L.al *
      L.normalizedFibreX * L.normalizedFibreY +
      (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) * L.normalizedFibreY =
        L.normalizedFibreX ^ 3 := by
  obtain ⟨h1, h3⟩ := mapT_scaled (algebraMap L.S L.PFibreAlgebra) L.hA1 L.hA3
  rw [← h1, ← h3]
  simp only [normalizedFibreX, normalizedFibreY]
  have hc : L.fibreYCoordinate ^ 2 +
      algebraMap L.S L.PFibreAlgebra L.a1 * fibreRoot L.a1 L.a3 L.markedPx * L.fibreYCoordinate +
      algebraMap L.S L.PFibreAlgebra L.a3 * L.fibreYCoordinate =
        fibreRoot L.a1 L.a3 L.markedPx ^ 3 :=
    fibreY_curve L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
      L.markedP_ring_equation L.markedP_D_isUnit
  linear_combination algebraMap L.S L.PFibreAlgebra L.lam ^ 6 * hc

theorem normalizedFibrePsi_eq :
    L.normalizedFibrePsi = algebraMap L.S L.PFibreAlgebra L.lam ^ 8 *
      psi3 (algebraMap L.S L.PFibreAlgebra L.a1) (algebraMap L.S L.PFibreAlgebra L.a3)
        (fibreRoot L.a1 L.a3 L.markedPx) := by
  obtain ⟨h1, h3⟩ := mapT_scaled (algebraMap L.S L.PFibreAlgebra) L.hA1 L.hA3
  have h := psi3_scale (algebraMap L.S L.PFibreAlgebra L.lam)
    (algebraMap L.S L.PFibreAlgebra L.a1) (algebraMap L.S L.PFibreAlgebra L.a3)
    (fibreRoot L.a1 L.a3 L.markedPx)
  rw [h1, h3] at h
  exact h

theorem normalizedFibrePsi_isUnit : IsUnit L.normalizedFibrePsi := by
  rw [L.normalizedFibrePsi_eq]
  exact ((L.hlam.map (algebraMap L.S L.PFibreAlgebra)).pow 8).mul
    (fibreRoot_psi_isUnit L.a1 L.a3 L.markedPx L.discriminant_isUnit)

theorem normalizedFibre_Omega :
    omegaPoly (3 * algebraMap L.S L.PFibreAlgebra L.al)
      (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) L.normalizedFibreX L.normalizedFibreY =
        algebraMap L.S L.PFibreAlgebra L.YP * L.normalizedFibrePsi ^ 3 := by
  let f : L.S →+* L.PFibreAlgebra := algebraMap L.S L.PFibreAlgebra
  obtain ⟨h1, h3⟩ := mapT_scaled f L.hA1 L.hA3
  have h := omega_scale (f L.lam) (f L.a1) (f L.a3)
    (fibreRoot L.a1 L.a3 L.markedPx) L.fibreYCoordinate
  rw [h1, h3] at h
  rw [show omegaPoly (f L.a1) (f L.a3) (fibreRoot L.a1 L.a3 L.markedPx) L.fibreYCoordinate =
    f L.markedPy * psi3 (f L.a1) (f L.a3) (fibreRoot L.a1 L.a3 L.markedPx) ^ 3 from
      fibreY_omega L.a1 L.a3 L.markedPx L.markedPy L.discriminant_isUnit
        L.markedP_ring_equation L.markedP_D_isUnit] at h
  have hp := congrArg f L.markedPy_scale
  simp only [map_mul, map_pow] at hp
  calc
    _ = _ := h
    _ = _ := by rw [L.normalizedFibrePsi_eq, ← hp]; ring

def recoveredU : L.PFibreAlgebra :=
  (ynum (algebraMap L.S L.PFibreAlgebra L.al) L.normalizedFibreX L.normalizedFibreY -
    4 * (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) * L.normalizedFibreX ^ 3) *
      ↑L.normalizedFibrePsi_isUnit.unit⁻¹

theorem recoveredU_mul_psi :
    L.recoveredU * L.normalizedFibrePsi =
      ynum (algebraMap L.S L.PFibreAlgebra L.al) L.normalizedFibreX L.normalizedFibreY -
        4 * (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) * L.normalizedFibreX ^ 3 := by
  rw [recoveredU, mul_assoc, IsUnit.val_inv_mul, mul_one]

theorem recoveredU_cube : L.recoveredU ^ 3 = algebraMap L.S L.PFibreAlgebra L.YP := by
  apply (L.normalizedFibrePsi_isUnit.pow 3).mul_right_cancel
  rw [← mul_pow, L.recoveredU_mul_psi,
    recoveryU_cube _ _ _ L.normalizedFibre_curve, L.normalizedFibre_Omega]

theorem recoveredU_isUnit : IsUnit L.recoveredU := by
  have h : IsUnit (L.recoveredU ^ 3) := L.recoveredU_cube.symm ▸ L.uP.map (algebraMap L.S L.PFibreAlgebra)
  rw [show L.recoveredU ^ 3 = L.recoveredU * L.recoveredU ^ 2 by ring] at h
  exact isUnit_of_mul_isUnit_left h

def recoveredT : L.PFibreAlgebra :=
  algebraMap L.S L.PFibreAlgebra L.XP * ↑L.recoveredU_isUnit.unit⁻¹

theorem recoveredU_mul_T : L.recoveredU * L.recoveredT = algebraMap L.S L.PFibreAlgebra L.XP := by
  rw [recoveredT, mul_left_comm, IsUnit.mul_val_inv, mul_one]

theorem recoveredT_cube :
    L.recoveredT ^ 3 = L.recoveredU ^ 3 +
      3 * algebraMap L.S L.PFibreAlgebra L.al * L.recoveredU * L.recoveredT +
        (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) := by
  apply (L.recoveredU_isUnit.pow 3).mul_left_cancel
  have he := congrArg (algebraMap L.S L.PFibreAlgebra) L.eqP
  simp only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] at he
  calc
    _ = (L.recoveredU * L.recoveredT) ^ 3 := by ring
    _ = _ := by rw [L.recoveredU_mul_T, ← he, ← L.recoveredU_cube, ← L.recoveredU_mul_T]; ring

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisection_y
#print axioms VasiuICM.UniformTrisection.TowerLevel.recoveredU_cube
#print axioms VasiuICM.UniformTrisection.TowerLevel.recoveredT_cube
