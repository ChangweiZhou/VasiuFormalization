import RequestProject.Vasiu.UniformTrisectionRecoveredParameters

/-! # The canonical fibre map recovers the actual two Kummer generators

All recovered elements live in the displayed marked-fibre algebra. Their
images are the existing u2 and vv, so the forthcoming surjectivity assertion
concerns this particular coefficient-preserving map.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open TripleFormula WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

theorem fibreToTrisection_normalizedPsi :
    L.fibreToTrisection L.normalizedFibrePsi =
      psi3 (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT := by
  simp only [normalizedFibrePsi, psi3, map_add, map_mul, map_pow, map_sub, map_one,
    map_ofNat, AlgHom.commutes, fibreToTrisection_normalizedX]

/-- The first reconstructed element maps to the existing first adjoined root. -/
theorem fibreToTrisection_recoveredU : L.fibreToTrisection L.recoveredU = u2 L.uP := by
  have h := congrArg L.fibreToTrisection L.recoveredU_mul_psi
  have hn : L.fibreToTrisection
      (ynum (algebraMap L.S L.PFibreAlgebra L.al) L.normalizedFibreX L.normalizedFibreY -
        4 * (algebraMap L.S L.PFibreAlgebra L.al ^ 3 - 1) * L.normalizedFibreX ^ 3) =
      ynum (algebraMap L.S L.T L.al) L.xPT L.yPT -
        4 * (algebraMap L.S L.T L.al ^ 3 - 1) * L.xPT ^ 3 := by
    simp only [ynum, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one,
      AlgHom.commutes, fibreToTrisection_normalizedX, fibreToTrisection_normalizedY]
  rw [map_mul, hn, L.fibreToTrisection_normalizedPsi] at h
  obtain ⟨hw, ht, hv⟩ := tri_ring L.uP L.hw L.eqP
  have hr := recoveryU_numerator _ _ _ _ _ hw ht hv
  change ynum (algebraMap L.S L.T L.al) L.xPT L.yPT -
      4 * (algebraMap L.S L.T L.al ^ 3 - 1) * L.xPT ^ 3 =
    u2 L.uP * psi3 (3 * algebraMap L.S L.T L.al) (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT at hr
  have hu : IsUnit (psi3 (3 * algebraMap L.S L.T L.al)
      (algebraMap L.S L.T L.al ^ 3 - 1) L.xPT) := by
    rw [← L.fibreToTrisection_normalizedPsi]
    exact L.normalizedFibrePsi_isUnit.map L.fibreToTrisection.toRingHom
  exact hu.mul_right_cancel (h.trans hr)

theorem fibreToTrisection_recoveredT : L.fibreToTrisection L.recoveredT = tP L.uP := by
  have h := congrArg L.fibreToTrisection L.recoveredU_mul_T
  rw [map_mul, L.fibreToTrisection_recoveredU, AlgHom.commutes] at h
  have ht : u2 L.uP * tP L.uP = algebraMap L.S L.T L.XP := by
    have he := congrArg (algebraMap (Tri1 L.YP) L.T) (ut_eq (XR := L.XP) L.uP)
    simpa only [map_mul, ← IsScalarTower.algebraMap_apply, u2, tP] using! he
  have hu : IsUnit (u2 (al := L.al) (w := L.w) (XR := L.XP) L.uP) := by
    rw [← L.fibreToTrisection_recoveredU]
    exact L.recoveredU_isUnit.map L.fibreToTrisection.toRingHom
  exact hu.mul_left_cancel (h.trans ht.symm)

def recoveredDet : L.PFibreAlgebra :=
  recoveryDet (algebraMap L.S L.PFibreAlgebra L.al) (algebraMap L.S L.PFibreAlgebra L.w)
    L.recoveredU L.recoveredT

theorem recoveredDet_isUnit : IsUnit L.recoveredDet := by
  apply recoveryDet_isUnit _ _ _ _ _ _ _ L.recoveredT_cube
  · simpa only [map_ofNat] using! L.h3.map (algebraMap L.S L.PFibreAlgebra)
  · exact mapT_unitA (algebraMap L.S L.PFibreAlgebra) L.hA
  · exact map_w (algebraMap L.S L.PFibreAlgebra) L.hw

def recoveredVNumerator : L.PFibreAlgebra :=
  recoveryY2 (algebraMap L.S L.PFibreAlgebra L.al) (algebraMap L.S L.PFibreAlgebra L.w)
      L.recoveredU L.recoveredT *
      (L.normalizedFibreX - recoveryX0 (algebraMap L.S L.PFibreAlgebra L.al)
        (algebraMap L.S L.PFibreAlgebra L.w) L.recoveredU L.recoveredT) -
    recoveryX2 (algebraMap L.S L.PFibreAlgebra L.al) (algebraMap L.S L.PFibreAlgebra L.w)
      L.recoveredU L.recoveredT *
      (L.normalizedFibreY - recoveryY0 (algebraMap L.S L.PFibreAlgebra L.al)
        (algebraMap L.S L.PFibreAlgebra L.w) L.recoveredU L.recoveredT)

def recoveredV : L.PFibreAlgebra := L.recoveredVNumerator * ↑L.recoveredDet_isUnit.unit⁻¹

theorem recoveredV_mul_det : L.recoveredV * L.recoveredDet = L.recoveredVNumerator := by
  rw [recoveredV, mul_assoc, IsUnit.val_inv_mul, mul_one]

private theorem map_recoveredDet :
    L.fibreToTrisection L.recoveredDet =
      recoveryDet (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP) (tP L.uP) := by
  simp only [recoveredDet, recoveryDet, recoveryX1, recoveryX2, recoveryY1, recoveryY2,
    map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one,
    AlgHom.commutes, fibreToTrisection_recoveredU, fibreToTrisection_recoveredT]

private theorem map_recoveredVNumerator :
    L.fibreToTrisection L.recoveredVNumerator =
      recoveryY2 (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP) (tP L.uP) *
        (L.xPT - recoveryX0 (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP) (tP L.uP)) -
      recoveryX2 (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP) (tP L.uP) *
        (L.yPT - recoveryY0 (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w) (u2 L.uP) (tP L.uP)) := by
  simp only [recoveredVNumerator, recoveryX0, recoveryX2, recoveryY0, recoveryY2,
    map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one,
    AlgHom.commutes, fibreToTrisection_recoveredU, fibreToTrisection_recoveredT,
    fibreToTrisection_normalizedX, fibreToTrisection_normalizedY]

/-- The second reconstructed element maps to the existing second adjoined root. -/
theorem fibreToTrisection_recoveredV :
    L.fibreToTrisection L.recoveredV = vv L.al L.w L.XP L.YP L.uP := by
  have h := congrArg L.fibreToTrisection L.recoveredV_mul_det
  rw [map_mul, L.map_recoveredDet, L.map_recoveredVNumerator] at h
  have hr := recoveryV_numerator (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w)
    (u2 L.uP) (tP L.uP) (vv L.al L.w L.XP L.YP L.uP)
  change _ = recoveryDet _ _ (u2 L.uP) (tP L.uP) * vv L.al L.w L.XP L.YP L.uP at hr
  have hu : IsUnit (recoveryDet (algebraMap L.S L.T L.al) (algebraMap L.S L.T L.w)
      (u2 L.uP) (tP L.uP)) := by
    rw [← L.map_recoveredDet]
    exact L.recoveredDet_isUnit.map L.fibreToTrisection.toRingHom
  apply hu.mul_right_cancel
  exact h.trans (hr.trans (mul_comm _ _))

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisection_recoveredU
#print axioms VasiuICM.UniformTrisection.TowerLevel.recoveredDet_isUnit
#print axioms VasiuICM.UniformTrisection.TowerLevel.fibreToTrisection_recoveredV
