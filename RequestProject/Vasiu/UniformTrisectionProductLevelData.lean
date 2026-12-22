import RequestProject.Vasiu.UniformTrisectionFibreSchemeIso

/-! # The existing second marking over the existing first extension

Both level records are built from the original coefficients, markings and
ring map. Their equations and units are mapped proofs. The second extension
is definitionally the existing T2, and unscaling commutes with this map.
-/
noncomputable section
namespace VasiuICM.UniformTrisection.TowerLevel
open WeierstrassCubic WeierstrassCubic.Tripling
variable (L : TowerLevel)

/-- Exchange only the two existing markings. -/
def qLevel : TowerLevel where
  S := L.S
  lam := L.lam
  a1 := L.a1
  a3 := L.a3
  al := L.al
  w := L.w
  XP := L.XQ
  YP := L.YQ
  XQ := L.XP
  YQ := L.YP
  hlam := L.hlam
  hA1 := L.hA1
  hA3 := L.hA3
  h3 := L.h3
  hw := L.hw
  hA := L.hA
  eqP := L.eqQ
  eqQ := L.eqP
  uP := L.uQ
  uQ := L.uP
  dP := L.dQ
  dQ := L.dP

/-- Coefficient transport of the existing data, with every premise derived. -/
def coefficientChange {B : Type} [CommRing B] (f : L.S →+* B) : TowerLevel where
  S := B
  lam := f L.lam
  a1 := f L.a1
  a3 := f L.a3
  al := f L.al
  w := f L.w
  XP := f L.XP
  YP := f L.YP
  XQ := f L.XQ
  YQ := f L.YQ
  hlam := L.hlam.map f
  hA1 := by simpa only [map_mul, map_ofNat] using! congrArg f L.hA1
  hA3 := by simpa only [map_mul, map_pow, map_sub, map_one] using! congrArg f L.hA3
  h3 := by simpa only [map_ofNat] using! L.h3.map f
  hw := by simpa only [map_add, map_pow, map_one, map_zero] using! congrArg f L.hw
  hA := by simpa only [map_sub, map_pow, map_one] using! L.hA.map f
  eqP := by simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using! congrArg f L.eqP
  eqQ := by simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using! congrArg f L.eqQ
  uP := L.uP.map f
  uQ := L.uQ.map f
  dP := by simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using! L.dP.map f
  dQ := by simpa only [map_add, map_mul, map_pow, map_sub, map_one, map_ofNat] using! L.dQ.map f

@[simp] theorem coefficientChange_inverseLambda {B : Type} [CommRing B] (f : L.S →+* B) :
    (L.coefficientChange f).inverseLambda = f L.inverseLambda := by
  change (↑(L.hlam.map f).unit⁻¹ : B) = f L.inverseLambda
  apply (L.hlam.map f).mul_left_cancel
  rw [IsUnit.mul_val_inv, ← map_mul, lambda_mul_inverse, map_one]

@[simp] theorem coefficientChange_markedPx {B : Type} [CommRing B] (f : L.S →+* B) :
    (L.coefficientChange f).markedPx = f L.markedPx := by
  simp only [markedPx, coefficientChange_inverseLambda, map_mul, map_pow]
  rfl

@[simp] theorem coefficientChange_markedPy {B : Type} [CommRing B] (f : L.S →+* B) :
    (L.coefficientChange f).markedPy = f L.markedPy := by
  simp only [markedPy, coefficientChange_inverseLambda, map_mul, map_pow]
  rfl

/-- The second marked problem over the actual existing first extension. -/
def qAfterP : TowerLevel := L.qLevel.coefficientChange (algebraMap L.S L.T)

/-- These are exactly the existing second-step rings, including their ring operations. -/
def qAfterP_toT2 : L.qAfterP.T ≃+* L.T2 := RingEquiv.refl _

@[simp] theorem qAfterP_markedPx :
    L.qAfterP.markedPx = algebraMap L.S L.T L.markedQx :=
  L.qLevel.coefficientChange_markedPx (algebraMap L.S L.T)

@[simp] theorem qAfterP_markedPy :
    L.qAfterP.markedPy = algebraMap L.S L.T L.markedQy :=
  L.qLevel.coefficientChange_markedPy (algebraMap L.S L.T)

end VasiuICM.UniformTrisection.TowerLevel
#print axioms VasiuICM.UniformTrisection.TowerLevel.coefficientChange_inverseLambda
#print axioms VasiuICM.UniformTrisection.TowerLevel.qAfterP_toT2
