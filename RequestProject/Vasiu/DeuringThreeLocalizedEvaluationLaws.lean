import RequestProject.Vasiu.DeuringThreeLocalizedAffineMap
import RequestProject.Vasiu.DeuringThreeLocalizedOriginMap
import RequestProject.Vasiu.DeuringThreeChartOverlapIdentity

/-! Actual localized Deuring maps satisfy the target overlap equations after
any common evaluation of the two source charts. -/
noncomputable section
universe u
namespace VasiuICM.DeuringThreeCandidate
variable {R F : Type u} [CommRing R] [CommRing F] (a b : R)

theorem map_originG (f : R →+* F) (a b u v : R) :
    f (originG a b u v) = originG (f a) (f b) (f u) (f v) := by
  simp only [originG, map_add, map_one, map_mul]

theorem map_originL (f : R →+* F) (a b u v : R) :
    f (originL a b u v) = originL (f a) (f b) (f u) (f v) := by
  simp only [originL, map_originG, map_add, map_sub, map_mul, map_pow]

theorem map_xNumerator (f : R →+* F) (a b x : R) :
    f (xNumerator a b x) = xNumerator (f a) (f b) (f x) := by
  simp only [xNumerator, map_add, map_sub, map_mul, map_pow]

theorem map_yNumerator (f : R →+* F) (a b x y : R) :
    f (yNumerator a b x y) = yNumerator (f a) (f b) (f x) (f y) := by
  simp only [yNumerator, map_add, map_sub, map_mul, map_pow, map_ofNat]

theorem map_outputX (f : LocalizedSource a b →+* F) :
    f (outputX a b) = xNumerator (f (localizedBase a b a)) (f (localizedBase a b b))
      (f (localizedX a b)) * f (localizedInvX a b) ^ 2 := by
  unfold outputX
  rw [map_mul, map_xNumerator, map_pow]

theorem map_outputY (f : LocalizedSource a b →+* F) :
    f (outputY a b) = yNumerator (f (localizedBase a b a)) (f (localizedBase a b b))
      (f (localizedX a b)) (f (localizedY a b)) * f (localizedInvX a b) ^ 3 := by
  unfold outputY
  rw [map_mul, map_yNumerator, map_pow]

theorem map_originOutputU (f : LocalizedOrigin a b →+* F) :
    f (originOutputU a b) = f (originLocalizedU a b) *
      originL (f (originLocalizedBase a b a)) (f (originLocalizedBase a b b))
        (f (originLocalizedU a b)) (f (originLocalizedV a b)) * f (originInvH a b) := by
  unfold originOutputU
  rw [map_mul, map_mul, map_originL]

theorem map_originOutputV (f : LocalizedOrigin a b →+* F) :
    f (originOutputV a b) = f (originLocalizedU a b) ^ 3 * f (originInvH a b) := by
  unfold originOutputV
  rw [map_mul, map_pow]

theorem mapped_origin_source_equation (fy : LocalizedOrigin a b →+* F) :
    fy (originLocalizedV a b) *
      originG (fy (originLocalizedBase a b a)) (fy (originLocalizedBase a b b))
        (fy (originLocalizedU a b)) (fy (originLocalizedV a b)) =
      fy (originLocalizedU a b) ^ 3 := by
  simpa only [map_originG, map_mul, map_one, map_pow] using!
    congrArg fy (originLocalized_source_equation a b)

theorem mapped_affine_inverse (fz : LocalizedSource a b →+* F) :
    fz (localizedX a b) * fz (localizedInvX a b) = 1 := by
  simpa only [map_mul, map_one] using! congrArg fz (localizedX_mul_inv a b)

theorem mapped_origin_inverse (fy : LocalizedOrigin a b →+* F) :
    originH (fy (originLocalizedBase a b a)) (fy (originLocalizedBase a b b))
      (fy (originLocalizedU a b)) (fy (originLocalizedV a b)) * fy (originInvH a b) = 1 := by
  simpa only [map_mul, map_one, map_originH] using!
    congrArg fy (originLocalized_inverse a b)

end VasiuICM.DeuringThreeCandidate
#print axioms VasiuICM.DeuringThreeCandidate.map_outputX
#print axioms VasiuICM.DeuringThreeCandidate.map_outputY
#print axioms VasiuICM.DeuringThreeCandidate.map_originOutputU
#print axioms VasiuICM.DeuringThreeCandidate.map_originOutputV
#print axioms VasiuICM.DeuringThreeCandidate.mapped_origin_source_equation
#print axioms VasiuICM.DeuringThreeCandidate.mapped_affine_inverse
#print axioms VasiuICM.DeuringThreeCandidate.mapped_origin_inverse
