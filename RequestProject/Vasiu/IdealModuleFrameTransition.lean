import RequestProject.Vasiu.IdealSheafModuleFrames

/-! # Literal parameter changes for ideal-module frames

The canonical inclusion into O_X detects equality of affine sections. Thus
changing an ideal equation by a unit changes its actual module-sheaf frame
by the same unit; the nth power changes by the nth power of that unit.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Changing the equation multiplies the actual frame by the same scalar. -/
theorem regularEquationSection_smul (U : X.affineOpens)
    (t t' a : Γ(X, U.1)) (hI : I.ideal U = Ideal.span {t})
    (hI' : I.ideal U = Ideal.span {t'}) (ht' : t' = a * t) :
    I.regularEquationSection U t' hI' = a • I.regularEquationSection U t hI := by
  apply (I.toModulesSectionsEquiv U).injective
  rw [map_smul]
  apply Subtype.ext
  change (I.toModulesSectionsEquiv U (I.regularEquationSection U t' hI') : Γ(X, U.1)) =
    a * (I.toModulesSectionsEquiv U (I.regularEquationSection U t hI) : Γ(X, U.1))
  simpa only [I.toModulesSectionsEquiv_coe, I.toModulesι_regularEquationSection] using! ht'

/-- The literal power-equation frame changes by the power of the unit. -/
theorem regularEquationSection_power_transition (U : X.affineOpens)
    (t t' : Γ(X, U.1)) (a : Γ(X, U.1)ˣ) (n : ℕ)
    (hI : I.ideal U = Ideal.span {t ^ n})
    (hI' : I.ideal U = Ideal.span {t' ^ n})
    (ht' : t' = (a : Γ(X, U.1)) * t) :
    I.regularEquationSection U (t' ^ n) hI' =
      ((a : Γ(X, U.1)) ^ n) • I.regularEquationSection U (t ^ n) hI := by
  apply I.regularEquationSection_smul U (t ^ n) (t' ^ n) _ hI hI'
  rw [ht', mul_pow]

end AlgebraicGeometry.Scheme.IdealSheafData

#print axioms AlgebraicGeometry.Scheme.IdealSheafData.regularEquationSection_smul
#print axioms AlgebraicGeometry.Scheme.IdealSheafData.regularEquationSection_power_transition
