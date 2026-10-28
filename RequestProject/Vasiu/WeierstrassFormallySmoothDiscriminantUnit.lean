import RequestProject.Vasiu.WeierstrassDiscriminantGeometricConverse
import RequestProject.Vasiu.WeierstrassDiscriminantUnitOfGeometricNonzero
import RequestProject.Vasiu.WeierstrassFormallySmoothGeometricNonsingular

/-! The native discriminant is a unit over an arbitrary commutative base
when its actual native affine coordinate algebra is formally smooth. No
coordinate-ring base-change identification or reducedness premise is needed. -/
noncomputable section
universe u
namespace VasiuICM

theorem weierstrass_discriminant_isUnit_of_formallySmooth
    {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)
    [Algebra.FormallySmooth R W.CoordinateRing] : IsUnit W.Δ := by
  apply weierstrass_discriminant_isUnit_of_geometric_nonzero W
  intro K _ _ f hΔ
  letI : Algebra R K := f.toAlgebra
  obtain ⟨x,y,hF,hX,hY⟩ := weierstrass_exists_singular_of_discriminant_zero
    (W.map f).toAffine hΔ
  exact weierstrass_formallySmooth_no_geometric_singular_point W x y hF hX hY

/-- This supplies the native elliptic discriminant class, rather than assuming it. -/
theorem weierstrass_isElliptic_of_formallySmooth
    {R : Type u} [CommRing R] (W : WeierstrassCurve.Affine R)
    [Algebra.FormallySmooth R W.CoordinateRing] : W.IsElliptic :=
  ⟨weierstrass_discriminant_isUnit_of_formallySmooth W⟩

end VasiuICM
#print axioms VasiuICM.weierstrass_discriminant_isUnit_of_formallySmooth
#print axioms VasiuICM.weierstrass_isElliptic_of_formallySmooth
