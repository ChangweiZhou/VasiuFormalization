import RequestProject.Vasiu.NativeScalarPaddedIndexReadbacks

/-! Scalar-balanced total degree produces the second original full level,
unit and basis. It is not an assertion of kernel-span equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic

theorem scalarPaddedMiddle_level_eq {e d b e' d' b' N : ℕ}
    (h : b*b*(e*d)=b'*b'*(e'*d')) :
    e*(3*(d*N))*(b*b) = e'*(3*(d'*N))*(b'*b') := by
  calc
    _ = (b*b*(e*d))*(3*N) := by ring
    _ = (b'*b'*(e'*d'))*(3*N) := congrArg (fun k => k*(3*N)) h
    _ = _ := by ring

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d b e' d' b' N : ℕ)
variable [NeZero e] [NeZero d] [NeZero b] [NeZero e'] [NeZero d'] [NeZero b'] [NeZero N]
variable (he : 2≤e) (he' : 2≤e') (h : b*b*(e*d)=b'*b'*(e'*d'))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)

include h hu in
theorem nativeScalarPadded_equalProduct_unit :
    IsUnit ((e'*(3*(d'*N))*(b'*b') : ℕ) : R) := by
  rw [← scalarPaddedMiddle_level_eq (N:=N) h]
  exact hu

include h hAB in
theorem nativeScalarPadded_equalProduct_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e'*(3*(d'*N))*(b'*b')) (𝟙 _) A B := by
  rw [← scalarPaddedMiddle_level_eq (N:=N) h]
  exact hAB

theorem nativeScalarPaddedSourceIndexHom_equalProduct
    (hAB' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e'*(3*(d'*N))*(b'*b')) (𝟙 _) A B)
    (z : ZMod (e'*(3*(d'*N))*(b'*b')) × ZMod (e'*(3*(d'*N))*(b'*b'))) :
    nativeScalarPaddedSourceIndexHom W e d N b he A B hAB
      (Multiplicative.ofAdd (equalModulusCoefficientMap (scalarPaddedMiddle_level_eq h) z)) =
      nativeScalarPaddedSourceIndexHom W e' d' N b' he' A B hAB' (Multiplicative.ofAdd z) :=
  nativeFullBasisIndexHom_equalModulus W (e*(3*(d*N))*(b*b))
    (nativeScalarPadded_upper_bound e d N b he) A B hAB
    (e'*(3*(d'*N))*(b'*b')) (nativeScalarPadded_upper_bound e' d' N b' he')
    (scalarPaddedMiddle_level_eq h) hAB' z

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPadded_equalProduct_unit
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPadded_equalProduct_basis
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedSourceIndexHom_equalProduct
