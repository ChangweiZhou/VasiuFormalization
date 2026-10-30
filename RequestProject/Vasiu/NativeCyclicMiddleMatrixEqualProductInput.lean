import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIndexHom
import RequestProject.Vasiu.DrinfeldIndexHomEqualModulus

/-! Equal total product supplies the second ACTUAL source-level input on
exactly the same W,A,B. It does not imply equality of kernel subgroups. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic

theorem cyclicMiddleMatrix_level_eq {e d e' d' N : ℕ}
    (h : e*d = e'*d') : e*(3*(d*N)) = e'*(3*(d'*N)) := by
  calc
    e*(3*(d*N)) = (e*d)*(3*N) := by ring
    _ = (e'*d')*(3*N) := congrArg (fun k => k*(3*N)) h
    _ = e'*(3*(d'*N)) := by ring

variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (he' : 2 ≤ e') (h : e*d = e'*d')
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

include h hu in
theorem cyclicMiddleMatrix_equalProduct_unit :
    IsUnit ((e'*(3*(d'*N)) : ℕ) : R) := by
  rw [← cyclicMiddleMatrix_level_eq (N := N) h]
  exact hu

include h hb in
theorem cyclicMiddleMatrix_equalProduct_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e'*(3*(d'*N))) (𝟙 _) A B := by
  rw [← cyclicMiddleMatrix_level_eq (N := N) h]
  exact hb

include hu in
theorem cyclicMiddleMatrixSourceIndexHom_equalProduct
    (hu' : IsUnit ((e'*(3*(d'*N)) : ℕ) : R))
    (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e'*(3*(d'*N))) (𝟙 _) A B)
    (z : ZMod (e'*(3*(d'*N))) × ZMod (e'*(3*(d'*N)))) :
    cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h) z)) =
    cyclicMiddleMatrixSourceIndexHom W e' d' N he' hu' A B hb' (Multiplicative.ofAdd z) :=
  (projectiveCommGroupScheme W).drinfeldIndexHom_equalModulus (𝟙 _) A B
    (cyclicMiddleMatrix_level_eq h) _ _ _ _ z

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_equalProduct_unit
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrix_equalProduct_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIndexHom_equalProduct
