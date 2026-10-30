import RequestProject.Vasiu.NativeCyclicMiddleMatrixKernelScalar
import RequestProject.Vasiu.DrinfeldIndexHomNaturalCoefficients

/-! Actual coefficient-index homomorphism into the ORIGINAL represented
section group, with generator torsion produced by the given full basis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

include he hb in
theorem cyclicMiddleMatrixSource_generators_torsion :
    (schemeHomOverToOverHom A)^(e*(3*(d*N)))=1 ∧
      (schemeHomOverToOverHom B)^(e*(3*(d*N)))=1 := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom :=
    inferInstanceAs (IsSeparated (structureMorphism W))
  have hm : 0 < 3*(d*N) := Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne d)) (Nat.pos_of_ne_zero (NeZero.ne N)))
  exact hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _)
    (le_trans he (Nat.le_mul_of_pos_right e hm))

def cyclicMiddleMatrixSourceIndexHom
    (W : WeierstrassCurve R) [W.IsElliptic]
    (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e)
    (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
    (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
    (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B) :
    Multiplicative (ZMod (e*(3*(d*N))) × ZMod (e*(3*(d*N)))) →*
      (Over.mk (𝟙 (Spec (.of R))) ⟶ (projectiveCommGroupScheme W).overObj) :=
  (projectiveCommGroupScheme W).drinfeldIndexHom (𝟙 _) A B
    (cyclicMiddleMatrixSource_generators_torsion W e d N he A B hb).1
    (cyclicMiddleMatrixSource_generators_torsion W e d N he A B hb).2

include hu in
theorem cyclicMiddleMatrixSourceIndexHom_nat_pair (a b : ℕ) :
    cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd ((a : ZMod (e*(3*(d*N)))),(b : ZMod (e*(3*(d*N)))))) =
      (schemeHomOverToOverHom A)^a * (schemeHomOverToOverHom B)^b :=
  (projectiveCommGroupScheme W).drinfeldIndexHom_nat_pair (𝟙 _) A B _ _ a b

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSource_generators_torsion
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIndexHom
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIndexHom_nat_pair
