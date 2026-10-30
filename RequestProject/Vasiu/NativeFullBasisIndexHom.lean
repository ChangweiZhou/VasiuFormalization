import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIndexHom
import RequestProject.Vasiu.DrinfeldIndexHomEqualModulus

/-! The existing Drinfeld coefficient hom on the actual native curve,
with torsion produced from an arbitrary original full level. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (m : ℕ) [NeZero m] (hm : 2≤m)
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver m (𝟙 _) A B)

include hm hb in
theorem nativeFullBasis_generators_torsion :
    (schemeHomOverToOverHom A)^m=1 ∧ (schemeHomOverToOverHom B)^m=1 := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (projectiveCommGroupScheme W).hom :=
    inferInstanceAs (IsSeparated (structureMorphism W))
  exact hb.generators_pow_eq_one (projectiveCommGroupScheme W) (𝟙 _) hm

def nativeFullBasisIndexHom : Multiplicative (ZMod m × ZMod m) →*
    (Over.mk (𝟙 (Spec (.of R))) ⟶ (projectiveCommGroupScheme W).overObj) :=
  (projectiveCommGroupScheme W).drinfeldIndexHom (𝟙 _) A B
    (nativeFullBasis_generators_torsion W m hm A B hb).1
    (nativeFullBasis_generators_torsion W m hm A B hb).2

theorem nativeFullBasisIndexHom_nat_pair (a b : ℕ) :
    nativeFullBasisIndexHom W m hm A B hb
      (Multiplicative.ofAdd ((a:ZMod m),(b:ZMod m))) =
      (schemeHomOverToOverHom A)^a * (schemeHomOverToOverHom B)^b :=
  (projectiveCommGroupScheme W).drinfeldIndexHom_nat_pair (𝟙 _) A B _ _ a b

theorem nativeFullBasisIndexHom_equalModulus
    (n : ℕ) [NeZero n] (hn : 2≤n) (h : m=n)
    (hb' : (projectiveCommGroupScheme W).IsDrinfeldBasisOver n (𝟙 _) A B)
    (z : ZMod n × ZMod n) :
    nativeFullBasisIndexHom W m hm A B hb
      (Multiplicative.ofAdd (equalModulusCoefficientMap h z)) =
      nativeFullBasisIndexHom W n hn A B hb' (Multiplicative.ofAdd z) :=
  (projectiveCommGroupScheme W).drinfeldIndexHom_equalModulus (𝟙 _) A B h _ _ _ _ z

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeFullBasisIndexHom
#print axioms VasiuICM.WeierstrassCubic.nativeFullBasisIndexHom_nat_pair
