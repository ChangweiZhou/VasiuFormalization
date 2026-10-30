import RequestProject.Vasiu.NativeCyclicNestedDegreeNormalizedInput

/-! The direct degree e*d quotient uses the SAME original curve and sections.
Its full-level and unit data are rebracketings, not new hypotheses. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)

include he hd in
theorem cyclicNestedDegree_product_bound : 2 ≤ e*d :=
  le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul he hd)

include hu in
theorem cyclicNestedDegree_product_unit : IsUnit (((e*d)*(3*N) : ℕ) : R) := by
  have h : (e*d)*(3*N)=e*(3*(d*N)) := by ac_rfl
  rw [h]
  exact hu

include hb in
theorem cyclicNestedDegree_product_basis :
    (projectiveCommGroupScheme W).IsDrinfeldBasisOver ((e*d)*(3*N)) (𝟙 _) A B := by
  have h : (e*d)*(3*N)=e*(3*(d*N)) := by ac_rfl
  rw [h]
  exact hb

def cyclicNestedDegreeDirectFamily : OriginalMarkedFamily R :=
  nativeCyclicHigherMarkedFamily W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B
    (cyclicNestedDegree_product_basis W e d N A B hb)

def cyclicNestedDegreeDirectHom : (projectiveCommGroupScheme W).overObj ⟶
    (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver.overObj :=
  nativeCyclicHigherMarkedHom W (e*d) N (cyclicNestedDegree_product_bound e d he hd)
    (cyclicNestedDegree_product_unit e d N hu) A B
    (cyclicNestedDegree_product_basis W e d N A B hb)

instance cyclicNestedDegreeDirectHom_isMonHom :
    IsMonHom (cyclicNestedDegreeDirectHom W e d N he hd hu A B hb) := by
  unfold cyclicNestedDegreeDirectHom
  infer_instance

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegree_product_basis
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeDirectFamily
