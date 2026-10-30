import RequestProject.Vasiu.FiniteEtaleGroupOperationIdentityTransfer
import RequestProject.Vasiu.FiniteEtaleGroupAssociativityTransfer

/-! An actual commutative group structure on the target of an étale
surjective cover, constructed from descended operations and their literal
readbacks. All target axioms are derived; none is a supplied premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {S Q : Scheme} (G : CommGroupSchemeOver S)
variable (r : Q ⟶ S) (q : G.carrier ⟶ Q) (hqr : q ≫ r = G.hom)
variable [Etale q] [Surjective q]
variable (m : sqOver r ⟶ Q) (e : S ⟶ Q) (j : Q ⟶ Q)
variable (hm : m ≫ r = pullback.fst r r ≫ r)
variable (he : e ≫ r = 𝟙 S) (hj : j ≫ r = r)
variable (hmq : finiteEtaleOverProductMap G.hom G.hom r r q q hqr hqr ≫ m = G.mul ≫ q)
variable (heq : e = G.one ≫ q) (hjq : q ≫ j = G.inv ≫ q)

def quotientCommGroupStructure : CommGroupSchemeOver S where
  carrier := Q
  hom := r
  mul := m
  one := e
  inv := j
  mul_hom := hm
  one_hom := he
  inv_hom := hj
  one_mul := quotient_one_mul (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (e := e) (he := he) (hmq := hmq) (heq := heq)
  mul_one := quotient_mul_one (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (e := e) (he := he) (hmq := hmq) (heq := heq)
  mul_assoc := quotient_mul_assoc (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (hm := hm) (hmq := hmq)
  inv_mul_cancel := quotient_inv_mul_cancel (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (e := e) (j := j) (hj := hj) (hmq := hmq) (heq := heq) (hjq := hjq)
  mul_inv_cancel := quotient_mul_inv_cancel (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (e := e) (j := j) (hj := hj) (hmq := hmq) (heq := heq) (hjq := hjq)
  mul_comm := quotient_mul_comm (G := G) (r := r) (q := q) (hqr := hqr)
    (m := m) (hmq := hmq)

end VasiuICM
#print axioms VasiuICM.quotientCommGroupStructure
