import RequestProject.Reuse.GenericCompatibleOperations
import RequestProject.Reuse.GenericBaseChangeWordEpi

/-! The same compatible carrier and operations become an abelian scheme.
All six laws come from genuine flat-cover word epimorphisms. Properness,
smoothness and the genuine geometric-fibre predicate are retained exactly. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.GenericCompatibleOperations.CompatibleOperations
variable {S T : Scheme.{u}} {A : AbelianSchemeCore S}
  {Y : Scheme.{u}} {p : Y ⟶ T} {b : S ⟶ T} {q : A.carrier ⟶ Y}
  {hq : q ≫ p = A.hom ≫ b}
  (O : CompatibleOperations A p b q hq)
  (e : pullback p b ≅ A.carrier) (he : e.inv ≫ pullback.snd p b = A.hom)
  (hqread : q = e.inv ≫ pullback.fst p b)
  [Flat b] [Surjective b] [IsProper p] [Smooth p]
  (hconn : HasGeometricallyConnectedFibres p)

/-- No carrier, stage, or operation is changed by this packaging. -/
def toAbelianModel : AbelianSchemeCore T := by
  letI : Epi q := by
    rw [hqread]
    exact baseChangeWordMap_epi p b e
  letI : Epi (pullback.map A.hom A.hom p p q q b hq.symm hq.symm) := by
    subst q
    exact baseChangeWordPair_epi p b A.hom e he
  letI : Epi (operationTripleMap A.hom p b q hq) := by
    subst q
    exact baseChangeWordTriple_epi p b A.hom e he
  exact {
    toCommGroupSchemeOver := O.toCommGroup
    smooth_hom := by change Smooth p; infer_instance
    isProper_hom := by change IsProper p; infer_instance
    connected_fibres := hconn }

@[simp] theorem toAbelianModel_carrier :
    (O.toAbelianModel e he hqread hconn).carrier = Y := rfl
@[simp] theorem toAbelianModel_hom :
    (O.toAbelianModel e he hqread hconn).hom = p := rfl
@[simp] theorem toAbelianModel_one :
    (O.toAbelianModel e he hqread hconn).one = O.one := rfl
@[simp] theorem toAbelianModel_inv :
    (O.toAbelianModel e he hqread hconn).inv = O.inv := rfl
@[simp] theorem toAbelianModel_mul :
    (O.toAbelianModel e he hqread hconn).mul = O.mul := rfl

/-- The original pullback carrier comparison is literally reused. -/
def toAbelianModel_fullIso :
    pullback (O.toAbelianModel e he hqread hconn).hom b ≅ A.carrier := e

theorem toAbelianModel_fullIso_over :
    (O.toAbelianModel_fullIso e he hqread hconn).inv ≫ pullback.snd _ _ = A.hom := he

theorem toAbelianModel_q_readback :
    q = (O.toAbelianModel_fullIso e he hqread hconn).inv ≫ pullback.fst _ _ := hqread

theorem toAbelianModel_one_readback :
    b ≫ (O.toAbelianModel e he hqread hconn).one = A.one ≫ q := O.one_readback

theorem toAbelianModel_inv_readback :
    q ≫ (O.toAbelianModel e he hqread hconn).inv = A.inv ≫ q := O.inv_readback

theorem toAbelianModel_mul_readback :
    pullback.map A.hom A.hom p p q q b hq.symm hq.symm ≫
      (O.toAbelianModel e he hqread hconn).mul = A.mul ≫ q := O.mul_readback

end VasiuICM.GenericCompatibleOperations.CompatibleOperations
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toAbelianModel
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toAbelianModel_q_readback
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toAbelianModel_one_readback
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toAbelianModel_inv_readback
#print axioms VasiuICM.GenericCompatibleOperations.CompatibleOperations.toAbelianModel_mul_readback
