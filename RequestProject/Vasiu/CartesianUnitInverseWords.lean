import RequestProject.Vasiu.CartesianOperationPullback

/-! The four unit/inverse words commute with canonical Cartesian pullback
of operation maps, before any stage group laws are imposed. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
inductive UnitInverseWordIndex
  | leftUnit | rightUnit | leftInverse | rightInverse
  deriving DecidableEq, Fintype

variable {X S : Scheme.{u}} (p : X ⟶ S)
  (one : S ⟶ X) (inv : X ⟶ X)
  (h1 : one ≫ p = 𝟙 _) (hi : inv ≫ p = p)

def unitInverseGraph : UnitInverseWordIndex → (X ⟶ pullback p p)
  | .leftUnit => oneSectionLift p one h1
  | .rightUnit => sectionOneLift p one h1
  | .leftInverse => invLeftLift p inv hi
  | .rightInverse => invRightLift p inv hi

def unitInverseWord (mul : pullback p p ⟶ X) (i : UnitInverseWordIndex) : X ⟶ X :=
  unitInverseGraph p one inv h1 hi i ≫ mul

def unitInverseWordTarget : UnitInverseWordIndex → (X ⟶ X)
  | .leftUnit => 𝟙 _
  | .rightUnit => 𝟙 _
  | .leftInverse => p ≫ one
  | .rightInverse => p ≫ one

theorem unitInverseWord_over (mul : pullback p p ⟶ X)
    (hm : mul ≫ p = pullback.fst p p ≫ p) (i : UnitInverseWordIndex) :
    unitInverseWord p one inv h1 hi mul i ≫ p = p := by
  cases i <;> simp [unitInverseWord,unitInverseGraph,oneSectionLift,sectionOneLift,
    invLeftLift,invRightLift,Category.assoc,hm,h1,hi]

include h1 in
theorem unitInverseWordTarget_over (i : UnitInverseWordIndex) :
    unitInverseWordTarget p one i ≫ p = p := by
  cases i <;> simp [unitInverseWordTarget,Category.assoc,h1]

variable {X' S' : Scheme.{u}} {p' : X' ⟶ S'} {q : X' ⟶ X} {b : S' ⟶ S}
  (H : IsPullback q p' p b)

local notation "one'" => cartesianOperationOne H one h1
local notation "inv'" => cartesianOperationInv H inv hi
local notation "q₂" => pullback.map p' p' p p q q b H.w.symm H.w.symm

theorem cartesian_unitInverseGraph_naturality (i : UnitInverseWordIndex) :
    unitInverseGraph p' one' inv' (cartesianOperationOne_snd H one h1)
      (cartesianOperationInv_snd H inv hi) i ≫ q₂ =
    q ≫ unitInverseGraph p one inv h1 hi i := by
  cases i <;> apply pullback.hom_ext <;>
    simp [unitInverseGraph,oneSectionLift,sectionOneLift,invLeftLift,invRightLift,
      pullback.map,Category.assoc]
  all_goals simpa only [Category.assoc] using! congrArg (fun z => z ≫ one) H.w.symm

theorem cartesian_unitInverseWord_naturality (mul : pullback p p ⟶ X)
    (hm : mul ≫ p = pullback.fst p p ≫ p) (i : UnitInverseWordIndex) :
    unitInverseWord p' one' inv' (cartesianOperationOne_snd H one h1)
      (cartesianOperationInv_snd H inv hi) (cartesianOperationMul H mul hm) i ≫ q =
    q ≫ unitInverseWord p one inv h1 hi mul i := by
  dsimp only [unitInverseWord]
  rw [Category.assoc,cartesianOperationMul_fst,← Category.assoc,
    cartesian_unitInverseGraph_naturality,Category.assoc]

theorem cartesian_unitInverseWordTarget_naturality (i : UnitInverseWordIndex) :
    unitInverseWordTarget p' one' i ≫ q = q ≫ unitInverseWordTarget p one i := by
  cases i <;> simp [unitInverseWordTarget,Category.assoc]
  all_goals simpa only [Category.assoc] using! congrArg (fun z => z ≫ one) H.w.symm

end VasiuICM
#print axioms VasiuICM.unitInverseWord_over
#print axioms VasiuICM.cartesian_unitInverseWord_naturality
#print axioms VasiuICM.cartesian_unitInverseWordTarget_naturality
