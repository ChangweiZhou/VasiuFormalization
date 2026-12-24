import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Extend a commutative monoid homomorphism to an arbitrary group by first
using its actual commuting image subgroup. The ambient group is not declared
commutative. -/
noncomputable section
namespace VasiuICM
variable {M G : Type*} [CommMonoid M] [Group G]

def commutingImageSubgroup (f : M →* G) : Subgroup G :=
  Subgroup.closure (Set.range f)

-- Mathlib Dec 2026: the closure lemma gives unbundled commutativity, which is then bundled.
def commutingImageCommGroup (f : M →* G) : CommGroup (commutingImageSubgroup f) :=
  haveI : IsMulCommutative (commutingImageSubgroup f) := Subgroup.isMulCommutative_closure (by
    rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩
    intro _
    show f a * f b = f b * f a
    rw [← f.map_mul, ← f.map_mul, mul_comm a b])
  open scoped IsMulCommutative in inferInstance

def commutingImageHom (f : M →* G) : M →* commutingImageSubgroup f where
  toFun a := ⟨f a, Subgroup.subset_closure ⟨a,rfl⟩⟩
  map_one' := Subtype.ext f.map_one
  map_mul' a b := Subtype.ext (f.map_mul a b)

def commutingImageGroupCompletionLift (f : M →* G) : Algebra.GrothendieckGroup M →* G := by
  letI := commutingImageCommGroup f
  exact (commutingImageSubgroup f).subtype.comp
    (Algebra.GrothendieckGroup.lift (commutingImageHom f))

theorem commutingImageGroupCompletionLift_of (f : M →* G) (a : M) :
    commutingImageGroupCompletionLift f (Algebra.GrothendieckGroup.of a) = f a := by
  letI := commutingImageCommGroup f
  have h := congrArg (fun k : M →* commutingImageSubgroup f => k a)
    (Algebra.GrothendieckGroup.lift.symm_apply_apply (commutingImageHom f))
  change (Algebra.GrothendieckGroup.lift (commutingImageHom f))
    (Algebra.GrothendieckGroup.of a) = commutingImageHom f a at h
  exact congrArg Subtype.val h

theorem commutingImageGroupCompletionLift_fraction (f : M →* G) (a b : M) :
    commutingImageGroupCompletionLift f
      (Algebra.GrothendieckGroup.of a / Algebra.GrothendieckGroup.of b) = f a / f b := by
  rw [map_div, commutingImageGroupCompletionLift_of, commutingImageGroupCompletionLift_of]

end VasiuICM
#print axioms VasiuICM.commutingImageGroupCompletionLift
#print axioms VasiuICM.commutingImageGroupCompletionLift_of
#print axioms VasiuICM.commutingImageGroupCompletionLift_fraction
