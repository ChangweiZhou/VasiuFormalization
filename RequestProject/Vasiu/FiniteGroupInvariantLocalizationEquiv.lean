import RequestProject.Vasiu.FiniteGroupInvariantLocalization
import Mathlib.Algebra.Algebra.Subalgebra.Operations
import Mathlib.Algebra.Ring.Subring.Basic

/-! Actual fixed-ring localization inclusion, its image, and its ring equivalence.
No regularity assumption or inversion of the finite group order is used. -/
noncomputable section
namespace VasiuICM.FiniteInvariantLocalization
variable {G A S : Type*} [Group G] [Finite G] [CommRing A]
  [MulSemiringAction G A] [CommRing S] [Algebra A S]
variable (s : A) [IsLocalization.Away s S] (hs : ∀ g : G, g • s = s)

/-- Fixed elements under the produced localization maps. No supplied local
action or supplied fixed-ring identification occurs in this definition. -/
def localizedFixedSubring : Subring S where
  carrier := {z | ∀ g : G, awayActionMap (S:=S) s hs g z = z}
  zero_mem' := fun g => map_zero _
  one_mem' := fun g => map_one _
  add_mem' := by
    intro x y hx hy g
    rw [map_add, hx g, hy g]
  mul_mem' := by
    intro x y hx hy g
    rw [map_mul, hx g, hy g]
  neg_mem' := by
    intro x hx g
    rw [map_neg, hx g]

def fixedDenominator : FixedPoints.subring A G := ⟨s, hs⟩

local instance fixedDenominatorImageLocalization :
    IsLocalization.Away ((FixedPoints.subring A G).subtype (fixedDenominator s hs)) S := by
  change IsLocalization.Away s S
  infer_instance


variable (T : Type*) [CommRing T] [Algebra (FixedPoints.subring A G) T]
  [IsLocalization.Away (fixedDenominator s hs) T]

/-- The actual localized inclusion of fixed elements. -/
def localizedFixedInclusion : T →+* S :=
  IsLocalization.Away.map T S (FixedPoints.subring A G).subtype
    (fixedDenominator s hs)

@[simp] theorem localizedFixedInclusion_algebraMap (a : FixedPoints.subring A G) :
    localizedFixedInclusion (S:=S) s hs T
        (algebraMap (FixedPoints.subring A G) T a) =
      algebraMap A S (a : A) := by
  unfold localizedFixedInclusion IsLocalization.Away.map
  exact IsLocalization.map_eq _ a

/-- Localization of an injective inclusion stays injective, even for a
zero divisor denominator. -/
theorem localizedFixedInclusion_injective :
    Function.Injective (localizedFixedInclusion (S:=S) s hs T) := by
  apply (IsLocalization.Away.map_injective_iff (S:=T) (Q:=S)
    (FixedPoints.subring A G).subtype (fixedDenominator s hs)).2
  intro a ha
  have ha0 : a = 0 := Subtype.ext ha
  subst a
  exact ⟨0, by simp⟩

theorem localizedFixedInclusion_fixed (t : T) :
    localizedFixedInclusion (S:=S) s hs T t ∈ localizedFixedSubring (S:=S) s hs := by
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (fixedDenominator s hs) t
  have hi : localizedFixedInclusion (S:=S) s hs T t * algebraMap A S s ^ n =
      algebraMap A S (a : A) := by
    have hh := congrArg (localizedFixedInclusion (S:=S) s hs T) ha
    simpa only [map_mul, map_pow, localizedFixedInclusion_algebraMap,
      fixedDenominator] using hh
  intro g
  have hh := congrArg (awayActionMap (S:=S) s hs g) hi
  simp only [map_mul, map_pow, awayActionMap_algebraMap, hs g, a.property g] at hh
  apply (IsLocalization.Away.algebraMap_pow_isUnit (S:=S) s n).mul_right_cancel
  exact hh.trans hi.symm

/-- The converse image statement is supplied by the uniform-numerator
producer, not by averaging over the group. -/
theorem exists_localizedFixedInclusion_eq (z : S)
    (hz : z ∈ localizedFixedSubring (S:=S) s hs) :
    ∃ t : T, localizedFixedInclusion (S:=S) s hs T t = z := by
  obtain ⟨n,a,ha,hza⟩ := fixed_localized_exists_mk' s hs z hz
  let af : FixedPoints.subring A G := ⟨a,ha⟩
  let den : Submonoid.powers (fixedDenominator s hs) :=
    ⟨(fixedDenominator s hs)^n, ⟨n,rfl⟩⟩
  refine ⟨IsLocalization.mk' T af den, ?_⟩
  unfold localizedFixedInclusion IsLocalization.Away.map
  rw [IsLocalization.map_mk']
  simpa only [af, den, fixedDenominator] using! hza.symm

theorem localizedFixedInclusion_range :
    (localizedFixedInclusion (S:=S) s hs T).range = localizedFixedSubring (S:=S) s hs := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact localizedFixedInclusion_fixed s hs T t
  · exact exists_localizedFixedInclusion_eq s hs T z

def localizedFixedMap : T →+* localizedFixedSubring (S:=S) s hs :=
  (localizedFixedInclusion (S:=S) s hs T).codRestrict
    (localizedFixedSubring (S:=S) s hs) (localizedFixedInclusion_fixed s hs T)

def localizedFixedEquiv : T ≃+* localizedFixedSubring (S:=S) s hs :=
  RingEquiv.ofBijective (localizedFixedMap (S:=S) s hs T) ⟨by
    intro x y hxy
    apply localizedFixedInclusion_injective (S:=S) s hs T
    exact congrArg Subtype.val hxy, by
    intro z
    obtain ⟨t,ht⟩ := exists_localizedFixedInclusion_eq s hs T z.val z.property
    exact ⟨t, Subtype.ext ht⟩⟩

end VasiuICM.FiniteInvariantLocalization
#print axioms VasiuICM.FiniteInvariantLocalization.localizedFixedInclusion_injective
#print axioms VasiuICM.FiniteInvariantLocalization.localizedFixedInclusion_range
#print axioms VasiuICM.FiniteInvariantLocalization.localizedFixedEquiv
