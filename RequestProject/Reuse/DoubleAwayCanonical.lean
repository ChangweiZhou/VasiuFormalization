import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
namespace VasiuICM

variable {A : Type*} [CommRing A]

def awayLeftAlgebra (x y : A) :
    Algebra (Localization.Away y) (Localization.Away (x * y)) :=
  (IsLocalization.Away.awayToAwayLeft
    (S := Localization.Away y) (P := Localization.Away (x * y)) y x).toAlgebra

def awayRightAlgebra (x y : A) :
    Algebra (Localization.Away x) (Localization.Away (x * y)) :=
  (IsLocalization.Away.awayToAwayRight
    (S := Localization.Away x) (P := Localization.Away (x * y)) x y).toAlgebra

variable (x y : A)

/-- Exact double-localization equivalence, linear over the literal y-chart. -/
def doubleAwayLeftEquiv :
    letI := awayLeftAlgebra x y
    Localization.Away (algebraMap A (Localization.Away y) x) ≃ₐ[Localization.Away y]
      Localization.Away (x * y) := by
  letI := awayLeftAlgebra x y
  let e := IsLocalization.algEquiv (Submonoid.powers (x * y))
    (Localization.Away (algebraMap A (Localization.Away y) x))
    (Localization.Away (x * y))
  have he : e.toRingHom.comp
      (algebraMap (Localization.Away y)
        (Localization.Away (algebraMap A (Localization.Away y) x))) =
      IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x * y)) y x := by
    apply IsLocalization.ringHom_ext (Submonoid.powers y)
    ext a
    simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.awayToAwayRight_eq] using! e.commutes a
  exact AlgEquiv.ofCommutes (e.toRingEquiv) (fun a => congrArg (fun f => f a) he)

/-- Exact double-localization equivalence, linear over the literal x-chart. -/
def doubleAwayRightEquiv :
    letI := awayRightAlgebra x y
    Localization.Away (algebraMap A (Localization.Away x) y) ≃ₐ[Localization.Away x]
      Localization.Away (x * y) := by
  letI := awayRightAlgebra x y
  let e := IsLocalization.algEquiv (Submonoid.powers (x * y))
    (Localization.Away (algebraMap A (Localization.Away x) y))
    (Localization.Away (x * y))
  have he : e.toRingHom.comp
      (algebraMap (Localization.Away x)
        (Localization.Away (algebraMap A (Localization.Away x) y))) =
      IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x * y)) x y := by
    apply IsLocalization.ringHom_ext (Submonoid.powers x)
    ext a
    simpa only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply, IsLocalization.Away.awayToAwayLeft_eq, IsLocalization.Away.awayToAwayRight_eq] using! e.commutes a
  exact AlgEquiv.ofCommutes (e.toRingEquiv) (fun a => congrArg (fun f => f a) he)

end VasiuICM
#print axioms VasiuICM.doubleAwayLeftEquiv
#print axioms VasiuICM.doubleAwayRightEquiv
