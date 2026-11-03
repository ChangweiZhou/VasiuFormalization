import RequestProject.Reuse.DoubleAwayCanonical
open VasiuICM
example {A : Type*} [CommRing A] (x y : A) (a : Localization.Away y) :
    doubleAwayLeftEquiv x y
      (algebraMap (Localization.Away y)
        (Localization.Away (algebraMap A (Localization.Away y) x)) a) =
    IsLocalization.Away.awayToAwayLeft
      (S := Localization.Away y) (P := Localization.Away (x*y)) y x a :=
by
  letI := awayLeftAlgebra x y
  exact (doubleAwayLeftEquiv x y).commutes a
example {A : Type*} [CommRing A] (x y : A) (a : Localization.Away x) :
    doubleAwayRightEquiv x y
      (algebraMap (Localization.Away x)
        (Localization.Away (algebraMap A (Localization.Away x) y)) a) =
    IsLocalization.Away.awayToAwayRight
      (S := Localization.Away x) (P := Localization.Away (x*y)) x y a :=
by
  letI := awayRightAlgebra x y
  exact (doubleAwayRightEquiv x y).commutes a
#print axioms doubleAwayLeftEquiv
#print axioms doubleAwayRightEquiv
