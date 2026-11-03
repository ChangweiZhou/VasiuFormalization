import RequestProject.Reuse.RegularPairAwayEqualizer
namespace VasiuICM
theorem regularPair_away_equalizer_independent
    {R : Type*} [CommRing R]
    (x y : R) (hx : IsSMulRegular R x) (hy : IsSMulRegular (QuotSMulTop x R) y)
    (u : Localization.Away x) (v : Localization.Away y)
    (hcompat :
      IsLocalization.Away.awayToAwayRight (S := Localization.Away x)
        (P := Localization.Away (x * y)) x y u =
      IsLocalization.Away.awayToAwayLeft (S := Localization.Away y)
        (P := Localization.Away (x * y)) y x v) :
    ∃! r : R, algebraMap R (Localization.Away x) r = u ∧
      algebraMap R (Localization.Away y) r = v :=
  regularPair_away_equalizer x y hx hy u v hcompat
end VasiuICM
#print axioms VasiuICM.regularPair_away_equalizer
#print axioms VasiuICM.regularPair_away_equalizer_independent
