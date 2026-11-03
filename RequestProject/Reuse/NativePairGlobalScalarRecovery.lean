import RequestProject.Reuse.NativePairScalarReadbacks
import RequestProject.Reuse.NativePatchKernelEquiv
import RequestProject.Reuse.RegularPairAwayEqualizer
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) (x y : A)

def pairGlobalSectionMap : A →+* Γ(pairOpen A x y,⊤) :=
  nativeSpecSectionMap A (pairOpen A x y).ι ⊤

theorem pairGlobalSectionMap_left (a : A) :
    ((pairOpen A x y).toScheme.presheaf.map
      (homOfLE (show (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ≤ ⊤ from le_top)).op).hom
      (pairGlobalSectionMap A x y a) = pairLeftChartEquiv A x y (algebraMap A _ a) := by
  have h := nativeSpecSectionMap_restrict A (pairOpen A x y).ι
    (show (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ≤ ⊤ from le_top) a
  exact h.trans ((nativeSpecSectionMap_preimage A (pairOpen A x y).ι
    (PrimeSpectrum.basicOpen x) a).trans (pairLeftChartEquiv_numerator A x y a).symm)

theorem pairGlobalSectionMap_right (a : A) :
    ((pairOpen A x y).toScheme.presheaf.map
      (homOfLE (show (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) ≤ ⊤ from le_top)).op).hom
      (pairGlobalSectionMap A x y a) = pairRightChartEquiv A x y (algebraMap A _ a) := by
  have h := nativeSpecSectionMap_restrict A (pairOpen A x y).ι
    (show (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) ≤ ⊤ from le_top) a
  exact h.trans ((nativeSpecSectionMap_preimage A (pairOpen A x y).ι
    (PrimeSpectrum.basicOpen y) a).trans (pairRightChartEquiv_numerator A x y a).symm)

theorem pairGlobalSectionMap_bijective (hx : IsSMulRegular A x)
    (hy : IsSMulRegular (QuotSMulTop x A) y) :
    Function.Bijective (pairGlobalSectionMap A x y) := by
  let U := pairOpen A x y
  let Vx : U.toScheme.Opens := pairLeftAffine A x y
  let Vy : U.toScheme.Opens := pairRightAffine A x y
  let Vxy : U.toScheme.Opens := pairOverlapAffine A x y
  let rx := (U.toScheme.presheaf.map (homOfLE (show Vx ≤ ⊤ from le_top)).op).hom
  let ry := (U.toScheme.presheaf.map (homOfLE (show Vy ≤ ⊤ from le_top)).op).hom
  let ex := pairLeftChartEquiv A x y
  let ey := pairRightChartEquiv A x y
  let ez := pairOverlapChartEquiv A x y
  let e := nativeSpecGlobalPairEquiv A U.ι Vx Vy (pairNativeChart_sup A x y)
  constructor
  · intro a b hab
    have h := congrArg rx hab
    have h' : ex (algebraMap A _ a) = ex (algebraMap A _ b) :=
      (pairGlobalSectionMap_left A x y a).symm.trans (h.trans (pairGlobalSectionMap_left A x y b))
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq x (ex.injective h')
    exact (hx.pow n) hn
  · intro s
    let sx := rx s
    let sy := ry s
    let u := ex.symm sx
    let v := ey.symm sy
    have hs := sub_eq_zero.mp (e s).property
    have hi : (U.toScheme.presheaf.map (homOfLE (show Vx ⊓ Vy ≤ Vx from inf_le_left)).op).hom sx =
        (U.toScheme.presheaf.map (homOfLE (show Vx ⊓ Vy ≤ Vy from inf_le_right)).op).hom sy := hs
    have hxy := (nativeRestriction_eq_iff_intersection Vx Vy Vxy
      (U.ι.preimage_mono ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left))
      (U.ι.preimage_mono ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right))
      (pairOverlap_eq_intersection A x y) sx sy).mpr hi
    have hl := congrArg (fun k : Localization.Away x →+* Γ(U,Vxy) => k u)
      (pairLeftChartEquiv_overlap_square A x y)
    have hr := congrArg (fun k : Localization.Away y →+* Γ(U,Vxy) => k v)
      (pairRightChartEquiv_overlap_square A x y)
    change (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono
      ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left))).op).hom (ex (ex.symm sx)) =
      ez (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y u) at hl
    change (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono
      ((PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right))).op).hom (ey (ey.symm sy)) =
      ez (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x v) at hr
    rw [ex.apply_symm_apply] at hl
    rw [ey.apply_symm_apply] at hr
    have hc : IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y u =
        IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x v :=
      ez.injective (hl.symm.trans (hxy.trans hr))
    obtain ⟨a, ha, _⟩ := regularPair_away_equalizer x y hx hy u v hc
    refine ⟨a, e.injective ?_⟩
    apply Subtype.ext
    apply Prod.ext
    · change rx (pairGlobalSectionMap A x y a) = sx
      exact (pairGlobalSectionMap_left A x y a).trans
        ((congrArg ex ha.1).trans (ex.apply_symm_apply sx))
    · change ry (pairGlobalSectionMap A x y a) = sy
      exact (pairGlobalSectionMap_right A x y a).trans
        ((congrArg ey ha.2).trans (ey.apply_symm_apply sy))

/-- The ring equivalence is the canonical section map, not an arbitrary chosen ring identification. -/
def pairGlobalSectionEquiv (hx : IsSMulRegular A x)
    (hy : IsSMulRegular (QuotSMulTop x A) y) : A ≃+* Γ(pairOpen A x y,⊤) :=
  RingEquiv.ofBijective (pairGlobalSectionMap A x y) (pairGlobalSectionMap_bijective A x y hx hy)

theorem pairGlobalSectionEquiv_apply (hx : IsSMulRegular A x)
    (hy : IsSMulRegular (QuotSMulTop x A) y) (a : A) :
    pairGlobalSectionEquiv A x y hx hy a = pairGlobalSectionMap A x y a := rfl
end VasiuICM
#print axioms VasiuICM.pairGlobalSectionMap
#print axioms VasiuICM.pairGlobalSectionMap_left
#print axioms VasiuICM.pairGlobalSectionMap_right
#print axioms VasiuICM.pairGlobalSectionMap_bijective
#print axioms VasiuICM.pairGlobalSectionEquiv
#print axioms VasiuICM.pairGlobalSectionEquiv_apply
