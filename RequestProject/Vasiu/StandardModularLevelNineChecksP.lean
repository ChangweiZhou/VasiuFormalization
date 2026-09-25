import RequestProject.Vasiu.StandardModularLevelNineData

/-!
# Level nine: kernel-checked identities for the point `P` (target `T = (0,0)`)

Generated from the PARI/GP computation recorded in `docs/ITERATION_02_LOG.md`; every identity is
checked by kernel evaluation of normal forms and then transported to an arbitrary commutative
ring in which `ω² + ω + 1 = 0`, `u³ = κ_u`, `v³ = κ_v` hold.  See
`StandardModularLevelNineData` for the notation.
-/

set_option linter.unusedSimpArgs false

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm

/-- Kernel check: `onCurve` for `P`. -/
theorem check_P_onCurve :
    KV.isZero (KV.sub (KV.add (KV.add (KV.mul kuP kvP YP YP) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) XP) YP)) (KV.mul kuP kvP (KV.ofZW zA3) YP))
      (KV.mul kuP kvP (KV.mul kuP kvP XP XP) XP)) = true := by
  decide +kernel

/-- The identity `onCurve` for `P`, in any commutative ring where the relations hold. -/
theorem P_onCurve {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((YP.eval w c u v) * (YP.eval w c u v)) + (((zA1.eval w c) * (XP.eval w c u v)) * (YP.eval w c u v))) + ((zA3.eval w c) * (YP.eval w c u v))) =
      (((XP.eval w c u v) * (XP.eval w c u v)) * (XP.eval w c u v)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_onCurve
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `xinv` for `P`. -/
theorem check_P_xinv :
    KV.isZero (KV.sub (KV.mul kuP kvP XP XnP)
      (KV.ofZW KxP)) = true := by
  decide +kernel

/-- The identity `xinv` for `P`, in any commutative ring where the relations hold. -/
theorem P_xinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((XP.eval w c u v) * (XnP.eval w c u v)) =
      (KxP.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_xinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `tinv` for `P`. -/
theorem check_P_tinv :
    KV.isZero (KV.sub (KV.mul kuP kvP (KV.add (KV.add (KV.mul kuP kvP (KV.ofZW (zc 2)) YP) (KV.mul kuP kvP (KV.ofZW zA1) XP)) (KV.ofZW zA3)) DnP)
      (KV.ofZW KdP)) = true := by
  decide +kernel

/-- The identity `tinv` for `P`, in any commutative ring where the relations hold. -/
theorem P_tinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((2 * (YP.eval w c u v)) + ((zA1.eval w c) * (XP.eval w c u v))) + (zA3.eval w c)) * (DnP.eval w c u v)) =
      (KdP.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_tinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `zinv` for `P`. -/
theorem check_P_zinv :
    KV.isZero (KV.sub (KV.mul kuP kvP (KV.sub XP (KV.ofZW zXq0)) ZnP)
      (KV.ofZW KzP)) = true := by
  decide +kernel

/-- The identity `zinv` for `P`, in any commutative ring where the relations hold. -/
theorem P_zinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    (((XP.eval w c u v) - (zXq0.eval w c)) * (ZnP.eval w c u v)) =
      (KzP.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_zinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `slopeT` for `P`. -/
theorem check_P_slopeT :
    KV.isZero (KV.sub (KV.mul kuP kvP MmuP (KV.add (KV.add (KV.mul kuP kvP (KV.ofZW (zc 2)) YP) (KV.mul kuP kvP (KV.ofZW zA1) XP)) (KV.ofZW zA3)))
      (KV.mul kuP kvP (KV.sub (KV.mul kuP kvP (KV.ofZW (zc 3)) (KV.mul kuP kvP XP XP)) (KV.mul kuP kvP (KV.ofZW zA1) YP)) (KV.ofZW KmuP))) = true := by
  decide +kernel

/-- The identity `slopeT` for `P`, in any commutative ring where the relations hold. -/
theorem P_slopeT {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((MmuP.eval w c u v) * (((2 * (YP.eval w c u v)) + ((zA1.eval w c) * (XP.eval w c u v))) + (zA3.eval w c))) =
      (((3 * ((XP.eval w c u v) * (XP.eval w c u v))) - ((zA1.eval w c) * (YP.eval w c u v))) * (KmuP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_slopeT
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `slopeC` for `P`. -/
theorem check_P_slopeC :
    KV.isZero (KV.sub (KV.mul kuP kvP MellP XP)
      (KV.mul kuP kvP (KV.neg (KV.add (KV.add YP (KV.mul kuP kvP (KV.ofZW zA1) XP)) (KV.ofZW zA3))) (KV.ofZW KellP))) = true := by
  decide +kernel

/-- The identity `slopeC` for `P`, in any commutative ring where the relations hold. -/
theorem P_slopeC {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((MellP.eval w c u v) * (XP.eval w c u v)) =
      ((-(((YP.eval w c u v) + ((zA1.eval w c) * (XP.eval w c u v))) + (zA3.eval w c))) * (KellP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_slopeC
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `dblX` for `P`. -/
theorem check_P_dblX :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuP kvP MmuP MmuP) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) MmuP) (KV.ofZW KmuP))) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW (zc 2)) XP) (KV.mul kuP kvP (KV.ofZW KmuP) (KV.ofZW KmuP))))
      (KV.mul kuP kvP XdblP (KV.mul kuP kvP (KV.ofZW KmuP) (KV.ofZW KmuP)))) = true := by
  decide +kernel

/-- The identity `dblX` for `P`, in any commutative ring where the relations hold. -/
theorem P_dblX {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((MmuP.eval w c u v) * (MmuP.eval w c u v)) + (((zA1.eval w c) * (MmuP.eval w c u v)) * (KmuP.eval w c))) - ((2 * (XP.eval w c u v)) * ((KmuP.eval w c) * (KmuP.eval w c)))) =
      ((XdblP.eval w c u v) * ((KmuP.eval w c) * (KmuP.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_dblX
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `chdX` for `P`. -/
theorem check_P_chdX :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuP kvP MellP MellP) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) MellP) (KV.ofZW KellP))) (KV.mul kuP kvP XP (KV.mul kuP kvP (KV.ofZW KellP) (KV.ofZW KellP))))
      (KV.mul kuP kvP XdblP (KV.mul kuP kvP (KV.ofZW KellP) (KV.ofZW KellP)))) = true := by
  decide +kernel

/-- The identity `chdX` for `P`, in any commutative ring where the relations hold. -/
theorem P_chdX {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((MellP.eval w c u v) * (MellP.eval w c u v)) + (((zA1.eval w c) * (MellP.eval w c u v)) * (KellP.eval w c))) - ((XP.eval w c u v) * ((KellP.eval w c) * (KellP.eval w c)))) =
      ((XdblP.eval w c u v) * ((KellP.eval w c) * (KellP.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_chdX
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `dblY` for `P`. -/
theorem check_P_dblY :
    KV.isZero (KV.sub (KV.add (KV.mul kuP kvP MmuP (KV.sub XdblP XP)) (KV.mul kuP kvP YP (KV.ofZW KmuP)))
      (KV.mul kuP kvP YdblP (KV.ofZW KmuP))) = true := by
  decide +kernel

/-- The identity `dblY` for `P`, in any commutative ring where the relations hold. -/
theorem P_dblY {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    (((MmuP.eval w c u v) * ((XdblP.eval w c u v) - (XP.eval w c u v))) + ((YP.eval w c u v) * (KmuP.eval w c))) =
      ((YdblP.eval w c u v) * (KmuP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_dblY
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `chdY` for `P`. -/
theorem check_P_chdY :
    KV.isZero (KV.sub (KV.mul kuP kvP MellP XdblP)
      (KV.mul kuP kvP YdblP (KV.ofZW KellP))) = true := by
  decide +kernel

/-- The identity `chdY` for `P`, in any commutative ring where the relations hold. -/
theorem P_chdY {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((MellP.eval w c u v) * (XdblP.eval w c u v)) =
      ((YdblP.eval w c u v) * (KellP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_chdY
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqTx` for `P`. -/
theorem check_P_eqTx :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuP kvP (KV.mul kuP kvP YP XnP) (KV.mul kuP kvP YP XnP)) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) (KV.mul kuP kvP YP XnP)) (KV.ofZW KxP))) (KV.mul kuP kvP XP (KV.mul kuP kvP (KV.ofZW KxP) (KV.ofZW KxP))))
      (KV.mul kuP kvP (KV.twistU XP) (KV.mul kuP kvP (KV.ofZW KxP) (KV.ofZW KxP)))) = true := by
  decide +kernel

/-- The identity `eqTx` for `P`, in any commutative ring where the relations hold. -/
theorem P_eqTx {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    (((((YP.eval w c u v) * (XnP.eval w c u v)) * ((YP.eval w c u v) * (XnP.eval w c u v))) + (((zA1.eval w c) * ((YP.eval w c u v) * (XnP.eval w c u v))) * (KxP.eval w c))) - ((XP.eval w c u v) * ((KxP.eval w c) * (KxP.eval w c)))) =
      ((XP.eval w c (w * u) v) * ((KxP.eval w c) * (KxP.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_eqTx
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqTy` for `P`. -/
theorem check_P_eqTy :
    KV.isZero (KV.sub (KV.sub (KV.sub (KV.sub (KV.neg (KV.mul kuP kvP (KV.mul kuP kvP YP XnP) (KV.sub (KV.twistU XP) XP))) (KV.mul kuP kvP YP (KV.ofZW KxP))) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) (KV.twistU XP)) (KV.ofZW KxP))) (KV.mul kuP kvP (KV.ofZW zA3) (KV.ofZW KxP)))
      (KV.mul kuP kvP (KV.twistU YP) (KV.ofZW KxP))) = true := by
  decide +kernel

/-- The identity `eqTy` for `P`, in any commutative ring where the relations hold. -/
theorem P_eqTy {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((-(((YP.eval w c u v) * (XnP.eval w c u v)) * ((XP.eval w c (w * u) v) - (XP.eval w c u v)))) - ((YP.eval w c u v) * (KxP.eval w c))) - (((zA1.eval w c) * (XP.eval w c (w * u) v)) * (KxP.eval w c))) - ((zA3.eval w c) * (KxP.eval w c))) =
      ((YP.eval w c (w * u) v) * (KxP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_eqTy
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqQx` for `P`. -/
theorem check_P_eqQx :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuP kvP (KV.mul kuP kvP (KV.sub YP (KV.ofZW zYq0)) ZnP) (KV.mul kuP kvP (KV.sub YP (KV.ofZW zYq0)) ZnP)) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) (KV.mul kuP kvP (KV.sub YP (KV.ofZW zYq0)) ZnP)) (KV.ofZW KzP))) (KV.mul kuP kvP (KV.add XP (KV.ofZW zXq0)) (KV.mul kuP kvP (KV.ofZW KzP) (KV.ofZW KzP))))
      (KV.mul kuP kvP (KV.twistV XP) (KV.mul kuP kvP (KV.ofZW KzP) (KV.ofZW KzP)))) = true := by
  decide +kernel

/-- The identity `eqQx` for `P`, in any commutative ring where the relations hold. -/
theorem P_eqQx {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((((YP.eval w c u v) - (zYq0.eval w c)) * (ZnP.eval w c u v)) * (((YP.eval w c u v) - (zYq0.eval w c)) * (ZnP.eval w c u v))) + (((zA1.eval w c) * (((YP.eval w c u v) - (zYq0.eval w c)) * (ZnP.eval w c u v))) * (KzP.eval w c))) - (((XP.eval w c u v) + (zXq0.eval w c)) * ((KzP.eval w c) * (KzP.eval w c)))) =
      ((XP.eval w c u (w * v)) * ((KzP.eval w c) * (KzP.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_eqQx
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqQy` for `P`. -/
theorem check_P_eqQy :
    KV.isZero (KV.sub (KV.sub (KV.sub (KV.sub (KV.neg (KV.mul kuP kvP (KV.mul kuP kvP (KV.sub YP (KV.ofZW zYq0)) ZnP) (KV.sub (KV.twistV XP) XP))) (KV.mul kuP kvP YP (KV.ofZW KzP))) (KV.mul kuP kvP (KV.mul kuP kvP (KV.ofZW zA1) (KV.twistV XP)) (KV.ofZW KzP))) (KV.mul kuP kvP (KV.ofZW zA3) (KV.ofZW KzP)))
      (KV.mul kuP kvP (KV.twistV YP) (KV.ofZW KzP))) = true := by
  decide +kernel

/-- The identity `eqQy` for `P`, in any commutative ring where the relations hold. -/
theorem P_eqQy {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuP.eval w c) (hv : v ^ 3 = kvP.eval w c) :
    ((((-((((YP.eval w c u v) - (zYq0.eval w c)) * (ZnP.eval w c u v)) * ((XP.eval w c u (w * v)) - (XP.eval w c u v)))) - ((YP.eval w c u v) * (KzP.eval w c))) - (((zA1.eval w c) * (XP.eval w c u (w * v))) * (KzP.eval w c))) - ((zA3.eval w c) * (KzP.eval w c))) =
      ((YP.eval w c u (w * v)) * (KzP.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_P_eqQy
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

end StandardModularLevelNine
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularLevelNine.P_onCurve
#print axioms VasiuICM.StandardModularLevelNine.P_dblY
#print axioms VasiuICM.StandardModularLevelNine.P_eqQy
