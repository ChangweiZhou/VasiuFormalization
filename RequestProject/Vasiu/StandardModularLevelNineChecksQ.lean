import RequestProject.Vasiu.StandardModularLevelNineData

/-!
# Level nine: kernel-checked identities for the point `Q` (target `Q₀`)

Generated from the PARI/GP computation recorded in `docs/ITERATION_02_LOG.md`; every identity is
checked by kernel evaluation of normal forms and then transported to an arbitrary commutative
ring in which `ω² + ω + 1 = 0`, `u³ = κ_u`, `v³ = κ_v` hold.  See
`StandardModularLevelNineData` for the notation.
-/

set_option linter.unusedSimpArgs false

namespace VasiuICM
namespace StandardModularLevelNine

open KummerNormalForm

/-- Kernel check: `onCurve` for `Q`. -/
theorem check_Q_onCurve :
    KV.isZero (KV.sub (KV.add (KV.add (KV.mul kuQ kvQ YQ YQ) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) XQ) YQ)) (KV.mul kuQ kvQ (KV.ofZW zA3) YQ))
      (KV.mul kuQ kvQ (KV.mul kuQ kvQ XQ XQ) XQ)) = true := by
  decide +kernel

/-- The identity `onCurve` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_onCurve {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((YQ.eval w c u v) * (YQ.eval w c u v)) + (((zA1.eval w c) * (XQ.eval w c u v)) * (YQ.eval w c u v))) + ((zA3.eval w c) * (YQ.eval w c u v))) =
      (((XQ.eval w c u v) * (XQ.eval w c u v)) * (XQ.eval w c u v)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_onCurve
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `xinv` for `Q`. -/
theorem check_Q_xinv :
    KV.isZero (KV.sub (KV.mul kuQ kvQ XQ XnQ)
      (KV.ofZW KxQ)) = true := by
  decide +kernel

/-- The identity `xinv` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_xinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((XQ.eval w c u v) * (XnQ.eval w c u v)) =
      (KxQ.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_xinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `tinv` for `Q`. -/
theorem check_Q_tinv :
    KV.isZero (KV.sub (KV.mul kuQ kvQ (KV.add (KV.add (KV.mul kuQ kvQ (KV.ofZW (zc 2)) YQ) (KV.mul kuQ kvQ (KV.ofZW zA1) XQ)) (KV.ofZW zA3)) DnQ)
      (KV.ofZW KdQ)) = true := by
  decide +kernel

/-- The identity `tinv` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_tinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((2 * (YQ.eval w c u v)) + ((zA1.eval w c) * (XQ.eval w c u v))) + (zA3.eval w c)) * (DnQ.eval w c u v)) =
      (KdQ.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_tinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `zinv` for `Q`. -/
theorem check_Q_zinv :
    KV.isZero (KV.sub (KV.mul kuQ kvQ (KV.sub XQ (KV.ofZW zXq0)) ZnQ)
      (KV.ofZW KzQ)) = true := by
  decide +kernel

/-- The identity `zinv` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_zinv {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    (((XQ.eval w c u v) - (zXq0.eval w c)) * (ZnQ.eval w c u v)) =
      (KzQ.eval w c) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_zinv
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `slopeT` for `Q`. -/
theorem check_Q_slopeT :
    KV.isZero (KV.sub (KV.mul kuQ kvQ MmuQ (KV.add (KV.add (KV.mul kuQ kvQ (KV.ofZW (zc 2)) YQ) (KV.mul kuQ kvQ (KV.ofZW zA1) XQ)) (KV.ofZW zA3)))
      (KV.mul kuQ kvQ (KV.sub (KV.mul kuQ kvQ (KV.ofZW (zc 3)) (KV.mul kuQ kvQ XQ XQ)) (KV.mul kuQ kvQ (KV.ofZW zA1) YQ)) (KV.ofZW KmuQ))) = true := by
  decide +kernel

/-- The identity `slopeT` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_slopeT {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((MmuQ.eval w c u v) * (((2 * (YQ.eval w c u v)) + ((zA1.eval w c) * (XQ.eval w c u v))) + (zA3.eval w c))) =
      (((3 * ((XQ.eval w c u v) * (XQ.eval w c u v))) - ((zA1.eval w c) * (YQ.eval w c u v))) * (KmuQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_slopeT
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `slopeC` for `Q`. -/
theorem check_Q_slopeC :
    KV.isZero (KV.sub (KV.mul kuQ kvQ MellQ (KV.sub (KV.ofZW zXq0) XQ))
      (KV.mul kuQ kvQ (KV.add (KV.add (KV.add (KV.ofZW zYq0) YQ) (KV.mul kuQ kvQ (KV.ofZW zA1) XQ)) (KV.ofZW zA3)) (KV.ofZW KellQ))) = true := by
  decide +kernel

/-- The identity `slopeC` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_slopeC {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((MellQ.eval w c u v) * ((zXq0.eval w c) - (XQ.eval w c u v))) =
      (((((zYq0.eval w c) + (YQ.eval w c u v)) + ((zA1.eval w c) * (XQ.eval w c u v))) + (zA3.eval w c)) * (KellQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_slopeC
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `dblX` for `Q`. -/
theorem check_Q_dblX :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuQ kvQ MmuQ MmuQ) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) MmuQ) (KV.ofZW KmuQ))) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW (zc 2)) XQ) (KV.mul kuQ kvQ (KV.ofZW KmuQ) (KV.ofZW KmuQ))))
      (KV.mul kuQ kvQ XdblQ (KV.mul kuQ kvQ (KV.ofZW KmuQ) (KV.ofZW KmuQ)))) = true := by
  decide +kernel

/-- The identity `dblX` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_dblX {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((MmuQ.eval w c u v) * (MmuQ.eval w c u v)) + (((zA1.eval w c) * (MmuQ.eval w c u v)) * (KmuQ.eval w c))) - ((2 * (XQ.eval w c u v)) * ((KmuQ.eval w c) * (KmuQ.eval w c)))) =
      ((XdblQ.eval w c u v) * ((KmuQ.eval w c) * (KmuQ.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_dblX
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `chdX` for `Q`. -/
theorem check_Q_chdX :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuQ kvQ MellQ MellQ) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) MellQ) (KV.ofZW KellQ))) (KV.mul kuQ kvQ (KV.add (KV.ofZW zXq0) XQ) (KV.mul kuQ kvQ (KV.ofZW KellQ) (KV.ofZW KellQ))))
      (KV.mul kuQ kvQ XdblQ (KV.mul kuQ kvQ (KV.ofZW KellQ) (KV.ofZW KellQ)))) = true := by
  decide +kernel

/-- The identity `chdX` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_chdX {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((MellQ.eval w c u v) * (MellQ.eval w c u v)) + (((zA1.eval w c) * (MellQ.eval w c u v)) * (KellQ.eval w c))) - (((zXq0.eval w c) + (XQ.eval w c u v)) * ((KellQ.eval w c) * (KellQ.eval w c)))) =
      ((XdblQ.eval w c u v) * ((KellQ.eval w c) * (KellQ.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_chdX
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `dblY` for `Q`. -/
theorem check_Q_dblY :
    KV.isZero (KV.sub (KV.add (KV.mul kuQ kvQ MmuQ (KV.sub XdblQ XQ)) (KV.mul kuQ kvQ YQ (KV.ofZW KmuQ)))
      (KV.mul kuQ kvQ YdblQ (KV.ofZW KmuQ))) = true := by
  decide +kernel

/-- The identity `dblY` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_dblY {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    (((MmuQ.eval w c u v) * ((XdblQ.eval w c u v) - (XQ.eval w c u v))) + ((YQ.eval w c u v) * (KmuQ.eval w c))) =
      ((YdblQ.eval w c u v) * (KmuQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_dblY
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `chdY` for `Q`. -/
theorem check_Q_chdY :
    KV.isZero (KV.sub (KV.add (KV.mul kuQ kvQ MellQ (KV.sub XdblQ (KV.ofZW zXq0))) (KV.mul kuQ kvQ (KV.ofZW zYq0) (KV.ofZW KellQ)))
      (KV.mul kuQ kvQ YdblQ (KV.ofZW KellQ))) = true := by
  decide +kernel

/-- The identity `chdY` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_chdY {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    (((MellQ.eval w c u v) * ((XdblQ.eval w c u v) - (zXq0.eval w c))) + ((zYq0.eval w c) * (KellQ.eval w c))) =
      ((YdblQ.eval w c u v) * (KellQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_chdY
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqTx` for `Q`. -/
theorem check_Q_eqTx :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuQ kvQ (KV.mul kuQ kvQ YQ XnQ) (KV.mul kuQ kvQ YQ XnQ)) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) (KV.mul kuQ kvQ YQ XnQ)) (KV.ofZW KxQ))) (KV.mul kuQ kvQ XQ (KV.mul kuQ kvQ (KV.ofZW KxQ) (KV.ofZW KxQ))))
      (KV.mul kuQ kvQ (KV.twistU XQ) (KV.mul kuQ kvQ (KV.ofZW KxQ) (KV.ofZW KxQ)))) = true := by
  decide +kernel

/-- The identity `eqTx` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_eqTx {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    (((((YQ.eval w c u v) * (XnQ.eval w c u v)) * ((YQ.eval w c u v) * (XnQ.eval w c u v))) + (((zA1.eval w c) * ((YQ.eval w c u v) * (XnQ.eval w c u v))) * (KxQ.eval w c))) - ((XQ.eval w c u v) * ((KxQ.eval w c) * (KxQ.eval w c)))) =
      ((XQ.eval w c (w * u) v) * ((KxQ.eval w c) * (KxQ.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_eqTx
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqTy` for `Q`. -/
theorem check_Q_eqTy :
    KV.isZero (KV.sub (KV.sub (KV.sub (KV.sub (KV.neg (KV.mul kuQ kvQ (KV.mul kuQ kvQ YQ XnQ) (KV.sub (KV.twistU XQ) XQ))) (KV.mul kuQ kvQ YQ (KV.ofZW KxQ))) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) (KV.twistU XQ)) (KV.ofZW KxQ))) (KV.mul kuQ kvQ (KV.ofZW zA3) (KV.ofZW KxQ)))
      (KV.mul kuQ kvQ (KV.twistU YQ) (KV.ofZW KxQ))) = true := by
  decide +kernel

/-- The identity `eqTy` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_eqTy {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((-(((YQ.eval w c u v) * (XnQ.eval w c u v)) * ((XQ.eval w c (w * u) v) - (XQ.eval w c u v)))) - ((YQ.eval w c u v) * (KxQ.eval w c))) - (((zA1.eval w c) * (XQ.eval w c (w * u) v)) * (KxQ.eval w c))) - ((zA3.eval w c) * (KxQ.eval w c))) =
      ((YQ.eval w c (w * u) v) * (KxQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_eqTy
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqQx` for `Q`. -/
theorem check_Q_eqQx :
    KV.isZero (KV.sub (KV.sub (KV.add (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.sub YQ (KV.ofZW zYq0)) ZnQ) (KV.mul kuQ kvQ (KV.sub YQ (KV.ofZW zYq0)) ZnQ)) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) (KV.mul kuQ kvQ (KV.sub YQ (KV.ofZW zYq0)) ZnQ)) (KV.ofZW KzQ))) (KV.mul kuQ kvQ (KV.add XQ (KV.ofZW zXq0)) (KV.mul kuQ kvQ (KV.ofZW KzQ) (KV.ofZW KzQ))))
      (KV.mul kuQ kvQ (KV.twistV XQ) (KV.mul kuQ kvQ (KV.ofZW KzQ) (KV.ofZW KzQ)))) = true := by
  decide +kernel

/-- The identity `eqQx` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_eqQx {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((((YQ.eval w c u v) - (zYq0.eval w c)) * (ZnQ.eval w c u v)) * (((YQ.eval w c u v) - (zYq0.eval w c)) * (ZnQ.eval w c u v))) + (((zA1.eval w c) * (((YQ.eval w c u v) - (zYq0.eval w c)) * (ZnQ.eval w c u v))) * (KzQ.eval w c))) - (((XQ.eval w c u v) + (zXq0.eval w c)) * ((KzQ.eval w c) * (KzQ.eval w c)))) =
      ((XQ.eval w c u (w * v)) * ((KzQ.eval w c) * (KzQ.eval w c))) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_eqQx
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

/-- Kernel check: `eqQy` for `Q`. -/
theorem check_Q_eqQy :
    KV.isZero (KV.sub (KV.sub (KV.sub (KV.sub (KV.neg (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.sub YQ (KV.ofZW zYq0)) ZnQ) (KV.sub (KV.twistV XQ) XQ))) (KV.mul kuQ kvQ YQ (KV.ofZW KzQ))) (KV.mul kuQ kvQ (KV.mul kuQ kvQ (KV.ofZW zA1) (KV.twistV XQ)) (KV.ofZW KzQ))) (KV.mul kuQ kvQ (KV.ofZW zA3) (KV.ofZW KzQ)))
      (KV.mul kuQ kvQ (KV.twistV YQ) (KV.ofZW KzQ))) = true := by
  decide +kernel

/-- The identity `eqQy` for `Q`, in any commutative ring where the relations hold. -/
theorem Q_eqQy {S : Type*} [CommRing S] {w c u v : S} (hw : w ^ 2 + w + 1 = 0)
    (hu : u ^ 3 = kuQ.eval w c) (hv : v ^ 3 = kvQ.eval w c) :
    ((((-((((YQ.eval w c u v) - (zYq0.eval w c)) * (ZnQ.eval w c u v)) * ((XQ.eval w c u (w * v)) - (XQ.eval w c u v)))) - ((YQ.eval w c u v) * (KzQ.eval w c))) - (((zA1.eval w c) * (XQ.eval w c u (w * v))) * (KzQ.eval w c))) - ((zA3.eval w c) * (KzQ.eval w c))) =
      ((YQ.eval w c u (w * v)) * (KzQ.eval w c)) := by
  have h := KV.eval_eq_zero_of_isZero w c u v _ check_Q_eqQy
  simp only [KV.eval_sub, KV.eval_add, KV.eval_neg, KV.eval_mul hw hu hv, KV.eval_ofZW,
    KV.eval_twistU c u v hw, KV.eval_twistV c u v hw, zc_eval, Int.cast_ofNat] at h
  linear_combination h

end StandardModularLevelNine
end VasiuICM

/-! ## Soundness check -/

#print axioms VasiuICM.StandardModularLevelNine.Q_onCurve
#print axioms VasiuICM.StandardModularLevelNine.Q_dblY
#print axioms VasiuICM.StandardModularLevelNine.Q_eqQy
