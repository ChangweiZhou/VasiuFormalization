import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelActionMap
import RequestProject.Vasiu.OriginalPrescribedDrinfeldPointsExt
import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransition
import RequestProject.Vasiu.OriginalThreeDivisibleDrinfeldLevels

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual transition equivariance for compatible residual matrices fixing the
original level-three marking. The only compatibility input is equality of
finite matrices under reduction; scheme-map compatibility is proved. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R] {i j : UnitDrinfeldLevel R}
  (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

 theorem originalReductionKernelMap_transition_equivariant
    (Ci : drinfeldReductionKernel hthree)
    (Cj : drinfeldReductionKernel (hthree.trans hij))
    (hC : Matrix.GeneralLinearGroup.map (ZMod.castHom hij (ZMod i.val)) Cj.val = Ci.val) :
    originalReductionKernelMap R
        (i := (originalUnitDrinfeldLevelThree R).val) (hthree.trans hij) (dvd_refl 3) E Cj ≫
      originalPrescribedDrinfeldTransitionMap R hij hthree D E =
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫
      originalReductionKernelMap R
        (i := (originalUnitDrinfeldLevelThree R).val) hthree (dvd_refl 3) D Ci := by
  letI : NeZero i.val := ⟨by have := i.two_le; omega⟩
  letI : NeZero j.val := ⟨by have := j.two_le; omega⟩
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  letI : SmoothOfRelativeDimension 1 G.hom := projectiveCurveToBase_smoothOfRelativeDimension R
  letI : Etale (G.torsion i.val).hom := universalAbelianScheme_torsion_etale R i.val i.isUnit
  letI : Etale (G.torsion j.val).hom := universalAbelianScheme_torsion_etale R j.val j.isUnit
  let t := originalPrescribedDrinfeldTransitionMap R hij hthree D E
  have ht : t ≫ D.baseMap = E.baseMap := originalPrescribedDrinfeldTransitionMap_over R hij hthree D E
  let P := G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.first
  let Q := G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.second
  have hp : schemeHomOverComp t ht D.first = P :=
    Subtype.ext (originalPrescribedDrinfeldTransitionMap_first R hij hthree D E)
  have hq : schemeHomOverComp t ht D.second = Q :=
    Subtype.ext (originalPrescribedDrinfeldTransitionMap_second R hij hthree D E)
  have hcomb (a b : ℕ) : t ≫
      (G.toAnthropicRelativeGroupLaw.linCombOver D.baseMap D.first D.second a b).val =
      (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap P Q a b).val := by
    have hh : schemeHomOverComp t ht
        (G.toAnthropicRelativeGroupLaw.linCombOver D.baseMap D.first D.second a b) =
        G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap P Q a b := by
      simp only [RelativeGroupLaw.linCombOver,RelativeGroupLaw.mul_natural,
        RelativeGroupLaw.nsmul_natural,hp,hq]
    exact congrArg Subtype.val hh
  have hlow := E.basis.lower_schemeTest G E.baseMap i.two_le j.two_le hij
  have hpow := hlow.generators_pow_eq_one G E.baseMap i.two_le
  have hc (a b : Fin 2) : ZMod.castHom hij (ZMod i.val) (Cj.val.val a b) = Ci.val.val a b :=
    congrArg (fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod i.val) => M.val a b) hC
  have hcol (b : Fin 2) :
      G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val)
        (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
          (Cj.val.val 0 b).val (Cj.val.val 1 b).val) =
      G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap P Q
        (Ci.val.val 0 b).val (Ci.val.val 1 b).val := by
    rw [G.modularColumn_lower_readback E.baseMap hij E.first E.second
      (j.val/i.val) hpow.1 hpow.2,hc,hc]
  apply D.points_ext
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_over,
      originalReductionKernelMap_over,E.baseMap_eq_spec]
  · rw [Category.assoc,originalReductionKernelMap_over,
      originalPrescribedDrinfeldTransitionMap_over,E.baseMap_eq_spec]
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_first,
      G.native_nsmul_val,← Category.assoc,originalReductionKernelMap_first,
      ← G.native_nsmul_val]
    rw [Category.assoc,originalReductionKernelMap_first]
    change _ = t ≫ (G.toAnthropicRelativeGroupLaw.linCombOver D.baseMap D.first D.second
      (Ci.val.val 0 0).val (Ci.val.val 1 0).val).val
    rw [hcomb]
    exact congrArg Subtype.val (hcol 0)
  · rw [Category.assoc,originalPrescribedDrinfeldTransitionMap_second,
      G.native_nsmul_val,← Category.assoc,originalReductionKernelMap_second,
      ← G.native_nsmul_val]
    rw [Category.assoc,originalReductionKernelMap_second]
    change _ = t ≫ (G.toAnthropicRelativeGroupLaw.linCombOver D.baseMap D.first D.second
      (Ci.val.val 0 1).val (Ci.val.val 1 1).val).val
    rw [hcomb]
    exact congrArg Subtype.val (hcol 1)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalReductionKernelMap_transition_equivariant
