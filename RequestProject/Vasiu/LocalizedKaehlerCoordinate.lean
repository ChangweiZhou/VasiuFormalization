import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localization of a retained differential coordinate equivalence.
No new frame is selected: the coordinate on the localization is the base
change of the given coordinate, along the native Kaehler localization map. -/
noncomputable section
open scoped TensorProduct
namespace VasiuICM
variable (K B : Type*) [CommRing K] [CommRing B] [Algebra K B]

def localizedKaehlerCoordinate (q : Ideal B) [q.IsPrime]
    (e : Ω[B⁄K] ≃ₗ[B] B) :
    Ω[Localization.AtPrime q⁄K] ≃ₗ[Localization.AtPrime q] Localization.AtPrime q := by
  let T := Localization.AtPrime q
  letI : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B T).symm.trans
    ((e.baseChange B T Ω[B⁄K] B).trans (TensorProduct.AlgebraTensorModule.rid B T T))

theorem localizedKaehlerCoordinate_map (q : Ideal B) [q.IsPrime]
    (e : Ω[B⁄K] ≃ₗ[B] B) (w : Ω[B⁄K]) :
    localizedKaehlerCoordinate K B q e
      (KaehlerDifferential.map K K B (Localization.AtPrime q) w) =
      algebraMap B (Localization.AtPrime q) (e w) := by
  let T := Localization.AtPrime q
  letI : Algebra.FormallyEtale B T := Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have hi : (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B T).symm
      (KaehlerDifferential.map K K B T w) = (1 : T) ⊗ₜ[B] w := by
    apply (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B T).symm_apply_eq.mpr
    simp only [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul, one_smul]
  change TensorProduct.AlgebraTensorModule.rid B T T
    ((e.baseChange B T Ω[B⁄K] B)
      ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K B T).symm
        (KaehlerDifferential.map K K B T w))) = _
  rw [hi,LinearEquiv.baseChange_tmul,TensorProduct.AlgebraTensorModule.rid_tmul]
  simp only [Algebra.smul_def,mul_one]
  rfl

theorem localizedKaehlerCoordinate_retains_frame (q : Ideal B) [q.IsPrime]
    (e : Ω[B⁄K] ≃ₗ[B] B) (ω : Ω[B⁄K]) (hω : e ω = 1) :
    localizedKaehlerCoordinate K B q e
      (KaehlerDifferential.map K K B (Localization.AtPrime q) ω) = 1 := by
  rw [localizedKaehlerCoordinate_map,hω,map_one]

theorem localizedKaehlerCoordinate_D (q : Ideal B) [q.IsPrime]
    (e : Ω[B⁄K] ≃ₗ[B] B) (b : B) :
    localizedKaehlerCoordinate K B q e
      (KaehlerDifferential.D K (Localization.AtPrime q)
        (algebraMap B (Localization.AtPrime q) b)) =
      algebraMap B (Localization.AtPrime q) (e (KaehlerDifferential.D K B b)) := by
  rw [← KaehlerDifferential.map_D K K B (Localization.AtPrime q),
    localizedKaehlerCoordinate_map]

end VasiuICM
#print axioms VasiuICM.localizedKaehlerCoordinate_map
#print axioms VasiuICM.localizedKaehlerCoordinate_retains_frame
#print axioms VasiuICM.localizedKaehlerCoordinate_D

