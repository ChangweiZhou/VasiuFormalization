import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

noncomputable section
namespace VasiuICM
open IsLocalRing
variable {S R : Type*} [CommRing S] [CommRing R] [IsLocalRing R]
variable (f : S →+* R) (q : Ideal S) [q.IsPrime]
variable (hq : q = RingHom.ker ((residue R).comp f))

include hq in
theorem residuePoint_denominator_isUnit (s : q.primeCompl) : IsUnit (f s) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  intro h
  apply s.property
  exact (congrArg (fun I : Ideal S => (s : S) ∈ I) hq).mpr h

def residuePointLocalMap : Localization.AtPrime q →+* R :=
  IsLocalization.lift (S := Localization.AtPrime q)
    (residuePoint_denominator_isUnit f q hq)

theorem residuePointLocalMap_algebraMap (s : S) :
    residuePointLocalMap f q hq (algebraMap S (Localization.AtPrime q) s) = f s :=
  IsLocalization.lift_eq _ _

theorem residuePointLocalMap_isLocalHom : IsLocalHom (residuePointLocalMap f q hq) := by
  refine IsLocalHom.mk ?_
  intro z hz
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl z
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hr
  have hm := congrArg (residuePointLocalMap f q hq)
    (IsLocalization.mk'_spec (Localization.AtPrime q) r s)
  simp only [map_mul, residuePointLocalMap_algebraMap] at hm
  have hu : IsUnit (f r) := hm ▸ hz.mul (residuePoint_denominator_isUnit f q hq s)
  have hn := (residue_ne_zero_iff_isUnit _).mpr hu
  apply hn
  rw [hq] at hr
  exact hr
end VasiuICM
#print axioms VasiuICM.residuePoint_denominator_isUnit
#print axioms VasiuICM.residuePointLocalMap
#print axioms VasiuICM.residuePointLocalMap_algebraMap
#print axioms VasiuICM.residuePointLocalMap_isLocalHom
