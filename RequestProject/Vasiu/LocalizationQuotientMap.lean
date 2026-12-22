import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section
universe u v
namespace VasiuICM

/-- Quotienting an ACTUAL localization by the extension of an ideal is the
localization of the source quotient. The algebra is the literal quotientMap.
No domain, reducedness or prime-ideal hypothesis is used. -/
theorem quotientMap_isLocalization
    {R : Type u} [CommRing R] (M : Submonoid R)
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S]
    (I : Ideal R) :
    letI := (Ideal.quotientMap (I.map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map).toAlgebra
    IsLocalization (M.map (Ideal.Quotient.mk I)) (S ⧸ I.map (algebraMap R S)) := by
  let J := I.map (algebraMap R S)
  let q := Ideal.quotientMap J (algebraMap R S) Ideal.le_comap_map
  letI := q.toAlgebra
  apply (isLocalization_iff (M.map (Ideal.Quotient.mk I)) (S ⧸ J)).mpr
  refine ⟨?_,?_,?_⟩
  · rintro ⟨y,hy⟩
    obtain ⟨m,hm,rfl⟩ := Submonoid.mem_map.mp hy
    change IsUnit (Ideal.Quotient.mk J (algebraMap R S m))
    exact (IsLocalization.map_units S ⟨m,hm⟩).map (Ideal.Quotient.mk J)
  · intro z
    obtain ⟨s,rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨⟨r,m⟩,h⟩ := IsLocalization.surj M s
    refine ⟨⟨Ideal.Quotient.mk I r,
      ⟨Ideal.Quotient.mk I m,Submonoid.mem_map.mpr ⟨m,m.2,rfl⟩⟩⟩,?_⟩
    change Ideal.Quotient.mk J s * Ideal.Quotient.mk J (algebraMap R S m) =
      Ideal.Quotient.mk J (algebraMap R S r)
    simpa only [map_mul] using! congrArg (Ideal.Quotient.mk J) h
  · intro x y h
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (algebraMap R S x) =
      Ideal.Quotient.mk J (algebraMap R S y) at h
    have hm : algebraMap R S (x-y) ∈ I.map (algebraMap R S) := by
      rw [map_sub]
      exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := J) _ _).mp h
    obtain ⟨m,hm,hclear⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff M S I (x-y)).mp hm
    refine ⟨⟨Ideal.Quotient.mk I m,Submonoid.mem_map.mpr ⟨m,hm,rfl⟩⟩,?_⟩
    change Ideal.Quotient.mk I m * Ideal.Quotient.mk I x =
      Ideal.Quotient.mk I m * Ideal.Quotient.mk I y
    rw [← map_mul,← map_mul,Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    simpa only [mul_sub] using! hclear

/-- The exact away-localization specialization needed for cubic overlap
quotients. Its coefficient action is still quotientMap.toAlgebra. -/
theorem quotientMap_isLocalizationAway
    {R : Type u} [CommRing R] (r : R)
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    (I : Ideal R) :
    letI := (Ideal.quotientMap (I.map (algebraMap R S))
      (algebraMap R S) Ideal.le_comap_map).toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk I r) (S ⧸ I.map (algebraMap R S)) := by
  simpa only [Submonoid.map_powers] using! quotientMap_isLocalization (Submonoid.powers r) S I

end VasiuICM
#print axioms VasiuICM.quotientMap_isLocalizationAway
