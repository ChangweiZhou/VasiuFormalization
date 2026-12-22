import RequestProject.Vasiu.WeierstrassCubicTriplingCoordinateMap
import RequestProject.Vasiu.WeierstrassCubicTriplingNoBasePoint
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-! # The genuine source cover for the projective tripling morphism

The positive-degree coordinate images need not generate the unit ideal in
the homogeneous ring. Instead, no homogeneous prime of the actual Proj can
contain both image Y and image Z: pass to its residue field and use the
proved nonvanishing of the exact degree-nine tuple.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

theorem tripling_basicOpen_cover (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    Proj.basicOpen (degree (curve a1 a3))
        (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)) ⊔
      Proj.basicOpen (degree (curve a1 a3))
        (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2)) = ⊤ := by
  apply top_le_iff.mp
  intro p _
  change triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1) ∉ p.asHomogeneousIdeal ∨
    triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2) ∉ p.asHomogeneousIdeal
  by_contra h
  push_neg at h
  let I := p.asHomogeneousIdeal.toIdeal
  let ι : CoordinateRing (curve a1 a3) →+* I.ResidueField := algebraMap _ _
  let c : A →+* I.ResidueField := ι.comp (algebraMap A (CoordinateRing (curve a1 a3)))
  let x := ι (coord (curve a1 a3) 0)
  let y := ι (coord (curve a1 a3) 1)
  let z := ι (coord (curve a1 a3) 2)
  have hΔ' : IsUnit ((c a3) ^ 3 * ((c a1) ^ 3 - 27 * c a3)) := by
    simpa only [map_mul, map_pow, map_sub, map_ofNat] using! hΔ.map c
  have hF : y ^ 2 * z + c a1 * x * y * z + c a3 * y * z ^ 2 = x ^ 3 := by
    have hc := congrArg ι (coordinate_cubic_relation a1 a3)
    simpa only [map_add, map_mul, map_pow] using! hc
  have hpoint : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 := by
    by_contra hn
    push_neg at hn
    have hp : p ∈ (⨆ i : Fin 3, Proj.basicOpen (degree (curve a1 a3))
        (coord (curve a1 a3) i)) := by
      rw [iSup_coordinate_basicOpen]
      trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
    fin_cases i
    · exact hi (Ideal.algebraMap_residueField_eq_zero.mp hn.1)
    · exact hi (Ideal.algebraMap_residueField_eq_zero.mp hn.2.1)
    · exact hi (Ideal.algebraMap_residueField_eq_zero.mp hn.2.2)
  have hY : hy (c a1) (c a3) x y z = 0 := by
    have he : ι (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr h.1
    rw [triplingCoordinateHom_coord] at he
    change ι (quotientMap (curve a1 a3) (HY a1 a3)) = 0 at he
    simpa only [quotientMap_HY, map_hy] using! he
  have hZ : hz (c a1) (c a3) x y z = 0 := by
    have he : ι (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2)) = 0 :=
      Ideal.algebraMap_residueField_eq_zero.mpr h.2
    rw [triplingCoordinateHom_coord] at he
    change ι (quotientMap (curve a1 a3) (HZ a1 a3)) = 0 at he
    simpa only [quotientMap_HZ, map_hz] using! he
  exact (hy_hz_ne_zero (c a1) (c a3) x y z hΔ' hF hpoint).elim
    (fun h => h hY) (fun h => h hZ)

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.tripling_basicOpen_cover
