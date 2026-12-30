import RequestProject.Bridge.CMNumberFieldDescent

/-!
# Complex points with coordinates in a subfield

If `g₂, g₃ ∈ F ⊆ ℂ` and the coordinates `℘(z), ℘'(z)/2` of `z` lie in `F`, the complex point of
`z` is the image of an `F`-point of `latticeCurveOver L F`.
-/

set_option backward.isDefEq.respectTransparency true

open WeierstrassCurve TauCeti TauCeti.Isogeny

namespace VasiuICM.TauCetiBridge.TorsionPoints

variable (L : PeriodPair) (F : IntermediateField ℚ ℂ) (h2 : L.g₂ ∈ F) (h3 : L.g₃ ∈ F)

theorem exists_point_mapAlong (z : ℂ)
    (hz : z ∈ L.lattice ∨ (L.weierstrassP z ∈ F ∧ L.derivWeierstrassP z / 2 ∈ F)) :
    ∃ P : (latticeCurveOver L F h2 h3).toAffine.Point,
      P.mapAlong (algebraMap F ℂ) (algebraMap F ℂ).injective = L.weierstrassPoint z := by
  classical
  by_cases hzL : z ∈ L.lattice
  · exact ⟨0, by rw [Affine.Point.mapAlong_zero, L.weierstrassPoint_of_mem hzL]; rfl⟩
  obtain ⟨hx, hy⟩ := hz.resolve_left hzL
  have hns := L.nonsingular_weierstrassP hzL
  have hnsF : (latticeCurveOver L F h2 h3).toAffine.Nonsingular ⟨_, hx⟩ ⟨_, hy⟩ :=
    (Affine.map_nonsingular (latticeCurveOver L F h2 h3).toAffine
      (algebraMap F ℂ).injective _ _).1 hns
  refine ⟨.some _ _ hnsF, ?_⟩
  rw [Affine.Point.mapAlong_some, L.weierstrassPoint_of_notMem hzL]
  rfl

end VasiuICM.TauCetiBridge.TorsionPoints
