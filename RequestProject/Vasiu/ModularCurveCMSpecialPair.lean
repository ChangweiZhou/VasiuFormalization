import RequestProject.Vasiu.ComplexMultiplicationTorus
import RequestProject.Vasiu.ModularCurveHodgeMorphism
import RequestProject.Concrete.AffineGroupBaseChange
import RequestProject.Concrete.AffineGroupMorphismProperties

set_option backward.isDefEq.respectTransparency false

/-!
# The standard modular CM special pair

The rational matrix-shape subgroup of represented `GL₂` is the actual
quadratic CM subgroup used by the standard modular special point.  This file
base-changes that closed subgroup to `ℝ`, proves that the ambient general-linear
base-change equivalence carries its defining Hopf ideal to the defining ideal
of the represented Deligne torus, and factors the modular Hodge morphism
through the resulting real quotient.  The factor is proved to be an actual
represented-group isomorphism. This is genuine standard-CM Hodge
factorization. Together with `ModularCurveCMTorusSplitting`, it supplies the
standard positive producer for the repaired represented-special-pair type.
No Artin map is constructed here.
-/

namespace VasiuICM.ModularCurveCMSpecialPair

open scoped TensorProduct

noncomputable local instance : HopfAlgebra ℚ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance : HopfAlgebra ℝ
    (GeneralLinearCoordinate.Coordinate (Fin 2) ℝ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℝ

noncomputable abbrev rationalTorus :=
  ComplexMultiplicationTorus.affineGroup ℚ

noncomputable abbrev rationalInclusion :=
  ComplexMultiplicationTorus.inclusion ℚ

theorem rationalInclusion_isClosedImmersion :
    rationalInclusion.IsClosedImmersion :=
  AffineGroupHopf.ClosedSubgroup.inclusion_isClosedImmersion
    (ComplexMultiplicationTorus.closedSubgroup ℚ)

noncomputable abbrev realClosedSubgroup :=
  (ComplexMultiplicationTorus.closedSubgroup ℚ).baseChange ℝ

noncomputable abbrev realTorus := realClosedSubgroup.toAffineGroup

noncomputable def ambientBaseChangeEquiv :
    ModularCurveShimura.realBaseChange.Coord ≃ₐc[ℝ]
      (ComplexMultiplicationTorus.ambientGroup ℝ).Coord :=
  GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ

theorem ambientBaseChangeEquiv_diagonalRelation :
    ambientBaseChangeEquiv
        ((1 : ℝ) ⊗ₜ[ℚ]
          ComplexMultiplicationTorus.diagonalRelation ℚ) =
      ComplexMultiplicationTorus.diagonalRelation ℝ := by
  rw [ComplexMultiplicationTorus.diagonalRelation,
    TensorProduct.tmul_sub, map_sub]
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 0 0) -
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 1 1) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp
  rfl

theorem ambientBaseChangeEquiv_offDiagonalRelation :
    ambientBaseChangeEquiv
        ((1 : ℝ) ⊗ₜ[ℚ]
          ComplexMultiplicationTorus.offDiagonalRelation ℚ) =
      ComplexMultiplicationTorus.offDiagonalRelation ℝ := by
  rw [ComplexMultiplicationTorus.offDiagonalRelation,
    TensorProduct.tmul_add, map_add]
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 0 1) +
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv (Fin 2) ℚ ℝ)
        ((1 : ℝ) ⊗ₜ[ℚ] GeneralLinearCoordinate.entry (Fin 2) ℚ 1 0) = _
  rw [GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul,
    GeneralLinearCoordinate.coordinateMap_entry,
    GeneralLinearCoordinate.coordinateMap_entry]
  simp
  rfl

theorem ambientBaseChangeEquiv_shapeIdeal :
    Ideal.map ambientBaseChangeEquiv.toAlgEquiv.toAlgHom.toRingHom
      realClosedSubgroup.ideal.toIdeal =
        ComplexMultiplicationTorus.shapeIdeal ℝ := by
  rw [AffineGroupHopf.ClosedSubgroup.baseChange_ideal,
    HopfIdeal.baseChange_toIdeal]
  change Ideal.map ambientBaseChangeEquiv.toAlgEquiv.toAlgHom.toRingHom
      (Ideal.map
        (Algebra.TensorProduct.includeRight :
          (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
            ModularCurveShimura.realBaseChange.Coord).toRingHom
        (ComplexMultiplicationTorus.shapeIdeal ℚ)) =
      ComplexMultiplicationTorus.shapeIdeal ℝ
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap,
      ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change ambientBaseChangeEquiv
          ((1 : ℝ) ⊗ₜ[ℚ]
            ComplexMultiplicationTorus.diagonalRelation ℚ) ∈
          ComplexMultiplicationTorus.shapeIdeal ℝ
      rw [ambientBaseChangeEquiv_diagonalRelation]
      exact ComplexMultiplicationTorus.diagonalRelation_mem ℝ
    · change ambientBaseChangeEquiv
          ((1 : ℝ) ⊗ₜ[ℚ]
            ComplexMultiplicationTorus.offDiagonalRelation ℚ) ∈
          ComplexMultiplicationTorus.shapeIdeal ℝ
      rw [ambientBaseChangeEquiv_offDiagonalRelation]
      exact ComplexMultiplicationTorus.offDiagonalRelation_mem ℝ
  · rw [ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · have hmem := Ideal.mem_map_of_mem (ambientBaseChangeEquiv.toAlgEquiv.toAlgHom).toRingHom
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeRight :
              (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
                ModularCurveShimura.realBaseChange.Coord).toRingHom
            (ComplexMultiplicationTorus.diagonalRelation_mem ℚ))
      rw [← ambientBaseChangeEquiv_diagonalRelation]
      exact hmem
    · have hmem := Ideal.mem_map_of_mem (ambientBaseChangeEquiv.toAlgEquiv.toAlgHom).toRingHom
          (Ideal.mem_map_of_mem
            (Algebra.TensorProduct.includeRight :
              (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
                ModularCurveShimura.realBaseChange.Coord).toRingHom
            (ComplexMultiplicationTorus.offDiagonalRelation_mem ℚ))
      rw [← ambientBaseChangeEquiv_offDiagonalRelation]
      exact hmem

theorem transport_realClosedSubgroup :
    AffineGroupHopf.ClosedSubgroup.transport ambientBaseChangeEquiv
        realClosedSubgroup =
      ComplexMultiplicationTorus.closedSubgroup ℝ := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  exact ambientBaseChangeEquiv_shapeIdeal

noncomputable def realTorusToDirectRealEquiv :
    realTorus.Coord ≃ₐ[ℝ]
      (ComplexMultiplicationTorus.affineGroup ℝ).Coord := by
  change realClosedSubgroup.toAffineGroup.Coord ≃ₐ[ℝ]
    (ComplexMultiplicationTorus.closedSubgroup ℝ).toAffineGroup.Coord
  exact Ideal.quotientEquivAlg realClosedSubgroup.ideal.toIdeal
    (ComplexMultiplicationTorus.shapeIdeal ℝ)
    ambientBaseChangeEquiv.toAlgEquiv ambientBaseChangeEquiv_shapeIdeal.symm

theorem directRealClosedSubgroup_eq_deligne :
    ComplexMultiplicationTorus.closedSubgroup ℝ =
      DeligneTorus.closedSubgroup := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  rfl

noncomputable def directRealToDeligneEquiv :
    (ComplexMultiplicationTorus.affineGroup ℝ).Coord ≃ₐ[ℝ]
      DeligneTorus.affineGroup.Coord := by
  change (ComplexMultiplicationTorus.closedSubgroup ℝ).toAffineGroup.Coord ≃ₐ[ℝ]
    DeligneTorus.closedSubgroup.toAffineGroup.Coord
  exact Ideal.quotientEquivAlgOfEq ℝ (by rfl)

@[simp]
theorem realTorusToDirectRealEquiv_mk
    (a : ModularCurveShimura.realBaseChange.Coord) :
    realTorusToDirectRealEquiv (realClosedSubgroup.ideal.mkAlgHom a) =
      (ComplexMultiplicationTorus.shapeHopfIdeal ℝ).mkAlgHom
        (ambientBaseChangeEquiv a) := by
  rfl

@[simp]
theorem directRealToDeligneEquiv_mk
    (a : (ComplexMultiplicationTorus.ambientGroup ℝ).Coord) :
    directRealToDeligneEquiv
        ((ComplexMultiplicationTorus.shapeHopfIdeal ℝ).mkAlgHom a) =
      DeligneTorus.shapeHopfIdeal.mkAlgHom a := by
  rfl

noncomputable def realTorusCoordEquiv :
    realTorus.Coord ≃ₐ[ℝ] DeligneTorus.affineGroup.Coord :=
  realTorusToDirectRealEquiv.trans directRealToDeligneEquiv

theorem h_kills_realClosedSubgroupIdeal
    (a : ModularCurveShimura.realBaseChange.Coord)
    (ha : a ∈ realClosedSubgroup.ideal.toIdeal) :
    ModularCurveShimura.h a = 0 := by
  rw [AffineGroupHopf.ClosedSubgroup.baseChange_ideal,
    HopfIdeal.baseChange_toIdeal, HopfIdeal.baseChangeIdeal] at ha
  have hle : Ideal.map
      (Algebra.TensorProduct.includeRight :
        (ComplexMultiplicationTorus.ambientGroup ℚ).Coord →ₐ[ℚ]
          ModularCurveShimura.realBaseChange.Coord).toRingHom
      (ComplexMultiplicationTorus.shapeIdeal ℚ) ≤
        RingHom.ker (ModularCurveShimura.h :
          ModularCurveShimura.realBaseChange.Coord →ₐ[ℝ]
            DeligneTorus.affineGroup.Coord).toRingHom := by
    rw [Ideal.map_le_iff_le_comap,
      ComplexMultiplicationTorus.shapeIdeal, Ideal.span_le]
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · change ModularCurveShimura.h
          (Algebra.TensorProduct.includeRight
            (ComplexMultiplicationTorus.diagonalRelation ℚ)) = 0
      rw [ComplexMultiplicationTorus.diagonalRelation, map_sub, map_sub]
      change ModularCurveShimura.h
          ((1 : ℝ) ⊗ₜ[ℚ]
            GeneralLinearCoordinate.entry (Fin 2) ℚ 0 0) -
          ModularCurveShimura.h
          ((1 : ℝ) ⊗ₜ[ℚ]
            GeneralLinearCoordinate.entry (Fin 2) ℚ 1 1) = 0
      rw [ModularCurveShimura.h_tmul_entry,
        ModularCurveShimura.h_tmul_entry]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        DeligneTorus.diagonalRelation_mem
    · change ModularCurveShimura.h
          (Algebra.TensorProduct.includeRight
            (ComplexMultiplicationTorus.offDiagonalRelation ℚ)) = 0
      rw [ComplexMultiplicationTorus.offDiagonalRelation, map_add, map_add]
      change ModularCurveShimura.h
          ((1 : ℝ) ⊗ₜ[ℚ]
            GeneralLinearCoordinate.entry (Fin 2) ℚ 0 1) +
          ModularCurveShimura.h
          ((1 : ℝ) ⊗ₜ[ℚ]
            GeneralLinearCoordinate.entry (Fin 2) ℚ 1 0) = 0
      rw [ModularCurveShimura.h_tmul_entry,
        ModularCurveShimura.h_tmul_entry]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        DeligneTorus.offDiagonalRelation_mem
  exact hle ha

noncomputable def hToRealTorus :
    AffineGroupHopf.Hom DeligneTorus.affineGroup realTorus :=
  realClosedSubgroup.factorMap ModularCurveShimura.h
    h_kills_realClosedSubgroupIdeal

theorem inclusion_comp_hToRealTorus :
    AffineGroupHopf.Hom.comp
      realClosedSubgroup.inclusion
      hToRealTorus = ModularCurveShimura.h := by
  exact realClosedSubgroup.inclusion_comp_factorMap
    ModularCurveShimura.h h_kills_realClosedSubgroupIdeal

theorem hToRealTorus_eq_coordEquiv :
    (hToRealTorus : realTorus.Coord →ₐ[ℝ]
      DeligneTorus.affineGroup.Coord) = realTorusCoordEquiv.toAlgHom := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := realClosedSubgroup.ideal.mkAlgHom_surjective x
  change ModularCurveShimura.h a =
    realTorusCoordEquiv (realClosedSubgroup.ideal.mkAlgHom a)
  rw [show realTorusCoordEquiv (realClosedSubgroup.ideal.mkAlgHom a) =
      directRealToDeligneEquiv
        (realTorusToDirectRealEquiv
          (realClosedSubgroup.ideal.mkAlgHom a)) by rfl,
    realTorusToDirectRealEquiv_mk, directRealToDeligneEquiv_mk]
  rfl

theorem hToRealTorus_isIsomorphism : hToRealTorus.IsIsomorphism := by
  change Function.Bijective (hToRealTorus : realTorus.Coord →
    DeligneTorus.affineGroup.Coord)
  rw [show (hToRealTorus : realTorus.Coord →
      DeligneTorus.affineGroup.Coord) = realTorusCoordEquiv from by
    funext x
    exact DFunLike.congr_fun hToRealTorus_eq_coordEquiv x]
  exact realTorusCoordEquiv.bijective

end VasiuICM.ModularCurveCMSpecialPair
