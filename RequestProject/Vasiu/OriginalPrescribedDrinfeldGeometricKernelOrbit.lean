import RequestProject.Vasiu.UniversalGeometricKernelMatrix
import RequestProject.Vasiu.OriginalPrescribedDrinfeldKernelMapOverTransition

/-! Actual geometric points in one fibre of an original prescribed transition
form a unique orbit under the actual reduction-kernel maps. The matrix is
produced from both full bases and their equal lower markings. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable (K : Type) [Field K] [IsAlgClosed K] [Algebra (CoordinateRing R) K]

theorem originalPrescribedDrinfeld_geometric_unique_kernel_orbit
    {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
    (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)
    (u v : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of E.carrier))
    (hu : u ≫ E.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (hv : v ≫ E.baseMap = Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K)))
    (he : u ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E =
      v ≫ originalPrescribedDrinfeldTransitionMap R hij hthree D E) :
    ∃! C : drinfeldReductionKernel hij,
      u ≫ originalReductionKernelMap R hij hthree E C = v := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  let g := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) K))
  let P := schemeHomOverComp u hu E.first
  let Q := schemeHomOverComp u hu E.second
  let P' := schemeHomOverComp v hv E.first
  let Q' := schemeHomOverComp v hv E.second
  have hb : G.IsDrinfeldBasisOver j.val g P Q :=
    E.basis.test_natural G E.baseMap g u hu j.val E.first E.second
  have hb' : G.IsDrinfeldBasisOver j.val g P' Q' :=
    E.basis.test_natural G E.baseMap g v hv j.val E.first E.second
  have hp : G.toAnthropicRelativeGroupLaw.nsmul g (j.val/i.val) P' =
      G.toAnthropicRelativeGroupLaw.nsmul g (j.val/i.val) P := by
    apply Subtype.ext
    have hh := congrArg (fun f => f ≫ D.first.val) he
    try dsimp only at hh
    rw [Category.assoc,Category.assoc,originalPrescribedDrinfeldTransitionMap_first] at hh
    change u ≫ (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.first).val =
      v ≫ (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.first).val at hh
    simp only [G.native_nsmul_val] at hh ⊢
    exact (Category.assoc _ _ _).trans (hh.symm.trans (Category.assoc _ _ _).symm)
  have hq : G.toAnthropicRelativeGroupLaw.nsmul g (j.val/i.val) Q' =
      G.toAnthropicRelativeGroupLaw.nsmul g (j.val/i.val) Q := by
    apply Subtype.ext
    have hh := congrArg (fun f => f ≫ D.second.val) he
    try dsimp only at hh
    rw [Category.assoc,Category.assoc,originalPrescribedDrinfeldTransitionMap_second] at hh
    change u ≫ (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.second).val =
      v ≫ (G.toAnthropicRelativeGroupLaw.nsmul E.baseMap (j.val/i.val) E.second).val at hh
    simp only [G.native_nsmul_val] at hh ⊢
    exact (Category.assoc _ _ _).trans (hh.symm.trans (Category.assoc _ _ _).symm)
  have hcomb (a b : ℕ) : u ≫
      (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second a b).val =
        (G.toAnthropicRelativeGroupLaw.linCombOver g P Q a b).val := by
    have hh : schemeHomOverComp u hu
        (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second a b) =
        G.toAnthropicRelativeGroupLaw.linCombOver g P Q a b := by
      simp only [RelativeGroupLaw.linCombOver,RelativeGroupLaw.mul_natural,
        RelativeGroupLaw.nsmul_natural]
      rfl
    exact congrArg Subtype.val hh
  have horbit (C : drinfeldReductionKernel hij) :
      u ≫ originalReductionKernelMap R hij hthree E C = v ↔
      G.toAnthropicRelativeGroupLaw.linCombOver g P Q (C.val.val 0 0).val (C.val.val 1 0).val = P' ∧
      G.toAnthropicRelativeGroupLaw.linCombOver g P Q (C.val.val 0 1).val (C.val.val 1 1).val = Q' := by
    constructor
    · intro hh
      constructor
      · apply Subtype.ext
        have ht := congrArg (fun f => f ≫ E.first.val) hh
        try dsimp only at ht
        rw [Category.assoc,originalReductionKernelMap_first] at ht
        change u ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
          (C.val.val 0 0).val (C.val.val 1 0).val).val = _ at ht
        rw [hcomb] at ht
        exact ht
      · apply Subtype.ext
        have ht := congrArg (fun f => f ≫ E.second.val) hh
        try dsimp only at ht
        rw [Category.assoc,originalReductionKernelMap_second] at ht
        change u ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
          (C.val.val 0 1).val (C.val.val 1 1).val).val = _ at ht
        rw [hcomb] at ht
        exact ht
    · intro hh
      apply E.points_ext (u ≫ originalReductionKernelMap R hij hthree E C) v
      · rw [Category.assoc,originalReductionKernelMap_over]
        exact hu
      · exact hv
      · rw [Category.assoc,originalReductionKernelMap_first]
        change u ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
          (C.val.val 0 0).val (C.val.val 1 0).val).val = _
        rw [hcomb]
        exact congrArg Subtype.val hh.1
      · rw [Category.assoc,originalReductionKernelMap_second]
        change u ≫ (G.toAnthropicRelativeGroupLaw.linCombOver E.baseMap E.first E.second
          (C.val.val 0 1).val (C.val.val 1 1).val).val = _
        rw [hcomb]
        exact congrArg Subtype.val hh.2
  obtain ⟨C,hC,huniq⟩ := universalGeometric_existsUnique_kernel_matrix R K
    i.val j.val i.two_le j.two_le hij i.isUnit j.isUnit P Q P' Q' hb hb' hp hq
  refine ⟨C,(horbit C).mpr hC,?_⟩
  intro B hB
  exact huniq B ((horbit B).mp hB)

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeld_geometric_unique_kernel_orbit
