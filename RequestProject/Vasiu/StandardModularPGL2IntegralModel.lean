import RequestProject.Vasiu.GL2AdjointBaseChange
import RequestProject.Concrete.LocalizedIntegers
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Conditional.AE3QuotientBialgBaseChange

set_option backward.isDefEq.respectTransparency false

/-!
# The standard integral PGL2 model on the modular path

This module forms the scheme-theoretic image of the adjoint representation
`GL2 -> GL3` over `Z_(p)`.  Its coordinate algebra is proved flat by embedding
the kernel quotient into the flat coordinate algebra of `GL2`.  Flat kernel
base change and naturality of the adjoint representation then identify its
generic fibre with the represented rational `PGL2` from `GL2AdjointGroup`.
-/

namespace VasiuICM
namespace GL2AdjointIntegralModel

open scoped TensorProduct
open GL2AdjointBase

set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "OC2" => GeneralLinearCoordinate.Coordinate (Fin 2) O
local notation "OC3" => GeneralLinearCoordinate.Coordinate (Fin 3) O

noncomputable local instance integralGL2CoordinateHopf : HopfAlgebra O OC2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) O

noncomputable local instance integralGL3CoordinateHopf : HopfAlgebra O OC3 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) O

noncomputable local instance rationalGL2CoordinateHopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance rationalGL3CoordinateHopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 3) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

noncomputable local instance integralGL2CoordinateFlat : Module.Flat O OC2 :=
  StandardModularModelIdentification.generalLinearTwo_flat O

noncomputable local instance integralGL2CoordinateTorsionFree :
    Module.IsTorsionFree O OC2 := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot]
  exact Module.Flat.torsion_eq_bot

noncomputable local instance rationalTorsionFreeOverIntegralBase :
    Module.IsTorsionFree O ℚ :=
  Module.isTorsionFree_iff_algebraMap_injective.mpr
    (intLocalizedAt_algebraMap_injective p hp)

noncomputable local instance rationalFlatOverIntegralBase :
    Module.Flat O ℚ := by
  apply (IsDedekindDomain.flat_iff_torsion_eq_bot).2
  rw [← Submodule.isTorsionFree_iff_torsion_eq_bot]
  infer_instance

/-- The quotient by the integral adjoint kernel is flat over `Z_(p)`. -/
theorem integralAdjointQuotient_flat :
    Module.Flat O
      (OC3 ⧸ RingHom.ker
        (adjointBialgHom O : OC3 →ₐ[O] OC2).toRingHom) := by
  let e :
      (OC3 ⧸ RingHom.ker
        (adjointBialgHom O : OC3 →ₐ[O] OC2).toRingHom) →ₐ[O] OC2 :=
    Ideal.kerLiftAlg (adjointBialgHom O : OC3 →ₐ[O] OC2)
  letI : Module.IsTorsionFree O
      (OC3 ⧸ RingHom.ker
        (adjointBialgHom O : OC3 →ₐ[O] OC2).toRingHom) :=
    Function.Injective.moduleIsTorsionFree (fun x => e x)
      (Ideal.kerLiftAlg_injective
        (adjointBialgHom O : OC3 →ₐ[O] OC2))
      (by intro r x; exact map_smul e r x)
  infer_instance

/-- The integral adjoint kernel as an actual Hopf ideal. -/
noncomputable def integralAdjointKernel : HopfIdeal O OC3 := by
  letI : Module.Flat O
      (OC3 ⧸ RingHom.ker
        (adjointBialgHom O : OC3 →ₐ[O] OC2).toRingHom) :=
    integralAdjointQuotient_flat p hp
  exact kernelHopfIdealOfFlatQuotient (adjointBialgHom O)

@[simp]
theorem mem_integralAdjointKernel (x : OC3) :
    x ∈ integralAdjointKernel p hp ↔ adjointBialgHom O x = 0 :=
  Iff.rfl

/-- The represented integral adjoint image as a closed subgroup of `GL3`. -/
noncomputable def integralAdjointClosedSubgroup :
    (gl3 O).ClosedSubgroup :=
  ⟨integralAdjointKernel p hp⟩

/-- The flat scheme-theoretic adjoint image over `Z_(p)`. -/
noncomputable def integralPGL2 : AffineGroupHopf O :=
  (integralAdjointClosedSubgroup p hp).toAffineGroup

/-- The integral adjoint representation factors through its
scheme-theoretic image. -/
noncomputable def integralAdjointQuotient :
    AffineGroupHopf.Hom (gl2 O) (integralPGL2 p hp) := by
  let K := integralAdjointKernel p hp
  let g : (OC3 ⧸ K.toIdeal) →ₐ[O] OC2 :=
    Ideal.kerLiftAlg (adjointBialgHom O : OC3 →ₐ[O] OC2)
  refine BialgHom.ofAlgHom g ?_ ?_
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change Coalgebra.counit (R := O) (g (K.mkAlgHom a)) =
      Coalgebra.counit (R := O) (K.mkAlgHom a)
    have hfg : g (K.mkAlgHom a) = adjointBialgHom O a := by rfl
    rw [hfg, HopfIdeal.counit_mk]
    exact LinearMap.congr_fun
      (CoalgHomClass.counit_comp (R := O) (adjointBialgHom O)) a
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change TensorProduct.map (g : (OC3 ⧸ K.toIdeal) →ₗ[O] OC2)
        (g : (OC3 ⧸ K.toIdeal) →ₗ[O] OC2)
        (Coalgebra.comul (R := O) (K.mkAlgHom a)) =
      Coalgebra.comul (R := O) (g (K.mkAlgHom a))
    have hfg : g (K.mkAlgHom a) = adjointBialgHom O a := by rfl
    have hlin : (g : (OC3 ⧸ K.toIdeal) →ₗ[O] OC2).comp K.mkLin =
        (adjointBialgHom O).toCoalgHom.toLinearMap := by
      ext z
      rfl
    rw [HopfIdeal.comul_mk, hfg, TensorProduct.map_map, hlin]
    exact LinearMap.congr_fun
      (CoalgHomClass.map_comp_comul (R := O) (adjointBialgHom O)) a

@[simp]
theorem integralAdjointQuotient_mk (a : OC3) :
    integralAdjointQuotient p hp
        ((integralAdjointKernel p hp).mkAlgHom a) =
      adjointBialgHom O a :=
  rfl

noncomputable def rationalAdjointClosedSubgroup :
    (gl3 ℚ).ClosedSubgroup :=
  ⟨GL2Adjoint.adjointKernel⟩

/-- The extension of the integral adjoint kernel is the kernel of the
scalar-extended adjoint coordinate map. -/
theorem integralAdjointKernel_baseChange_eq_ker :
    HopfIdeal.baseChangeIdeal (R := O) ℚ
        (integralAdjointKernel p hp).toIdeal =
      RingHom.ker
        (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
          (adjointBialgHom O : OC3 →ₐ[O] OC2)).toRingHom := by
  have h := ker_tensorProductMap_of_flat
    (k := O) (A := OC3) (B := OC2) (S := ℚ)
    (adjointBialgHom O : OC3 →ₐ[O] OC2)
  simpa only [HopfIdeal.baseChangeIdeal] using! h.symm

/-- Under the canonical base-change equivalence for `GL3`, the integral
adjoint image has rational fibre equal to the existing rational adjoint
image. -/
theorem transportedIntegralAdjointClosedSubgroup_eq :
    AffineGroupHopf.ClosedSubgroup.transport
      (G := (gl3 O).baseChange ℚ) (G' := gl3 ℚ)
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ)
      ((integralAdjointClosedSubgroup p hp).baseChange ℚ) =
    rationalAdjointClosedSubgroup := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  apply HopfIdeal.ext
  rw [AffineGroupHopf.ClosedSubgroup.transport_ideal]
  ext x
  change x ∈ Ideal.map
      (RingHomClass.toRingHom (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ).toAlgEquiv.toAlgHom)
      (HopfIdeal.baseChangeIdeal (R := O) ℚ
        (integralAdjointKernel p hp).toIdeal) ↔
    x ∈ GL2Adjoint.adjointKernel.toIdeal
  let E3 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ
  let E2 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 2) O ℚ
  let F := Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
    (adjointBialgHom O : OC3 →ₐ[O] OC2)
  rw [integralAdjointKernel_baseChange_eq_ker p hp]
  have hmap : Ideal.map E3.toAlgEquiv.toAlgHom
      (RingHom.ker F.toRingHom) =
      Ideal.comap (RingHomClass.toRingHom E3.symm.toAlgEquiv.toAlgHom)
        (RingHom.ker F.toRingHom) := by
    simpa only using!
      (Ideal.map_comap_of_equiv E3.toAlgEquiv.toRingEquiv
        (I := RingHom.ker F.toRingHom))
  rw [hmap]
  have hnat := BialgHom.congr_fun
    (transportedBaseChangeAdjoint_eq O ℚ) x
  have hnat' : E2 (F (E3.symm x)) = adjointBialgHom ℚ x := by
    change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) O ℚ)
      ((Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
        (adjointBialgHom O : OC3 →ₐ[O] OC2))
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ).symm x)) = adjointBialgHom ℚ x
    simpa only [transportedBaseChangeAdjoint, adjointHom,
      AffineGroupHopf.Hom.baseChange] using! hnat
  change F (E3.symm x) = 0 ↔ adjointBialgHom ℚ x = 0
  constructor
  · intro hx
    rw [← hnat', hx, map_zero]
  · intro hx
    apply E2.injective
    exact hnat'.trans (hx.trans (map_zero E2).symm)

/-- The constructed integral adjoint image is flat over `Z_(p)`. -/
theorem integralPGL2_flat :
    (integralPGL2 p hp).IsFlat := by
  change Module.Flat O
    (OC3 ⧸ (integralAdjointKernel p hp).toIdeal)
  exact integralAdjointQuotient_flat p hp

/-- The final dependent cast from the transported rational subgroup to the
existing represented rational adjoint subgroup. -/
noncomputable def integralPGL2GenericFibreCastEquiv :
    (AffineGroupHopf.ClosedSubgroup.transport
      (G' := gl3 ℚ)
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ)
      ((integralAdjointClosedSubgroup p hp).baseChange ℚ)).toAffineGroup.Coord
        ≃ₐc[ℚ] rationalAdjointClosedSubgroup.toAffineGroup.Coord :=
  AffineGroupHopf.ClosedSubgroup.castBialgEquiv
    (G := gl3 ℚ) (transportedIntegralAdjointClosedSubgroup_eq p hp)

/-- Transport the quotient of the base-changed ambient `GL3` to the fixed
rational adjoint subgroup. -/
noncomputable def integralPGL2RationalTransportEquiv :
    ((integralAdjointClosedSubgroup p hp).baseChange ℚ).toAffineGroup.Coord
      ≃ₐc[ℚ] rationalAdjointClosedSubgroup.toAffineGroup.Coord :=
  (AffineGroupHopf.ClosedSubgroup.transportQuotientBialgEquiv
      (G' := gl3 ℚ)
      ((integralAdjointClosedSubgroup p hp).baseChange ℚ)
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) O ℚ)).trans
    (integralPGL2GenericFibreCastEquiv p hp)

/-- The forward generic-fibre comparison, exposed as a bialgebra map so its
action on quotient generators is available without unfolding dependent
equivalences. -/
noncomputable def integralPGL2GenericFibreBialgHom :
    ((integralPGL2 p hp).baseChange ℚ).Coord →ₐc[ℚ]
      rationalAdjointClosedSubgroup.toAffineGroup.Coord :=
  AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom
    (integralAdjointClosedSubgroup p hp) ℚ
    (integralPGL2RationalTransportEquiv p hp)

/-- The generic fibre equivalence, first retained on the native closed-subgroup
coordinate carrier to keep dependent equality reduction local. -/
noncomputable def integralPGL2GenericFibreNativeEquiv :
    ((integralPGL2 p hp).baseChange ℚ).Coord ≃ₐc[ℚ]
      rationalAdjointClosedSubgroup.toAffineGroup.Coord := by
  refine BialgEquiv.ofBijective
    (integralPGL2GenericFibreBialgHom p hp) ?_
  change Function.Bijective
    ((AffineGroupHopf.ClosedSubgroup.baseChangeQuotBialgEquiv
      (integralAdjointClosedSubgroup p hp) ℚ).trans
      (integralPGL2RationalTransportEquiv p hp))
  exact ((AffineGroupHopf.ClosedSubgroup.baseChangeQuotBialgEquiv
      (integralAdjointClosedSubgroup p hp) ℚ).trans
    (integralPGL2RationalTransportEquiv p hp)).bijective

/-- The generic fibre of the integral adjoint image is the represented
rational adjoint image constructed in `GL2AdjointGroup`. -/
noncomputable def integralPGL2GenericFibreEquiv :
    ((integralPGL2 p hp).baseChange ℚ).Coord ≃ₐc[ℚ]
      GL2Adjoint.pgl2.Coord :=
  integralPGL2GenericFibreNativeEquiv p hp

theorem integralPGL2GenericFibreNativeEquiv_one_tmul_mk (a : OC3) :
    integralPGL2GenericFibreNativeEquiv p hp
        ((1 : ℚ) ⊗ₜ[O] (integralAdjointKernel p hp).mkAlgHom a) =
      rationalAdjointClosedSubgroup.ideal.mkAlgHom
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) ((1 : ℚ) ⊗ₜ[O] a)) := by
  let H := integralAdjointClosedSubgroup p hp
  let E3 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ
  let h := transportedIntegralAdjointClosedSubgroup_eq p hp
  change AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom
      H ℚ (integralPGL2RationalTransportEquiv p hp)
        ((1 : ℚ) ⊗ₜ[O] H.ideal.mkAlgHom a) = _
  rw [AffineGroupHopf.ClosedSubgroup.quotientScalarExtensionBialgHom_one_tmul]
  change AlgEquiv.cast (R := ℚ)
      (A := fun L : (gl3 ℚ).ClosedSubgroup => L.toAffineGroup.Coord) h
      (AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv E3
        (G' := gl3 ℚ) (H.baseChange ℚ)
          ((H.baseChange ℚ).ideal.mkAlgHom ((1 : ℚ) ⊗ₜ[O] a))) = _
  rw [AffineGroupHopf.ClosedSubgroup.transportQuotientEquiv_mkAlgHom]
  exact AffineGroupHopf.ClosedSubgroup.castQuotientCoord_mkAlgHom
    h (E3 ((1 : ℚ) ⊗ₜ[O] a))

theorem integralPGL2GenericFibreNativeEquiv_map_mk
    (z : ℚ ⊗[O] OC3) :
    integralPGL2GenericFibreNativeEquiv p hp
        (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
          (integralAdjointKernel p hp).mkAlgHom z) =
      rationalAdjointClosedSubgroup.ideal.mkAlgHom
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
      rw [Algebra.TensorProduct.map_tmul]
      change integralPGL2GenericFibreNativeEquiv p hp
          (s ⊗ₜ[O] (integralAdjointKernel p hp).mkAlgHom a) =
        rationalAdjointClosedSubgroup.ideal.mkAlgHom
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 3) O ℚ) (s ⊗ₜ[O] a))
      rw [show s ⊗ₜ[O] (integralAdjointKernel p hp).mkAlgHom a =
          s • ((1 : ℚ) ⊗ₜ[O]
            (integralAdjointKernel p hp).mkAlgHom a) by
              rw [TensorProduct.smul_tmul']
              simp]
      rw [map_smul, integralPGL2GenericFibreNativeEquiv_one_tmul_mk]
      rw [show s ⊗ₜ[O] a = s • ((1 : ℚ) ⊗ₜ[O] a) by
            rw [TensorProduct.smul_tmul']
            simp,
        map_smul, map_smul]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem integralAdjointQuotient_baseChange_map_mk
    (z : ℚ ⊗[O] OC3) :
    (integralAdjointQuotient p hp).baseChange ℚ
        (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
          (integralAdjointKernel p hp).mkAlgHom z) =
      (adjointHom O).baseChange ℚ z := by
  induction z using TensorProduct.induction_on with
  | zero => simp <;> first | exact map_zero _ | exact (map_zero _).trans (map_zero _).symm | rfl
  | tmul s a =>
      rw [Algebra.TensorProduct.map_tmul,
        AffineGroupHopf.Hom.baseChange_tmul,
        integralAdjointQuotient_mk,
        AffineGroupHopf.Hom.baseChange_tmul]
      rfl
  | add x y hx hy => simp only [map_add, hx, hy]

theorem adjointBialgHom_baseChange_natural (z : ℚ ⊗[O] OC3) :
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) O ℚ) ((adjointHom O).baseChange ℚ z) =
      GL2Adjoint.adjointBialgHom
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) O ℚ) z) := by
  let E3 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ
  have hnat := BialgHom.congr_fun
    (transportedBaseChangeAdjoint_eq O ℚ) (E3 z)
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) O ℚ)
      ((adjointHom O).baseChange ℚ (E3.symm (E3 z))) =
    GL2Adjoint.adjointBialgHom (E3 z) at hnat
  rw [E3.symm_apply_apply] at hnat
  exact hnat

/-- The integral quotient specializes to the represented rational adjoint
quotient under the canonical generic-fibre comparisons. -/
theorem integralAdjointQuotient_genericFibre_native :
    AffineGroupHopf.Hom.comp
        (integralPGL2GenericFibreNativeEquiv p hp).symm.toBialgHom
        ((integralAdjointQuotient p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp (G := (gl2 O).baseChange ℚ) GL2Adjoint.adjointQuotient
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) O ℚ).symm.toBialgHom := by
  apply AffineGroupHopf.Hom.ext
  intro x
  obtain ⟨a, rfl⟩ := GL2Adjoint.adjointKernel.mkAlgHom_surjective x
  let E3 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 3) O ℚ
  let z := E3.symm a
  have hE := integralPGL2GenericFibreNativeEquiv_map_mk p hp z
  have hE3 : E3 z = a := E3.apply_symm_apply a
  rw [hE3] at hE
  change (integralAdjointQuotient p hp).baseChange ℚ
      ((integralPGL2GenericFibreNativeEquiv p hp).symm
        (rationalAdjointClosedSubgroup.ideal.mkAlgHom a)) =
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) O ℚ).symm
        (GL2Adjoint.adjointQuotient
          (rationalAdjointClosedSubgroup.ideal.mkAlgHom a))
  have hinv :
      (integralPGL2GenericFibreNativeEquiv p hp).symm
          (rationalAdjointClosedSubgroup.ideal.mkAlgHom a) =
        Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
          (integralAdjointKernel p hp).mkAlgHom z := by
    rw [← hE, BialgEquiv.symm_apply_apply]
  rw [hinv]
  let E2 := GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
    (Fin 2) O ℚ
  apply E2.injective
  have hcancel :
      E2.toMulEquiv
          (E2.symm (GL2Adjoint.adjointQuotient
            (rationalAdjointClosedSubgroup.ideal.mkAlgHom a))) =
        GL2Adjoint.adjointQuotient
          (rationalAdjointClosedSubgroup.ideal.mkAlgHom a) :=
    E2.apply_symm_apply _
  rw [hcancel]
  rw [integralAdjointQuotient_baseChange_map_mk]
  have hnat :
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) O ℚ).toMulEquiv ((adjointHom O).baseChange ℚ z) =
        GL2Adjoint.adjointBialgHom (E3 z) :=
    adjointBialgHom_baseChange_natural p hp z
  rw [show E2.toMulEquiv ((adjointHom O).baseChange ℚ z) =
        GL2Adjoint.adjointBialgHom (E3 z) by exact hnat]
  rw [hE3]
  rfl

theorem integralAdjointQuotient_genericFibre :
    AffineGroupHopf.Hom.comp
        (integralPGL2GenericFibreEquiv p hp).symm.toBialgHom
        ((integralAdjointQuotient p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp (G := (gl2 O).baseChange ℚ) GL2Adjoint.adjointQuotient
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) O ℚ).symm.toBialgHom := by
  exact integralAdjointQuotient_genericFibre_native p hp

end GL2AdjointIntegralModel
end VasiuICM

#print axioms VasiuICM.GL2AdjointIntegralModel.integralAdjointQuotient_flat

#print axioms VasiuICM.GL2AdjointIntegralModel.integralPGL2_flat

#print axioms VasiuICM.GL2AdjointIntegralModel.integralPGL2GenericFibreNativeEquiv

#print axioms VasiuICM.GL2AdjointIntegralModel.integralAdjointQuotient_genericFibre_native

#print axioms VasiuICM.GL2AdjointIntegralModel.integralAdjointQuotient_genericFibre
