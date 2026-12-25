import RequestProject.Vasiu.GL2AdjointGroup
import RequestProject.Concrete.GeneralLinearBaseChange
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

set_option backward.isDefEq.respectTransparency false

/-!
# The GL2 adjoint representation over a general base

The rational adjoint quotient in `GL2AdjointGroup` was originally built from
a coordinate map specialized to `Q`.  This module constructs that map over an
arbitrary commutative ring, proves its compatibility with scalar extension,
and gives the flatness criterion needed for its kernel to be a Hopf ideal.
-/

namespace VasiuICM
namespace GL2AdjointBase

open scoped TensorProduct

universe u

variable (R : Type u) [CommRing R]

noncomputable local instance (priority := 100) coordinateTwoRestrictAlgebra
    (S : Type u) [CommRing S] [Algebra R S] :
    Algebra R (GeneralLinearCoordinate.Coordinate (Fin 2) S) :=
  ((algebraMap S (GeneralLinearCoordinate.Coordinate (Fin 2) S)).comp
    (algebraMap R S)).toAlgebra

local instance (priority := 100) coordinateTwoRestrictScalarTower
    (S : Type u) [CommRing S] [Algebra R S] :
    IsScalarTower R S (GeneralLinearCoordinate.Coordinate (Fin 2) S) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

noncomputable local instance (priority := 100) coordinateThreeRestrictAlgebra
    (S : Type u) [CommRing S] [Algebra R S] :
    Algebra R (GeneralLinearCoordinate.Coordinate (Fin 3) S) :=
  ((algebraMap S (GeneralLinearCoordinate.Coordinate (Fin 3) S)).comp
    (algebraMap R S)).toAlgebra

local instance (priority := 100) coordinateThreeRestrictScalarTower
    (S : Type u) [CommRing S] [Algebra R S] :
    IsScalarTower R S (GeneralLinearCoordinate.Coordinate (Fin 3) S) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) R
local notation "C3" => GeneralLinearCoordinate.Coordinate (Fin 3) R

noncomputable local instance gl2CoordinateHopf : HopfAlgebra R C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) R

noncomputable local instance gl3CoordinateHopf : HopfAlgebra R C3 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) R

/-- The adjoint representation evaluated on the universal `GL2` matrix. -/
noncomputable def universalAdjointMatrix :
    Matrix.GeneralLinearGroup (Fin 3) C2 :=
  GL2Adjoint.representation C2
    (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)

/-- The coordinate pullback of the adjoint representation over `R`. -/
noncomputable def coordinatePullback : C3 →ₐ[R] C2 :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 3) R (universalAdjointMatrix R)

@[simp]
theorem coordinatePullback_entry (i j : Fin 3) :
    coordinatePullback R (GeneralLinearCoordinate.entry (Fin 3) R i j) =
      universalAdjointMatrix R i j := by
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 3) R
    (universalAdjointMatrix R) i j

theorem map_universalMatrixUnit_counit :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) R).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) R
    (GeneralLinearCoordinate.entry (Fin 2) R i j) = _
  rw [GeneralLinearCoordinate.counitAlgHom_entry]
  rfl

theorem map_universalAdjointMatrix_counit :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) R).toRingHom
        (universalAdjointMatrix R) = 1 := by
  calc
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) R).toRingHom
        (universalAdjointMatrix R) =
        GL2Adjoint.representation R
          (Matrix.GeneralLinearGroup.map
            (GeneralLinearCoordinate.counitAlgHom (Fin 2) R).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = GL2Adjoint.representation R 1 := by
      rw [map_universalMatrixUnit_counit]
    _ = 1 := map_one (GL2Adjoint.representation R)

theorem coordinatePullback_counit :
    (GeneralLinearCoordinate.counitAlgHom (Fin 2) R).comp
        (coordinatePullback R) =
      GeneralLinearCoordinate.counitAlgHom (Fin 3) R := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) R => M i j)
    (map_universalAdjointMatrix_counit R)
  have hSimpa := h
  simp only [AlgHom.comp_apply, coordinatePullback_entry,
    Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.counitAlgHom_entry, Matrix.one_apply] at hSimpa ⊢
  exact hSimpa

theorem map_universalMatrixUnit_comul :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R) =
      GeneralLinearCoordinate.productUniversalMatrix (Fin 2) R := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) R
    (GeneralLinearCoordinate.entry (Fin 2) R i j) = _
  rw [GeneralLinearCoordinate.comulAlgHom_entry]
  change _ =
    (GeneralLinearCoordinate.leftUniversalMatrix (Fin 2) R *
      GeneralLinearCoordinate.rightUniversalMatrix (Fin 2) R :
        Matrix.GeneralLinearGroup (Fin 2) (C2 ⊗[R] C2)) i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp [GeneralLinearCoordinate.leftUniversalMatrix,
    GeneralLinearCoordinate.rightUniversalMatrix,
    GeneralLinearCoordinate.mapMatrixToLeftTensor,
    GeneralLinearCoordinate.mapMatrixToRightTensor]

theorem map_universalAdjointMatrix_comul :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R).toRingHom
      (universalAdjointMatrix R) =
      Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeft : C2 →ₐ[R] C2 ⊗[R] C2).toRingHom
          (universalAdjointMatrix R) *
        Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeRight : C2 →ₐ[R] C2 ⊗[R] C2).toRingHom
          (universalAdjointMatrix R) := by
  calc
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) R).toRingHom
        (universalAdjointMatrix R) =
        GL2Adjoint.representation (C2 ⊗[R] C2)
          (Matrix.GeneralLinearGroup.map
            (GeneralLinearCoordinate.comulAlgHom (Fin 2) R).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)) :=
      (GL2Adjoint.representation_map _ _).symm
    _ = GL2Adjoint.representation (C2 ⊗[R] C2)
        (GeneralLinearCoordinate.productUniversalMatrix (Fin 2) R) := by
      rw [map_universalMatrixUnit_comul]
    _ = GL2Adjoint.representation (C2 ⊗[R] C2)
          (GeneralLinearCoordinate.leftUniversalMatrix (Fin 2) R) *
        GL2Adjoint.representation (C2 ⊗[R] C2)
          (GeneralLinearCoordinate.rightUniversalMatrix (Fin 2) R) :=
      map_mul (GL2Adjoint.representation (C2 ⊗[R] C2)) _ _
    _ = _ := by
      change GL2Adjoint.representation (C2 ⊗[R] C2)
          (Matrix.GeneralLinearGroup.map
            (Algebra.TensorProduct.includeLeft : C2 →ₐ[R] C2 ⊗[R] C2).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)) *
        GL2Adjoint.representation (C2 ⊗[R] C2)
          (Matrix.GeneralLinearGroup.map
            (Algebra.TensorProduct.includeRight : C2 →ₐ[R] C2 ⊗[R] C2).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)) = _
      rw [GL2Adjoint.representation_map, GL2Adjoint.representation_map]
      rfl

theorem coordinatePullback_comul :
    (Algebra.TensorProduct.map (coordinatePullback R) (coordinatePullback R)).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 3) R) =
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) R).comp
        (coordinatePullback R) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (C2 ⊗[R] C2) => M i j)
    (map_universalAdjointMatrix_comul R)
  simp only [AlgHom.comp_apply, GeneralLinearCoordinate.comulAlgHom_entry,
    map_sum, Algebra.TensorProduct.map_tmul, coordinatePullback_entry]
  calc
    (∑ x, universalAdjointMatrix R i x ⊗ₜ[R]
        universalAdjointMatrix R x j) =
        ∑ x,
          (Algebra.TensorProduct.includeLeft : C2 →ₐ[R] C2 ⊗[R] C2)
              (universalAdjointMatrix R i x) *
            (Algebra.TensorProduct.includeRight : C2 →ₐ[R] C2 ⊗[R] C2)
              (universalAdjointMatrix R x j) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = GeneralLinearCoordinate.comulAlgHom (Fin 2) R
          (universalAdjointMatrix R i j) := by
      have hSimpa := h.symm
      simp only [Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply] at hSimpa ⊢
      exact hSimpa

/-- The adjoint representation as a bialgebra morphism over any commutative
base ring. -/
noncomputable def adjointBialgHom : C3 →ₐc[R] C2 :=
  BialgHom.ofAlgHom (coordinatePullback R) (coordinatePullback_counit R)
    (coordinatePullback_comul R)

theorem coordinateMap_universalAdjointMatrix
    (S : Type u) [CommRing S] [Algebra R S] (i j : Fin 3) :
    GeneralLinearCoordinate.coordinateMap (Fin 2) R S
        (universalAdjointMatrix R i j) =
      universalAdjointMatrix S i j := by
  have hU : Matrix.GeneralLinearGroup.map
      (GeneralLinearCoordinate.coordinateMap (Fin 2) R S).toRingHom
      (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R) =
      GeneralLinearCoordinate.universalMatrixUnit (Fin 2) S := by
    apply Matrix.GeneralLinearGroup.ext
    intro a b
    rw [Matrix.GeneralLinearGroup.map_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply,
      GeneralLinearCoordinate.universalMatrixUnit_apply]
    change GeneralLinearCoordinate.coordinateMap (Fin 2) R S
      (GeneralLinearCoordinate.entry (Fin 2) R a b) = _
    rw [GeneralLinearCoordinate.coordinateMap_entry]
  have h := GL2Adjoint.representation_map
    (GeneralLinearCoordinate.coordinateMap (Fin 2) R S).toRingHom
    (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) R)
  rw [hU] at h
  have hij := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3)
      (GeneralLinearCoordinate.Coordinate (Fin 2) S) => M i j) h
  exact hij.symm

noncomputable abbrev gl2 : AffineGroupHopf R :=
  GeneralLinearCoordinate.affineGroup (Fin 2) R

noncomputable abbrev gl3 : AffineGroupHopf R :=
  GeneralLinearCoordinate.affineGroup (Fin 3) R

noncomputable def adjointHom : AffineGroupHopf.Hom (gl2 R) (gl3 R) :=
  adjointBialgHom R

/-- Scalar extension of the adjoint map, transported to the direct `GL`
coordinate models over the target ring. -/
noncomputable def transportedBaseChangeAdjoint
    (S : Type u) [CommRing S] [Algebra R S] :
    GeneralLinearCoordinate.Coordinate (Fin 3) S →ₐc[S]
      GeneralLinearCoordinate.Coordinate (Fin 2) S :=
  BialgHom.comp
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) R S).toBialgHom
    (BialgHom.comp ((adjointHom R).baseChange S)
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) R S).symm.toBialgHom)

/-- The adjoint coordinate map commutes with arbitrary scalar extension. -/
theorem transportedBaseChangeAdjoint_eq
    (S : Type u) [CommRing S] [Algebra R S] :
    transportedBaseChangeAdjoint R S = adjointBialgHom S := by
  apply BialgHom.coe_toAlgHom_injective
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  change (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) R S)
      ((adjointHom R).baseChange S
        ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 3) R S).symm
          (GeneralLinearCoordinate.entry (Fin 3) S i j))) = _
  have hentry :
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 3) R S).symm
          (GeneralLinearCoordinate.entry (Fin 3) S i j) =
        (1 : S) ⊗ₜ[R] GeneralLinearCoordinate.entry (Fin 3) R i j :=
    GeneralLinearCoordinate.coordinateBaseChangeEquiv_symm_entry
      (Fin 3) R S i j
  rw [hentry, AffineGroupHopf.Hom.baseChange_tmul,
    GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
  simp only [map_one, one_mul]
  change GeneralLinearCoordinate.coordinateMap (Fin 2) R S
      (adjointBialgHom R
        (GeneralLinearCoordinate.entry (Fin 3) R i j)) =
    adjointBialgHom S (GeneralLinearCoordinate.entry (Fin 3) S i j)
  have hR : adjointBialgHom R
      (GeneralLinearCoordinate.entry (Fin 3) R i j) =
      universalAdjointMatrix R i j := coordinatePullback_entry R i j
  have hS : adjointBialgHom S
      (GeneralLinearCoordinate.entry (Fin 3) S i j) =
      universalAdjointMatrix S i j := coordinatePullback_entry S i j
  rw [hR, hS]
  exact coordinateMap_universalAdjointMatrix R S i j

section FlatBaseChangeKernel

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]

/-- Flat scalar extension preserves the kernel ideal of an algebra map. -/
theorem ker_tensorProductMap_of_flat
    {S : Type u} [CommRing S] [Algebra k S] [Module.Flat k S]
    (f : A →ₐ[k] B) :
    RingHom.ker
        (Algebra.TensorProduct.map (AlgHom.id S S) f).toRingHom =
      Ideal.map (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A)
        (RingHom.ker f.toRingHom) := by
  ext x
  change x ∈ LinearMap.ker
      (Algebra.TensorProduct.map (AlgHom.id S S) f).toLinearMap ↔ _
  change x ∈ LinearMap.ker
      (TensorProduct.AlgebraTensorModule.lTensor S S f.toLinearMap) ↔ _
  rw [Module.Flat.ker_lTensor_eq]
  constructor
  · rintro ⟨z, hz⟩
    have hx : x ∈
        (Ideal.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A)
          (RingHom.ker f.toRingHom)).restrictScalars k := by
      erw [Ideal.map_includeRight_eq]
      refine ⟨z, ?_⟩
      simpa only [TensorProduct.AlgebraTensorModule.coe_lTensor] using! hz
    exact hx
  · intro hx
    have hx' : x ∈
        (Ideal.map
          (Algebra.TensorProduct.includeRight : A →ₐ[k] S ⊗[k] A)
          (RingHom.ker f.toRingHom)).restrictScalars k := hx
    erw [Ideal.map_includeRight_eq] at hx'
    obtain ⟨z, hz⟩ := hx'
    refine ⟨z, ?_⟩
    simpa only [TensorProduct.AlgebraTensorModule.coe_lTensor] using! hz

end FlatBaseChangeKernel

section FlatHopfKernel

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B]
variable [HopfAlgebra k A] [HopfAlgebra k B]

/-- The kernel of a bialgebra morphism is a Hopf ideal whenever both its
target and the quotient by its kernel are flat over the base. -/
noncomputable def kernelHopfIdealOfFlatQuotient
    (f : A →ₐc[k] B) [Module.Flat k B]
    [Module.Flat k (A ⧸ RingHom.ker (f : A →ₐ[k] B).toRingHom)] :
    HopfIdeal k A where
  toIdeal := RingHom.ker (f : A →ₐ[k] B).toRingHom
  comul_mem := by
    intro a ha
    apply mem_idealTensorSum_iff_map_quotient_eq_zero.mpr
    let q : A →ₐ[k] A ⧸ RingHom.ker (f : A →ₐ[k] B).toRingHom :=
      Ideal.Quotient.mkₐ k (RingHom.ker (f : A →ₐ[k] B).toRingHom)
    let e : (A ⧸ RingHom.ker (f : A →ₐ[k] B).toRingHom) →ₐ[k] B :=
      Ideal.kerLiftAlg (f : A →ₐ[k] B)
    let z := TensorProduct.map q.toLinearMap q.toLinearMap
      (Coalgebra.comul (R := k) a)
    have heq : e.toLinearMap.comp q.toLinearMap =
        f.toCoalgHom.toLinearMap := by
      ext x
      rfl
    have hz : TensorProduct.map e.toLinearMap e.toLinearMap z = 0 := by
      rw [show TensorProduct.map e.toLinearMap e.toLinearMap z =
          TensorProduct.map (e.toLinearMap.comp q.toLinearMap)
            (e.toLinearMap.comp q.toLinearMap)
            (Coalgebra.comul (R := k) a) by
        exact TensorProduct.map_map _ _ _ _ _]
      rw [heq]
      have hcm := LinearMap.congr_fun
        (CoalgHomClass.map_comp_comul (R := k) f) a
      simp only [LinearMap.comp_apply, LinearMap.coe_coe] at hcm
      change TensorProduct.map f.toCoalgHom.toLinearMap
          f.toCoalgHom.toLinearMap (Coalgebra.comul (R := k) a) =
        Coalgebra.comul (R := k) (f a) at hcm
      rw [hcm, show f a = 0 from ha]
      simp
    have hinjective : Function.Injective
        (TensorProduct.map e.toLinearMap e.toLinearMap) :=
      TensorProduct.map_injective_of_flat_flat e.toLinearMap e.toLinearMap
        (Ideal.kerLiftAlg_injective (f : A →ₐ[k] B))
        (Ideal.kerLiftAlg_injective (f : A →ₐ[k] B))
    exact hinjective (by simpa [z] using! hz)
  counit_zero := by
    intro a ha
    have hc := LinearMap.congr_fun
      (CoalgHomClass.counit_comp (R := k) f) a
    simp only [LinearMap.comp_apply, LinearMap.coe_coe] at hc
    rw [show f a = 0 from ha] at hc
    simpa using! hc.symm
  antipode_mem := by
    intro a ha
    change (f : A →ₐ[k] B) (HopfAlgebra.antipode k a) = 0
    have hS := LinearMap.congr_fun (bialgHom_comp_antipode (R := k) f) a
    simp only [LinearMap.comp_apply] at hS
    calc
      (f : A →ₐ[k] B) (HopfAlgebra.antipode k a) =
          HopfAlgebra.antipode k ((f : A →ₐ[k] B) a) := by
        simpa using! hS
      _ = 0 := by
        rw [show (f : A →ₐ[k] B) a = 0 from ha]
        exact map_zero (HopfAlgebra.antipode k)

end FlatHopfKernel

end GL2AdjointBase
end VasiuICM
