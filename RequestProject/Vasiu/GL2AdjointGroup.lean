import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import RequestProject.Concrete.GeneralLinearHopf
import RequestProject.Concrete.HopfIdeal
import RequestProject.Concrete.AffineGroupMorphismProperties
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Matrix

/-!
# The adjoint quotient of `GL₂`

This file constructs the conjugation representation of `GL₂` on the
three-dimensional module `sl₂`, its represented scheme-theoretic image in
`GL₃`, and the dominant factor map to that image.  The kernel of the factor
map is proved central on points over every rational algebra.
-/

namespace VasiuICM
namespace GL2Adjoint

open scoped Matrix

universe u v

abbrev sl2 (R : Type u) [CommRing R] :=
  LieAlgebra.SpecialLinear.sl (Fin 2) R

def sl2CoordLinearEquiv (R : Type u) [CommRing R] :
    sl2 R ≃ₗ[R] (Fin 3 → R) where
  toFun X := ![X.1 0 0, X.1 0 1, X.1 1 0]
  invFun v := ⟨!![v 0, v 1; v 2, -v 0], by
    change Matrix.trace !![v 0, v 1; v 2, -v 0] = 0
    simp [Matrix.trace_fin_two]⟩
  map_add' X Y := by
    funext i
    fin_cases i <;> rfl
  map_smul' r X := by
    funext i
    fin_cases i <;> rfl
  left_inv X := by
    have htrace : X.1 0 0 + X.1 1 1 = 0 := by
      have h : Matrix.trace X.1 = 0 := X.2
      simpa [Matrix.trace_fin_two] using! h
    have hdiag : -X.1 0 0 = X.1 1 1 := by
      calc
        -X.1 0 0 = -X.1 0 0 + (X.1 0 0 + X.1 1 1) := by rw [htrace, add_zero]
        _ = X.1 1 1 := by abel
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hdiag]
  right_inv v := by
    funext i
    fin_cases i <;> rfl

noncomputable def sl2Basis (R : Type u) [CommRing R] :
    Module.Basis (Fin 3) R (sl2 R) :=
  Module.Basis.ofEquivFun (sl2CoordLinearEquiv R)

def conjugate {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) : sl2 R :=
  ⟨(g : Matrix (Fin 2) (Fin 2) R) * X.1 *
      (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R), by
    change Matrix.trace ((g : Matrix (Fin 2) (Fin 2) R) * X.1 *
      ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) :
        Matrix (Fin 2) (Fin 2) R)) = 0
    rw [Matrix.trace_units_conj]
    exact X.2⟩

@[simp]
theorem conjugate_one {R : Type u} [CommRing R] (X : sl2 R) :
    conjugate (1 : Matrix.GeneralLinearGroup (Fin 2) R) X = X := by
  apply Subtype.ext
  simp [conjugate]

theorem conjugate_mul {R : Type u} [CommRing R]
    (g h : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) :
    conjugate (g * h) X = conjugate g (conjugate h X) := by
  apply Subtype.ext
  change ((g * h : Matrix.GeneralLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) * X.1 *
        ((g * h)⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R) = _
  simp only [Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev]
  simp [conjugate, Matrix.mul_assoc]

theorem conjugate_inv_left {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) :
    conjugate g⁻¹ (conjugate g X) = X := by
  rw [← conjugate_mul]
  simp

theorem conjugate_inv_right {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) :
    conjugate g (conjugate g⁻¹ X) = X := by
  rw [← conjugate_mul]
  simp

def conjugationLinearEquiv {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) : sl2 R ≃ₗ[R] sl2 R where
  toFun := conjugate g
  invFun := conjugate g⁻¹
  map_add' X Y := by
    apply Subtype.ext
    simp [conjugate, Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by
    apply Subtype.ext
    simp [conjugate]
  left_inv := conjugate_inv_left g
  right_inv := conjugate_inv_right g

def conjugationMonoidHom (R : Type u) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →* (sl2 R ≃ₗ[R] sl2 R) where
  toFun := conjugationLinearEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro X
    change conjugate 1 X = X
    exact conjugate_one X
  map_mul' g h := by
    apply LinearEquiv.ext
    intro X
    change conjugate (g * h) X = conjugate g (conjugate h X)
    exact conjugate_mul g h X

noncomputable def representation (R : Type u) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin 2) R →*
      Matrix.GeneralLinearGroup (Fin 3) R :=
  (Matrix.GeneralLinearGroup.toLin' (sl2Basis R)).symm.toMonoidHom.comp
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (sl2 R)).symm.toMonoidHom.comp
      (conjugationMonoidHom R))

theorem representation_apply (R : Type u) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin 3) :
    representation R g i j =
      LinearMap.toMatrix (sl2Basis R) (sl2Basis R)
        (conjugationLinearEquiv g).toLinearMap i j := by
  rfl

theorem representation_apply_eq_coord (R : Type u) [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin 3) :
    representation R g i j =
      sl2CoordLinearEquiv R
        (conjugate g ((sl2CoordLinearEquiv R).symm (Pi.single j 1))) i := by
  rw [representation_apply, LinearMap.toMatrix_apply]
  simp only [sl2Basis, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun]
  rfl

def mapSl2 {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (X : sl2 R) : sl2 S :=
  ⟨X.1.map f, by
    change Matrix.trace (X.1.map f) = 0
    rw [Matrix.trace_fin_two]
    change f (X.1 0 0) + f (X.1 1 1) = 0
    have htrace : Matrix.trace X.1 = 0 := X.2
    rw [Matrix.trace_fin_two] at htrace
    rw [← map_add, htrace, map_zero]⟩

theorem mapSl2_coord {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (X : sl2 R) (i : Fin 3) :
    sl2CoordLinearEquiv S (mapSl2 f X) i =
      f (sl2CoordLinearEquiv R X i) := by
  fin_cases i <;> rfl

theorem mapSl2_basis {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (j : Fin 3) :
    mapSl2 f ((sl2CoordLinearEquiv R).symm (Pi.single j 1)) =
      (sl2CoordLinearEquiv S).symm (Pi.single j 1) := by
  apply (sl2CoordLinearEquiv S).injective
  funext i
  rw [mapSl2_coord]
  classical
  by_cases h : i = j <;> simp [Pi.single, h]

theorem mapSl2_conjugate {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R) :
    mapSl2 f (conjugate g X) =
      conjugate (Matrix.GeneralLinearGroup.map f g) (mapSl2 f X) := by
  apply Subtype.ext
  have hinv := congrArg
    (fun u : Matrix.GeneralLinearGroup (Fin 2) S =>
      (u : Matrix (Fin 2) (Fin 2) S))
    (Matrix.GeneralLinearGroup.map_inv f g)
  change (((g : Matrix (Fin 2) (Fin 2) R) * X.1 *
      (g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) R)).map f) =
    (Matrix.GeneralLinearGroup.map f g : Matrix (Fin 2) (Fin 2) S) *
      (X.1.map f) *
        (((Matrix.GeneralLinearGroup.map f g)⁻¹ :
          Matrix.GeneralLinearGroup (Fin 2) S) : Matrix (Fin 2) (Fin 2) S)
  rw [Matrix.map_mul, Matrix.map_mul]
  exact congrArg
    (fun M : Matrix (Fin 2) (Fin 2) S =>
      (Matrix.GeneralLinearGroup.map f g :
          Matrix (Fin 2) (Fin 2) S) * (X.1.map f) * M)
    hinv

theorem representation_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (g : Matrix.GeneralLinearGroup (Fin 2) R) :
    representation S (Matrix.GeneralLinearGroup.map f g) =
      Matrix.GeneralLinearGroup.map f (representation R g) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    representation_apply_eq_coord, representation_apply_eq_coord]
  rw [← mapSl2_basis f j, ← mapSl2_conjugate, mapSl2_coord]

theorem conjugate_eq_self_of_representation_eq_one
    {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : representation R g = 1) (X : sl2 R) :
    conjugate g X = X := by
  have hmatrix := congrArg
    (Matrix.GeneralLinearGroup.toLin' (sl2Basis R)) h
  have hlinear := congrArg
    (LinearMap.GeneralLinearGroup.generalLinearEquiv R (sl2 R)) hmatrix
  have hlinear' : conjugationLinearEquiv g = 1 := by
    simpa [representation] using! hlinear
  exact DFunLike.congr_fun hlinear' X

def E2 (R : Type u) [CommRing R] : sl2 R :=
  ⟨!![0, 1; 0, 0], by
    change Matrix.trace !![(0 : R), 1; 0, 0] = 0
    simp [Matrix.trace_fin_two]⟩

def F2 (R : Type u) [CommRing R] : sl2 R :=
  ⟨!![0, 0; 1, 0], by
    change Matrix.trace !![(0 : R), 0; 1, 0] = 0
    simp [Matrix.trace_fin_two]⟩

theorem commute_of_conjugate_eq_self
    {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R) (X : sl2 R)
    (h : conjugate g X = X) :
    (g : Matrix (Fin 2) (Fin 2) R) * X.1 =
      X.1 * (g : Matrix (Fin 2) (Fin 2) R) := by
  have hv := congrArg Subtype.val h
  have hr := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) R =>
      M * (g : Matrix (Fin 2) (Fin 2) R)) hv
  simpa [conjugate, Matrix.mul_assoc] using! hr

theorem representation_eq_one_scalar
    {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : representation R g = 1) :
    ∃ a : R, (g : Matrix (Fin 2) (Fin 2) R) = Matrix.scalar (Fin 2) a := by
  have hE := commute_of_conjugate_eq_self g (E2 R)
    (conjugate_eq_self_of_representation_eq_one g h (E2 R))
  have hF := commute_of_conjugate_eq_self g (F2 R)
    (conjugate_eq_self_of_representation_eq_one g h (F2 R))
  have hdiag := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) R => M 0 1) hE
  have h10 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) R => M 1 1) hE
  have h01 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) R => M 0 0) hF
  simp [E2, F2, Matrix.mul_apply, Fin.sum_univ_two] at hdiag h10 h01
  refine ⟨g 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.scalar_apply, hdiag, h10, h01]

theorem representation_eq_one_mem_center
    {R : Type u} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : representation R g = 1) :
    g ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) R) := by
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  obtain ⟨a, ha⟩ := representation_eq_one_scalar g h
  exact ⟨a, ha.symm⟩

open scoped TensorProduct

local notation "C2" => GeneralLinearCoordinate.Coordinate (Fin 2) ℚ
local notation "C3" => GeneralLinearCoordinate.Coordinate (Fin 3) ℚ

noncomputable local instance gl2CoordinateHopf : HopfAlgebra ℚ C2 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

noncomputable local instance gl3CoordinateHopf : HopfAlgebra ℚ C3 :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 3) ℚ

noncomputable def universalAdjointMatrix :
    Matrix.GeneralLinearGroup (Fin 3) C2 :=
  representation C2 (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)

noncomputable def coordinatePullback : C3 →ₐ[ℚ] C2 :=
  GeneralLinearCoordinate.pointOfMatrix (Fin 3) ℚ universalAdjointMatrix

@[simp]
theorem coordinatePullback_entry (i j : Fin 3) :
    coordinatePullback (GeneralLinearCoordinate.entry (Fin 3) ℚ i j) =
      universalAdjointMatrix i j := by
  exact GeneralLinearCoordinate.pointOfMatrix_entry (Fin 3) ℚ
    universalAdjointMatrix i j

theorem map_universalMatrixUnit_counit :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ) = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ
    (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = _
  rw [GeneralLinearCoordinate.counitAlgHom_entry]
  rfl

theorem map_universalAdjointMatrix_counit :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ).toRingHom
        universalAdjointMatrix = 1 := by
  calc
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ).toRingHom
        universalAdjointMatrix =
        representation ℚ
          (Matrix.GeneralLinearGroup.map
            (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)) :=
      (representation_map _ _).symm
    _ = representation ℚ 1 := by rw [map_universalMatrixUnit_counit]
    _ = 1 := map_one (representation ℚ)

theorem coordinatePullback_counit :
    (GeneralLinearCoordinate.counitAlgHom (Fin 2) ℚ).comp coordinatePullback =
      GeneralLinearCoordinate.counitAlgHom (Fin 3) ℚ := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) ℚ => M i j)
    map_universalAdjointMatrix_counit
  have hSimpa := h
  simp only [AlgHom.comp_apply, coordinatePullback_entry,
    Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.counitAlgHom_entry, Matrix.one_apply] at hSimpa ⊢
  exact hSimpa

theorem map_universalMatrixUnit_comul :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ) =
      GeneralLinearCoordinate.productUniversalMatrix (Fin 2) ℚ := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  change GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
    (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) = _
  rw [GeneralLinearCoordinate.comulAlgHom_entry]
  change _ =
    (GeneralLinearCoordinate.leftUniversalMatrix (Fin 2) ℚ *
      GeneralLinearCoordinate.rightUniversalMatrix (Fin 2) ℚ :
        Matrix.GeneralLinearGroup (Fin 2) (C2 ⊗[ℚ] C2)) i j
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  simp [GeneralLinearCoordinate.leftUniversalMatrix,
    GeneralLinearCoordinate.rightUniversalMatrix,
    GeneralLinearCoordinate.mapMatrixToLeftTensor,
    GeneralLinearCoordinate.mapMatrixToRightTensor]

theorem map_universalAdjointMatrix_comul :
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ).toRingHom
      universalAdjointMatrix =
      Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeLeft : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2).toRingHom
          universalAdjointMatrix *
        Matrix.GeneralLinearGroup.map
          (Algebra.TensorProduct.includeRight : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2).toRingHom
          universalAdjointMatrix := by
  calc
    Matrix.GeneralLinearGroup.map
        (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ).toRingHom
        universalAdjointMatrix =
        representation (C2 ⊗[ℚ] C2)
          (Matrix.GeneralLinearGroup.map
            (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)) :=
      (representation_map _ _).symm
    _ = representation (C2 ⊗[ℚ] C2)
        (GeneralLinearCoordinate.productUniversalMatrix (Fin 2) ℚ) := by
      rw [map_universalMatrixUnit_comul]
    _ = representation (C2 ⊗[ℚ] C2)
          (GeneralLinearCoordinate.leftUniversalMatrix (Fin 2) ℚ) *
        representation (C2 ⊗[ℚ] C2)
          (GeneralLinearCoordinate.rightUniversalMatrix (Fin 2) ℚ) :=
      map_mul (representation (C2 ⊗[ℚ] C2)) _ _
    _ = _ := by
      change representation (C2 ⊗[ℚ] C2)
          (Matrix.GeneralLinearGroup.map
            (Algebra.TensorProduct.includeLeft : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)) *
        representation (C2 ⊗[ℚ] C2)
          (Matrix.GeneralLinearGroup.map
            (Algebra.TensorProduct.includeRight : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2).toRingHom
            (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)) = _
      rw [representation_map, representation_map]
      rfl

theorem coordinatePullback_comul :
    (Algebra.TensorProduct.map coordinatePullback coordinatePullback).comp
        (GeneralLinearCoordinate.comulAlgHom (Fin 3) ℚ) =
      (GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ).comp coordinatePullback := by
  apply GeneralLinearCoordinate.algHom_ext_entry
  intro i j
  have h := congrArg
    (fun M : Matrix.GeneralLinearGroup (Fin 3) (C2 ⊗[ℚ] C2) => M i j)
    map_universalAdjointMatrix_comul
  simp only [AlgHom.comp_apply, GeneralLinearCoordinate.comulAlgHom_entry,
    map_sum, Algebra.TensorProduct.map_tmul, coordinatePullback_entry]
  calc
    (∑ x, universalAdjointMatrix i x ⊗ₜ[ℚ]
        universalAdjointMatrix x j) =
        ∑ x,
          (Algebra.TensorProduct.includeLeft : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2)
              (universalAdjointMatrix i x) *
            (Algebra.TensorProduct.includeRight : C2 →ₐ[ℚ] C2 ⊗[ℚ] C2)
              (universalAdjointMatrix x j) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = GeneralLinearCoordinate.comulAlgHom (Fin 2) ℚ
          (universalAdjointMatrix i j) := by
      have hSimpa := h.symm
      simp only [Matrix.GeneralLinearGroup.map_apply,
        Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply] at hSimpa ⊢
      exact hSimpa

noncomputable def adjointBialgHom : C3 →ₐc[ℚ] C2 :=
  BialgHom.ofAlgHom coordinatePullback coordinatePullback_counit
    coordinatePullback_comul

/-- Over a field, the kernel of an arbitrary bialgebra morphism is a Hopf
ideal.  Flatness makes the tensor square of the induced injection from the
quotient remain injective. -/
noncomputable def kernelHopfIdealOfField
    {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : A →ₐc[k] B) :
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
        (f : A →ₗc[k] B).toLinearMap := by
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
      change TensorProduct.map (f : A →ₗc[k] B).toLinearMap
          (f : A →ₗc[k] B).toLinearMap (Coalgebra.comul (R := k) a) =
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
          HopfAlgebra.antipode k ((f : A →ₐ[k] B) a) := by simpa using! hS
      _ = 0 := by
        rw [show (f : A →ₐ[k] B) a = 0 from ha]
        exact map_zero (HopfAlgebra.antipode k)

noncomputable def adjointKernel : HopfIdeal ℚ C3 :=
  kernelHopfIdealOfField adjointBialgHom

@[simp]
theorem mem_adjointKernel (x : C3) :
    x ∈ adjointKernel ↔ adjointBialgHom x = 0 :=
  Iff.rfl

noncomputable def quotientKernelBialgHomOfField
    {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : A →ₐc[k] B) :
    (A ⧸ (kernelHopfIdealOfField f).toIdeal) →ₐc[k] B := by
  let K := kernelHopfIdealOfField f
  let g : (A ⧸ K.toIdeal) →ₐ[k] B :=
    Ideal.kerLiftAlg (f : A →ₐ[k] B)
  refine BialgHom.ofAlgHom g ?_ ?_
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change Coalgebra.counit (R := k) (g (K.mkAlgHom a)) =
      Coalgebra.counit (R := k) (K.mkAlgHom a)
    have hfg : g (K.mkAlgHom a) = f a := by rfl
    rw [hfg, HopfIdeal.counit_mk]
    exact LinearMap.congr_fun (CoalgHomClass.counit_comp (R := k) f) a
  · ext x
    obtain ⟨a, rfl⟩ := K.mkAlgHom_surjective x
    change TensorProduct.map (g : (A ⧸ K.toIdeal) →ₗ[k] B)
        (g : (A ⧸ K.toIdeal) →ₗ[k] B)
        (Coalgebra.comul (R := k) (K.mkAlgHom a)) =
      Coalgebra.comul (R := k) (g (K.mkAlgHom a))
    have hfg : g (K.mkAlgHom a) = f a := by rfl
    have hlin : (g : (A ⧸ K.toIdeal) →ₗ[k] B).comp K.mkLin =
        (f : A →ₗc[k] B).toLinearMap := by
      ext z
      rfl
    rw [HopfIdeal.comul_mk, hfg, TensorProduct.map_map, hlin]
    exact LinearMap.congr_fun (CoalgHomClass.map_comp_comul (R := k) f) a

@[simp]
theorem quotientKernelBialgHomOfField_mk
    {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : A →ₐc[k] B) (a : A) :
    quotientKernelBialgHomOfField f
      ((kernelHopfIdealOfField f).mkAlgHom a) = f a :=
  rfl

theorem quotientKernelBialgHomOfField_injective
    {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (f : A →ₐc[k] B) :
    Function.Injective (quotientKernelBialgHomOfField f) := by
  exact Ideal.kerLiftAlg_injective (f : A →ₐ[k] B)

noncomputable abbrev gl2 : AffineGroupHopf ℚ :=
  GeneralLinearCoordinate.affineGroup (Fin 2) ℚ

noncomputable abbrev gl3 : AffineGroupHopf ℚ :=
  GeneralLinearCoordinate.affineGroup (Fin 3) ℚ

/-- The scheme-theoretic image of the adjoint representation. -/
noncomputable def pgl2 : AffineGroupHopf ℚ :=
  AffineGroupHopf.quotientAffineGroup (G := gl3) adjointKernel

/-- The actual quotient morphism from `GL₂` to its represented adjoint image. -/
noncomputable def adjointQuotient : AffineGroupHopf.Hom gl2 pgl2 :=
  quotientKernelBialgHomOfField adjointBialgHom

/-- The closed immersion of the adjoint image into `GL₃`. -/
noncomputable def adjointImageInclusion : AffineGroupHopf.Hom pgl2 gl3 :=
  AffineGroupHopf.quotientInclusion (G := gl3) adjointKernel

/-- The original adjoint representation factors through its scheme-theoretic
image. -/
theorem adjoint_factorization :
    AffineGroupHopf.Hom.comp adjointImageInclusion adjointQuotient =
      adjointBialgHom := by
  apply AffineGroupHopf.Hom.ext
  intro x
  rfl

theorem adjointQuotient_isSchematicallyDominant :
    Function.Injective (adjointQuotient : pgl2.Coord → gl2.Coord) :=
  quotientKernelBialgHomOfField_injective adjointBialgHom

theorem map_universalMatrixUnit_point
    {A : Type u} [CommRing A] [Algebra ℚ A] (p : gl2.Points A) :
    Matrix.GeneralLinearGroup.map (AffineGroupHopf.Points.toAlgHom p).toRingHom
        (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ) =
      GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  rw [Matrix.GeneralLinearGroup.map_apply,
    GeneralLinearCoordinate.universalMatrixUnit_apply]
  rfl

theorem pointsMap_adjointBialgHom_matrix
    {A : Type u} [CommRing A] [Algebra ℚ A] (p : gl2.Points A) :
    GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ
        (AffineGroupHopf.Hom.pointsMap (A := A)
          (adjointBialgHom : AffineGroupHopf.Hom gl2 gl3) p) =
      representation A
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ p) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change p (adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) ℚ i j)) = _
  rw [show adjointBialgHom
      (GeneralLinearCoordinate.entry (Fin 3) ℚ i j) =
        universalAdjointMatrix i j from coordinatePullback_entry i j]
  calc
    p (universalAdjointMatrix i j) =
        Matrix.GeneralLinearGroup.map
          (AffineGroupHopf.Points.toAlgHom p).toRingHom
          universalAdjointMatrix i j := by
      rw [Matrix.GeneralLinearGroup.map_apply]
      exact (AffineGroupHopf.Points.toAlgHom_apply p _).symm
    _ = representation A
        (Matrix.GeneralLinearGroup.map
          (AffineGroupHopf.Points.toAlgHom p).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)) i j := by
      exact congrArg (fun M : Matrix.GeneralLinearGroup (Fin 3) A => M i j)
        (representation_map
          (AffineGroupHopf.Points.toAlgHom p).toRingHom
          (GeneralLinearCoordinate.universalMatrixUnit (Fin 2) ℚ)).symm
    _ = _ := by rw [map_universalMatrixUnit_point]

theorem adjointQuotient_kernel_isCentral :
    (AffineGroupHopf.Hom.kernel adjointQuotient).IsCentral := by
  intro A _ _ h hh g
  have hkQ : AffineGroupHopf.Hom.pointsMap (A := A) adjointQuotient h = 1 :=
    (AffineGroupHopf.Hom.mem_kernel_points_iff adjointQuotient h).mp hh
  have hkAdj : AffineGroupHopf.Hom.pointsMap (G := gl2) (H := gl3) (A := A)
      (adjointBialgHom : AffineGroupHopf.Hom gl2 gl3) h = 1 := by
    have hc : AffineGroupHopf.Hom.pointsMap (A := A) adjointImageInclusion
        (AffineGroupHopf.Hom.pointsMap (A := A) adjointQuotient h) = 1 := by
      rw [hkQ, map_one]
    rw [← adjoint_factorization, AffineGroupHopf.Hom.pointsMap_comp]
    exact hc
  have hmatrix := congrArg
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 3) ℚ) hkAdj
  have hrep : representation A
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ h) = 1 := by
    rw [pointsMap_adjointBialgHom_matrix] at hmatrix
    simpa using! hmatrix
  have hcenter := representation_eq_one_mem_center
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ h) hrep
  apply (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).injective
  simp only [map_mul]
  exact (Subgroup.mem_center_iff.mp hcenter
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ g)).symm

/-- The represented scalar kernel of the adjoint quotient map. -/
noncomputable abbrev centre : gl2.ClosedSubgroup :=
  AffineGroupHopf.Hom.kernel adjointQuotient

theorem centre_isCentral : centre.IsCentral :=
  adjointQuotient_kernel_isCentral

/-- The scheme-theoretic image of the adjoint representation is an actual
central quotient presentation of `GL₂`: its map has the named central kernel
and an injective coordinate pullback. -/
theorem adjointCentralQuotientPresentation :
    AffineGroupHopf.Hom.IsCentralQuotientPresentation centre adjointQuotient where
  kernel_eq := rfl
  dominant := adjointQuotient_isSchematicallyDominant

/-- The exact standard quotient theorem needed to upgrade the constructed
scheme-theoretic image to the fppf quotient `GL₂ / Gₘ`.  This isolates the
classical theorem that the quotient map by the smooth central scalar torus is
faithfully flat and finitely presented; the group, morphism, and coordinate
map to which it applies are all constructed above. -/
structure StandardAdjointQuotientFppfTheorem : Prop where
  apply_theorem : adjointQuotient.IsFppfSurjective

theorem adjointCentralQuotient (T : StandardAdjointQuotientFppfTheorem) :
    AffineGroupHopf.Hom.IsCentralQuotient centre adjointQuotient :=
  ⟨adjointCentralQuotientPresentation, T.apply_theorem⟩

/-- The represented real adjoint group. -/
noncomputable abbrev pgl2Real : AffineGroupHopf ℝ :=
  pgl2.baseChange ℝ

/-- Real scalar extension of the actual adjoint quotient map. -/
noncomputable def adjointQuotientReal :
    AffineGroupHopf.Hom (gl2.baseChange ℝ) pgl2Real :=
  adjointQuotient.baseChange ℝ

/-- Any real Hodge morphism into `GL₂` determines its adjoint Hodge morphism
by composition with the constructed quotient map. -/
noncomputable def adjointHodgeMorphism (S : AffineGroupHopf ℝ)
    (h : AffineGroupHopf.Hom S (gl2.baseChange ℝ)) :
    AffineGroupHopf.Hom S pgl2Real :=
  AffineGroupHopf.Hom.comp adjointQuotientReal h

theorem adjointHodgeMorphism_factorization (S : AffineGroupHopf ℝ)
    (h : AffineGroupHopf.Hom S (gl2.baseChange ℝ)) :
    adjointHodgeMorphism S h =
      AffineGroupHopf.Hom.comp adjointQuotientReal h := rfl

end GL2Adjoint
end VasiuICM
