import RequestProject.Vasiu.NativeCyclicMiddleMatrixEqualProductInput
import RequestProject.Vasiu.NativeCyclicMiddleMatrixSpanInvariant

/-! Varying factorization: BOTH original source generators are tested against
the transported explicit coefficient span. The second unit and basis are
produced from equality of total products, not supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d e' d' N : ℕ) [NeZero e] [NeZero d] [NeZero e'] [NeZero d'] [NeZero N]
variable (he : 2 ≤ e) (hd : 2 ≤ d) (he' : 2 ≤ e') (hd' : 2 ≤ d')
variable (h : e*d = e'*d') (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
variable (C' : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d'*N))))
local notation "hu2" => cyclicMiddleMatrix_equalProduct_unit
  (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (hu:=hu)
local notation "hb2" => cyclicMiddleMatrix_equalProduct_basis
  (W:=W) (e:=e) (d:=d) (e':=e') (d':=d') (N:=N) (h:=h) (A:=A) (B:=B) (hb:=hb)
local notation "q2" => cyclicMiddleMatrixCompositeHom R0 W e' d' N he' hd' hu2 A B hb2 C'

include hu hd in
theorem cyclicMiddleMatrixVaryingSpan_generator_invariant
    (hspan : (middleMatrixKernelCoefficientSpan e d N C.val).map
      (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm) ≤
        middleMatrixKernelCoefficientSpan e' d' N C'.val)
    (z : ZMod (e*(3*(d*N))) × ZMod (e*(3*(d*N))))
    (hz : z ∈ middleMatrixKernelCoefficientSpan e d N C.val) :
    (GrpObj.mulRight (cyclicMiddleMatrixSourceIndexHom W e d N he hu A B hb
      (Multiplicative.ofAdd z))).hom.left ≫ (q2).left = (q2).left := by
  have hz2 : equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm z ∈
      middleMatrixKernelCoefficientSpan e' d' N C'.val :=
    hspan ⟨z, hz, rfl⟩
  have hv := cyclicMiddleMatrixCompositeHom_coefficientSpan_invariant
    R0 W e' d' N he' hd' hu2 A B hb2 C' _ hz2
  have heq := cyclicMiddleMatrixSourceIndexHom_equalProduct
    W e' d' e d N he' he h.symm hu2 A B hb2 hu hb z
  have hval := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶
      (projectiveCommGroupScheme W).overObj =>
      (GrpObj.mulRight a).hom.left ≫ (q2).left) heq
  exact hval.symm.trans hv

 theorem cyclicMiddleMatrixVaryingSpan_factor
    (hspan : (middleMatrixKernelCoefficientSpan e d N C.val).map
      (equalModulusCoefficientMap (cyclicMiddleMatrix_level_eq h).symm) ≤
        middleMatrixKernelCoefficientSpan e' d' N C'.val) :
    ∃! f : (cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C).family.carrier ⟶
      (cyclicMiddleMatrixSecondFamily R0 W e' d' N he' hd' hu2 A B hb2 C').family.carrier,
      (cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu A B hb C).left ≫ f = (q2).left := by
  apply cyclicMiddleMatrixCompositeHom_generator_descent R0 W e d N he hd hu A B hb C
  · have hz : middleCyclicCoefficientFirst e (3*(d*N)) ∈
        middleMatrixKernelCoefficientSpan e d N C.val :=
      AddSubgroup.subset_closure (Set.mem_insert _ _)
    have hv := cyclicMiddleMatrixVaryingSpan_generator_invariant
      R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶
        (projectiveCommGroupScheme W).overObj =>
        (GrpObj.mulRight a).hom.left ≫ (q2).left)
      (cyclicMiddleMatrixSourceIndexHom_first W e d N he hu A B hb)
    exact heq.symm.trans hv
  · have hz : middleCyclicCoefficientSecond e (3*(d*N)) (3*N)
        (C.val 0 0).val (C.val 1 0).val ∈ middleMatrixKernelCoefficientSpan e d N C.val :=
      AddSubgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hv := cyclicMiddleMatrixVaryingSpan_generator_invariant
      R0 W e d e' d' N he hd he' hd' h hu A B hb C C' hspan _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶
        (projectiveCommGroupScheme W).overObj =>
        (GrpObj.mulRight a).hom.left ≫ (q2).left)
      (cyclicMiddleMatrixSourceIndexHom_second W e d N he hu A B hb C)
    exact heq.symm.trans hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpan_generator_invariant
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixVaryingSpan_factor
