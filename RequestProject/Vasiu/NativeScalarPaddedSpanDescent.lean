import RequestProject.Vasiu.NativeScalarPaddedSpanInvariant

/-! The actual padded quotient has unique arbitrary-target descent from
invariance under its entire produced finite coefficient subgroup. -/
noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N b : ℕ) [NeZero e] [NeZero d] [NeZero N] [NeZero b]
variable (he : 2≤e) (hd : 2≤d) (hb : 2≤b)
local notation "L" => e*(3*(d*N))
variable (hu : IsUnit ((e*(3*(d*N))*(b*b) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (hAB : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))*(b*b)) (𝟙 _) A B)
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "G" => projectiveCommGroupScheme W
local notation "A0" => nativeScalarPaddedReducedSection W b A
local notation "B0" => nativeScalarPaddedReducedSection W b B
local notation "hL" => nativeScalarPaddedMiddle_level_bound e d N he
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) L b hu
local notation "hub" => nativeScalarPadded_scalar_unit (R:=R) L b hu
local notation "h0" => nativeScalarPadded_reduced_basis W L b hL hu A B hAB
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0 A0 B0 h0 C
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu0 A0 B0 h0 C


local notation "M" => e*(3*(d*N))*(b*b)
local notation "F" => nativeScalarPaddedSourceIndexHom W e d N b he A B hAB
local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C
local notation "K" => scalarPaddedCoefficientSpan (e*(3*(d*N))*(b*b)) e d (b*3*N) (ZMod.val (Units.val C 0 0)) (ZMod.val (Units.val C 1 0))


include hb in
theorem nativeScalarPaddedMiddle_span_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hInv : ∀ z : ZMod M × ZMod M, z ∈ K →
      (GrpObj.mulRight (F (Multiplicative.ofAdd z))).hom.left ≫ f = f) :
    ∃! g : (J).family.carrier ⟶ Z, (Q).left ≫ g = f := by
  change ∃! g : (J).family.carrier ⟶ Z, ((G).mulByN b ≫ (q).left) ≫ g = f
  apply nativeScalarPaddedMiddle_invariant_descent R0 W e d N b he hd hb hu A B hAB C f
  · have hz : (((L*b:ℕ):ZMod M),(0:ZMod M)) ∈ K := by
      have heq : (((L*b:ℕ):ZMod M),(0:ZMod M)) = (((b*3*N:ℕ):ZMod M)*e*d,0) := by
        ext <;> simp only [Nat.cast_mul] <;> ring
      rw [heq]
      exact scalarPaddedCoefficientSpan_extra_first_mem M e d (b*3*N) _ _
    have hv := hInv _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶ (G).overObj =>
      (GrpObj.mulRight a).hom.left ≫ f)
      (nativeScalarPaddedSourceIndexHom_torsion_first W e d N b he A B hAB)
    exact heq.symm.trans hv
  · have hz : ((0:ZMod M),((L*b:ℕ):ZMod M)) ∈ K := by
      have heq : ((0:ZMod M),((L*b:ℕ):ZMod M)) = (0,((b*3*N:ℕ):ZMod M)*e*d) := by
        ext <;> simp only [Nat.cast_mul] <;> ring
      rw [heq]
      exact AddSubgroup.subset_closure (by simp)
    have hv := hInv _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶ (G).overObj =>
      (GrpObj.mulRight a).hom.left ≫ f)
      (nativeScalarPaddedSourceIndexHom_torsion_second W e d N b he A B hAB)
    exact heq.symm.trans hv
  · have hz : ((((b*3*N:ℕ):ZMod M)*d),(0:ZMod M)) ∈ K := AddSubgroup.subset_closure (by simp)
    have hv := hInv _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶ (G).overObj =>
      (GrpObj.mulRight a).hom.left ≫ f)
      (nativeScalarPaddedSourceIndexHom_span_first W e d N b he A B hAB)
    exact heq.symm.trans hv
  · have hz : (((b*3*N:ℕ):ZMod M)*(((C.val 0 0).val:ℤ):ZMod M),
        ((b*3*N:ℕ):ZMod M)*e*(((C.val 1 0).val:ℤ):ZMod M)) ∈ K :=
      AddSubgroup.subset_closure (by simp)
    have hv := hInv _ hz
    have heq := congrArg (fun a : Over.mk (𝟙 (Spec (.of R))) ⟶ (G).overObj =>
      (GrpObj.mulRight a).hom.left ≫ f)
      (nativeScalarPaddedSourceIndexHom_span_third W e d N b he A B hAB C)
    exact heq.symm.trans hv

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddle_span_descent
