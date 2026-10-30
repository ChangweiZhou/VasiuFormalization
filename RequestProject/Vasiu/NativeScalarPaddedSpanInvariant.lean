import RequestProject.Vasiu.NativeScalarPaddedIndexReadbacks
import RequestProject.Vasiu.NativeScalarPaddedMiddleGeometry
import RequestProject.Vasiu.ScalarPaddedCoefficientLiftIndependence
import RequestProject.Vasiu.NativeTranslationIndexInvariantSubgroup

/-! Actual finite coefficient-span membership supplies translation
invariance of the scalar-padded native quotient on all test schemes. -/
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

theorem nativeScalarPadded_translation_of_mem_span {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hfirst : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (nativeCyclicHigherKernelFirst W (d*N) A))).hom ≫ f = f)
    (htorB : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B)).hom ≫ f = f)
    (hsecond : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (cyclicMiddleMatrixSourceKernel W e d N A B C))).hom ≫ f = f)
    (z : ZMod M × ZMod M) (hz : z ∈ K) :
    (GrpObj.mulRight (F (Multiplicative.ofAdd z))).hom.left ≫ f = f := by
  let H := (G).nativeTranslationIndexInvariantSubgroup f F
  have h1 : (((b*3*N:ℕ):ZMod M)*d,0) ∈ H := by
    change (GrpObj.mulRight (F (Multiplicative.ofAdd _))).hom.left ≫ f = f
    rw [nativeScalarPaddedSourceIndexHom_span_first]
    exact hfirst
  have h2 : (0,((b*3*N:ℕ):ZMod M)*e*d) ∈ H := by
    change (GrpObj.mulRight (F (Multiplicative.ofAdd _))).hom.left ≫ f = f
    rw [nativeScalarPaddedSourceIndexHom_span_second]
    exact htorB
  have h3 : (((b*3*N:ℕ):ZMod M)*(((C.val 0 0).val:ℤ):ZMod M),
      ((b*3*N:ℕ):ZMod M)*e*(((C.val 1 0).val:ℤ):ZMod M)) ∈ H := by
    change (GrpObj.mulRight (F (Multiplicative.ofAdd _))).hom.left ≫ f = f
    rw [nativeScalarPaddedSourceIndexHom_span_third]
    exact hsecond
  have hle : K ≤ H := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
  exact hle hz

include hb in
theorem nativeScalarPaddedMiddleHom_span_invariant (z : ZMod M × ZMod M) (hz : z ∈ K) :
    (GrpObj.mulRight (F (Multiplicative.ofAdd z))).hom.left ≫ (Q).left = (Q).left :=
  nativeScalarPadded_translation_of_mem_span W e d N b he A B hAB C (Q).left
    (nativeScalarPaddedMiddleHom_first_invariant R0 W e d N b he hd hu A B hAB C)
    (nativeScalarPaddedMiddleHom_torsion_invariants R0 W e d N b he hd hb hu A B hAB C).2
    (nativeScalarPaddedMiddleHom_second_invariant R0 W e d N b he hd hu A B hAB C) z hz

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPadded_translation_of_mem_span
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddleHom_span_invariant
