import RequestProject.Vasiu.FourGeneratorQuotientCompositeDescent
import RequestProject.Vasiu.NativeScalarPaddedBasis
import RequestProject.Vasiu.NativeCyclicKernelScalarNaturality
import RequestProject.Vasiu.NativeMultiplicationTranslationLift
import RequestProject.Vasiu.NativeMultiplicationTwoGeneratorDescent
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeDescent

/-! Actual scalar multiplication followed by the native middle-matrix
quotient descends from FOUR displayed original-source invariances. Both
required bases and both translation alignments are produced, not supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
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

def nativeScalarPaddedReducedSection (P : SchemeHomOver (𝟙 (Spec (.of R))) (G).hom) :=
  (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (b*b) P
local notation "A0" => nativeScalarPaddedReducedSection W b A
local notation "B0" => nativeScalarPaddedReducedSection W b B

include he in
theorem nativeScalarPaddedMiddle_level_bound : 2≤L := by
  exact he.trans (Nat.le_mul_of_pos_right e (Nat.mul_pos (by decide) (Nat.mul_pos (NeZero.pos d) (NeZero.pos N))))
local notation "hL" => nativeScalarPaddedMiddle_level_bound e d N he
local notation "hu0" => nativeScalarPadded_level_unit (R:=R) L b hu
local notation "hub" => nativeScalarPadded_scalar_unit (R:=R) L b hu
local notation "h0" => nativeScalarPadded_reduced_basis W L b hL hu A B hAB
local notation "J" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu0 A0 B0 h0 C
local notation "q" => cyclicMiddleMatrixCompositeHom R0 W e d N he hd hu0 A0 B0 h0 C

include hb in
theorem nativeScalarPaddedMiddle_invariant_descent {Z : Scheme}
    (f : projectiveScheme W ⟶ Z)
    (hA : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) A)).hom ≫ f = f)
    (hB : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B)).hom ≫ f = f)
    (hfirst : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (nativeCyclicHigherKernelFirst W (d*N) A))).hom ≫ f = f)
    (hsecond : ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (cyclicMiddleMatrixSourceKernel W e d N A B C))).hom ≫ f = f) :
    ∃! g : (J).family.carrier ⟶ Z,
      ((G).mulByN b ≫ (q).left) ≫ g = f := by
  have hmult := nativeMultiplication_ring_finiteEtale_surjective W b hub
  letI : Etale ((G).mulByN b) := hmult.2.1
  letI : Surjective ((G).mulByN b) := hmult.2.2
  letI : Epi ((G).mulByN b) := Flat.epi_of_flat_of_surjective _
  apply fourGeneratorQuotient_composite_descent ((G).mulByN b) (q).left
    _ _ _ _ _ _
    (fun f hA hB => nativeMultiplication_invariant_descent W b hub _ _
      (nativeScalarPadded_torsion_basis W L b hb hu A B hAB) f hA hB)
    (fun f hf hs => cyclicMiddleMatrixCompositeHom_generator_descent R0 W e d N he hd hu0 A0 B0 h0 C f hf hs)
    _ _ f hA hB hfirst hsecond
  · have hh := (G).nativeMultiplication_translation_nsmul b (nativeCyclicHigherKernelFirst W (d*N) A)
    rw [← nativeCyclicHigherKernelFirst_nsmul W (d*N) (b*b) A] at hh
    exact hh
  · have hh := (G).nativeMultiplication_translation_nsmul b (cyclicMiddleMatrixSourceKernel W e d N A B C)
    rw [← cyclicMiddleMatrixSourceKernel_nsmul W e d N (b*b) A B C] at hh
    exact hh

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddle_invariant_descent
