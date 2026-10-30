import RequestProject.Vasiu.NativeScalarPaddedMiddleDescent
import RequestProject.Vasiu.NativeMultiplicationKernelInvariant
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeInvariants
import RequestProject.Vasiu.NativeCyclicMiddleMatrixCompositeGeometry

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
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


def nativeScalarPaddedMiddleHom : (G).overObj ⟶ (J).family.toCommGroupSchemeOver.overObj :=
  (G).mulByNOver b ≫ q

instance nativeScalarPaddedMiddleHom_isMonHom :
    IsMonHom (nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C) := by
  unfold nativeScalarPaddedMiddleHom
  infer_instance

local notation "Q" => nativeScalarPaddedMiddleHom R0 W e d N b he hd hu A B hAB C

theorem nativeScalarPaddedMiddleHom_left : (Q).left = (G).mulByN b ≫ (q).left := rfl

theorem nativeScalarPaddedMiddleHom_finiteEtale_surjective :
    IsFinite (Q).left ∧ Etale (Q).left ∧ Surjective (Q).left := by
  have hm := nativeMultiplication_ring_finiteEtale_surjective W b hub
  have hq := cyclicMiddleMatrixCompositeHom_finiteEtale_surjective R0 W e d N he hd hu0 A0 B0 h0 C
  letI : IsFinite ((G).mulByN b) := hm.1
  letI : Etale ((G).mulByN b) := hm.2.1
  letI : Surjective ((G).mulByN b) := hm.2.2
  letI : IsFinite (q).left := hq.1
  letI : Etale (q).left := hq.2.1
  letI : Surjective (q).left := hq.2.2
  rw [nativeScalarPaddedMiddleHom_left]
  exact ⟨inferInstance,inferInstance,inferInstance⟩

include hb in
theorem nativeScalarPaddedMiddleHom_torsion_invariants :
    (((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) A)).hom ≫ (Q).left = (Q).left) ∧
    (((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (L*b) B)).hom ≫ (Q).left = (Q).left) := by
  letI : IsProper (structureMorphism W) := structureMorphism_isProper W
  letI : IsSeparated (G).hom := inferInstanceAs (IsSeparated (structureMorphism W))
  have ht := (nativeScalarPadded_torsion_basis W L b hb hu A B hAB).generators_pow_eq_one (G) (𝟙 _) hb
  constructor
  · rw [nativeScalarPaddedMiddleHom_left,← Category.assoc,
      (G).nativeMultiplication_translation_of_pow_eq_one b _ ht.1]
  · rw [nativeScalarPaddedMiddleHom_left,← Category.assoc,
      (G).nativeMultiplication_translation_of_pow_eq_one b _ ht.2]

theorem nativeScalarPaddedMiddleHom_first_invariant :
    ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (nativeCyclicHigherKernelFirst W (d*N) A))).hom ≫ (Q).left = (Q).left := by
  rw [nativeScalarPaddedMiddleHom_left,← Category.assoc,
    (G).nativeMultiplication_translation_nsmul,Category.assoc,
    ← nativeCyclicHigherKernelFirst_nsmul]
  exact congrArg (fun f => (G).mulByN b ≫ f)
    (cyclicMiddleMatrixCompositeHom_first_invariant R0 W e d N he hd hu0 A0 B0 h0 C)

theorem nativeScalarPaddedMiddleHom_second_invariant :
    ((G).sectionTranslationIso ((G).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) b
      (cyclicMiddleMatrixSourceKernel W e d N A B C))).hom ≫ (Q).left = (Q).left := by
  rw [nativeScalarPaddedMiddleHom_left,← Category.assoc,
    (G).nativeMultiplication_translation_nsmul,Category.assoc,
    ← cyclicMiddleMatrixSourceKernel_nsmul]
  exact congrArg (fun f => (G).mulByN b ≫ f)
    (cyclicMiddleMatrixCompositeHom_second_invariant R0 W e d N he hd hu0 A0 B0 h0 C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddleHom_finiteEtale_surjective
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddleHom_torsion_invariants
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddleHom_first_invariant
#print axioms VasiuICM.WeierstrassCubic.nativeScalarPaddedMiddleHom_second_invariant
