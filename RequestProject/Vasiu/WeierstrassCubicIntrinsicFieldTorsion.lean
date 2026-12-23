import RequestProject.Vasiu.WeierstrassCubicFieldPointAddition
import RequestProject.Vasiu.WeierstrassCubicFieldPointClassification
import RequestProject.Crystalline.DrinfeldSectionArithmetic
import RequestProject.External.FLT.DivisionPolynomialTorsion.TorsionCardinality

/-! # Field-valued points of the literal intrinsic torsion kernel

The original projective point equivalence and actual addition law identify
the kernel's field-valued sections with the existing affine point torsion.
The accepted all-n cardinality theorem is then reused, including even levels.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.WeierstrassCubic

variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
local notation "S" => Spec (CommRingCat.of F)
local notation "G" => projectiveCommGroupScheme W

theorem affinePointToSection_nsmul (n : ℕ) (P : W.toAffine.Point) :
    (G).toAnthropicRelativeGroupLaw.nsmul (𝟙 S) n (affinePointToSection W P) =
      affinePointToSection W (n • P) := by
  induction n with
  | zero =>
    simpa only [RelativeGroupLaw.nsmul_zero, zero_nsmul] using!
      (affinePointToSection_zero_eq W).symm
  | succ n ih =>
    rw [RelativeGroupLaw.nsmul_succ, ih, affinePointToSection_add, succ_nsmul]

theorem affinePointToSection_mulByN (n : ℕ) (P : W.toAffine.Point) :
    (affinePointToSection W P).1 ≫ (G).mulByN n =
      (affinePointToSection W (n • P)).1 := by
  have h := congrArg (fun p : Over.mk (𝟙 S) ⟶ (G).overObj => p.left)
    ((G).toAnthropicRelativeGroupLaw_nsmul (𝟙 S) n (affinePointToSection W P))
  try dsimp only at h
  rw [(G).section_pow_left] at h
  exact h.symm.trans (congrArg Subtype.val (affinePointToSection_nsmul W n P))

/-- An affine n-torsion point gives a section of the literal `[n]`-kernel. -/
def affineTorsionToKernelSection (n : ℕ) (P : {P : W.toAffine.Point // n • P = 0}) :
    SchemeHomOver (𝟙 S) ((G).torsion n).hom :=
  ⟨pullback.lift (affinePointToSection W P.1).1 (𝟙 S) (by
    rw [affinePointToSection_mulByN, P.2, affinePointToSection_zero]
    exact (Category.id_comp _).symm), pullback.lift_snd _ _ _⟩

@[reassoc] theorem affineTorsionToKernelSection_incl (n : ℕ)
    (P : {P : W.toAffine.Point // n • P = 0}) :
    (affineTorsionToKernelSection W n P).1 ≫ (G).torsionIncl n =
      (affinePointToSection W P.1).1 := pullback.lift_fst _ _ _

theorem affineTorsionToKernelSection_bijective (n : ℕ) :
    Function.Bijective (affineTorsionToKernelSection W n) := by
  constructor
  · intro P Q h
    apply Subtype.ext
    apply affinePointToSection_injective W
    apply Subtype.ext
    have h' := congrArg (fun p => p.1 ≫ (G).torsionIncl n) h
    simpa only [affineTorsionToKernelSection_incl] using! h'
  · intro q
    let p : SchemeHomOver (𝟙 S) (G).hom :=
      ⟨q.1 ≫ (G).torsionIncl n, by
        rw [Category.assoc, (G).torsionIncl_comp_hom]
        exact q.2⟩
    obtain ⟨P, hP⟩ := affinePointToSection_surjective W p
    have hp : (affinePointToSection W P).1 = q.1 ≫ (G).torsionIncl n :=
      congrArg Subtype.val hP
    have hn : n • P = 0 := by
      apply affinePointToSection_injective W
      apply Subtype.ext
      rw [← affinePointToSection_mulByN, hp, Category.assoc,
        (G).torsionIncl_comp_mulByN, ← Category.assoc]
      change (q.1 ≫ ((G).torsion n).hom) ≫ (G).one = _
      rw [q.2, Category.id_comp]
      rfl
    refine ⟨⟨P, hn⟩, ?_⟩
    apply Subtype.ext
    apply pullback.hom_ext
    · exact (affineTorsionToKernelSection_incl W n ⟨P, hn⟩).trans hp
    · exact (pullback.lift_snd _ _ _).trans q.2.symm

/-- Equivalence on the original intrinsic kernel, proved from its pullback. -/
def intrinsicFieldTorsionSectionEquiv (n : ℕ) :
    {P : W.toAffine.Point // n • P = 0} ≃ SchemeHomOver (𝟙 S) ((G).torsion n).hom :=
  Equiv.ofBijective _ (affineTorsionToKernelSection_bijective W n)

/-- Every invertible level has n² geometric sections of the literal intrinsic kernel.
This counts field-valued sections; a global rank or basis statement is separate. -/
theorem intrinsicFieldTorsionSection_card [IsAlgClosed F] (n : ℕ) (hn : (n : F) ≠ 0) :
    Nat.card (SchemeHomOver (𝟙 S) ((G).torsion n).hom) = n ^ 2 := by
  rw [← Nat.card_congr (intrinsicFieldTorsionSectionEquiv W n)]
  have hc := VasiuFLT.DivisionPolynomialTorsion.card_torsion_of_isAlgClosed
    (F := F) (K := F) W hn
  have hc' : Nat.card (Submodule.torsionBy ℤ W.toAffine.Point (n : ℤ)) = n ^ 2 := by
    simpa only [WeierstrassCurve.baseChange, Algebra.algebraMap_self,
      WeierstrassCurve.map_id] using hc
  rw [← hc']
  exact Nat.card_congr (Equiv.subtypeEquivRight fun P => by
    change n • P = 0 ↔ P ∈ Submodule.torsionBy ℤ W.toAffine.Point (n : ℤ)
    rw [Submodule.mem_torsionBy_iff, natCast_zsmul])

end VasiuICM.WeierstrassCubic
