import RequestProject.Vasiu.StandardModularIntrinsicLevelThreeEmbedding
import RequestProject.Vasiu.StandardModularIntrinsicLevelThreeSections
import RequestProject.Vasiu.ConstantFiniteGroupSchemeOperations
import RequestProject.Crystalline.TorsionSchemeInclusion

/-! # The intrinsic level-three basis respects the actual constant group law

The existing coefficient-ring addition table proves the multiplication
identity on the finite split cover of the relative square. The domain law
is the Spec of the previously constructed constant Hopf comultiplication.
-/
noncomputable section
namespace VasiuICM.StandardModularFineLevelThreeScheme
open AlgebraicGeometry CategoryTheory Limits WeierstrassCubic
open FiniteSplitSchemeComparison ConstantFiniteGroupSchemeOperations
open MonoidalCategory
open scoped MonObj

local instance : universalCurve.IsElliptic := universalCurve_isElliptic
local notation "A₃" => CoordinateRing
local notation "G₃" => ZMod 3 × ZMod 3
local notation "K₃" => projectiveTorsionScheme universalCurve 3

def intrinsicLevelKernelSection (g : G₃) : Spec (CommRingCat.of A₃) ⟶ (K₃).carrier :=
  splitSection A₃ G₃ g ≫ intrinsicLevelBasisMorphism

@[reassoc] theorem intrinsicLevelKernelSection_over (g : G₃) :
    intrinsicLevelKernelSection g ≫ (K₃).hom = 𝟙 _ := by
  rw [intrinsicLevelKernelSection, Category.assoc, intrinsicLevelBasisMorphism_over]
  exact splitSection_over A₃ G₃ g

@[reassoc] theorem intrinsicLevelKernelSection_inclusion (g : G₃) :
    intrinsicLevelKernelSection g ≫ projectiveTorsionInclusion universalCurve 3 =
      universalProjectiveSection (toIdx g) :=
  intrinsicLevelBasisMorphism_component g

theorem intrinsicLevelKernelSection_add (i j : G₃) :
    pullback.lift (intrinsicLevelKernelSection i) (intrinsicLevelKernelSection j)
      ((intrinsicLevelKernelSection_over i).trans (intrinsicLevelKernelSection_over j).symm) ≫
      (K₃).mul = intrinsicLevelKernelSection (i + j) := by
  apply (cancel_mono (projectiveTorsionInclusion universalCurve 3)).mp
  rw [Category.assoc, intrinsicLevelKernelSection_inclusion]
  have h := CommGroupSchemeOver.torsionIncl_pair_mul
    (projectiveCommGroupScheme universalCurve) 3 (𝟙 (Spec (CommRingCat.of A₃)))
    (intrinsicLevelKernelSection i) (intrinsicLevelKernelSection j)
    (intrinsicLevelKernelSection_over i) (intrinsicLevelKernelSection_over j)
  refine h.trans ?_
  have hp : pullback.lift
      (intrinsicLevelKernelSection i ≫ projectiveTorsionInclusion universalCurve 3)
      (intrinsicLevelKernelSection j ≫ projectiveTorsionInclusion universalCurve 3)
      (by rw [intrinsicLevelKernelSection_inclusion, intrinsicLevelKernelSection_inclusion,
        universalProjectiveSection_over, universalProjectiveSection_over]) =
      universalProjectiveSectionPair (toIdx i) (toIdx j) := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst, universalProjectiveSectionPair,
        intrinsicLevelKernelSection_inclusion]
    · simp only [pullback.lift_snd, universalProjectiveSectionPair,
        intrinsicLevelKernelSection_inclusion]
  calc
    _ = universalProjectiveSectionPair (toIdx i) (toIdx j) ≫ projectiveAddition universalCurve :=
      congrArg (fun p => p ≫ projectiveAddition universalCurve) hp
    _ = universalProjectiveSection (secIdxEquiv i + secIdxEquiv j) :=
      universalProjectiveSection_add (toIdx i) (toIdx j)
    _ = universalProjectiveSection (toIdx (i + j)) :=
      congrArg universalProjectiveSection (secIdxEquiv.map_add i j).symm

def intrinsicLevelBasisPair : pullback constantLevelOver constantLevelOver ⟶
    pullback (K₃).hom (K₃).hom :=
  pullback.lift (pullback.fst _ _ ≫ intrinsicLevelBasisMorphism)
    (pullback.snd _ _ ≫ intrinsicLevelBasisMorphism)
    (by simp only [Category.assoc, intrinsicLevelBasisMorphism_over, pullback.condition])

@[reassoc] theorem splitSectionPair_intrinsicLevelBasisPair (i j : G₃) :
    splitSectionPair A₃ G₃ i j ≫ intrinsicLevelBasisPair =
      pullback.lift (intrinsicLevelKernelSection i) (intrinsicLevelKernelSection j)
        ((intrinsicLevelKernelSection_over i).trans (intrinsicLevelKernelSection_over j).symm) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, intrinsicLevelBasisPair, pullback.lift_fst,
      pullback.lift_fst_assoc, splitSectionPair, intrinsicLevelKernelSection,
      constantLevelOver, splitStructure]
  · simp only [Category.assoc, intrinsicLevelBasisPair, pullback.lift_snd,
      pullback.lift_snd_assoc, splitSectionPair, intrinsicLevelKernelSection,
      constantLevelOver, splitStructure]

/-- The level basis preserves the genuine intrinsic kernel multiplication
and the existing constant finite Hopf multiplication as scheme morphisms. -/
theorem intrinsicLevelBasisMorphism_mul :
    constantMultiplication A₃ G₃ ≫ intrinsicLevelBasisMorphism =
      intrinsicLevelBasisPair ≫ (K₃).mul := by
  apply splitPullback_hom_ext A₃ G₃
  intro i j
  rw [splitSectionPair_multiplication_assoc,
    splitSectionPair_intrinsicLevelBasisPair_assoc, intrinsicLevelKernelSection_add]
  rfl

def intrinsicLevelBasisOverIso : Over.mk constantLevelOver ≅ (K₃).overObj :=
  Over.isoMk (asIso intrinsicLevelBasisMorphism) intrinsicLevelBasisMorphism_over

/-- The actual constant group object. Its multiplication is identified below
with the existing constant finite Hopf algebra, independently of transport. -/
def intrinsicConstantLevelGrpObj : GrpObj (Over.mk constantLevelOver) :=
  GrpObj.ofIso intrinsicLevelBasisOverIso.symm

theorem intrinsicConstantLevelGrpObj_mul :
    letI := intrinsicConstantLevelGrpObj
    (MonObj.mul (X := Over.mk constantLevelOver)).left = constantMultiplication A₃ G₃ := by
  letI := intrinsicConstantLevelGrpObj
  apply (cancel_mono intrinsicLevelBasisMorphism).mp
  rw [intrinsicLevelBasisMorphism_mul]
  change (((intrinsicLevelBasisOverIso.hom ⊗ₘ intrinsicLevelBasisOverIso.hom) ≫
    MonObj.mul ≫ intrinsicLevelBasisOverIso.inv).left ≫ intrinsicLevelBasisMorphism) = _
  simp only [Over.comp_left, Category.assoc]
  rw [show intrinsicLevelBasisOverIso.inv.left ≫ intrinsicLevelBasisMorphism = 𝟙 _ from
    congrArg CommaMorphism.left intrinsicLevelBasisOverIso.inv_hom_id]
  rw [Category.comp_id, Over.tensorHom_left]
  rfl

/-- An actual group-object isomorphism over the moduli base. Its source
multiplication is the standard `(Z/3Z)^2` Hopf multiplication by the preceding theorem. -/
def intrinsicLevelThreeGroupIso :
    letI := intrinsicConstantLevelGrpObj
    Grp.mk (Over.mk constantLevelOver) ≅ Grp.mk (K₃).overObj := by
  letI := intrinsicConstantLevelGrpObj
  haveI : IsMonHom intrinsicLevelBasisOverIso.inv :=
    isMonHom_ofIso intrinsicLevelBasisOverIso.symm
  haveI : IsMonHom intrinsicLevelBasisOverIso.hom :=
    inferInstanceAs (IsMonHom intrinsicLevelBasisOverIso.symm.inv)
  exact Grp.mkIso' intrinsicLevelBasisOverIso

end VasiuICM.StandardModularFineLevelThreeScheme
