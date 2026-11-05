import RequestProject.Reuse.RootsOfUnityCommGroupKernelLift
import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! The literal roots-of-unity inclusion is a categorical kernel in internal commutative groups. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The canonical trivial morphism uses the existing group identity, not a new group law. -/
def rootsUnityCommGroupZero
    (A B : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) : A ⟶ B := by
  letI : IsMonHom (1 : A.X ⟶ B.X) := by
    change IsMonHom (toUnit A.X ≫ MonObj.one (X := B.X))
    infer_instance
  exact InducedCategory.homMk (Grp.homMk (1 : A.X ⟶ B.X))

namespace RootsUnityKernel
/-- Opt-in zero-morphism packaging, restricted to this unchanged internal-group category. -/
scoped instance zeroMorphisms :
    HasZeroMorphisms (CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) where
  zero A B := ⟨rootsUnityCommGroupZero R A B⟩
  comp_zero := by
    intro A B f D
    apply CommGrp.hom_ext
    change f.hom.hom.hom ≫ (1 : B.X ⟶ D.X) = 1
    exact MonObj.comp_one _
  zero_comp := by
    intro A B D f
    apply CommGrp.hom_ext
    change (1 : A.X ⟶ B.X) ≫ f.hom.hom.hom = 1
    exact MonObj.one_comp _
end RootsUnityKernel
open scoped RootsUnityKernel

/-- Forgetting the opted-in zero arrow returns the original constant identity section. -/
theorem rootsUnityCommGroup_zero_underlying
    (A B : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) :
    (CommGrp.forget _).map (0 : A ⟶ B) = (1 : A.X ⟶ B.X) := rfl

/-- The mapped identity section agrees with the canonical unit of the same transported group. -/
theorem rootsUnitySheafKernel_unit_alignment (n : ℕ) [NeZero n]
    (T : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
    (b : T ⟶ (rootsUnityLeftExactSheafification R).1.obj
      (𝟙_ (Over (Spec (CommRingCat.of R))))) :
    b ≫ (rootsUnityLeftExactSheafification R).1.map
      (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) =
      (1 : T ⟶ (rootsUnityCommGroupSheaf R n).X) := by
  let F := (rootsUnityLeftExactSheafification R).1
  letI : PreservesFiniteLimits F := (rootsUnityLeftExactSheafification R).2
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  have ht : IsTerminal (F.obj (𝟙_ (Over (Spec (CommRingCat.of R))))) :=
    IsTerminal.isTerminalObj F _ isTerminalTensorUnit
  have hb : b = toUnit T ≫ Functor.LaxMonoidal.ε F := ht.hom_ext _ _
  change b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) =
    toUnit T ≫ (Functor.LaxMonoidal.ε F ≫
      F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)))
  rw [hb, Category.assoc]

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- The same inclusion and power map compose to the canonical internal-group zero. -/
theorem rootsUnityCommGroupKernel_comp_zero :
    rootsUnityCommGroupSheafKernelInclusion R m n ≫ rootsUnityCommGroupSheafPower R m n = 0 := by
  apply (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).map_injective
  rw [Functor.map_comp, rootsUnityCommGroup_zero_underlying]
  change (rootsUnityLeftExactSheafification R).1.map
      (rootsUnityInclusionOver R (Nat.dvd_mul_right m n)) ≫
    (rootsUnityLeftExactSheafification R).1.map (rootsUnityPowerMapOver R m n) = _
  rw [(rootsUnitySheafKernel_diagram R m n).2.1.w]
  exact rootsUnitySheafKernel_unit_alignment R n _ _

/-- The literal inclusion is a kernel fork, with no independently selected kernel object. -/
def rootsUnityCommGroupKernelFork : KernelFork (rootsUnityCommGroupSheafPower R m n) :=
  KernelFork.ofι (rootsUnityCommGroupSheafKernelInclusion R m n)
    (rootsUnityCommGroupKernel_comp_zero R m n)

/-- Its categorical universal property follows from the derived group-compatible unique lift. -/
def rootsUnityCommGroupKernelIsLimit : IsLimit (rootsUnityCommGroupKernelFork R m n) := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  let F := (rootsUnityLeftExactSheafification R).1
  letI : Mono (rootsUnityCommGroupSheafKernelInclusion R m n) :=
    (rootsUnityCommGroupKernel_mono_epi R m n).1
  apply KernelFork.IsLimit.ofι' (rootsUnityCommGroupSheafKernelInclusion R m n)
    (rootsUnityCommGroupKernel_comp_zero R m n)
  intro T a ha
  let ht := Classical.choice (rootsUnitySheafKernel_diagram R m n).1
  let b : T.X ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))) := ht.from T.X
  have hz : U.map a ≫ F.map (rootsUnityPowerMapOver R m n) =
      (1 : T.X ⟶ (rootsUnityCommGroupSheaf R n).X) := by
    have h := congrArg U.map ha
    rw [U.map_comp, rootsUnityCommGroup_zero_underlying] at h
    exact h
  have hc : U.map a ≫ F.map (rootsUnityPowerMapOver R m n) =
      b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) :=
    hz.trans (rootsUnitySheafKernel_unit_alignment R n T.X b).symm
  have hex := rootsUnityCommGroupKernel_existsUnique_lift R m n T a b hc
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- The kernel arrow is exactly the original transported inclusion. -/
theorem rootsUnityCommGroupKernelFork_ι :
    (rootsUnityCommGroupKernelFork R m n).ι = rootsUnityCommGroupSheafKernelInclusion R m n := rfl

/-- The same categorical kernel retains the established epimorphic power map. -/
theorem rootsUnityCommGroupKernel_epi : Epi (rootsUnityCommGroupSheafPower R m n) :=
  rootsUnityCommGroupSheafPower_epi R m n
end VasiuICM
