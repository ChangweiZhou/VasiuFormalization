import RequestProject.Reuse.RootsOfUnityCommGroupKernel
import Mathlib.CategoryTheory.Sites.RegularEpi

/-! Maps killing the actual roots-of-unity kernel descend through the power morphism. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj VasiuICM.RootsUnityKernel
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]

/-- Effectiveness follows from the installed regular-epi theorem for the unchanged Type-sheaf site. -/
theorem rootsUnityPowerSheaf_effectiveEpi :
    EffectiveEpi ((CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)) := by
  let q := (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)
  letI : Epi q := rootsUnityCommGroupSheafPower_underlying_epi R m n
  letI : IsRegularEpi q := IsRegularEpiCategory.regularEpiOfEpi q
  infer_instance

/-- Killing the kernel forces equality on every pair with the same power image. -/
theorem rootsUnitySheafQuotient_fibre_invariance
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0)
    (Z : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
    (x y : Z ⟶ (rootsUnityCommGroupSheaf R (m * n)).X)
    (hxy : x ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) =
      y ≫ (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)) :
    x ≫ (CommGrp.forget _).map e = y ≫ (CommGrp.forget _).map e := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  let F := (rootsUnityLeftExactSheafification R).1
  let q : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ (rootsUnityCommGroupSheaf R n).X :=
    U.map (rootsUnityCommGroupSheafPower R m n)
  let j : (rootsUnityCommGroupSheaf R m).X ⟶ (rootsUnityCommGroupSheaf R (m * n)).X :=
    U.map (rootsUnityCommGroupSheafKernelInclusion R m n)
  let ee : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ T.X := U.map e
  haveI : IsMonHom q := (rootsUnityCommGroupSheafPower R m n).hom.hom.isMonHom_hom
  haveI : IsMonHom ee := e.hom.hom.isMonHom_hom
  have hxy' : x ≫ q = y ≫ q := hxy
  have hd : (x / y) ≫ q = 1 := by
    rw [GrpObj.div_comp, hxy']
    exact div_self' (y ≫ q)
  have hje : j ≫ ee = 1 := by
    have h := congrArg U.map he
    rw [U.map_comp, rootsUnityCommGroup_zero_underlying] at h
    exact h
  let ht := Classical.choice (rootsUnitySheafKernel_diagram R m n).1
  let b : Z ⟶ F.obj (𝟙_ (Over (Spec (CommRingCat.of R)))) := ht.from Z
  have hc : (x / y) ≫ F.map (rootsUnityPowerMapOver R m n) =
      b ≫ F.map (MonObj.one (X := (rootsUnityCommGroupScheme R n).overObj)) :=
    hd.trans (rootsUnitySheafKernel_unit_alignment R n Z b).symm
  obtain ⟨l, hl, _⟩ := rootsUnitySheafKernel_existsUnique_lift R m n Z (x / y) b hc
  have hlj : l ≫ j = x / y := hl.1
  have hde : (x / y) ≫ ee = 1 := by
    rw [← hlj, Category.assoc, hje, MonObj.comp_one]
  change x ≫ ee = y ≫ ee
  apply div_eq_one.mp
  rw [← GrpObj.div_comp]
  exact hde

/-- A unique underlying sheaf map is constructed, without assuming invariance or effectiveness. -/
theorem rootsUnitySheafQuotient_existsUnique_desc
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0) :
    ∃! d : (rootsUnityCommGroupSheaf R n).X ⟶ T.X,
      (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) ≫ d =
        (CommGrp.forget _).map e := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  let q : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ (rootsUnityCommGroupSheaf R n).X :=
    U.map (rootsUnityCommGroupSheafPower R m n)
  let ee : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ T.X := U.map e
  letI : EffectiveEpi q := rootsUnityPowerSheaf_effectiveEpi R m n
  have h : ∀ {Z : Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))}
      (x y : Z ⟶ (rootsUnityCommGroupSheaf R (m * n)).X),
      x ≫ q = y ≫ q → x ≫ ee = y ≫ ee := by
    intro Z x y hxy
    exact rootsUnitySheafQuotient_fibre_invariance R m n T e he Z x y hxy
  exact ⟨EffectiveEpi.desc q ee h, EffectiveEpi.fac q ee h,
    fun d hd => EffectiveEpi.uniq q ee h d hd⟩
end VasiuICM
