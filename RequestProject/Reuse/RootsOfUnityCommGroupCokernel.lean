import RequestProject.Reuse.RootsOfUnitySheafQuotientDescent
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-! The descended roots-of-unity quotient map preserves the native internal group structure. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped CategoryTheory.MonObj VasiuICM.RootsUnityKernel
namespace VasiuICM
variable (R : Type u) [CommRing R] (m n : ℕ) [NeZero m] [NeZero n]

/-- Cartesian closedness of the unchanged Type-sheaf category makes the product power map epi. -/
theorem rootsUnityPowerSheaf_tensor_epi :
    let q := (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)
    Epi (q ⊗ₘ q) := by
  letI : MonoidalClosed ((Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ Type (u + 1)) :=
    FunctorToTypes.monoidalClosed.{0, u, u + 1}
  letI : MonoidalClosed (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
    inferInstance
  let G := (rootsUnityCommGroupSheaf R (m * n)).X
  let H := (rootsUnityCommGroupSheaf R n).X
  let q : G ⟶ H := (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)
  letI : Epi q := rootsUnityCommGroupSheafPower_underlying_epi R m n
  letI : (tensorRight G).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms.of_iso (BraidedCategory.tensorLeftIsoTensorRight G)
  haveI : Epi (q ▷ G) := inferInstanceAs (Epi ((tensorRight G).map q))
  haveI : Epi (H ◁ q) := inferInstanceAs (Epi ((tensorLeft H).map q))
  change Epi (q ⊗ₘ q)
  rw [tensorHom_def]
  infer_instance

/-- Every actual underlying descent is forced to preserve the original unit and multiplication. -/
theorem rootsUnitySheafQuotientDesc_isMonHom
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (d : (rootsUnityCommGroupSheaf R n).X ⟶ T.X)
    (hd : (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n) ≫ d =
      (CommGrp.forget _).map e) : IsMonHom d := by
  let G := (rootsUnityCommGroupSheaf R (m * n)).X
  let H := (rootsUnityCommGroupSheaf R n).X
  let q : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ (rootsUnityCommGroupSheaf R n).X :=
    (CommGrp.forget _).map (rootsUnityCommGroupSheafPower R m n)
  let ee : (rootsUnityCommGroupSheaf R (m * n)).X ⟶ T.X := (CommGrp.forget _).map e
  haveI : IsMonHom q := (rootsUnityCommGroupSheafPower R m n).hom.hom.isMonHom_hom
  haveI : IsMonHom ee := e.hom.hom.isMonHom_hom
  have hqd : q ≫ d = ee := hd
  haveI : Epi (q ⊗ₘ q) := rootsUnityPowerSheaf_tensor_epi R m n
  constructor
  · calc
      MonObj.one (X := (rootsUnityCommGroupSheaf R n).X) ≫ d =
          (MonObj.one (X := (rootsUnityCommGroupSheaf R (m * n)).X) ≫ q) ≫ d := by
            rw [IsMonHom.one_hom q]
      _ = MonObj.one (X := (rootsUnityCommGroupSheaf R (m * n)).X) ≫ ee := by
        rw [Category.assoc, hqd]
      _ = MonObj.one (X := T.X) := IsMonHom.one_hom ee
  · apply (cancel_epi (q ⊗ₘ q)).1
    calc
      (q ⊗ₘ q) ≫ (MonObj.mul (X := (rootsUnityCommGroupSheaf R n).X) ≫ d) =
          MonObj.mul (X := (rootsUnityCommGroupSheaf R (m * n)).X) ≫ (q ≫ d) := by
            rw [← Category.assoc, ← IsMonHom.mul_hom q, Category.assoc]
      _ = MonObj.mul (X := (rootsUnityCommGroupSheaf R (m * n)).X) ≫ ee := by rw [hqd]
      _ = (ee ⊗ₘ ee) ≫ MonObj.mul (X := T.X) := IsMonHom.mul_hom ee
      _ = ((q ≫ d) ⊗ₘ (q ≫ d)) ≫ MonObj.mul (X := T.X) := by rw [hqd]
      _ = (q ⊗ₘ q) ≫ ((d ⊗ₘ d) ≫ MonObj.mul (X := T.X)) := by
        rw [← tensorHom_comp_tensorHom, Category.assoc]

/-- Kernel-annihilating internal-group maps descend uniquely as internal-group maps. -/
theorem rootsUnityCommGroupQuotient_existsUnique_desc
    (T : CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))
    (e : rootsUnityCommGroupSheaf R (m * n) ⟶ T)
    (he : rootsUnityCommGroupSheafKernelInclusion R m n ≫ e = 0) :
    ∃! d : rootsUnityCommGroupSheaf R n ⟶ T,
      rootsUnityCommGroupSheafPower R m n ≫ d = e := by
  let U := CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))
  obtain ⟨d₀, hd, _⟩ := rootsUnitySheafQuotient_existsUnique_desc R m n T e he
  let d : (rootsUnityCommGroupSheaf R n).X ⟶ T.X := d₀
  have hd' : U.map (rootsUnityCommGroupSheafPower R m n) ≫ d = U.map e := hd
  letI : IsMonHom d := rootsUnitySheafQuotientDesc_isMonHom R m n T e d hd'
  let D : rootsUnityCommGroupSheaf R n ⟶ T := InducedCategory.homMk (Grp.homMk d)
  have hD : rootsUnityCommGroupSheafPower R m n ≫ D = e := by
    apply U.map_injective
    rw [U.map_comp]
    change U.map (rootsUnityCommGroupSheafPower R m n) ≫ d = U.map e
    exact hd'
  refine ⟨D, hD, ?_⟩
  intro k hk
  letI : Epi (rootsUnityCommGroupSheafPower R m n) := rootsUnityCommGroupSheafPower_epi R m n
  apply (cancel_epi (rootsUnityCommGroupSheafPower R m n)).1
  exact hk.trans hD.symm

/-- The actual power map is the cokernel cofork of the same inclusion. -/
def rootsUnityCommGroupCokernelCofork :
    CokernelCofork (rootsUnityCommGroupSheafKernelInclusion R m n) :=
  CokernelCofork.ofπ (rootsUnityCommGroupSheafPower R m n)
    (rootsUnityCommGroupKernel_comp_zero R m n)

/-- The categorical cokernel is derived, not supplied as an exactness hypothesis. -/
def rootsUnityCommGroupCokernelIsColimit :
    IsColimit (rootsUnityCommGroupCokernelCofork R m n) := by
  letI : Epi (rootsUnityCommGroupSheafPower R m n) := rootsUnityCommGroupSheafPower_epi R m n
  apply CokernelCofork.IsColimit.ofπ' (rootsUnityCommGroupSheafPower R m n)
    (rootsUnityCommGroupKernel_comp_zero R m n)
  intro T e he
  have hex := rootsUnityCommGroupQuotient_existsUnique_desc R m n T e he
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- The cokernel arrow is literally the existing transported power map. -/
theorem rootsUnityCommGroupCokernelCofork_π :
    (rootsUnityCommGroupCokernelCofork R m n).π = rootsUnityCommGroupSheafPower R m n := rfl
end VasiuICM
