import RequestProject.Reuse.RootsOfUnityPowerSheafificationEpi
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.CategoryTheory.Monoidal.CommGrp_

/-! The same sheafified power map as a morphism of internal commutative groups. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Limits
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The canonical braiding of the existing Cartesian Type-sheaf category. -/
instance rootsUnityTypeSheafBraided :
    BraidedCategory (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  BraidedCategory.ofCartesianMonoidalCategory

/-- The original over-base Yoneda construction followed by Type-sheafification is left exact. -/
def rootsUnityLeftExactSheafification :
    Over (Spec (CommRingCat.of R)) ⥤ₗ
      Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) :=
  ⟨uliftYoneda.{u+1} ⋙ presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)),
    comp_preservesFiniteLimits uliftYoneda.{u+1}
      (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))⟩

/-- Installed finite-product transport of the actual commutative group objects. -/
def rootsUnityCommGroupSheafFunctor :
    CommGrp (Over (Spec (CommRingCat.of R))) ⥤
      CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  Functor.mapCommGrpFunctor.obj (rootsUnityLeftExactSheafification R)

/-- The original represented commutative group, with no new pointwise operations. -/
def rootsUnityOriginalCommGrp (n : ℕ) [NeZero n] : CommGrp (Over (Spec (CommRingCat.of R))) :=
  ⟨(rootsUnityCommGroupScheme R n).overObj⟩

/-- An internal commutative group in Type-valued sheaves on the unchanged over-base site. -/
def rootsUnityCommGroupSheaf (n : ℕ) [NeZero n] :
    CommGrp (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :=
  (rootsUnityCommGroupSheafFunctor R).obj (rootsUnityOriginalCommGrp R n)

/-- Its underlying sheaf is exactly the already specified sheafification. -/
theorem rootsUnityCommGroupSheaf_underlying (n : ℕ) [NeZero n] :
    (rootsUnityCommGroupSheaf R n).X =
      (presheafToSheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))).obj
        (rootsUnityLargeRepresentable R n) := rfl

variable (m n : ℕ) [NeZero m] [NeZero n]

/-- The original power map bundled with its proved group compatibility. -/
def rootsUnityOriginalCommGrpPower : rootsUnityOriginalCommGrp R (m * n) ⟶
    rootsUnityOriginalCommGrp R n := by
  letI := rootsUnityPowerMapOver_isMonHom R m n
  exact InducedCategory.homMk (Grp.homMk (rootsUnityPowerMapOver R m n))

/-- Transport the same power morphism through the finite-limit functor. -/
def rootsUnityCommGroupSheafPower : rootsUnityCommGroupSheaf R (m * n) ⟶
    rootsUnityCommGroupSheaf R n :=
  (rootsUnityCommGroupSheafFunctor R).map (rootsUnityOriginalCommGrpPower R m n)

/-- The underlying arrow is literally the previously constructed Type-sheafification map. -/
theorem rootsUnityCommGroupSheafPower_underlying :
    (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).map
        (rootsUnityCommGroupSheafPower R m n) =
      rootsUnityPowerSheafificationMap R m n := rfl

/-- The unchanged underlying sheaf arrow retains the established epimorphism certificate. -/
theorem rootsUnityCommGroupSheafPower_underlying_epi :
    Epi ((CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).map
      (rootsUnityCommGroupSheafPower R m n)) := by
  rw [rootsUnityCommGroupSheafPower_underlying]
  exact rootsUnityPowerSheafificationMap_epi R m n

/-- Faithfulness of forgetting group structure gives an epimorphism of internal groups. -/
theorem rootsUnityCommGroupSheafPower_epi : Epi (rootsUnityCommGroupSheafPower R m n) := by
  letI := rootsUnityCommGroupSheafPower_underlying_epi R m n
  exact (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).epi_of_epi_map
    inferInstance
end VasiuICM
