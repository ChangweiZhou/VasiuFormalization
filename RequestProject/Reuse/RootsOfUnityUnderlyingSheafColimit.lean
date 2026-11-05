import RequestProject.Reuse.RootsOfUnityPrimePowerSheafDiagram
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Types
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory

/-! The actual underlying prime-power sheaf colimit and its finite-product comparisons. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- Exactness of natural-number colimits is derived at the unchanged sheaf universe and site. -/
def rootsUnityNatSheafColimitLeftExact :
    (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⥤ₗ
      Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) := by
  letI : HasExactColimitsOfShape ℕ (Type (u + 1)) := ⟨inferInstance⟩
  letI : HasExactColimitsOfShape ℕ
      (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) := inferInstance
  exact ⟨colim, (inferInstance : PreservesFiniteLimits
    (colim : (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⥤
      Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))))⟩

/-- The existing coherent diagram, forgetting only internal group structure. -/
def rootsUnityPrimePowerUnderlyingDiagram (p : ℕ) [NeZero p] :
    ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) :=
  rootsUnityPrimePowerSheafDiagram R p ⋙ CommGrp.forget _

/-- The actual sheaf colimit exists without a supplied colimit hypothesis. -/
def rootsUnityPrimePowerUnderlyingColimit (p : ℕ) [NeZero p] :
    Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) :=
  colimit (rootsUnityPrimePowerUnderlyingDiagram R p)

/-- Its canonical cocone retains the original stage maps. -/
def rootsUnityPrimePowerUnderlyingCocone (p : ℕ) [NeZero p] :
    Cocone (rootsUnityPrimePowerUnderlyingDiagram R p) :=
  colimit.cocone (rootsUnityPrimePowerUnderlyingDiagram R p)

/-- The universal property of this actual underlying sheaf colimit. -/
def rootsUnityPrimePowerUnderlyingIsColimit (p : ℕ) [NeZero p] :
    IsColimit (rootsUnityPrimePowerUnderlyingCocone R p) :=
  colimit.isColimit (rootsUnityPrimePowerUnderlyingDiagram R p)

/-- Every inclusion from a stage has the native existing stage carrier. -/
def rootsUnityPrimePowerColimitι (p : ℕ) [NeZero p] (r : ℕ) :
    (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶ rootsUnityPrimePowerUnderlyingColimit R p :=
  colimit.ι (rootsUnityPrimePowerUnderlyingDiagram R p) r

/-- The canonical colimit inclusions respect the original literal divisibility maps. -/
theorem rootsUnityPrimePowerColimitι_transition (p : ℕ) [NeZero p] {r s : ℕ} (hrs : r ≤ s) :
    (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p hrs)) ≫
      rootsUnityPrimePowerColimitι R p s = rootsUnityPrimePowerColimitι R p r :=
  colimit.w (rootsUnityPrimePowerUnderlyingDiagram R p) (homOfLE hrs)

/-- The actual colimit commutes with the binary product on this sheaf category. -/
def rootsUnityNatColimitProductIso
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) :
    colimit (A ⊗ B) ≅ colimit A ⊗ colimit B := by
  letI : PreservesFiniteLimits
      (colim : (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⥤ _) :=
    (rootsUnityNatSheafColimitLeftExact R).2
  exact prodComparisonIso colim A B

/-- Product comparison sends a common-stage representative to the pair of its stage images. -/
theorem rootsUnityNatColimitProductIso_stage
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) (r : ℕ) :
    colimit.ι (A ⊗ B) r ≫ (rootsUnityNatColimitProductIso R A B).hom =
      colimit.ι A r ⊗ₘ colimit.ι B r := by
  change colimit.ι (A ⊗ B) r ≫ prodComparison colim A B = _
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_fst, colimit.ι_map]
    change CartesianMonoidalCategory.fst (A.obj r) (B.obj r) ≫ colimit.ι A r =
      (colimit.ι A r ⊗ₘ colimit.ι B r) ≫
        CartesianMonoidalCategory.fst (colimit A) (colimit B)
    exact (CartesianMonoidalCategory.tensorHom_fst (colimit.ι A r) (colimit.ι B r)).symm
  · rw [Category.assoc, CartesianMonoidalCategory.prodComparison_snd, colimit.ι_map]
    change CartesianMonoidalCategory.snd (A.obj r) (B.obj r) ≫ colimit.ι B r =
      (colimit.ι A r ⊗ₘ colimit.ι B r) ≫
        CartesianMonoidalCategory.snd (colimit A) (colimit B)
    exact (CartesianMonoidalCategory.tensorHom_snd (colimit.ι A r) (colimit.ι B r)).symm

/-- The inverse comparison retains the same literal common-stage representative. -/
theorem rootsUnityNatColimitProductIso_inv_stage
    (A B : ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) (r : ℕ) :
    (colimit.ι A r ⊗ₘ colimit.ι B r) ≫ (rootsUnityNatColimitProductIso R A B).inv =
      colimit.ι (A ⊗ B) r := by
  rw [← rootsUnityNatColimitProductIso_stage R A B r, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- The same colimit preserves the chosen terminal object. -/
def rootsUnityNatColimitUnitIso :
    colimit (𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) ≅
      𝟙_ (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) := by
  letI : PreservesFiniteLimits
      (colim : (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1))) ⥤ _) :=
    (rootsUnityNatSheafColimitLeftExact R).2
  exact asIso (terminalComparison colim)

/-- The terminal-stage readback is the identity of the existing chosen terminal sheaf. -/
theorem rootsUnityNatColimitUnitIso_stage (r : ℕ) :
    colimit.ι (𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) r ≫
      (rootsUnityNatColimitUnitIso R).hom = 𝟙 _ := by
  exact isTerminalTensorUnit.hom_ext _ _
end VasiuICM
