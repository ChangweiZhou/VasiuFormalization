import RequestProject.Reuse.RootsOfUnityCommGroupColimit
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.Limits.Connected

/-! Actual cofinal tail comparisons and fixed-stage inclusions for the prime-power sheaf diagram. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The concrete additive tail on the original natural-number index category. -/
def rootsUnityNatTail (r : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun k : ℕ => r + k) from fun _ _ h => Nat.add_le_add_left h r).functor

/-- Every actual additive tail is cofinal; no finality premise is supplied. -/
instance rootsUnityNatTail_final (r : ℕ) : (rootsUnityNatTail r).Final := by
  apply (Monotone.final_functor_iff
    (show Monotone (fun k : ℕ => r + k) from fun _ _ h => Nat.add_le_add_left h r)).2
  intro k
  exact ⟨k, Nat.le_add_left k r⟩

/-- The same underlying sheaf diagram restricted to its actual additive tail. -/
def rootsUnityPrimePowerTailDiagram (p : ℕ) [NeZero p] (r : ℕ) :
    ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)) :=
  rootsUnityNatTail r ⋙ rootsUnityPrimePowerUnderlyingDiagram R p

/-- The tail colimit is isomorphic to the original actual sheaf colimit. -/
def rootsUnityPrimePowerTailColimitIso (p : ℕ) [NeZero p] (r : ℕ) :
    colimit (rootsUnityPrimePowerTailDiagram R p r) ≅
      rootsUnityPrimePowerUnderlyingColimit R p :=
  Functor.Final.colimitIso (rootsUnityNatTail r) (rootsUnityPrimePowerUnderlyingDiagram R p)

/-- The comparison retains the literal original stage at r+k. -/
theorem rootsUnityPrimePowerTailColimitIso_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι (rootsUnityPrimePowerTailDiagram R p r) k ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      rootsUnityPrimePowerColimitι R p (r + k) :=
  Functor.Final.ι_colimitIso_hom (rootsUnityNatTail r)
    (rootsUnityPrimePowerUnderlyingDiagram R p) k

/-- The inverse comparison has the same literal tail-stage readback. -/
theorem rootsUnityPrimePowerTailColimitIso_inv_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    rootsUnityPrimePowerColimitι R p (r + k) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).inv =
      colimit.ι (rootsUnityPrimePowerTailDiagram R p r) k :=
  Functor.Final.ι_colimitIso_inv (rootsUnityNatTail r)
    (rootsUnityPrimePowerUnderlyingDiagram R p) k

/-- The fixed original stage maps naturally to every stage of its tail by original inclusions. -/
def rootsUnityPrimePowerConstantToTail (p : ℕ) [NeZero p] (r : ℕ) :
    (Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      rootsUnityPrimePowerTailDiagram R p r where
  app k := (rootsUnityPrimePowerUnderlyingDiagram R p).map (homOfLE (Nat.le_add_right r k))
  naturality := by
    intro a b f
    change 𝟙 _ ≫ (rootsUnityPrimePowerUnderlyingDiagram R p).map (homOfLE (Nat.le_add_right r b)) =
      (rootsUnityPrimePowerUnderlyingDiagram R p).map (homOfLE (Nat.le_add_right r a)) ≫
        (rootsUnityPrimePowerUnderlyingDiagram R p).map ((rootsUnityNatTail r).map f)
    rw [Category.id_comp, ← Functor.map_comp]
    congr 1

/-- Each constant-to-tail component is precisely the already accepted divisibility inclusion. -/
theorem rootsUnityPrimePowerConstantToTail_app (p : ℕ) [NeZero p] (r k : ℕ) :
    (rootsUnityPrimePowerConstantToTail R p r).app k =
      (rootsUnityLeftExactSheafification R).1.map
        (rootsUnityInclusionOver R (Nat.pow_dvd_pow p (Nat.le_add_right r k))) := rfl

/-- After taking colimits, the constant-to-tail comparison retains the original stage inclusion. -/
theorem rootsUnityPrimePowerConstantToTail_colimit_stage (p : ℕ) [NeZero p] (r k : ℕ) :
    colimit.ι ((Functor.const ℕ).obj (rootsUnityCommGroupSheaf R (p ^ r)).X) k ≫
        colim.map (rootsUnityPrimePowerConstantToTail R p r) ≫
        (rootsUnityPrimePowerTailColimitIso R p r).hom =
      rootsUnityPrimePowerColimitι R p r := by
  rw [← Category.assoc, colimit.ι_map, Category.assoc,
    rootsUnityPrimePowerTailColimitIso_stage]
  exact colimit.w (rootsUnityPrimePowerUnderlyingDiagram R p) (homOfLE (Nat.le_add_right r k))
end VasiuICM
