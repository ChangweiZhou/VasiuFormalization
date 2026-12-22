import RequestProject.Reuse.RootsOfUnityColimitCommGroup

/-! The canonical stage inclusions preserve the actual transported colimit group operations. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The monoidal unit comparison of the actual colimit is its canonical terminal-stage map. -/
private theorem rootsUnity_colim_unit_stage (r : ℕ) :
    let F := (rootsUnityNatSheafColimitLeftExact R).1
    letI : PreservesFiniteLimits F := (rootsUnityNatSheafColimitLeftExact R).2
    letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
    Functor.LaxMonoidal.ε F =
      colimit.ι (𝟙_ (ℕ ⥤ Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))) r := by
  dsimp only
  let F := (rootsUnityNatSheafColimitLeftExact R).1
  letI : PreservesFiniteLimits F := (rootsUnityNatSheafColimitLeftExact R).2
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  rw [Functor.Monoidal.ε_of_cartesianMonoidalCategory]
  apply (cancel_mono (CartesianMonoidalCategory.preservesTerminalIso F).hom).1
  rw [Iso.inv_hom_id]
  exact isTerminalTensorUnit.hom_ext _ _

/-- Each literal canonical inclusion is a homomorphism for the already constructed group. -/
theorem rootsUnityPrimePowerColimitι_isMonHom (p : ℕ) [NeZero p] (r : ℕ) :
    IsMonHom (show (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X from rootsUnityPrimePowerColimitι R p r) := by
  let F := (rootsUnityNatSheafColimitLeftExact R).1
  letI : PreservesFiniteLimits F := (rootsUnityNatSheafColimitLeftExact R).2
  letI : F.Braided := Functor.Braided.ofChosenFiniteProducts F
  let A := (rootsUnityPrimePowerDiagramCommGroup R p).X
  refine ⟨?_, ?_⟩
  · change η[(rootsUnityCommGroupSheaf R (p ^ r)).X] ≫ colimit.ι A r =
      Functor.LaxMonoidal.ε F ≫ F.map η[A]
    rw [rootsUnity_colim_unit_stage R r]
    exact (colimit.ι_map η[A] r).symm
  · change μ[(rootsUnityCommGroupSheaf R (p ^ r)).X] ≫ colimit.ι A r =
      (colimit.ι A r ⊗ₘ colimit.ι A r) ≫
        (Functor.LaxMonoidal.μ F A A ≫ F.map μ[A])
    rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
    change μ[(rootsUnityCommGroupSheaf R (p ^ r)).X] ≫ colimit.ι A r =
      (colimit.ι A r ⊗ₘ colimit.ι A r) ≫
        ((rootsUnityNatColimitProductIso R A A).inv ≫ colim.map μ[A])
    rw [← Category.assoc, rootsUnityNatColimitProductIso_inv_stage]
    exact (colimit.ι_map μ[A] r).symm

/-- The bundled stage arrow has precisely the original canonical underlying inclusion. -/
def rootsUnityPrimePowerColimitStage (p : ℕ) [NeZero p] (r : ℕ) :
    rootsUnityCommGroupSheaf R (p ^ r) ⟶ rootsUnityPrimePowerColimitCommGroup R p := by
  let i : (rootsUnityCommGroupSheaf R (p ^ r)).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p r
  letI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p r
  exact InducedCategory.homMk (Grp.homMk i)

/-- No new underlying stage arrow is selected by bundling. -/
theorem rootsUnityPrimePowerColimitStage_underlying (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map (rootsUnityPrimePowerColimitStage R p r) =
      rootsUnityPrimePowerColimitι R p r := rfl

/-- Bundled canonical inclusions respect the exact pre-existing internal-group diagram. -/
theorem rootsUnityPrimePowerColimitStage_naturality (p : ℕ) [NeZero p]
    {r s : ℕ} (f : r ⟶ s) :
    (rootsUnityPrimePowerSheafDiagram R p).map f ≫ rootsUnityPrimePowerColimitStage R p s =
      rootsUnityPrimePowerColimitStage R p r := by
  apply CommGrp.hom_ext
  exact colimit.w (rootsUnityPrimePowerUnderlyingDiagram R p) f

/-- The actual internal-group cocone on the fixed stage diagram. -/
def rootsUnityPrimePowerCommGroupCocone (p : ℕ) [NeZero p] :
    Cocone (rootsUnityPrimePowerSheafDiagram R p) where
  pt := rootsUnityPrimePowerColimitCommGroup R p
  «ι» :=
    { app r := rootsUnityPrimePowerColimitStage R p r
      naturality := by
        intro r s f
        simpa using! rootsUnityPrimePowerColimitStage_naturality R p f }
end VasiuICM
