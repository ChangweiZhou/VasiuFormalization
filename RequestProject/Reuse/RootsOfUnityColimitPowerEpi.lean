import RequestProject.Reuse.RootsOfUnityCommGroupColimit
import RequestProject.Reuse.RootsOfUnitySheafDownwardPower

/-! Native pth-power multiplication is an epimorphism on the actual prime-power group colimit. -/
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj
namespace VasiuICM
variable (R : Type u) [CommRing R]

/-- The native power endomorphism is a homomorphism by the existing commutative group structure. -/
theorem rootsUnityColimitPower_isMonHom (p : ℕ) [NeZero p] :
    IsMonHom ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) := by
  let L := rootsUnityPrimePowerColimitCommGroup R p
  letI : IsCommMonObj L.toMon.X := L.comm
  let a : L.toMon ⟶ L.toMon := (𝟙 L.toMon) ^ p
  have ha : IsMonHom a.hom := a.isMonHom_hom
  simpa only [a, Mon.Hom.hom_pow, Mon.id_hom'] using! ha

/-- The actual native power, bundled without changing the underlying endomorphism. -/
def rootsUnityColimitPower (p : ℕ) [NeZero p] :
    rootsUnityPrimePowerColimitCommGroup R p ⟶ rootsUnityPrimePowerColimitCommGroup R p := by
  let f := (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p
  letI : IsMonHom f := rootsUnityColimitPower_isMonHom R p
  exact InducedCategory.homMk (Grp.homMk f)

/-- The bundled multiplication arrow is literally the native Hom-monoid power. -/
theorem rootsUnityColimitPower_underlying (p : ℕ) [NeZero p] :
    (CommGrp.forget _).map (rootsUnityColimitPower R p) =
      (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p := rfl

/-- Every stored downward component gives the exact square with native colimit multiplication. -/
theorem rootsUnityColimitPower_stage_square (p : ℕ) [NeZero p] (r : ℕ) :
    (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r) ≫
        rootsUnityPrimePowerColimitι R p r =
      rootsUnityPrimePowerColimitι R p (r + 1) ≫
        (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p := by
  let d := (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r)
  let t := (CommGrp.forget _).map
    ((rootsUnityPrimePowerSheafDiagram R p).map (homOfLE r.le_succ))
  let i : (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X ⟶
      (rootsUnityPrimePowerColimitCommGroup R p).X := rootsUnityPrimePowerColimitι R p (r + 1)
  haveI : IsMonHom i := rootsUnityPrimePowerColimitι_isMonHom R p (r + 1)
  have ht : t ≫ i = rootsUnityPrimePowerColimitι R p r :=
    colimit.w (rootsUnityPrimePowerUnderlyingDiagram R p) (homOfLE r.le_succ)
  have hd : d ≫ t = (𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X) ^ p :=
    rootsUnityPrimePowerSheafDown_comp_transition R p r
  change d ≫ rootsUnityPrimePowerColimitι R p r = i ≫ (𝟙 _) ^ p
  have hipow : ((𝟙 (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X) ^ p) ≫ i = i ^ p := by
    simpa only [Category.id_comp] using!
      (MonObj.pow_comp
        (M := (rootsUnityCommGroupSheaf R (p ^ (r + 1))).X)
        (N := (rootsUnityPrimePowerColimitCommGroup R p).X) (𝟙 _) p i)
  have hicomp : i ≫ ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) = i ^ p := by
    simpa only [Category.comp_id] using!
      (MonObj.comp_pow (𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) p i)
  rw [← ht, ← Category.assoc, hd, hipow, hicomp]

/-- Native multiplication is epi on the underlying sheaf, proved by finite-stage cancellation. -/
theorem rootsUnityColimitPower_underlying_epi (p : ℕ) [NeZero p] :
    Epi ((𝟙 (rootsUnityPrimePowerColimitCommGroup R p).X) ^ p) := by
  refine ⟨?_⟩
  intro Z a b hab
  apply colimit.hom_ext
  intro r
  let d := (CommGrp.forget _).map ((rootsUnityPrimePowerSheafDown R p).app r)
  haveI : Epi d := rootsUnityPrimePowerSheafDown_underlying_epi R p r
  apply (cancel_epi d).1
  have h := congrArg (fun f => rootsUnityPrimePowerColimitι R p (r + 1) ≫ f) hab
  have h' : (d ≫ rootsUnityPrimePowerColimitι R p r) ≫ a =
      (d ≫ rootsUnityPrimePowerColimitι R p r) ≫ b := by
    simpa only [← Category.assoc, ← rootsUnityColimitPower_stage_square] using! h
  simpa only [Category.assoc] using! h'

/-- Multiplication is epi in the exact internal commutative group category as well. -/
theorem rootsUnityColimitPower_epi (p : ℕ) [NeZero p] : Epi (rootsUnityColimitPower R p) := by
  haveI : Epi ((CommGrp.forget _).map (rootsUnityColimitPower R p)) :=
    rootsUnityColimitPower_underlying_epi R p
  exact (CommGrp.forget (Sheaf (rootsUnityFlatLfpOverTopology R) (Type (u + 1)))).epi_of_epi_map
    inferInstance
end VasiuICM
