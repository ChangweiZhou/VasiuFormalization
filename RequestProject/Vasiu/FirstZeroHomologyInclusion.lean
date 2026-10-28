import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Canonical native homology representatives when the incoming map is
zero. These lemmas provide map readbacks, not a completion assumption. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {R : Type u} [CommRing R]

def firstZeroHomologyInclusion (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0) :
    S.homology ⟶ S.X₂ := (S.asIsoHomologyπ hf).inv ≫ S.iCycles

instance firstZeroHomologyInclusion_mono (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0) :
    Mono (firstZeroHomologyInclusion S hf) := by
  dsimp [firstZeroHomologyInclusion]
  infer_instance

@[reassoc (attr := simp)] theorem firstZeroHomologyInclusion_π
    (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0) :
    S.homologyπ ≫ firstZeroHomologyInclusion S hf = S.iCycles := by
  simp [firstZeroHomologyInclusion]

@[reassoc] theorem firstZeroHomologyInclusion_naturality
    {S T : ShortComplex (ModuleCat.{u} R)} (φ : S ⟶ T) (hS : S.f = 0) (hT : T.f = 0) :
    ShortComplex.homologyMap φ ≫ firstZeroHomologyInclusion T hT =
      firstZeroHomologyInclusion S hS ≫ φ.τ₂ := by
  apply (cancel_epi S.homologyπ).mp
  rw [ShortComplex.homologyπ_naturality_assoc, firstZeroHomologyInclusion_π,
    ← Category.assoc, firstZeroHomologyInclusion_π, ShortComplex.cyclesMap_i]

@[reassoc] theorem firstZeroHomologyInclusion_data
    (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0) (h : S.LeftHomologyData) :
    h.π ≫ h.homologyIso.inv ≫ firstZeroHomologyInclusion S hf = h.i := by
  rw [h.π_comp_homologyIso_inv_assoc, firstZeroHomologyInclusion_π,
    h.cyclesIso_inv_comp_iCycles]

variable {T : Type u} [CommRing T]

theorem firstZeroHomologyInclusion_map
    (S : ShortComplex (ModuleCat.{u} R)) (hf : S.f = 0)
    (F : ModuleCat.{u} R ⥤ ModuleCat.{u} T) [F.PreservesZeroMorphisms]
    [F.PreservesHomology] [F.PreservesEpimorphisms]
    (hfF : (S.map F).f = 0) :
    (S.mapHomologyIso F).inv ≫ firstZeroHomologyInclusion (S.map F) hfF =
      F.map (firstZeroHomologyInclusion S hf) := by
  let h := S.homologyData.left
  have hcancel : F.map h.homologyIso.inv ≫ (S.mapHomologyIso F).inv =
      (h.map F).homologyIso.inv := by
    rw [h.mapHomologyIso_eq F]
    simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc,
      ← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  apply (cancel_epi (F.map (h.π ≫ h.homologyIso.inv))).mp
  simp only [F.map_comp, Category.assoc]
  rw [reassoc_of% hcancel]
  have hm := firstZeroHomologyInclusion_data (S.map F) hfF (h.map F)
  change F.map h.π ≫ (h.map F).homologyIso.inv ≫
    firstZeroHomologyInclusion (S.map F) hfF = _ at hm
  rw [hm]
  rw [← F.map_comp, ← F.map_comp, firstZeroHomologyInclusion_data]
  rfl

end VasiuICM
#print axioms VasiuICM.firstZeroHomologyInclusion_naturality
#print axioms VasiuICM.firstZeroHomologyInclusion_map
