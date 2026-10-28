import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! Finite biproduct transport of an actual natural transformation.
The equality with the canonical biproduct map is proved from naturality. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits
namespace VasiuICM
variable {C : Type u} {D : Type v} [Category C] [Category D]
  [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
  {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

theorem natTrans_isIso_app_finite_biproduct {J : Type} [Fintype J]
    (B : J → C) [∀ j, IsIso (α.app (B j))] : IsIso (α.app (⨁ B)) := by
  let E := F.mapBiproduct B ≪≫
    biproduct.mapIso (fun j => asIso (α.app (B j))) ≪≫ (G.mapBiproduct B).symm
  have hcomm : α.app (⨁ B) ≫ (G.mapBiproduct B).hom =
      (F.mapBiproduct B).hom ≫ (biproduct.mapIso (fun j => asIso (α.app (B j)))).hom := by
    apply biproduct.hom_ext
    intro j
    have hG : (G.mapBiproduct B).hom ≫ biproduct.π (G.obj ∘ B) j =
        G.map (biproduct.π B j) :=
      biproduct.lift_π (f := G.obj ∘ B) (fun k => G.map (biproduct.π B k)) j
    have hF : (F.mapBiproduct B).hom ≫ biproduct.π (F.obj ∘ B) j =
        F.map (biproduct.π B j) :=
      biproduct.lift_π (f := F.obj ∘ B) (fun k => F.map (biproduct.π B k)) j
    have hB : (biproduct.mapIso (fun k => asIso (α.app (B k)))).hom ≫
        biproduct.π (G.obj ∘ B) j = biproduct.π (F.obj ∘ B) j ≫ α.app (B j) :=
      biproduct.map_π (f := F.obj ∘ B) (g := G.obj ∘ B) (fun k => α.app (B k)) j
    rw [Category.assoc,hG,Category.assoc,hB,← Category.assoc,hF]
    exact (α.naturality (biproduct.π B j)).symm
  have heq : α.app (⨁ B) = E.hom := by
    apply (cancel_mono (G.mapBiproduct B).hom).mp
    simpa only [E,Iso.trans_hom,Iso.symm_hom,Category.assoc,
      Iso.inv_hom_id,Category.comp_id] using hcomm
  rw [heq]
  infer_instance

theorem natTrans_isIso_app_transport {A B : C} (e : A ≅ B)
    [IsIso (α.app A)] : IsIso (α.app B) := by
  have heq : α.app B = F.map e.inv ≫ α.app A ≫ G.map e.hom := by
    rw [← α.naturality e.hom,← Category.assoc,← F.map_comp,
      e.inv_hom_id,F.map_id,Category.id_comp]
  rw [heq]
  infer_instance

end VasiuICM
#print axioms VasiuICM.natTrans_isIso_app_finite_biproduct
#print axioms VasiuICM.natTrans_isIso_app_transport
