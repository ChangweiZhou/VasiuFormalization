import Mathlib.CategoryTheory.Iso

/-! Comparison from two PROVED invariant descent universal properties.
The application supplies the actual saturated-restriction descent theorems;
this lemma does not assert existence of any geometric quotient. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
universe u v w
open CategoryTheory
namespace VasiuICM

theorem uniqueInvariantDescentComparison_exists_iso
    {C : Type u} [Category.{v} C] {X Y A B : C} {ι : Type w}
    (e : X ≅ Y) (q : X ⟶ A) (r : Y ⟶ B)
    (a : ι → (X ⟶ X)) (b : ι → (Y ⟶ Y))
    (ha : ∀ i, a i ≫ q = q) (hb : ∀ i, b i ≫ r = r)
    (he : ∀ i, a i ≫ e.hom = e.hom ≫ b i)
    (dq : ∀ {Z : C} (f : X ⟶ Z), (∀ i, a i ≫ f = f) → ∃! g : A ⟶ Z, q ≫ g = f)
    (dr : ∀ {Z : C} (f : Y ⟶ Z), (∀ i, b i ≫ f = f) → ∃! g : B ⟶ Z, r ≫ g = f) :
    ∃ E : A ≅ B, q ≫ E.hom = e.hom ≫ r ∧ r ≫ E.inv = e.inv ≫ q := by
  have hei (i : ι) : b i ≫ e.inv = e.inv ≫ a i := by
    have h := congrArg (fun f => e.inv ≫ f ≫ e.inv) (he i)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, Category.comp_id] using h.symm
  obtain ⟨f,hf,_⟩ := dq (e.hom ≫ r) (fun i => by
    rw [← Category.assoc, he, Category.assoc, hb])
  obtain ⟨g,hg,_⟩ := dr (e.inv ≫ q) (fun i => by
    rw [← Category.assoc, hei, Category.assoc, ha])
  have hfg : f ≫ g = 𝟙 A := by
    obtain ⟨k,hk,hunique⟩ := dq q ha
    have hcomp : q ≫ (f ≫ g) = q := by
      rw [← Category.assoc, hf, Category.assoc, hg, Iso.hom_inv_id_assoc]
    exact (hunique (f ≫ g) hcomp).trans
      (hunique (𝟙 A) (Category.comp_id q)).symm
  have hgf : g ≫ f = 𝟙 B := by
    obtain ⟨k,hk,hunique⟩ := dr r hb
    have hcomp : r ≫ (g ≫ f) = r := by
      rw [← Category.assoc, hg, Category.assoc, hf, Iso.inv_hom_id_assoc]
    exact (hunique (g ≫ f) hcomp).trans
      (hunique (𝟙 B) (Category.comp_id r)).symm
  exact ⟨⟨f,g,hfg,hgf⟩,hf,hg⟩

#print axioms uniqueInvariantDescentComparison_exists_iso
end VasiuICM
