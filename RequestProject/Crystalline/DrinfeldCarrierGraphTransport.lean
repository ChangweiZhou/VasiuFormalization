import RequestProject.Reuse.AnthropicGraphBaseChange

/-! # Exact graph-ideal transport along a carrier isomorphism

This changes the group carrier while retaining the test scheme and base map.
The graph-product identity holds over arbitrary schemes, including nonreduced
ones; no pointwise replacement of the ideal equality is used.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits

namespace VasiuICM.DrinfeldCarrierTransport

variable {X Y S T : Scheme.{u}}

/-- The actual base change of a carrier comparison over the same base. -/
def carrierMap (p : X ⟶ S) (q : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) : pullback p t ⟶ pullback q t :=
  pullback.map p t q t e.hom (𝟙 T) (𝟙 S)
    (by simpa using! he.symm) (by simp)

instance carrierMap_isIso (p : X ⟶ S) (q : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) : IsIso (carrierMap p q e he t) := by
  unfold carrierMap
  exact pullback.map_isIso _ _ _ _ _ _ _ _ _

@[reassoc (attr := simp)] theorem carrierMap_fst
    (p : X ⟶ S) (q : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) :
    carrierMap p q e he t ≫ pullback.fst q t = pullback.fst p t ≫ e.hom := by
  simp only [carrierMap, pullback.map, pullback.lift_fst]

@[reassoc (attr := simp)] theorem carrierMap_snd
    (p : X ⟶ S) (q : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) :
    carrierMap p q e he t ≫ pullback.snd q t = pullback.snd p t := by
  simp only [carrierMap, pullback.map, pullback.lift_snd, Category.comp_id]

theorem graphOver_comp_carrierMap
    (p : X ⟶ S) (q : Y ⟶ S) (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = t) :
    graphOver p a ha ≫ carrierMap p q e he t =
      graphOver q (a ≫ e.hom) (by rw [Category.assoc, he, ha]) := by
  apply pullback.hom_ext <;> simp

/-- Kernel ideals retain the literal closed immersion in a cartesian square. -/
theorem ker_comap_of_isPullback {Z Z' : Scheme.{u}}
    {i : Z ⟶ X} {j : Z' ⟶ Y} {a : Z ⟶ Z'} {f : X ⟶ Y}
    [IsClosedImmersion j] (h : IsPullback i a f j) : j.ker.comap f = i.ker := by
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← h.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

theorem graphKer_comap_carrierMap
    (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated q] (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) (a : T ⟶ X) (ha : a ≫ p = t) :
    (graphOver q (a ≫ e.hom) (by rw [Category.assoc, he, ha])).ker.comap
        (carrierMap p q e he t) = (graphOver p a ha).ker := by
  apply ker_comap_of_isPullback
    (a := 𝟙 T)
  exact IsPullback.of_vert_isIso
    ⟨by simpa using! graphOver_comp_carrierMap p q e he t a ha⟩

theorem comap_finsetProd {ι : Type*} (s : Finset ι)
    (I : ι → Y.IdealSheafData) (f : X ⟶ Y) :
    (∏ i ∈ s, I i).comap f = ∏ i ∈ s, (I i).comap f := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem prodKerGraph_comap_carrierMap
    (p : X ⟶ S) (q : Y ⟶ S) [IsSeparated q] (e : X ≅ Y)
    (he : e.hom ≫ q = p) (t : T ⟶ S) {n : ℕ}
    (a : Fin n → (T ⟶ X)) (ha : ∀ i, a i ≫ p = t) :
    (prodKerGraph q (fun i => a i ≫ e.hom)
      (fun i => by rw [Category.assoc, he, ha])).comap (carrierMap p q e he t) =
      prodKerGraph p a ha := by
  simp only [prodKerGraph_eq_prod, comap_finsetProd]
  apply Finset.prod_congr rfl
  intro i hi
  exact graphKer_comap_carrierMap p q e he t (a i) (ha i)

/-- Pullback of ideal sheaves along an isomorphism reflects exact equality. -/
theorem comap_injective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Injective (fun I : Y.IdealSheafData => I.comap f) := by
  intro I J h
  have hi := congrArg (fun K : X.IdealSheafData => K.comap (inv f)) h
  simpa only [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id,
    Scheme.IdealSheafData.comap_id] using hi

end VasiuICM.DrinfeldCarrierTransport
