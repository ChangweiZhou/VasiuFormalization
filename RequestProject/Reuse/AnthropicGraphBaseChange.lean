/-
Copyright 2026 Anthropic, PBC. Released under Apache-2.0.
See RequestProject/Reuse/Anthropic/LICENSE and NOTICE.
Adapted from P2M/Sol/S_AlgebraicGeometry_RelEffCartierDiv_pullbackAlong_ofPoint.lean
and P2M/Sol/S_AlgebraicGeometry_prodKerGraph_comap_mapOnProdOver.lean,
anthropics/fermats-last-theorem commit 6e837e75355538c7f80bab5b956861e86c4eacc2.
Modified 2026-10-09: explicit local imports and original root theorem names;
P2M packaging removed. The graph/base-change proofs are retained.
-/
import RequestProject.Reuse.AnthropicRelativeDivisor
import RequestProject.Reuse.AnthropicIdealSheafComapMul

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry
namespace RelEffCartierDiv.OfPointNaturality

variable {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) {T T' : Scheme.{u}}
  {g : T ⟶ S} {g' : T' ⟶ S}

theorem isPullback_graphOver_comp [IsSeparated f] (a : T' ⟶ 𝒞) (ha : a ≫ f = g')
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    IsPullback (graphOver f (φ ≫ a) (by rw [Category.assoc, ha, hφ])) φ
      (mapOnProdOver f φ hφ) (graphOver f a ha) := by
  have s : IsPullback (graphOver f (φ ≫ a) (by rw [Category.assoc, ha, hφ]) ≫ pullback.snd f g)
      φ φ (graphOver f a ha ≫ pullback.snd f g') := by
    rw [graphOver_snd, graphOver_snd]
    exact IsPullback.of_horiz_isIso ⟨by simp⟩
  refine IsPullback.of_right s ?_ (isPullback_mapOnProdOver f φ hφ).flip
  apply pullback.hom_ext <;> simp

end RelEffCartierDiv.OfPointNaturality

theorem RelEffCartierDiv.pullbackAlong_ofPoint
    {𝒞 S : Scheme.{u}} (f : 𝒞 ⟶ S) [IsSeparated f]
    {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (a : T' ⟶ 𝒞) (ha : a ≫ f = g') (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    (RelEffCartierDiv.ofPoint f a ha).pullbackAlong φ hφ =
      RelEffCartierDiv.ofPoint f (φ ≫ a) (by rw [Category.assoc, ha, hφ]) := by
  refine RelEffCartierDiv.ext ?_
  change (graphOver f a ha).ker.comap (mapOnProdOver f φ hφ) = (graphOver f (φ ≫ a) _).ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← (RelEffCartierDiv.OfPointNaturality.isPullback_graphOver_comp
      f a ha φ hφ).isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso]

namespace ProdKerGraphNaturality

variable {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f]
  {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}

theorem ker_graphOver_comap (a : T' ⟶ 𝒞) (ha : a ≫ f = g') (φ : T ⟶ T')
    (hφ : φ ≫ g' = g) :
    (graphOver f a ha).ker.comap (mapOnProdOver f φ hφ) =
      (graphOver f (φ ≫ a) (by rw [Category.assoc, ha, hφ])).ker :=
  congrArg RelEffCartierDiv.I (RelEffCartierDiv.pullbackAlong_ofPoint f a ha φ hφ)

omit [IsSeparated f] in
theorem comap_finsetProd {ι : Type*} (s : Finset ι)
    (I : ι → (pullback f g').IdealSheafData) (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    (∏ i ∈ s, I i).comap (mapOnProdOver f φ hφ) =
      ∏ i ∈ s, (I i).comap (mapOnProdOver f φ hφ) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.comap_mul, ih]

theorem prodKerGraph_comap {r : ℕ} (a : Fin r → (T' ⟶ 𝒞))
    (ha : ∀ i, a i ≫ f = g') (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    (prodKerGraph f a ha).comap (mapOnProdOver f φ hφ) =
      prodKerGraph f (fun i => φ ≫ a i) (fun i => by rw [Category.assoc, ha, hφ]) := by
  simp only [prodKerGraph_eq_prod, comap_finsetProd, ker_graphOver_comap]

end ProdKerGraphNaturality

theorem prodKerGraph_comap_mapOnProdOver
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsSeparated f]
    {r : ℕ} {T T' : Scheme.{u}} {g : T ⟶ S} {g' : T' ⟶ S}
    (a : Fin r → (T' ⟶ 𝒞)) (ha : ∀ i, a i ≫ f = g')
    (φ : T ⟶ T') (hφ : φ ≫ g' = g) :
    (prodKerGraph f a ha).comap (mapOnProdOver f φ hφ) =
      prodKerGraph f (fun i => φ ≫ a i) (fun i => by rw [Category.assoc, ha, hφ]) :=
  ProdKerGraphNaturality.prodKerGraph_comap a ha φ hφ

end AlgebraicGeometry
