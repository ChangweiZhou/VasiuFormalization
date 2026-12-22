import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Reuse.AnthropicDivisorProduct
import RequestProject.Reuse.AnthropicDrinfeldBasisKernel
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Étale products of Cartier graphs have disjoint sections

An individual graph embeds openly in the étale graph-product subscheme.
On a Cartier chart inside this open image, its regular generator already
vanishes in the product quotient. Cancelling that generator forces the
remaining ideal product to be the unit ideal. A second graph cannot meet it.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace AlgebraicGeometry

theorem ideal_eq_top_of_regular_mem_span_mul {R : Type u} [CommRing R]
    {g : R} (hg : g ∈ nonZeroDivisors R) (J : Ideal R)
    (h : g ∈ Ideal.span {g} * J) : J = ⊤ := by
  obtain ⟨z, hz, hgz⟩ := Ideal.mem_span_singleton_mul.mp h
  have hz1 : z = 1 := by
    apply sub_eq_zero.mp
    apply (mem_nonZeroDivisors_iff.mp hg).2 (z - 1)
    rw [sub_mul, one_mul, mul_comm z g, hgz, sub_self]
  exact (Ideal.eq_top_iff_one J).mpr (hz1 ▸ hz)

theorem graphProduct_eval_comp_eq {X Y Z : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (h : a ≫ b = c) (x : X) :
    b (a x) = c x := by
  simpa only [Scheme.Hom.comp_apply] using! congrArg (fun m : X ⟶ Z => m x) h

variable {C S T : Scheme.{u}} (f : C ⟶ S) [IsSeparated f]
    {t : T ⟶ S} {r : ℕ}

theorem graphFactorInclusion_isOpenImmersion
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    [Etale ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)] (i : Fin r) :
    IsOpenImmersion (Scheme.IdealSheafData.inclusion
      (AnthropicBasisKernelAux.prodKerGraph_le f a ha i)) := by
  let k := Scheme.IdealSheafData.inclusion
    (AnthropicBasisKernelAux.prodKerGraph_le f a ha i)
  haveI : IsClosedImmersion k := AnthropicDivisorSum.isClosedImmersion_inclusion _
  haveI : Etale (k ≫ ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)) := by
    dsimp only [k]
    rw [← Category.assoc, Scheme.IdealSheafData.inclusion_subschemeι]
    infer_instance
  haveI : Etale k := Etale.of_comp k
    ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)
  exact IsOpenImmersion.of_flat_of_mono k

/-- The graph ranges cannot meet if their full Cartier product is étale. -/
theorem pairwise_disjoint_graphOver_ranges_of_etale_prodKerGraph
    [SmoothOfRelativeDimension 1 f]
    (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    [Etale ((prodKerGraph f a ha).subschemeι ≫ pullback.snd f t)] :
    Pairwise fun i j => Disjoint (Set.range (graphOver f (a i) (ha i)))
      (Set.range (graphOver f (a j) (ha j))) := by
  classical
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨y, hy⟩ ⟨y', hy'⟩
  let K : (pullback f t).IdealSheafData := prodKerGraph f a ha
  let D : RelEffCartierDiv f 1 t := RelEffCartierDiv.ofPoint f (a i) (ha i)
  have hKD : K ≤ D.I := AnthropicBasisKernelAux.prodKerGraph_le f a ha i
  let k : D.I.subscheme ⟶ K.subscheme := Scheme.IdealSheafData.inclusion hKD
  haveI : IsOpenImmersion k := graphFactorInclusion_isOpenImmersion f a ha i
  let z : K.subscheme := k ((graphOver f (a i) (ha i)).toImage y)
  have hk : k ≫ K.subschemeι = D.I.subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι hKD
  have hz : K.subschemeι z = x := by
    calc
      K.subschemeι z = D.I.subschemeι ((graphOver f (a i) (ha i)).toImage y) :=
        graphProduct_eval_comp_eq k K.subschemeι D.I.subschemeι hk
          ((graphOver f (a i) (ha i)).toImage y)
      _ = graphOver f (a i) (ha i) y :=
        graphProduct_eval_comp_eq (graphOver f (a i) (ha i)).toImage
          (graphOver f (a i) (ha i)).imageι (graphOver f (a i) (ha i))
          (Scheme.Hom.toImage_imageι (graphOver f (a i) (ha i))) y
      _ = x := hy
  have hzrange : z ∈ k.opensRange := by
    rw [Scheme.Hom.mem_opensRange]
    exact ⟨(graphOver f (a i) (ha i)).toImage y, rfl⟩
  obtain ⟨O, hO, hpre⟩ :=
    K.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp k.opensRange.2
  have hxO : x ∈ O := by
    rw [← hz]
    change z ∈ K.subschemeι ⁻¹' O
    rw [hpre]
    exact hzrange
  haveI := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
  haveI : SmoothOfRelativeDimension 1 (pullback.snd f t) :=
    MorphismProperty.pullback_snd _ _ inferInstance
  haveI : Fact D.I.IsInvertible :=
    ⟨Scheme.Hom.isInvertible_ker_of_comp_eq_id (graphOver f (a i) (ha i))
      (graphOver_snd f (a i) (ha i))⟩
  obtain ⟨W, hxW, hWO, g, hg, hspan⟩ :=
    AnthropicDivisorSum.exists_affineOpen_le_span_nonZeroDivisor D
      (V₀ := ⟨O, hO⟩) hxO
  have hV : K.subschemeι ⁻¹ᵁ W.1 ≤ k.opensRange := by
    intro w hw
    change w ∈ (k.opensRange : Set K.subscheme)
    have hwO : w ∈ K.subschemeι ⁻¹' O := hWO hw
    exact (congrArg (fun U : Set K.subscheme => w ∈ U) hpre).mp hwO
  haveI : IsIso (k.app (K.subschemeι ⁻¹ᵁ W.1)) := k.isIso_app _ hV
  have hkinj : Function.Injective (k.app (K.subschemeι ⁻¹ᵁ W.1)).hom :=
    (ConcreteCategory.bijective_of_isIso (k.app (K.subschemeι ⁻¹ᵁ W.1))).1
  have hgD : g ∈ D.I.ideal W := by
    rw [hspan]
    exact Ideal.mem_span_singleton_self g
  have hzero : (k.app (K.subschemeι ⁻¹ᵁ W.1)).hom
      ((K.subschemeObjIso W).inv.hom (Ideal.Quotient.mk (K.ideal W) g)) = 0 :=
    (AnthropicDivisorSum.inclusion_app_mk_eq_zero_iff hKD W g).mpr hgD
  have hsection : (K.subschemeObjIso W).inv.hom
      (Ideal.Quotient.mk (K.ideal W) g) = 0 :=
    hkinj (hzero.trans (map_zero (k.app (K.subschemeι ⁻¹ᵁ W.1)).hom).symm)
  have hquot : Ideal.Quotient.mk (K.ideal W) g = 0 :=
    (ConcreteCategory.bijective_of_isIso (K.subschemeObjIso W).inv).1
      (hsection.trans (map_zero (K.subschemeObjIso W).inv.hom).symm)
  have hgK : g ∈ K.ideal W := Ideal.Quotient.eq_zero_iff_mem.mp hquot
  let J : Ideal Γ(pullback f t, W.1) :=
    ∏ l ∈ Finset.univ.erase i, (graphOver f (a l) (ha l)).ker.ideal W
  have hK : K.ideal W = D.I.ideal W * J := by
    change (prodKerGraph f a ha).ideal W = _
    rw [ideal_prodKerGraph]
    exact (Finset.mul_prod_erase Finset.univ
      (fun l => (graphOver f (a l) (ha l)).ker.ideal W) (Finset.mem_univ i)).symm
  have hJ : J = ⊤ := ideal_eq_top_of_regular_mem_span_mul hg J (by
    rw [hK, hspan] at hgK
    exact hgK)
  have hJle : J ≤ (graphOver f (a j) (ha j)).ker.ideal W :=
    Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.mpr
      ⟨Ne.symm hij, Finset.mem_univ j⟩))
  have htop : (graphOver f (a j) (ha j)).ker.ideal W = ⊤ :=
    top_le_iff.mp (hJ ▸ hJle)
  have hxsupport : x ∈ (graphOver f (a j) (ha j)).ker.support := by
    exact (graphOver f (a j) (ha j)).range_subset_ker_support ⟨y', hy'⟩
  have hxzero := ((graphOver f (a j) (ha j)).ker.mem_support_iff_of_mem hxW).mp hxsupport
  rw [htop] at hxzero
  change x ∈ (pullback f t).zeroLocus (U := W.1) Set.univ at hxzero
  rw [Scheme.zeroLocus_univ] at hxzero
  exact hxzero hxW

end AlgebraicGeometry
