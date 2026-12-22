import RequestProject.Crystalline.DisjointGraphProductIdeal

/-! # An étale closed subscheme covered by disjoint sections

Open sections and their actual point cover give a coproduct isomorphism.
The exact ideal criterion then recovers the graph-product divisor.
-/

noncomputable section
universe u
open CategoryTheory Limits

namespace AlgebraicGeometry

/-- A disjoint graph cover of an étale closed subscheme determines its exact ideal. -/
theorem prodKerGraph_eq_of_etale_graph_cover
    {C S T : Scheme.{u}} (f : C ⟶ S) [IsSeparated f]
    {t : T ⟶ S} {r : ℕ} (a : Fin r → (T ⟶ C)) (ha : ∀ i, a i ≫ f = t)
    (I : (pullback f t).IdealSheafData)
    [Etale (I.subschemeι ≫ pullback.snd f t)]
    (b : Fin r → (T ⟶ I.subscheme))
    (hb : ∀ i, b i ≫ I.subschemeι = graphOver f (a i) (ha i))
    (hdisj : Pairwise fun i j => Disjoint
      (Set.range (graphOver f (a i) (ha i)))
      (Set.range (graphOver f (a j) (ha j))))
    (hcover : ∀ x : I.subscheme, ∃ i y, graphOver f (a i) (ha i) y = I.subschemeι x) :
    prodKerGraph f a ha = I := by
  have hover (i : Fin r) : b i ≫ (I.subschemeι ≫ pullback.snd f t) = 𝟙 T := by
    rw [← Category.assoc, hb, graphOver_snd]
  haveI : ∀ i, IsClosedImmersion (b i) := fun i => by
    haveI : IsClosedImmersion (b i ≫ I.subschemeι) := by rw [hb]; infer_instance
    exact IsClosedImmersion.of_comp _ I.subschemeι
  haveI : ∀ i, IsOpenImmersion (b i) := fun i => by
    haveI : Etale (b i ≫ (I.subschemeι ≫ pullback.snd f t)) := by
      rw [hover]; infer_instance
    haveI : Etale (b i) := Etale.of_comp _ (I.subschemeι ≫ pullback.snd f t)
    exact IsOpenImmersion.of_flat_of_mono _
  have hdisjb : Pairwise fun i j => Disjoint (Set.range (b i)) (Set.range (b j)) := by
    intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ heq
    have heq' := congrArg I.subschemeι heq
    simp only [← Scheme.Hom.comp_apply, hb] at heq'
    exact (Set.disjoint_iff_forall_ne.mp (hdisj hij)) ⟨x, rfl⟩ ⟨y, rfl⟩ heq'
  haveI : IsOpenImmersion (Sigma.desc b) := isOpenImmersion_sigmaDesc _ b hdisjb
  haveI : IsIso (Sigma.desc b) := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply top_le_iff.mp
    intro x _
    obtain ⟨i, y, hy⟩ := hcover x
    rw [Scheme.Hom.mem_opensRange]
    refine ⟨(Sigma.ι (fun _ : Fin r => T) i) y, ?_⟩
    apply I.subschemeι.isClosedEmbedding.injective
    have key : (Sigma.ι (fun _ : Fin r => T) i ≫ Sigma.desc b) ≫ I.subschemeι =
        graphOver f (a i) (ha i) := by rw [Sigma.ι_desc, hb]
    have key' := congrArg (fun k : T ⟶ pullback f t => k y) key
    simp only [Scheme.Hom.comp_apply] at key'
    exact key'.trans hy
  have h := prodKerGraph_eq_ker_of_isIso_sigmaDesc f a ha I.subschemeι b hb hdisj
  simpa only [Scheme.IdealSheafData.ker_subschemeι] using! h

end AlgebraicGeometry
