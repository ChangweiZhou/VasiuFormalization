import RequestProject.Crystalline.IntrinsicDrinfeldPairBaseChange

/-! # Detecting the exact basis ideal by the universal section cover

The literal basis condition on every test scheme is equivalent to disjoint
coverage by the base-changed universal torsion-combination sections.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable [SmoothOfRelativeDimension 1 G.hom] (n : ℕ)
variable [IsFinite (G.torsion n).hom] [Etale (G.torsion n).hom]
variable {T : Scheme.{u}} (v : T ⟶ G.torsionPairCarrier n)

theorem torsionPairBasisIdeal_comap_eq_bot_iff_disjoint_cover :
    (G.torsionPairBasisIdeal n).comap v = ⊥ ↔
      (Pairwise fun i j => Disjoint
        (Set.range (G.torsionPairKernelPullbackSection n v i))
        (Set.range (G.torsionPairKernelPullbackSection n v j))) ∧
      ∀ x : (pullback (G.torsionPairKernelStruct n) v : Scheme.{u}),
        ∃ i y, G.torsionPairKernelPullbackSection n v i y = x := by
  rw [G.torsionPairBasisIdeal_comap_eq_bot_iff]
  let t := v ≫ G.torsionPairStruct n
  let P := schemeHomOverComp v rfl (G.torsionPairLeft n)
  let Q := schemeHomOverComp v rfl (G.torsionPairRight n)
  let I := G.torsionIdealOver n t
  let e := G.torsionPairKernelPullbackIso n v
  let b := G.torsionPairKernelPullbackSection n v
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hfac (i : Fin (n * n)) : (b i ≫ e.hom) ≫ I.subschemeι =
      graphOver G.hom (a i) (ha i) :=
    G.torsionPairKernelPullbackSection_graph n v i
  have hinj : Function.Injective (fun x => I.subschemeι (e.hom x)) :=
    I.subschemeι.isClosedEmbedding.injective.comp
      e.hom.isOpenEmbedding.injective
  have heval (i : Fin (n * n)) (y : T) :
      I.subschemeι (e.hom (b i y)) = graphOver G.hom (a i) (ha i) y := by
    simpa only [Scheme.Hom.comp_apply] using!
      congrArg (fun q : T ⟶ pullback G.hom t => q y) (hfac i)
  constructor
  · intro h
    have hd := h.graph_ranges_disjoint G t
    refine ⟨?_, ?_⟩
    · intro i j hij
      apply Set.disjoint_iff_forall_ne.mpr
      rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hb
      have hh := congrArg (fun x => I.subschemeι (e.hom x)) hb
      change I.subschemeι (e.hom (b i y)) = I.subschemeι (e.hom (b j z)) at hh
      rw [heval, heval] at hh
      exact (Set.disjoint_iff_forall_ne.mp (hd hij)) ⟨y, rfl⟩ ⟨z, rfl⟩ hh
    · intro x
      obtain ⟨i, y, hy⟩ := h.exists_graph_of_lower_torsion G t (dvd_refl n) (e.hom x)
      refine ⟨i, y, hinj ?_⟩
      exact (heval i y).trans hy
  · rintro ⟨hd, hc⟩
    haveI : Etale (I.subschemeι ≫ pullback.snd G.hom t) :=
      G.torsionIdealStruct_property (@Etale) n t inferInstance
    apply (G.isDrinfeldBasisOver_iff n t P Q).mpr
    change prodKerGraph G.hom a ha = I
    apply prodKerGraph_eq_of_etale_graph_cover G.hom a ha I (fun i => b i ≫ e.hom) hfac
    · intro i j hij
      apply Set.disjoint_iff_forall_ne.mpr
      rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ hh
      have hb : b i y = b j z := hinj ((heval i y).trans (hh.trans (heval j z).symm))
      exact (Set.disjoint_iff_forall_ne.mp (hd hij)) ⟨y, rfl⟩ ⟨z, rfl⟩ hb
    · intro x
      obtain ⟨i, y, hy⟩ := hc (e.inv x)
      refine ⟨i, y, ?_⟩
      rw [← heval, hy]
      have hx : e.hom (e.inv x) = x :=
        congrArg (fun q : I.subscheme ⟶ I.subscheme => q x) e.inv_hom_id
      exact congrArg I.subschemeι hx

end VasiuICM.CommGroupSchemeOver
