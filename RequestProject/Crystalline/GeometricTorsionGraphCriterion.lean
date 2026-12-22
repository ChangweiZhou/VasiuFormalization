import RequestProject.Crystalline.GeometricSectionCoverDescent
import RequestProject.Crystalline.IntrinsicDrinfeldLevelLowering

/-! # The exact torsion graph ideal from geometric enumeration

The sections and annihilation equations are on the original group scheme.
Their geometric-point enumeration yields equality with the literal kernel
ideal by the accepted open-section cover and graph-product criteria.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- An annihilated original section, regarded as an actual kernel section. -/
def annihilatedKernelSection (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (hP : P.1 ≫ G.mulByN n = (𝟙 _) ≫ G.one) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (G.torsion n).hom :=
  ⟨pullback.lift P.1 (𝟙 _) hP, pullback.lift_snd _ _ _⟩

@[reassoc] theorem annihilatedKernelSection_incl (n : ℕ)
    (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (hP : P.1 ≫ G.mulByN n = (𝟙 _) ≫ G.one) :
    (G.annihilatedKernelSection n P hP).1 ≫ G.torsionIncl n = P.1 :=
  pullback.lift_fst _ _ _

/-- The pointwise geometric enumeration determines the original exact ideal. -/
theorem prodKerGraph_eq_torsion_of_geometric_enumeration [IsSeparated G.hom]
    (n r : ℕ) [Etale (G.torsion n).hom]
    (P : Fin r → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (hP : ∀ i, (P i).1 ≫ G.mulByN n = (𝟙 _) ≫ G.one)
    (hgeo : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R)),
      Function.Bijective (geometricSectionMap (G.torsion n).hom
        (fun (i : Fin r) => G.annihilatedKernelSection n (P i) (hP i)) t)) :
    prodKerGraph G.hom (fun i => (P i).1) (fun i => (P i).2) =
      G.torsionIdealOver n (𝟙 (Spec (CommRingCat.of R))) := by
  let s := fun (i : Fin r) => G.annihilatedKernelSection n (P i) (hP i)
  obtain ⟨hdisj, hcover⟩ :=
    etaleSections_disjoint_cover_of_geometric_bijective (G.torsion n).hom s hgeo
  let I := G.torsionIdealOver n (𝟙 (Spec (CommRingCat.of R)))
  let c := G.torsionIdealToTorsion n (𝟙 (Spec (CommRingCat.of R)))
  haveI : IsIso c :=
    (G.isPullback_torsionIdealToTorsion n (𝟙 _)).isIso_fst_of_isIso
  let b (i : Fin r) := G.torsionSectionToIdeal (𝟙 _) n (P i) (hP i)
  have hb (i : Fin r) : b i ≫ I.subschemeι =
      graphOver G.hom (P i).1 (P i).2 :=
    G.torsionSectionToIdeal_subschemeι (𝟙 _) n (P i) (hP i)
  have hc (i : Fin r) : b i ≫ c = (s i).1 :=
    (G.isPullback_torsionIdealToTorsion n (𝟙 _)).lift_fst _ _ _
  have hgraphs : Pairwise fun i j => Disjoint
      (Set.range (graphOver G.hom (P i).1 (P i).2))
      (Set.range (graphOver G.hom (P j).1 (P j).2)) := by
    intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ heq
    have heq' : b i y = b j z := by
      apply I.subschemeι.isClosedEmbedding.injective
      change (b i ≫ I.subschemeι) y = (b j ≫ I.subschemeι) z
      rw [hb, hb]
      exact heq
    have hs : (s i).1 y = (s j).1 z := by
      have hh := congrArg c heq'
      simpa only [← Scheme.Hom.comp_apply, hc] using! hh
    exact (Set.disjoint_iff_forall_ne.mp (hdisj hij)) ⟨y, rfl⟩ ⟨z, rfl⟩ hs
  have hcovered : ∀ x : I.subscheme, ∃ i y,
      graphOver G.hom (P i).1 (P i).2 y = I.subschemeι x := by
    intro x
    obtain ⟨i, y, hy⟩ := hcover (c x)
    have hbxy : b i y = x := by
      apply c.homeomorph.injective
      change (b i ≫ c) y = c x
      rw [hc]
      exact hy
    refine ⟨i, y, ?_⟩
    rw [← hb]
    change I.subschemeι (b i y) = I.subschemeι x
    rw [hbxy]
  haveI : Etale (I.subschemeι ≫ pullback.snd G.hom (𝟙 _)) :=
    G.torsionIdealStruct_property (@Etale) n (𝟙 _) inferInstance
  exact prodKerGraph_eq_of_etale_graph_cover G.hom
    (fun i => (P i).1) (fun i => (P i).2) I b hb hgraphs hcovered

end VasiuICM.CommGroupSchemeOver
