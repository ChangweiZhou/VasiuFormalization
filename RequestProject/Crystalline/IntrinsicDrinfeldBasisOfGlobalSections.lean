import RequestProject.Crystalline.IntrinsicDrinfeldBasisKernelGeometry
import RequestProject.Crystalline.EtaleGraphCoverIdeal

/-! # A split intrinsic kernel gives the genuine global divisor basis

The sections must be the actual linear combinations of the chosen generators.
Their disjoint coverage of the intrinsic kernel then recovers the exact ideal,
including its scheme structure. This criterion is over the original base.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

/-- A disjoint, exhaustive family of actual kernel sections, identified with
the donor's linear combinations, supplies its literal divisor equality. -/
theorem isDrinfeldBasisOver_id_of_kernel_sections
    (n : ℕ) [Etale (G.torsion n).hom]
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) G.hom)
    (k : Fin (n * n) → (Spec (CommRingCat.of R) ⟶ (G.torsion n).carrier))
    (hk : ∀ i, k i ≫ (G.torsion n).hom = 𝟙 _)
    (hcomb : ∀ i, k i ≫ G.torsionIncl n =
      G.toAnthropicRelativeGroupLaw.basisTupleOver n (𝟙 _) P Q i)
    (hdisj : Pairwise fun i j => Disjoint (Set.range (k i)) (Set.range (k j)))
    (hcover : ∀ x : (G.torsion n).carrier, ∃ i y, k i y = x) :
    G.IsDrinfeldBasisOver n (𝟙 _) P Q := by
  let t := 𝟙 (Spec (CommRingCat.of R))
  let I := G.torsionIdealOver n t
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  let hpb := G.isPullback_torsionIdealToTorsion n t
  let b (i : Fin (n * n)) : Spec (CommRingCat.of R) ⟶ I.subscheme :=
    hpb.lift (k i) (𝟙 _) (by simpa only [Category.id_comp] using! hk i)
  have hb (i : Fin (n * n)) : b i ≫ I.subschemeι = graphOver G.hom (a i) (ha i) := by
    apply pullback.hom_ext
    · rw [Category.assoc, graphOver_fst,
        ← G.torsionIdealToTorsion_incl n t, ← Category.assoc]
      change (hpb.lift (k i) (𝟙 _) _ ≫ G.torsionIdealToTorsion n t) ≫
        G.torsionIncl n = a i
      rw [hpb.lift_fst]
      exact hcomb i
    · rw [Category.assoc, graphOver_snd]
      exact hpb.lift_snd _ _ _
  have heval (i : Fin (n * n)) (y : Spec (CommRingCat.of R)) :
      pullback.fst G.hom t (graphOver G.hom (a i) (ha i) y) =
        G.torsionIncl n (k i y) := by
    have h := (graphOver_fst G.hom (a i) (ha i)).trans (hcomb i).symm
    exact congrArg (fun q : Spec (CommRingCat.of R) ⟶ G.carrier => q y) h
  have hd : Pairwise fun i j => Disjoint
      (Set.range (graphOver G.hom (a i) (ha i)))
      (Set.range (graphOver G.hom (a j) (ha j))) := by
    intro i j hij
    apply Set.disjoint_iff_forall_ne.mpr
    rintro _ ⟨y, rfl⟩ _ ⟨z, rfl⟩ h
    have hh := congrArg (pullback.fst G.hom t) h
    rw [heval, heval] at hh
    exact (Set.disjoint_iff_forall_ne.mp (hdisj hij)) ⟨y, rfl⟩ ⟨z, rfl⟩
      ((G.torsionIncl n).isClosedEmbedding.injective hh)
  have hc (x : I.subscheme) :
      ∃ i y, graphOver G.hom (a i) (ha i) y = I.subschemeι x := by
    obtain ⟨i, y, hy⟩ := hcover (G.torsionIdealToTorsion n t x)
    refine ⟨i, y, (pullback.fst G.hom t).isOpenEmbedding.injective ?_⟩
    rw [heval, hy]
    exact congrArg (fun q : I.subscheme ⟶ G.carrier => q x)
      (G.torsionIdealToTorsion_incl n t)
  haveI : Etale (I.subschemeι ≫ pullback.snd G.hom t) :=
    G.torsionIdealStruct_property (@Etale) n t inferInstance
  apply (G.isDrinfeldBasisOver_iff n t P Q).mpr
  exact prodKerGraph_eq_of_etale_graph_cover G.hom a ha I b hb hd hc

end VasiuICM.CommGroupSchemeOver
