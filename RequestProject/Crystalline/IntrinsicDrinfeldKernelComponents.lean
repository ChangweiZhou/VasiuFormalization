import RequestProject.Crystalline.IntrinsicDrinfeldBasisSplit
import RequestProject.Crystalline.IntrinsicTorsionDivisibility
import RequestProject.Crystalline.DrinfeldSectionArithmetic

/-! # Intrinsic lower torsion in the actual basis components

All component calculations take place in the literal base-changed group
scheme, so they retain the residue-field data of the scheme pullback.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))

/-- Multiplication on the actual pullback carrier over the test scheme. -/
def mulByNOnTest (k : ℕ) : pullback G.hom t ⟶ pullback G.hom t :=
  pullback.lift (pullback.fst G.hom t ≫ G.mulByN k) (pullback.snd G.hom t) (by
    rw [Category.assoc, G.mulByN_comp_hom]
    exact pullback.condition)

@[reassoc (attr := simp)] theorem mulByNOnTest_fst (k : ℕ) :
    G.mulByNOnTest t k ≫ pullback.fst G.hom t =
      pullback.fst G.hom t ≫ G.mulByN k := pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem mulByNOnTest_snd (k : ℕ) :
    G.mulByNOnTest t k ≫ pullback.snd G.hom t = pullback.snd G.hom t :=
  pullback.lift_snd _ _ _

theorem graphOver_mulByNOnTest (a b : T ⟶ G.carrier)
    (ha : a ≫ G.hom = t) (hb : b ≫ G.hom = t)
    (k : ℕ) (hab : a ≫ G.mulByN k = b) :
    graphOver G.hom a ha ≫ G.mulByNOnTest t k = graphOver G.hom b hb := by
  apply pullback.hom_ext
  · rw [Category.assoc, G.mulByNOnTest_fst, ← Category.assoc,
      graphOver_fst, graphOver_fst, hab]
  · rw [Category.assoc, G.mulByNOnTest_snd, graphOver_snd, graphOver_snd]

theorem torsionIdealOver_le_of_dvd [IsSeparated G.hom] {m n : ℕ} (hmn : m ∣ n) :
    G.torsionIdealOver n t ≤ G.torsionIdealOver m t := by
  have h := (G.torsionInclusionOfDvd hmn).le_ker_comp (G.torsionIncl n)
  rw [G.torsionInclusionOfDvd_incl] at h
  exact Scheme.IdealSheafData.comap_mono (pullback.fst G.hom t) h

/-- The zero section of the literal base-changed carrier. -/
def zeroGraphOnTest : T ⟶ pullback G.hom t :=
  graphOver G.hom (t ≫ G.one) (by rw [Category.assoc, G.one_hom, Category.comp_id])

/-- The defining kernel equation remains an equality in the whole pullback. -/
theorem torsionIdeal_mulByNOnTest [IsSeparated G.hom] (m : ℕ) :
    (G.torsionIdealOver m t).subschemeι ≫ G.mulByNOnTest t m =
      ((G.torsionIdealOver m t).subschemeι ≫ pullback.snd G.hom t) ≫
        G.zeroGraphOnTest t := by
  apply pullback.hom_ext
  · rw [Category.assoc, G.mulByNOnTest_fst, Category.assoc]
    change (G.torsionIdealOver m t).subschemeι ≫ pullback.fst G.hom t ≫
      G.mulByN m = ((G.torsionIdealOver m t).subschemeι ≫ pullback.snd G.hom t) ≫
        graphOver G.hom (t ≫ G.one) _ ≫ pullback.fst G.hom t
    rw [graphOver_fst, ← Category.assoc (G.torsionIdealOver m t).subschemeι,
      ← G.torsionIdealToTorsion_incl, Category.assoc, G.torsionIncl_comp_mulByN,
      ← Category.assoc]
    exact congrArg (fun q => q ≫ G.one) (G.isPullback_torsionIdealToTorsion m t).w
  · simp only [Category.assoc, G.mulByNOnTest_snd, zeroGraphOnTest,
      graphOver_snd, Category.comp_id]

theorem IsDrinfeldBasisOver.graph_ranges_disjoint [IsSeparated G.hom]
    [SmoothOfRelativeDimension 1 G.hom] {n : ℕ} [Etale (G.torsion n).hom]
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) :
    Pairwise fun i j : Fin (n * n) =>
      Disjoint (Set.range (graphOver G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q i)))
      (Set.range (graphOver G.hom
        (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q j)
        (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q j))) := by
  haveI : Etale ((G.torsionIdealOver n t).subschemeι ≫ pullback.snd G.hom t) :=
    G.torsionIdealStruct_property (@Etale) n t inferInstance
  have heq : prodKerGraph G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q) =
      G.torsionIdealOver n t := (G.isDrinfeldBasisOver_iff n t P Q).mp h
  haveI : Etale ((prodKerGraph G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q)).subschemeι ≫
        pullback.snd G.hom t) := by
    rw [heq]
    infer_instance
  exact pairwise_disjoint_graphOver_ranges_of_etale_prodKerGraph G.hom _ _

/-- Every point of the lower kernel lies on one of the actual upper basis graphs. -/
theorem IsDrinfeldBasisOver.exists_graph_of_lower_torsion [IsSeparated G.hom]
    {m n : ℕ} (hmn : m ∣ n) {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q)
    (x : (G.torsionIdealOver m t).subscheme) :
    ∃ (i : Fin (n * n)) (y : T),
      graphOver G.hom (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i)
          (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q i) y =
        (G.torsionIdealOver m t).subschemeι x := by
  apply (mem_support_prodKerGraph_iff G.hom
    (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q) _).mp
  have heq : prodKerGraph G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q) =
      G.torsionIdealOver n t := (G.isDrinfeldBasisOver_iff n t P Q).mp h
  rw [heq]
  apply Scheme.IdealSheafData.support_antitone (G.torsionIdealOver_le_of_dvd t hmn)
  change (G.torsionIdealOver m t).subschemeι x ∈
    ((G.torsionIdealOver m t).support : Set ↥(pullback G.hom t : Scheme.{u}))
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨x, rfl⟩

/-- The components meeting the lower kernel have exactly the annihilated indices. -/
theorem IsDrinfeldBasisOver.exists_annihilated_index [IsSeparated G.hom]
    [SmoothOfRelativeDimension 1 G.hom] {m n : ℕ} [NeZero n]
    [Etale (G.torsion n).hom] (hn : 2 ≤ n) (hmn : m ∣ n)
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q)
    (x : (G.torsionIdealOver m t).subscheme) :
    ∃ (v : ZMod n × ZMod n) (y : T), m • v = 0 ∧
      graphOver G.hom
          (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q (DrinfeldIndex.pairEquiv v))
          (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
            (DrinfeldIndex.pairEquiv v)) y = (G.torsionIdealOver m t).subschemeι x := by
  obtain ⟨hP, hQ⟩ := h.generators_pow_eq_one G t hn
  obtain ⟨i, y, hi⟩ := h.exists_graph_of_lower_torsion G t hmn x
  let v : ZMod n × ZMod n := DrinfeldIndex.pairEquiv.symm i
  let a (z : ZMod n × ZMod n) :=
    graphOver G.hom (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
      (DrinfeldIndex.pairEquiv z))
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q (DrinfeldIndex.pairEquiv z))
  have hv : a v y = (G.torsionIdealOver m t).subschemeι x := by
    simpa only [a, v, Equiv.apply_symm_apply] using! hi
  have hy : ((G.torsionIdealOver m t).subschemeι ≫ pullback.snd G.hom t) x = y := by
    rw [Scheme.Hom.comp_apply, ← hv]
    exact congrArg (fun q : T ⟶ T => q y) (graphOver_snd G.hom _ _)
  have ham : a v ≫ G.mulByNOnTest t m = a (m • v) :=
    G.graphOver_mulByNOnTest t _ _ _ _ m (G.basisTuple_mulByN_index t P Q hP hQ v m)
  have ha0 : a 0 = G.zeroGraphOnTest t := by
    apply pullback.hom_ext
    · simp only [a, zeroGraphOnTest, graphOver_fst,
        G.basisTuple_zero_index t P Q hP hQ]
    · simp only [a, zeroGraphOnTest, graphOver_snd]
  have heq : a (m • v) y = a 0 y := by
    calc
      a (m • v) y = G.mulByNOnTest t m (a v y) := by
        exact (congrArg (fun q : T ⟶ pullback G.hom t => q y) ham).symm
      _ = G.mulByNOnTest t m ((G.torsionIdealOver m t).subschemeι x) := congrArg _ hv
      _ = G.zeroGraphOnTest t (((G.torsionIdealOver m t).subschemeι ≫
          pullback.snd G.hom t) x) :=
        congrArg (fun q : (G.torsionIdealOver m t).subscheme ⟶ pullback G.hom t => q x)
          (G.torsionIdeal_mulByNOnTest t m)
      _ = G.zeroGraphOnTest t y := congrArg _ hy
      _ = a 0 y := congrArg (fun q : T ⟶ pullback G.hom t => q y) ha0.symm
  refine ⟨v, y, ?_, hv⟩
  by_contra hm
  have hind : DrinfeldIndex.pairEquiv (m • v) ≠ DrinfeldIndex.pairEquiv (0 : ZMod n × ZMod n) :=
    fun he => hm (DrinfeldIndex.pairEquiv.injective he)
  exact (Set.disjoint_iff_forall_ne.mp (h.graph_ranges_disjoint G t hind))
    ⟨y, rfl⟩ ⟨y, rfl⟩ heq

end VasiuICM.CommGroupSchemeOver
