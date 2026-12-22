import RequestProject.Crystalline.IntrinsicDrinfeldKernelComponents
import RequestProject.Crystalline.FiniteEtaleGeometricSectionCover

/-! # Coordinates in a genuine intrinsic Drinfeld basis

The original divisor equality gives unique modular coordinates on geometric
sections of the original intrinsic torsion. These are the actual section
combinations used by level forgetting.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

section Injective
variable {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [Nonempty T]
  [SmoothOfRelativeDimension 1 G.hom] {n : ℕ} [Etale (G.torsion n).hom]
  {P Q : SchemeHomOver t G.hom}

theorem IsDrinfeldBasisOver.basisTuple_injective
    (h : G.IsDrinfeldBasisOver n t P Q) :
    Function.Injective (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q) := by
  intro i j hij
  by_contra hne
  let a := G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q
  let ha := G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q
  have hg : graphOver G.hom (a i) (ha i) = graphOver G.hom (a j) (ha j) := by
    apply pullback.hom_ext
    · simpa only [graphOver_fst] using! hij
    · simp only [graphOver_snd]
  let y : T := Classical.choice inferInstance
  exact (Set.disjoint_iff_forall_ne.mp (h.graph_ranges_disjoint G t hne))
    ⟨y, rfl⟩ ⟨y, rfl⟩ (congrArg (fun q : T ⟶ pullback G.hom t => q y) hg)

theorem IsDrinfeldBasisOver.drinfeldIndexHom_injective [NeZero n]
    (h : G.IsDrinfeldBasisOver n t P Q)
    (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1) :
    Function.Injective (G.drinfeldIndexHom t P Q hP hQ) := by
  intro z w hzw
  change z.toAdd = w.toAdd
  apply DrinfeldIndex.pairEquiv.injective
  apply h.basisTuple_injective G t
  have hh := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left) hzw
  change (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd z.toAdd)).left =
    (G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd w.toAdd)).left at hh
  rw [G.drinfeldIndexHom_left, G.drinfeldIndexHom_left] at hh
  exact hh
end Injective

section Geometric
variable {K : Type u} [Field K]
  (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  {n : ℕ} {P Q : SchemeHomOver t G.hom}

/-- Any section killed by n is one of the literal basis combinations. -/
theorem IsDrinfeldBasisOver.exists_basisTuple_of_mulByN_eq
    (h : G.IsDrinfeldBasisOver n t P Q)
    (q : SchemeHomOver t G.hom) (hq : q.1 ≫ G.mulByN n = t ≫ G.one) :
    ∃ i : Fin (n * n), G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i = q.1 := by
  let I := G.torsionIdealOver n t
  let H := G.isPullback_torsionIdealToTorsion n t
  let c : Spec (CommRingCat.of K) ⟶ (G.torsion n).carrier := pullback.lift q.1 t hq
  have hc : c ≫ (G.torsion n).hom = t := pullback.lift_snd _ _ _
  let b : Spec (CommRingCat.of K) ⟶ I.subscheme :=
    H.lift c (𝟙 _) (by simpa only [Category.id_comp] using! hc)
  have hb : b ≫ I.subschemeι = graphOver G.hom q.1 q.2 := by
    apply pullback.hom_ext
    · rw [Category.assoc, ← G.torsionIdealToTorsion_incl, ← Category.assoc]
      change (H.lift c (𝟙 _) _ ≫ G.torsionIdealToTorsion n t) ≫ G.torsionIncl n = _
      rw [H.lift_fst, graphOver_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, graphOver_snd]
      exact H.lift_snd _ _ _
  let s : Spec (CommRingCat.of K) := default
  obtain ⟨i, y, hi⟩ := h.exists_graph_of_lower_torsion G t (dvd_refl n) (b s)
  have hpoint : graphOver G.hom
      (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q i)
      (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q i) s =
        graphOver G.hom q.1 q.2 s := by
    have hb' := congrArg (fun m : Spec (CommRingCat.of K) ⟶ pullback G.hom t => m s) hb
    simpa only [Scheme.Hom.comp_apply, Subsingleton.elim y s] using! hi.trans hb'
  have heq := schemeSection_eq_of_apply_eq (pullback.snd G.hom t) _ _
    (graphOver_snd G.hom _ _) (graphOver_snd G.hom q.1 q.2) s hpoint
  refine ⟨i, ?_⟩
  simpa only [graphOver_fst] using! congrArg
    (fun m : Spec (CommRingCat.of K) ⟶ pullback G.hom t => m ≫ pullback.fst G.hom t) heq

/-- The actual index homomorphism exhausts the n-torsion of the represented
section group over a field. -/
theorem IsDrinfeldBasisOver.exists_drinfeldIndexHom [NeZero n]
    (h : G.IsDrinfeldBasisOver n t P Q)
    (hP : (schemeHomOverToOverHom P) ^ n = 1)
    (hQ : (schemeHomOverToOverHom Q) ^ n = 1)
    (q : Over.mk t ⟶ G.overObj) (hq : q ^ n = 1) :
    ∃ z : ZMod n × ZMod n,
      G.drinfeldIndexHom t P Q hP hQ (Multiplicative.ofAdd z) = q := by
  let q' := overHomToSchemeHomOver q
  have hq' : q'.1 ≫ G.mulByN n = t ≫ G.one := by
    apply (G.section_pow_eq_one_iff t q' n).mp
    simpa only [q', schemeHomOverToOverHom_overHomToSchemeHomOver] using! hq
  obtain ⟨i, hi⟩ := h.exists_basisTuple_of_mulByN_eq G t q' hq'
  refine ⟨DrinfeldIndex.pairEquiv.symm i, ?_⟩
  apply Over.OverMorphism.ext
  rw [G.drinfeldIndexHom_left, Equiv.apply_symm_apply]
  exact hi
end Geometric

end VasiuICM.CommGroupSchemeOver
