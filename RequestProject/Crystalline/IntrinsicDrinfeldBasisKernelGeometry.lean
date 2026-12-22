import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Crystalline.GraphProductSupport
import RequestProject.Reuse.AnthropicGraphDivisor

/-! # Intrinsic kernel geometry on a base carrying an actual basis

The closed subscheme cut out by `torsionIdealOver` is the actual base change
of the intrinsic torsion kernel. An actual basis then gives rank `n * n`
on this base by the already proved relative Cartier graph-product theorem.
This does not assert the rank on bases where no basis is known to exist.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]

/-- The canonical map from the intrinsic torsion ideal subscheme to the
original intrinsic torsion kernel. -/
def torsionIdealToTorsion (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    (G.torsionIdealOver n t).subscheme ⟶ (G.torsion n).carrier :=
  IsClosedImmersion.lift (G.torsionIncl n)
    ((G.torsionIdealOver n t).subschemeι ≫ pullback.fst G.hom t)
    ((G.torsionIncl n).ker.le_map_comap (pullback.fst G.hom t))

@[reassoc] theorem torsionIdealToTorsion_incl (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    G.torsionIdealToTorsion n t ≫ G.torsionIncl n =
      (G.torsionIdealOver n t).subschemeι ≫ pullback.fst G.hom t :=
  IsClosedImmersion.lift_fac _ _ _

/-- The ideal subscheme is a literal base change of the intrinsic kernel. -/
theorem isPullback_torsionIdealToTorsion (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) :
    IsPullback (G.torsionIdealToTorsion n t)
      ((G.torsionIdealOver n t).subschemeι ≫ pullback.snd G.hom t)
      (G.torsion n).hom t := by
  have h := isPullback_of_isClosedImmersion
    (G.torsionIdealOver n t).subschemeι (G.torsionIncl n)
    (G.torsionIdealToTorsion n t) (pullback.fst G.hom t)
    (G.torsionIdealToTorsion_incl n t).symm (by
      rw [Scheme.IdealSheafData.ker_subschemeι]
      rfl)
  simpa only [G.torsionIncl_comp_hom, G.torsion_hom] using!
    h.flip.paste_vert (IsPullback.of_hasPullback G.hom t)

theorem torsionIdealStruct_property (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] (n : ℕ) {T : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of R)) (hP : P (G.torsion n).hom) :
    P ((G.torsionIdealOver n t).subschemeι ≫ pullback.snd G.hom t) :=
  MorphismProperty.of_isPullback (G.isPullback_torsionIdealToTorsion n t) hP

/-- Rank `n²` is a consequence of an actual basis on this test scheme. -/
theorem IsDrinfeldBasisOver.exists_torsionDivisor
    [SmoothOfRelativeDimension 1 G.hom] {n : ℕ} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q) :
    ∃ D : RelEffCartierDiv G.hom (n * n) t, D.I = G.torsionIdealOver n t := by
  obtain ⟨D, hD⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph
    (G.toAnthropicRelativeGroupLaw.basisTupleOver n t P Q)
    (G.toAnthropicRelativeGroupLaw.basisTupleOver_over n t P Q)
  refine ⟨D, hD.trans ?_⟩
  exact (G.isDrinfeldBasisOver_iff n t P Q).mp h

theorem IsDrinfeldBasisOver.torsionIdeal_finrank
    [SmoothOfRelativeDimension 1 G.hom] {n : ℕ} {T : Scheme.{u}}
    {t : T ⟶ Spec (CommRingCat.of R)} {P Q : SchemeHomOver t G.hom}
    (h : G.IsDrinfeldBasisOver n t P Q) (x : T) :
    ((G.torsionIdealOver n t).subschemeι ≫ pullback.snd G.hom t).finrank x = n * n := by
  obtain ⟨D, hD⟩ := IsDrinfeldBasisOver.exists_torsionDivisor G h
  rw [← hD]
  exact D.finrank_eq x

/-- The intrinsic kernel has rank `n²` at every point under a test scheme
carrying an actual basis, without a global rank assertion. -/
theorem IsDrinfeldBasisOver.torsion_finrank_at
    [SmoothOfRelativeDimension 1 G.hom] {n : ℕ}
    [IsFinite (G.torsion n).hom] [Flat (G.torsion n).hom]
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) (x : T) :
    (G.torsion n).hom.finrank (t x) = n * n := by
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _
    (G.isPullback_torsionIdealToTorsion n t) x]
  exact IsDrinfeldBasisOver.torsionIdeal_finrank G h x

end VasiuICM.CommGroupSchemeOver
