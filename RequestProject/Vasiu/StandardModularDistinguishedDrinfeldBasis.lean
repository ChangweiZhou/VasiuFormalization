import RequestProject.Vasiu.StandardModularDistinguishedGeometricBasis
import RequestProject.Crystalline.GeometricTorsionGraphCriterion

/-! # The prescribed original marking is a genuine Drinfeld basis

The original sections `(0,0)` and `(C,B+C)` are retained. Their actual global
annihilation and their original-kernel geometric enumeration give equality
of the graph-product divisor with the intrinsic torsion ideal. No replacement
basis or assumed geometric comparison is used.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj

namespace VasiuICM.StandardModularIntegralLevelThree
open WeierstrassCubic

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The nine literal combinations of the two prescribed original sections. -/
def distinguishedTupleSection (i : Fin (3 * 3)) :
    SchemeHomOver (𝟙 (Spec (CommRingCat.of (CoordinateRing R))))
      (projectiveCommGroupScheme (universalCurve R)).hom :=
  (projectiveCommGroupScheme (universalCurve R)).toAnthropicRelativeGroupLaw.linCombOver
    (𝟙 _) (firstDistinguishedSection R) (secondDistinguishedSection R)
    (i.val / 3) (i.val % 3)

private theorem markedCombination_killed
    {A : Type} [CommRing A] (G : CommGroupSchemeOver (Spec (CommRingCat.of A)))
    (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) G.hom)
    (hP : P.1 ≫ G.mulByN 3 = (𝟙 _) ≫ G.one)
    (hQ : Q.1 ≫ G.mulByN 3 = (𝟙 _) ≫ G.one) (a b : ℕ) :
    (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b).1 ≫ G.mulByN 3 =
      (𝟙 _) ≫ G.one := by
  have hP' := (G.section_pow_eq_one_iff (𝟙 _) P 3).mpr hP
  have hQ' := (G.section_pow_eq_one_iff (𝟙 _) Q 3).mpr hQ
  apply (G.section_pow_eq_one_iff (𝟙 _)
    (G.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) P Q a b) 3).mp
  rw [G.toAnthropicRelativeGroupLaw_linComb, mul_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm a 3, Nat.mul_comm b 3,
    pow_mul, pow_mul, hP', hQ', one_pow, one_pow, one_mul]

/-- Every tuple entry is annihilated by the original multiplication-by-three map. -/
theorem distinguishedTupleSection_three (i : Fin (3 * 3)) :
    (distinguishedTupleSection R i).1 ≫
      (projectiveCommGroupScheme (universalCurve R)).mulByN 3 =
        (𝟙 _) ≫ (projectiveCommGroupScheme (universalCurve R)).one := by
  apply markedCombination_killed (projectiveCommGroupScheme (universalCurve R))
    (firstDistinguishedSection R) (secondDistinguishedSection R)
  · simpa only [Category.id_comp] using firstDistinguishedSection_three R
  · simpa only [Category.id_comp] using secondDistinguishedSection_three R

/-- Evaluation of the original kernel tuple is the already identified original
geometric-kernel enumeration, with the standard quotient/remainder index. -/
theorem distinguishedTupleSection_geometric
    {K : Type} [Field K] [DecidableEq K] (f : CoordinateRing R →+* K)
    (i : Fin (3 * 3)) :
    geometricSectionMap (projectiveTorsionScheme (universalCurve R) 3).hom
      (fun j => (projectiveCommGroupScheme (universalCurve R)).annihilatedKernelSection
        3 (distinguishedTupleSection R j) (distinguishedTupleSection_three R j))
      (Spec.map (CommRingCat.ofHom f)) i =
    distinguishedGeometricKernelMap R f (DrinfeldIndex.pairEquiv.symm i) := by
  apply Subtype.ext
  apply (cancel_mono (projectiveTorsionInclusion (universalCurve R) 3)).mp
  rw [distinguishedGeometricKernelMap_linComb]
  change (Spec.map (CommRingCat.ofHom f) ≫ _) ≫
    (projectiveCommGroupScheme (universalCurve R)).torsionIncl 3 = _
  rw [Category.assoc, CommGroupSchemeOver.annihilatedKernelSection_incl]
  let L := (projectiveCommGroupScheme (universalCurve R)).toAnthropicRelativeGroupLaw
  have hn : Spec.map (CommRingCat.ofHom f) ≫ (distinguishedTupleSection R i).1 =
      (L.linCombOver (Spec.map (CommRingCat.ofHom f))
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
          (firstDistinguishedSection R))
        (schemeHomOverComp (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _)
          (secondDistinguishedSection R)) (i.val / 3) (i.val % 3)).1 := by
    unfold distinguishedTupleSection RelativeGroupLaw.linCombOver
    rw [← schemeHomOverComp_coe (Spec.map (CommRingCat.ofHom f)) (Category.comp_id _),
      L.mul_natural, L.nsmul_natural, L.nsmul_natural]
  rw [hn]
  have hd := DrinfeldIndex.pairEquiv_val_div (DrinfeldIndex.pairEquiv.symm i)
  have hm := DrinfeldIndex.pairEquiv_val_mod (DrinfeldIndex.pairEquiv.symm i)
  simp only [Equiv.apply_symm_apply] at hd hm
  rw [hd, hm]

/-- The prescribed coordinate marking is a genuine basis on the original
universal group scheme, including nonreduced coefficient bases. -/
theorem distinguishedSections_isDrinfeldBasis :
    (projectiveCommGroupScheme (universalCurve R)).IsDrinfeldBasisOver 3 (𝟙 _)
      (firstDistinguishedSection R) (secondDistinguishedSection R) := by
  let G := projectiveCommGroupScheme (universalCurve R)
  haveI : IsSeparated G.hom := by
    change IsSeparated (structureMorphism (universalCurve R))
    dsimp only [structureMorphism]
    infer_instance
  haveI : Etale (G.torsion 3).hom := by
    simpa only [StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion] using
      StandardModularUniversalProjectiveCurve.universalAbelianScheme_torsion_etale
        R 3 (coordinateThree_isUnit R)
  apply (G.isDrinfeldBasisOver_iff 3 (𝟙 _) _ _).mpr
  change prodKerGraph G.hom (fun i => (distinguishedTupleSection R i).1)
    (fun i => (distinguishedTupleSection R i).2) = _
  apply G.prodKerGraph_eq_torsion_of_geometric_enumeration 3 (3 * 3)
    (distinguishedTupleSection R) (distinguishedTupleSection_three R)
  intro K _ _ t
  classical
  let f := (Spec.preimage t).hom
  have hf : Spec.map (CommRingCat.ofHom f) = t := Spec.map_preimage t
  rw [← hf]
  have he : geometricSectionMap (G.torsion 3).hom
      (fun i => G.annihilatedKernelSection 3 (distinguishedTupleSection R i)
        (distinguishedTupleSection_three R i)) (Spec.map (CommRingCat.ofHom f)) =
      (distinguishedGeometricKernelMap R f) ∘ DrinfeldIndex.pairEquiv.symm := by
    funext i
    exact distinguishedTupleSection_geometric R f i
  rw [he]
  exact (distinguishedGeometricKernelMap_bijective R f).comp
    DrinfeldIndex.pairEquiv.symm.bijective

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.distinguishedSections_isDrinfeldBasis
