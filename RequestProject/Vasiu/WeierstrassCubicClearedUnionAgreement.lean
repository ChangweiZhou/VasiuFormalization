import RequestProject.Vasiu.WeierstrassCubicClearedYZUnion
import RequestProject.Vasiu.WeierstrassCubicClearedYYAgreement
import RequestProject.Vasiu.WeierstrassCubicClearedMixedIntersections
import RequestProject.Vasiu.WeierstrassCubicTangentSecantIntersection

/-! # Compatibility of the two actual cleared Y/Z unions

Pull back the secant union's two-open cover to the intersection of the two
unions, then pull back the tangent union's two-open cover to each member.
The four resulting equalities follow from the actual YY, mixed Y/Z, and
denominator-chart intersections and their proved sum equalities.

No assertion that these opens cover the whole relative square is needed.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

/-- The secant and tangent Y/Z union sums agree on their actual intersection. -/
theorem clearedYZUnions_agree :
    pullback.fst (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W) ≫
        clearedSecantYZUnionSum W =
      pullback.snd (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W) ≫
        clearedTangentYZUnionSum W := by
  let L := TwoOpenUnion.cover (clearedSecantYOpenInclusion W) (secantOpenInclusion W)
  let R := TwoOpenUnion.cover
    (clearedTangentYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)
  let p := pullback.fst (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)
  let q := pullback.snd (clearedSecantYZUnionInclusion W) (clearedTangentYZUnionInclusion W)
  apply Scheme.Cover.hom_ext (L.pullback₁ p)
  intro c
  apply Scheme.Cover.hom_ext (R.pullback₁ ((L.pullback₁ p).f c ≫ q))
  intro d
  let v := (R.pullback₁ ((L.pullback₁ p).f c ≫ q)).f d
  let l := v ≫ L.pullbackHom p c
  let r := R.pullbackHom ((L.pullback₁ p).f c ≫ q) d
  have hl : l ≫ L.f c = v ≫ (L.pullback₁ p).f c ≫ p := by
    dsimp only [l]
    rw [Category.assoc, Scheme.Cover.pullbackHom_map]
  have hr : r ≫ R.f d = v ≫ (L.pullback₁ p).f c ≫ q := by
    simpa only [Category.assoc] using!
      (R.pullbackHom_map ((L.pullback₁ p).f c ≫ q) d)
  have hpq : p ≫ clearedSecantYZUnionInclusion W =
      q ≫ clearedTangentYZUnionInclusion W := pullback.condition
  have hw : l ≫ L.f c ≫ clearedSecantYZUnionInclusion W =
      r ≫ R.f d ≫ clearedTangentYZUnionInclusion W := by
    calc
      l ≫ L.f c ≫ clearedSecantYZUnionInclusion W =
          (v ≫ (L.pullback₁ p).f c ≫ p) ≫ clearedSecantYZUnionInclusion W := by
        rw [← Category.assoc, hl]
      _ = (v ≫ (L.pullback₁ p).f c ≫ q) ≫ clearedTangentYZUnionInclusion W := by
        simp only [Category.assoc, hpq]
      _ = r ≫ R.f d ≫ clearedTangentYZUnionInclusion W := by
        rw [← hr, Category.assoc]
  change v ≫ ((L.pullback₁ p).f c ≫ (p ≫ clearedSecantYZUnionSum W)) =
    v ≫ ((L.pullback₁ p).f c ≫ (q ≫ clearedTangentYZUnionSum W))
  calc
    v ≫ ((L.pullback₁ p).f c ≫ (p ≫ clearedSecantYZUnionSum W)) =
        l ≫ L.f c ≫ clearedSecantYZUnionSum W := by
      rw [← Category.assoc l, hl]
      simp only [Category.assoc]
    _ = r ≫ R.f d ≫ clearedTangentYZUnionSum W := by
      cases c <;> cases d
      · change l ≫ clearedSecantYToYZUnion W ≫ clearedSecantYZUnionSum W =
          r ≫ clearedTangentYToYZUnion W ≫ clearedTangentYZUnionSum W
        rw [clearedSecantYToYZUnion_sum, clearedTangentYToYZUnion_sum]
        apply TwoOpenUnion.agreement
          (clearedSecantYOpenInclusion W) (clearedTangentYOpenInclusion W)
          (clearedSecantTangentYYOverlap_isPullback W)
          (clearedSecantYSum W) (clearedTangentYSum W)
          (clearedSecantTangentYYOverlap_sum W) l r
        change l ≫ clearedSecantYToYZUnion W ≫ clearedSecantYZUnionInclusion W =
          r ≫ clearedTangentYToYZUnion W ≫ clearedTangentYZUnionInclusion W at hw
        simpa only [clearedSecantYToYZUnion_inclusion,
          clearedTangentYToYZUnion_inclusion] using hw
      · change l ≫ clearedSecantYToYZUnion W ≫ clearedSecantYZUnionSum W =
          r ≫ tangentToClearedYZUnion W ≫ clearedTangentYZUnionSum W
        rw [clearedSecantYToYZUnion_sum, tangentToClearedYZUnion_sum]
        apply TwoOpenUnion.agreement
          (clearedSecantYOpenInclusion W) (tangentNeighborhoodOpenInclusion W)
          (clearedSecantYTangentZOverlap_isPullback W)
          (clearedSecantYSum W) (tangentNeighborhoodSum W)
          (clearedSecantYTangentZOverlap_sum W) l r
        change l ≫ clearedSecantYToYZUnion W ≫ clearedSecantYZUnionInclusion W =
          r ≫ tangentToClearedYZUnion W ≫ clearedTangentYZUnionInclusion W at hw
        simpa only [clearedSecantYToYZUnion_inclusion,
          tangentToClearedYZUnion_inclusion] using hw
      · change l ≫ secantToClearedYZUnion W ≫ clearedSecantYZUnionSum W =
          r ≫ clearedTangentYToYZUnion W ≫ clearedTangentYZUnionSum W
        rw [secantToClearedYZUnion_sum, clearedTangentYToYZUnion_sum]
        symm
        apply TwoOpenUnion.agreement
          (clearedTangentYOpenInclusion W) (secantOpenInclusion W)
          (clearedTangentYSecantZOverlap_isPullback W)
          (clearedTangentYSum W) (secantSum W)
          (clearedTangentYSecantZOverlap_sum W) r l
        change l ≫ secantToClearedYZUnion W ≫ clearedSecantYZUnionInclusion W =
          r ≫ clearedTangentYToYZUnion W ≫ clearedTangentYZUnionInclusion W at hw
        simpa only [secantToClearedYZUnion_inclusion,
          clearedTangentYToYZUnion_inclusion] using hw.symm
      · change l ≫ secantToClearedYZUnion W ≫ clearedSecantYZUnionSum W =
          r ≫ tangentToClearedYZUnion W ≫ clearedTangentYZUnionSum W
        rw [secantToClearedYZUnion_sum, tangentToClearedYZUnion_sum]
        apply TwoOpenUnion.agreement
          (secantOpenInclusion W) (tangentNeighborhoodOpenInclusion W)
          (tangentSecantOverlap_isPullback W)
          (secantSum W) (tangentNeighborhoodSum W)
          (tangentNeighborhoodSum_agrees_secantSum W).symm l r
        change l ≫ secantToClearedYZUnion W ≫ clearedSecantYZUnionInclusion W =
          r ≫ tangentToClearedYZUnion W ≫ clearedTangentYZUnionInclusion W at hw
        simpa only [secantToClearedYZUnion_inclusion,
          tangentToClearedYZUnion_inclusion] using hw
    _ = v ≫ ((L.pullback₁ p).f c ≫ (q ≫ clearedTangentYZUnionSum W)) := by
      rw [← Category.assoc r, hr]
      simp only [Category.assoc]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.clearedYZUnions_agree
