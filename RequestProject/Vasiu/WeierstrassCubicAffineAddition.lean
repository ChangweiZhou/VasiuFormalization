import RequestProject.Vasiu.WeierstrassCubicClearedAffineCoverage

/-! # Addition on the entire affine input pair

Under ellipticity, transport the checked four-chart sum along the actual
open inclusion of the affine pair. The target remains the projective cubic,
so sums equal to infinity are included.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
private theorem transport_factor {S T U V : Scheme.{u}}
    (p : S ⟶ T) (q : T ⟶ U) (r : S ⟶ U) (i : U ⟶ V) [Mono i]
    (f : T ⟶ V) (g : S ⟶ V)
    (hq : q ≫ i = f) (hp : p ≫ f = g) (hr : r ≫ i = g) : p ≫ q = r :=
  (cancel_mono i).mp ((Category.assoc p q i).trans
    ((congrArg (fun k : T ⟶ V => p ≫ k) hq).trans (hp.trans hr.symm)))

private theorem transport_restrict {S T U V : Scheme.{u}}
    (p : S ⟶ T) (q : T ⟶ U) (s : U ⟶ V) (r : S ⟶ U) (t : S ⟶ V)
    (h : p ≫ q = r) (hr : r ≫ s = t) : p ≫ (q ≫ s) = t :=
  (Category.assoc p q s).symm.trans
    ((congrArg (fun k : S ⟶ U => k ≫ s) h).trans hr)

variable {A : Type u} [CommRing A] (W : WeierstrassCurve A) [W.IsElliptic]

def affinePairToClearedAddition : Spec (CommRingCat.of (SecantPairRing W)) ⟶
    clearedAdditionScheme W :=
  IsOpenImmersion.lift (clearedAdditionInclusion W) (affinePairOpenInclusion W) (by
    change Set.range (affinePairOpenInclusion W) ⊆ Set.range (clearedAdditionOpen W).ι
    rw [Scheme.Opens.range_ι, clearedAdditionOpen_eq_affinePair]
    exact Set.Subset.rfl)

@[reassoc (attr := simp)]
theorem affinePairToClearedAddition_inclusion :
    affinePairToClearedAddition W ≫ clearedAdditionInclusion W = affinePairOpenInclusion W :=
  IsOpenImmersion.lift_fac _ _ _

/-- Addition for every pair of affine inputs, including sums at infinity. -/
def affinePairSum : Spec (CommRingCat.of (SecantPairRing W)) ⟶ projectiveScheme W :=
  affinePairToClearedAddition W ≫ clearedAdditionSum W

@[reassoc]
theorem affinePairSum_over : affinePairSum W ≫ structureMorphism W =
    affinePairOpenInclusion W ≫
      pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  simp only [affinePairSum, Category.assoc, clearedAdditionSum_over,
    affinePairToClearedAddition_inclusion_assoc]

private theorem affinePairCover_zero_toAddition :
    (clearedAdditionAffinePairCover W).f (0 : Fin 4) ≫ affinePairToClearedAddition W =
      secantToClearedAddition W :=
  transport_factor ((clearedAdditionAffinePairCover W).f (0 : Fin 4))
    (affinePairToClearedAddition W) (secantToClearedAddition W)
    (clearedAdditionInclusion W) (affinePairOpenInclusion W) (secantOpenInclusion W)
    (affinePairToClearedAddition_inclusion W) (clearedAdditionAffinePairCover_zero W)
    (secantToClearedAddition_inclusion W)

private theorem affinePairCover_one_toAddition :
    (clearedAdditionAffinePairCover W).f (1 : Fin 4) ≫ affinePairToClearedAddition W =
      tangentToClearedAddition W :=
  transport_factor ((clearedAdditionAffinePairCover W).f (1 : Fin 4))
    (affinePairToClearedAddition W) (tangentToClearedAddition W)
    (clearedAdditionInclusion W) (affinePairOpenInclusion W) (tangentNeighborhoodOpenInclusion W)
    (affinePairToClearedAddition_inclusion W) (clearedAdditionAffinePairCover_one W)
    (tangentToClearedAddition_inclusion W)

private theorem affinePairCover_two_toAddition :
    (clearedAdditionAffinePairCover W).f (2 : Fin 4) ≫ affinePairToClearedAddition W =
      clearedSecantYToAddition W :=
  transport_factor ((clearedAdditionAffinePairCover W).f (2 : Fin 4))
    (affinePairToClearedAddition W) (clearedSecantYToAddition W)
    (clearedAdditionInclusion W) (affinePairOpenInclusion W) (clearedSecantYOpenInclusion W)
    (affinePairToClearedAddition_inclusion W) (clearedAdditionAffinePairCover_two W)
    (clearedSecantYToAddition_inclusion W)

private theorem affinePairCover_three_toAddition :
    (clearedAdditionAffinePairCover W).f (3 : Fin 4) ≫ affinePairToClearedAddition W =
      clearedTangentYToAddition W :=
  transport_factor ((clearedAdditionAffinePairCover W).f (3 : Fin 4))
    (affinePairToClearedAddition W) (clearedTangentYToAddition W)
    (clearedAdditionInclusion W) (affinePairOpenInclusion W) (clearedTangentYOpenInclusion W)
    (affinePairToClearedAddition_inclusion W) (clearedAdditionAffinePairCover_three W)
    (clearedTangentYToAddition_inclusion W)

theorem affinePairSum_secant :
    (clearedAdditionAffinePairCover W).f (0 : Fin 4) ≫ affinePairSum W = secantSum W :=
  transport_restrict ((clearedAdditionAffinePairCover W).f (0 : Fin 4))
    (affinePairToClearedAddition W) (clearedAdditionSum W) (secantToClearedAddition W) (secantSum W)
    (affinePairCover_zero_toAddition W) (secantToClearedAddition_sum W)

theorem affinePairSum_tangent :
    (clearedAdditionAffinePairCover W).f (1 : Fin 4) ≫ affinePairSum W = tangentNeighborhoodSum W :=
  transport_restrict ((clearedAdditionAffinePairCover W).f (1 : Fin 4))
    (affinePairToClearedAddition W) (clearedAdditionSum W) (tangentToClearedAddition W) (tangentNeighborhoodSum W)
    (affinePairCover_one_toAddition W) (tangentToClearedAddition_sum W)

theorem affinePairSum_clearedSecantY :
    (clearedAdditionAffinePairCover W).f (2 : Fin 4) ≫ affinePairSum W = clearedSecantYSum W :=
  transport_restrict ((clearedAdditionAffinePairCover W).f (2 : Fin 4))
    (affinePairToClearedAddition W) (clearedAdditionSum W) (clearedSecantYToAddition W) (clearedSecantYSum W)
    (affinePairCover_two_toAddition W) (clearedSecantYToAddition_sum W)

theorem affinePairSum_clearedTangentY :
    (clearedAdditionAffinePairCover W).f (3 : Fin 4) ≫ affinePairSum W = clearedTangentYSum W :=
  transport_restrict ((clearedAdditionAffinePairCover W).f (3 : Fin 4))
    (affinePairToClearedAddition W) (clearedAdditionSum W) (clearedTangentYToAddition W) (clearedTangentYSum W)
    (affinePairCover_three_toAddition W) (clearedTangentYToAddition_sum W)

theorem affinePairSum_unique (f : Spec (CommRingCat.of (SecantPairRing W)) ⟶ projectiveScheme W)
    (h0 : (clearedAdditionAffinePairCover W).f (0 : Fin 4) ≫ f = secantSum W)
    (h1 : (clearedAdditionAffinePairCover W).f (1 : Fin 4) ≫ f = tangentNeighborhoodSum W)
    (h2 : (clearedAdditionAffinePairCover W).f (2 : Fin 4) ≫ f = clearedSecantYSum W)
    (h3 : (clearedAdditionAffinePairCover W).f (3 : Fin 4) ≫ f = clearedTangentYSum W) :
    f = affinePairSum W := by
  apply (clearedAdditionAffinePairCover W).openCover.hom_ext
  intro i
  change Fin 4 at i
  fin_cases i
  · exact h0.trans (affinePairSum_secant W).symm
  · exact h1.trans (affinePairSum_tangent W).symm
  · exact h2.trans (affinePairSum_clearedSecantY W).symm
  · exact h3.trans (affinePairSum_clearedTangentY W).symm

end VasiuICM.WeierstrassCubic
