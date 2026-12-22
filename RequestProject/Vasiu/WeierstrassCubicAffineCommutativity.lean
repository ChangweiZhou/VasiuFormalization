import RequestProject.Vasiu.WeierstrassCubicAdditionChartData

/-! # Commutativity of addition on the actual affine input pair

Refine the accepted four-chart cover with its inverse image under the actual
tensor-factor swap. On every resulting source, an affine cover turns the two
restrictions into ring maps. The literal normalized coordinates and the proved
swapped cross minors then imply equality of the actual cubic-valued morphisms.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic
open AlgebraicGeometry CategoryTheory Limits
universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def additionChartTangent : Fin 4 → Bool := ![false, true, false, true]

abbrev AdditionChartRing (i : Fin 4) := Localization.Away (clearedAdditionCoverGenerators W i)

def additionChartPairMap (i : Fin 4) : SecantPairRing W →+* AdditionChartRing W i :=
  algebraMap (SecantPairRing W) (AdditionChartRing W i)

def additionChartInclusion (i : Fin 4) :
    Spec (CommRingCat.of (AdditionChartRing W i)) ⟶ Spec (CommRingCat.of (SecantPairRing W)) :=
  Spec.map (CommRingCat.ofHom (additionChartPairMap W i))

def additionNormalizedChart (i : Fin 4) :
    NormalizedCubicChart W ((additionChartPairMap W i).comp (algebraMap A (SecantPairRing W)))
      (fun k => additionChartPairMap W i (affineAdditionTriple W (additionChartTangent i) k)) := by
  refine Fin.cases (secantNormalizedChart W) (fun j => ?_) i
  refine Fin.cases (tangentNormalizedChart W) (fun k => ?_) j
  refine Fin.cases (clearedSecantYNormalizedChart W) (fun l => ?_) k
  exact Fin.cases (clearedTangentYNormalizedChart W) (fun n => Fin.elim0 n) l

def additionChartSum (i : Fin 4) :
    Spec (CommRingCat.of (AdditionChartRing W i)) ⟶ projectiveScheme W :=
  (additionNormalizedChart W i).toScheme

/-- Affine restrictions to any two of the actual four charts agree when their
input maps are exchanged by the genuine tensor-factor swap. -/
theorem additionChart_compare_swap {R : Type u} [CommRing R]
    (i j : Fin 4) (f : AdditionChartRing W i →+* R) (g : AdditionChartRing W j →+* R)
    (hw : g.comp (additionChartPairMap W j) =
      (f.comp (additionChartPairMap W i)).comp (affinePairSwapRingHom W)) :
    Spec.map (CommRingCat.ofHom f) ≫ additionChartSum W i =
      Spec.map (CommRingCat.ofHom g) ≫ additionChartSum W j := by
  have he (a : SecantPairRing W) : g (additionChartPairMap W j a) =
      f (additionChartPairMap W i (affinePairSwapRingHom W a)) :=
    DFunLike.congr_fun hw a
  rw [additionChartSum, additionChartSum,
    ← NormalizedCubicChart.map_toScheme, ← NormalizedCubicChart.map_toScheme]
  apply NormalizedCubicChart.compare
  · apply RingHom.ext
    intro a
    change f (additionChartPairMap W i (algebraMap A (SecantPairRing W) a)) =
      g (additionChartPairMap W j (algebraMap A (SecantPairRing W) a))
    rw [he, affinePairSwapRingHom_base]
  · intro k l
    change f (additionChartPairMap W i (affineAdditionTriple W (additionChartTangent i) k)) *
        g (additionChartPairMap W j (affineAdditionTriple W (additionChartTangent j) l)) =
      f (additionChartPairMap W i (affineAdditionTriple W (additionChartTangent i) l)) *
        g (additionChartPairMap W j (affineAdditionTriple W (additionChartTangent j) k))
    rw [he, he]
    have h := congrArg (f.comp (additionChartPairMap W i))
      (affineAdditionTriple_cross_swap W (additionChartTangent i) (additionChartTangent j) k l)
    simpa only [RingHom.map_mul (α := SecantPairRing W) (β := R)
      (f.comp (additionChartPairMap W i)), RingHom.comp_apply] using h

/-- The preceding comparison works on arbitrary scheme sources, by an actual
affine open cover and the full faithfulness of Spec. -/
theorem additionChart_scheme_compare_swap {S : Scheme.{u}} (i j : Fin 4)
    (l : S ⟶ Spec (CommRingCat.of (AdditionChartRing W i)))
    (r : S ⟶ Spec (CommRingCat.of (AdditionChartRing W j)))
    (hw : l ≫ additionChartInclusion W i ≫ affinePairSwap W =
      r ≫ additionChartInclusion W j) :
    l ≫ additionChartSum W i = r ≫ additionChartSum W j := by
  apply S.affineOpenCover.openCover.hom_ext
  intro k
  let f := Spec.preimage (S.affineOpenCover.f k ≫ l)
  let g := Spec.preimage (S.affineOpenCover.f k ≫ r)
  have hf : Spec.map f = S.affineOpenCover.f k ≫ l := Spec.map_preimage _
  have hg : Spec.map g = S.affineOpenCover.f k ≫ r := Spec.map_preimage _
  have hmaps : Spec.map g ≫ additionChartInclusion W j =
      Spec.map f ≫ additionChartInclusion W i ≫ affinePairSwap W := by
    rw [hf, hg]
    simpa only [Category.assoc] using!
      (congrArg (fun t => S.affineOpenCover.f k ≫ t) hw).symm
  have hring : g.hom.comp (additionChartPairMap W j) =
      (f.hom.comp (additionChartPairMap W i)).comp (affinePairSwapRingHom W) := by
    simp only [additionChartInclusion, affinePairSwap, ← Spec.map_comp,
      ← Category.assoc] at hmaps
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hmaps)
  have h := additionChart_compare_swap W i j f.hom g.hom hring
  change Spec.map f ≫ additionChartSum W i = Spec.map g ≫ additionChartSum W j at h
  rw [hf, hg] at h
  simpa only [Category.assoc] using! h

variable [W.IsElliptic]

theorem additionChartInclusion_eq_cover (i : Fin 4) :
    additionChartInclusion W i = (clearedAdditionAffinePairCover W).f i := rfl

theorem additionChartSum_eq_restriction (i : Fin 4) :
    (clearedAdditionAffinePairCover W).f i ≫ affinePairSum W = additionChartSum W i := by
  fin_cases i
  · exact affinePairSum_secant W
  · exact affinePairSum_tangent W
  · exact affinePairSum_clearedSecantY W
  · exact affinePairSum_clearedTangentY W

/-- Commutativity on the entire actual affine pair, including sums at infinity,
over every commutative base ring for which the curve is elliptic. -/
theorem affinePairSwap_sum : affinePairSwap W ≫ affinePairSum W = affinePairSum W := by
  let C := (clearedAdditionAffinePairCover W).openCover
  apply C.hom_ext
  intro i
  change Fin 4 at i
  apply Scheme.Cover.hom_ext (C.pullback₁ (C.f i ≫ affinePairSwap W))
  intro j
  change Fin 4 at j
  let v := (C.pullback₁ (C.f i ≫ affinePairSwap W)).f j
  let r := C.pullbackHom (C.f i ≫ affinePairSwap W) j
  have hw : v ≫ C.f i ≫ affinePairSwap W = r ≫ C.f j := by
    dsimp only [r]
    simpa only [Category.assoc] using!
      (C.pullbackHom_map (C.f i ≫ affinePairSwap W) j).symm
  have hcmp := additionChart_scheme_compare_swap W i j v r (by
    simpa only [additionChartInclusion_eq_cover, Category.assoc] using! hw)
  change v ≫ (C.f i ≫ (affinePairSwap W ≫ affinePairSum W)) =
    v ≫ (C.f i ≫ affinePairSum W)
  calc
    v ≫ (C.f i ≫ (affinePairSwap W ≫ affinePairSum W)) =
        r ≫ C.f j ≫ affinePairSum W := by
      exact (Category.assoc v (C.f i) (affinePairSwap W ≫ affinePairSum W)).symm.trans
        ((Category.assoc (v ≫ C.f i) (affinePairSwap W) (affinePairSum W)).symm.trans
          ((congrArg (fun t => t ≫ affinePairSum W)
            ((Category.assoc v (C.f i) (affinePairSwap W)).trans hw)).trans
              (Category.assoc r (C.f j) (affinePairSum W))))
    _ = r ≫ additionChartSum W j :=
      congrArg (fun t => r ≫ t) (additionChartSum_eq_restriction W j)
    _ = v ≫ additionChartSum W i := hcmp.symm
    _ = v ≫ (C.f i ≫ affinePairSum W) :=
      congrArg (fun t => v ≫ t) (additionChartSum_eq_restriction W i).symm

end VasiuICM.WeierstrassCubic
