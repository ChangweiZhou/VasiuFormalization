import RequestProject.Vasiu.WeierstrassCubicScalingLocalization
import RequestProject.Vasiu.WeierstrassCubicChartCover
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The actual projective pure-scaling isomorphism

The source cover is `D(Y), D(Z)` and its image-denominator cover is
`D(u³Y), D(Z)`. The first image open is exactly `D(Y)`, since `u` is a unit.
The maps on their genuine degree-zero homogeneous localizations glue by the
product-localization transition formula. Gluing the inverse algebra maps
gives an actual inverse scheme morphism.

This construction uses the pinned chart APIs directly; it does not require
a general `Proj.map` or assume a projective isomorphism as input.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A]

namespace ScalingConstruction

variable (W : WeierstrassCurve A)

def chartι (s : CoordinateRing W) (hs : s ∈ degree W 1) :
    Spec (CommRingCat.of (Away (degree W) s)) ⟶ projectiveScheme W :=
  Proj.awayι (degree W) s hs (by decide)

instance chartι_isOpenImmersion (s : CoordinateRing W) (hs : s ∈ degree W 1) :
    IsOpenImmersion (chartι W s hs) := by
  unfold chartι
  infer_instance

def chartCover (s : Fin 2 → CoordinateRing W) (hs : ∀ i, s i ∈ degree W 1)
    (hcover : Proj.basicOpen (degree W) (s 0) ⊔ Proj.basicOpen (degree W) (s 1) = ⊤) :
    (projectiveScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree W) (s i))))
    (fun i => chartι W (s i) (hs i)) (by
      intro p
      have hp : p ∈ (chartι W (s 0) (hs 0)).opensRange ⊔
          (chartι W (s 1) (hs 1)).opensRange := by
        simp only [chartι, Proj.opensRange_awayι]
        rw [hcover]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

variable (V : WeierstrassCurve A)
variable (f : CoordinateRing W →+* CoordinateRing V)
variable (hf : ∀ n a, a ∈ degree W n → f a ∈ degree V n)

def localMap (s : CoordinateRing W) (t : CoordinateRing V) {m : ℕ}
    (hs : s ∈ degree W m) (hm : 0 < m) (hst : f s = t) :
    Spec (CommRingCat.of (Away (degree V) t)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (scalingAwayMap W V f hf s t hst)) ≫
    Proj.awayι (degree W) s hs hm

private theorem away_comp_transition {e : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing V)
    (hs : f s = t) (hr : f r = v) (hxq : f x = q) (hdeg : r ∈ degree W e)
    (hx : x = s * r) (hq : q = t * v) :
    (scalingAwayMap W V f hf x q hxq).comp (awayMap (degree W) hdeg hx) =
      (awayMap (degree V)
        (show v ∈ degree V e from by simpa only [hr] using! hf _ _ hdeg) hq).comp
        (scalingAwayMap W V f hf s t hs) := by
  subst hx
  subst hq
  exact scalingAwayMap_comp_awayMap W V f hf s r t v hs hr hdeg

-- Mathlib v4.34: the rewrite takes longer to elaborate.
set_option maxHeartbeats 1000000 in
private theorem spec_transition {e : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing V)
    (hs : f s = t) (hr : f r = v) (hxq : f x = q) (hdeg : r ∈ degree W e)
    (hx : x = s * r) (hq : q = t * v) :
    Spec.map (CommRingCat.ofHom (awayMap (degree V)
        (show v ∈ degree V e from by simpa only [hr] using! hf _ _ hdeg) hq)) ≫
        Spec.map (CommRingCat.ofHom (scalingAwayMap W V f hf s t hs)) =
      Spec.map (CommRingCat.ofHom (scalingAwayMap W V f hf x q hxq)) ≫
        Spec.map (CommRingCat.ofHom (awayMap (degree W) hdeg hx)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (away_comp_transition W V f hf s r x t v q hs hr hxq hdeg hx hq).symm

private theorem localMap_transition {m n : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing V)
    (hsdeg : s ∈ degree W m) (hm : 0 < m) (hrdeg : r ∈ degree W n)
    (hs : f s = t) (hr : f r = v) (hxq : f x = q)
    (hx : x = s * r) (hq : q = t * v) :
    Spec.map (CommRingCat.ofHom (awayMap (degree V)
        (show v ∈ degree V n from by simpa only [hr] using! hf _ _ hrdeg) hq)) ≫
        localMap W V f hf s t hsdeg hm hs =
      localMap W V f hf x q (hx ▸ SetLike.mul_mem_graded hsdeg hrdeg)
        (hm.trans_le (Nat.le_add_right m n)) hxq := by
  rw [localMap, ← Category.assoc,
    spec_transition W V f hf s r x t v q hs hr hxq hrdeg hx hq,
    Category.assoc, Proj.SpecMap_awayMap_awayι]
  rfl

variable (s : Fin 2 → CoordinateRing W) (t : Fin 2 → CoordinateRing V)
variable (hs : ∀ i, s i ∈ degree W 1) (ht : ∀ i, t i ∈ degree V 1)
variable (hmap : ∀ i, f (s i) = t i)

private theorem localMap_compatible (i j : Fin 2) :
    pullback.fst (chartι V (t i) (ht i)) (chartι V (t j) (ht j)) ≫
        localMap W V f hf (s i) (t i) (hs i) (by decide) (hmap i) =
      pullback.snd (chartι V (t i) (ht i)) (chartι V (t j) (ht j)) ≫
        localMap W V f hf (s j) (t j) (hs j) (by decide) (hmap j) := by
  let e := Proj.pullbackAwayιIso (degree V)
    (ht i) (by decide) (ht j) (by decide) (rfl : t i * t j = _)
  rw [← cancel_epi e.inv]
  simp only [chartι, ← Category.assoc, e,
    Proj.pullbackAwayιIso_inv_fst, Proj.pullbackAwayιIso_inv_snd]
  have hprod : f (s i * s j) = t i * t j := by rw [map_mul, hmap, hmap]
  rw [localMap_transition W V f hf _ _ _ _ _ _
      (hs i) (by decide) (hs j) (hmap i) (hmap j) hprod rfl rfl,
    localMap_transition W V f hf _ _ _ _ _ _
      (hs j) (by decide) (hs i) (hmap j) (hmap i) hprod
      (mul_comm _ _) (mul_comm _ _)]

variable (hcover : Proj.basicOpen (degree V) (t 0) ⊔ Proj.basicOpen (degree V) (t 1) = ⊤)

def coverMap : projectiveScheme V ⟶ projectiveScheme W :=
  (chartCover V t ht hcover).glueMorphisms
    (fun i => localMap W V f hf (s i) (t i) (hs i) (by decide) (hmap i))
    (localMap_compatible W V f hf s t hs ht hmap)

@[reassoc] theorem chartι_coverMap (i : Fin 2) :
    chartι V (t i) (ht i) ≫ coverMap W V f hf s t hs ht hmap hcover =
      Spec.map (CommRingCat.ofHom (scalingAwayMap W V f hf (s i) (t i) (hmap i))) ≫
        chartι W (s i) (hs i) :=
  (chartCover V t ht hcover).ι_glueMorphisms _ _ i

-- Mathlib v4.34: the statement takes longer to elaborate.
set_option maxHeartbeats 800000 in
@[reassoc] theorem coverMap_over
    (hbase : ∀ a : A, f (quotientMap W (MvPolynomial.C a)) =
      quotientMap V (MvPolynomial.C a)) :
    coverMap W V f hf s t hs ht hmap hcover ≫ structureMorphism W =
      structureMorphism V := by
  apply (chartCover V t ht hcover).hom_ext
  intro i
  change chartι V (t i) (ht i) ≫
      (coverMap W V f hf s t hs ht hmap hcover ≫ structureMorphism W) =
    chartι V (t i) (ht i) ≫ structureMorphism V
  rw [← Category.assoc, chartι_coverMap, Category.assoc]
  simp only [structureMorphism, chartι, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact scalingAwayMap_fromZeroRingHom W V f hf hbase (s i) (t i) (hmap i) a

end ScalingConstruction

variable (W : WeierstrassCurve A) (u : Aˣ)

private def scalingSourceElem : Fin 2 → CoordinateRing W := ![y W, z W]

private theorem scalingSource_mem (i : Fin 2) : scalingSourceElem W i ∈ degree W 1 := by
  fin_cases i
  · exact y_mem_degree W
  · exact z_mem_degree W

private def scalingTargetElem (i : Fin 2) : CoordinateRing (scalingCurve W u) :=
  scalingCoordinateEquiv W u (scalingSourceElem W i)

private theorem scalingTarget_mem (i : Fin 2) :
    scalingTargetElem W u i ∈ degree (scalingCurve W u) 1 :=
  scalingCoordinateEquiv_mem_degree W u (scalingSource_mem W i)

private theorem basicOpen_unit_mul (V : WeierstrassCurve A)
    (a b : CoordinateRing V) (ha : IsUnit a) :
    Proj.basicOpen (degree V) (a * b) = Proj.basicOpen (degree V) b := by
  rcases ha with ⟨v, rfl⟩
  apply le_antisymm
  · exact Proj.basicOpen_mono _ _ _ ⟨(v : CoordinateRing V), mul_comm _ _⟩
  · apply Proj.basicOpen_mono
    exact ⟨(↑v⁻¹ : CoordinateRing V), by simp [mul_assoc, mul_left_comm]⟩

/-- The scaled Y denominator defines precisely the actual Y-chart open. -/
theorem scaling_y_basicOpen :
    Proj.basicOpen (degree (scalingCurve W u))
      (scalingCoordinateEquiv W u (y W)) =
        Proj.basicOpen (degree (scalingCurve W u)) (y (scalingCurve W u)) := by
  change Proj.basicOpen (degree (scalingCurve W u))
      (scalingCoordinateEquiv W u (quotientMap W (MvPolynomial.X (1 : Fin 3)))) = _
  rw [scalingCoordinateEquiv_y]
  exact basicOpen_unit_mul _ _ _
    (((u.isUnit.pow 3).map MvPolynomial.C).map (quotientMap (scalingCurve W u)).toRingHom)

private theorem scalingTarget_cover :
    Proj.basicOpen (degree (scalingCurve W u)) (scalingTargetElem W u 0) ⊔
      Proj.basicOpen (degree (scalingCurve W u)) (scalingTargetElem W u 1) = ⊤ := by
  change Proj.basicOpen (degree (scalingCurve W u))
      (scalingCoordinateEquiv W u (y W)) ⊔
    Proj.basicOpen (degree (scalingCurve W u))
      (scalingCoordinateEquiv W u (z W)) = ⊤
  rw [scaling_y_basicOpen, scalingCoordinateEquiv_z, y_z_basicOpen_cover]

/-- The genuine projective map `(X:Y:Z) ↦ (u²X:u³Y:Z)` from the scaled curve. -/
def projectiveScaling : projectiveScheme (scalingCurve W u) ⟶ projectiveScheme W :=
  ScalingConstruction.coverMap W (scalingCurve W u)
    (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (scalingSourceElem W) (scalingTargetElem W u)
    (scalingSource_mem W) (scalingTarget_mem W u) (fun _ => rfl)
    (scalingTarget_cover W u)

/-- The inverse map is glued from the inverse coordinate-ring equivalence. -/
def projectiveScalingInv : projectiveScheme W ⟶ projectiveScheme (scalingCurve W u) :=
  ScalingConstruction.coverMap (scalingCurve W u) W
    (scalingCoordinateEquiv W u).symm.toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_symm_mem_degree W u ha)
    (scalingTargetElem W u) (scalingSourceElem W)
    (scalingTarget_mem W u) (scalingSource_mem W)
    (fun i => (scalingCoordinateEquiv W u).symm_apply_apply (scalingSourceElem W i))
    (y_z_basicOpen_cover W)

@[reassoc] private theorem scalingTargetι_scaling (i : Fin 2) :
    ScalingConstruction.chartι (scalingCurve W u) (scalingTargetElem W u i)
        (scalingTarget_mem W u i) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom
        (scalingAwayEquiv W (scalingCurve W u) (scalingCoordinateEquiv W u)
          (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
          (fun _ _ ha => scalingCoordinateEquiv_symm_mem_degree W u ha)
          (scalingSourceElem W i) (scalingTargetElem W u i) rfl).toRingHom) ≫
        ScalingConstruction.chartι W (scalingSourceElem W i) (scalingSource_mem W i) :=
  ScalingConstruction.chartι_coverMap ..

@[reassoc] private theorem scalingSourceι_scalingInv (i : Fin 2) :
    ScalingConstruction.chartι W (scalingSourceElem W i) (scalingSource_mem W i) ≫
        projectiveScalingInv W u =
      Spec.map (CommRingCat.ofHom
        (scalingAwayEquiv W (scalingCurve W u) (scalingCoordinateEquiv W u)
          (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
          (fun _ _ ha => scalingCoordinateEquiv_symm_mem_degree W u ha)
          (scalingSourceElem W i) (scalingTargetElem W u i) rfl).symm.toRingHom) ≫
        ScalingConstruction.chartι (scalingCurve W u) (scalingTargetElem W u i)
          (scalingTarget_mem W u i) :=
  ScalingConstruction.chartι_coverMap ..

@[reassoc] theorem projectiveScaling_hom_inv_id :
    projectiveScaling W u ≫ projectiveScalingInv W u = 𝟙 _ := by
  apply (ScalingConstruction.chartCover (scalingCurve W u) (scalingTargetElem W u)
    (scalingTarget_mem W u) (scalingTarget_cover W u)).hom_ext
  intro i
  change ScalingConstruction.chartι _ _ _ ≫
    (projectiveScaling W u ≫ projectiveScalingInv W u) = _
  rw [← Category.assoc, scalingTargetι_scaling, Category.assoc,
    scalingSourceι_scalingInv, ← Category.assoc]
  let e := scalingAwayEquiv W (scalingCurve W u) (scalingCoordinateEquiv W u)
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (fun _ _ ha => scalingCoordinateEquiv_symm_mem_degree W u ha)
    (scalingSourceElem W i) (scalingTargetElem W u i) rfl
  change ((Scheme.Spec.mapIso e.toCommRingCatIso.op).hom ≫
      (Scheme.Spec.mapIso e.toCommRingCatIso.op).inv) ≫ _ = _
  simp only [Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  rfl

@[reassoc] theorem projectiveScaling_inv_hom_id :
    projectiveScalingInv W u ≫ projectiveScaling W u = 𝟙 _ := by
  apply (ScalingConstruction.chartCover W (scalingSourceElem W)
    (scalingSource_mem W) (y_z_basicOpen_cover W)).hom_ext
  intro i
  change ScalingConstruction.chartι _ _ _ ≫
    (projectiveScalingInv W u ≫ projectiveScaling W u) = _
  rw [← Category.assoc, scalingSourceι_scalingInv, Category.assoc,
    scalingTargetι_scaling, ← Category.assoc]
  let e := scalingAwayEquiv W (scalingCurve W u) (scalingCoordinateEquiv W u)
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (fun _ _ ha => scalingCoordinateEquiv_symm_mem_degree W u ha)
    (scalingSourceElem W i) (scalingTargetElem W u i) rfl
  change ((Scheme.Spec.mapIso e.toCommRingCatIso.op).inv ≫
      (Scheme.Spec.mapIso e.toCommRingCatIso.op).hom) ≫ _ = _
  simp only [Iso.inv_hom_id, Category.id_comp, Category.comp_id]
  rfl

/-- Pure scaling is an actual isomorphism of the constructed projective cubics. -/
def projectiveScalingIso : projectiveScheme (scalingCurve W u) ≅ projectiveScheme W where
  hom := projectiveScaling W u
  inv := projectiveScalingInv W u
  hom_inv_id := projectiveScaling_hom_inv_id W u
  inv_hom_id := projectiveScaling_inv_hom_id W u

/-- The ring map on the actual, unrescaled Z-chart. -/
def zChartScalingMap : ZChartRing W →+* ZChartRing (scalingCurve W u) :=
  scalingAwayMap W (scalingCurve W u) (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (z W) (z (scalingCurve W u)) (scalingCoordinateEquiv_z W u)

private theorem zAwayι_projectiveScaling_of_eq
    (t : CoordinateRing (scalingCurve W u)) (ht : t ∈ degree (scalingCurve W u) 1)
    (hzt : scalingCoordinateEquiv W u (z W) = t) :
    Proj.awayι (degree (scalingCurve W u)) t ht (by decide) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom
        (scalingAwayMap W (scalingCurve W u) (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
          (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha) (z W) t hzt)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) := by
  subst t
  exact ScalingConstruction.chartι_coverMap W (scalingCurve W u)
    (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (scalingSourceElem W) (scalingTargetElem W u)
    (scalingSource_mem W) (scalingTarget_mem W u) (fun _ => rfl)
    (scalingTarget_cover W u) 1

/-- The projective isomorphism restricts to the specified homogeneous localization map. -/
@[reassoc] theorem zAwayι_projectiveScaling :
    Proj.awayι (degree (scalingCurve W u)) (z (scalingCurve W u))
        (z_mem_degree (scalingCurve W u)) (by decide) ≫ projectiveScaling W u =
      Spec.map (CommRingCat.ofHom (zChartScalingMap W u)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) :=
  zAwayι_projectiveScaling_of_eq W u (z (scalingCurve W u))
    (z_mem_degree (scalingCurve W u)) (scalingCoordinateEquiv_z W u)

/-- The projective scaling isomorphism is over the original coefficient ring. -/
@[reassoc] theorem projectiveScaling_over :
    projectiveScaling W u ≫ structureMorphism W = structureMorphism (scalingCurve W u) :=
  ScalingConstruction.coverMap_over W (scalingCurve W u)
    (scalingCoordinateEquiv W u).toRingEquiv.toRingHom
    (fun _ _ ha => scalingCoordinateEquiv_mem_degree W u ha)
    (scalingSourceElem W) (scalingTargetElem W u)
    (scalingSource_mem W) (scalingTarget_mem W u) (fun _ => rfl)
    (scalingTarget_cover W u) (scalingCoordinateEquiv_constant W u)

@[reassoc] theorem projectiveScalingInv_over :
    projectiveScalingInv W u ≫ structureMorphism (scalingCurve W u) = structureMorphism W := by
  rw [← projectiveScaling_over W u, ← Category.assoc, projectiveScaling_inv_hom_id,
    Category.id_comp]

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveScalingIso
#print axioms VasiuICM.WeierstrassCubic.projectiveScaling_over
#print axioms VasiuICM.WeierstrassCubic.projectiveScalingInv_over
