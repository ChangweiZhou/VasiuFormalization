import RequestProject.Vasiu.WeierstrassCubicChartCoefficientMaps
import RequestProject.Vasiu.WeierstrassCubicChartCover
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The actual projective coefficient morphism

The homogeneous coefficient maps on the actual Y- and Z-localizations glue
on the proved two-chart cover. Their overlap compatibility follows from the
coefficient maps on product localizations. The resulting global morphism has
the prescribed chart restrictions and lies over the original coefficient map.

All coefficient rings are arbitrary commutative rings. This construction makes
no cartesianness, smoothness, or domain assumption, and asserts no pullback
property of the global square.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open WeierstrassCubicYChart

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def coefficientChartElem : Fin 2 → CoordinateRing W := ![y W, z W]

private theorem coefficientChart_mem (i : Fin 2) :
    coefficientChartElem W i ∈ degree W 1 := by
  fin_cases i
  · exact y_mem_degree W
  · exact z_mem_degree W

private def coefficientChartι (i : Fin 2) :
    Spec (CommRingCat.of (Away (degree W) (coefficientChartElem W i))) ⟶
      projectiveScheme W :=
  Proj.awayι (degree W) (coefficientChartElem W i) (coefficientChart_mem W i) (by decide)

private instance coefficientChartι_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (coefficientChartι W i) := by
  unfold coefficientChartι
  infer_instance

private def coefficientCover : (projectiveScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree W) (coefficientChartElem W i))))
    (coefficientChartι W) (by
      intro p
      have hp : p ∈ (coefficientChartι W 0).opensRange ⊔
          (coefficientChartι W 1).opensRange := by
        simp only [coefficientChartι, Proj.opensRange_awayι]
        change p ∈ Proj.basicOpen (degree W) (y W) ⊔ Proj.basicOpen (degree W) (z W)
        rw [y_z_basicOpen_cover]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

variable {B : Type u} [CommRing B] (f : A →+* B)

private theorem coefficientChart_mapped (i : Fin 2) :
    coordinateCoefficientMap W f (coefficientChartElem W i) =
      coefficientChartElem (W.map f) i := by
  fin_cases i
  · exact coordinateCoefficientMap_coord W f 1
  · exact coordinateCoefficientMap_z W f

private def coefficientLocalMap (s : CoordinateRing W)
    (t : CoordinateRing (W.map f)) {m : ℕ}
    (hs : s ∈ degree W m) (hm : 0 < m)
    (hst : coordinateCoefficientMap W f s = t) :
    Spec (CommRingCat.of (Away (degree (W.map f)) t)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (coefficientAway W f s t hst)) ≫
    Proj.awayι (degree W) s hs hm

-- The equalities here identify denominators, including the reversed overlap.
-- The transition conclusion is supplied by the proved localization theorem.
private theorem coefficientAway_comp_awayMap_of_eq {e : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing (W.map f))
    (hs : coordinateCoefficientMap W f s = t)
    (hr : coordinateCoefficientMap W f r = v)
    (hxq : coordinateCoefficientMap W f x = q) (hdeg : r ∈ degree W e)
    (hx : x = s * r) (hq : q = t * v) :
    (coefficientAway W f x q hxq).comp (awayMap (degree W) hdeg hx) =
      (awayMap (degree (W.map f))
        (show v ∈ degree (W.map f) e from by
          simpa only [hr] using! coordinateCoefficientMap_mem_degree W f hdeg)
        hq).comp (coefficientAway W f s t hs) := by
  subst hx
  subst hq
  exact coefficientAway_comp_awayMap W f s r t v hs hr hdeg

private theorem coefficient_spec_transition {e : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing (W.map f))
    (hs : coordinateCoefficientMap W f s = t)
    (hr : coordinateCoefficientMap W f r = v)
    (hxq : coordinateCoefficientMap W f x = q) (hdeg : r ∈ degree W e)
    (hx : x = s * r) (hq : q = t * v) :
    Spec.map (CommRingCat.ofHom (awayMap (degree (W.map f))
        (show v ∈ degree (W.map f) e from by
          simpa only [hr] using! coordinateCoefficientMap_mem_degree W f hdeg) hq)) ≫
        Spec.map (CommRingCat.ofHom (coefficientAway W f s t hs)) =
      Spec.map (CommRingCat.ofHom (coefficientAway W f x q hxq)) ≫
        Spec.map (CommRingCat.ofHom (awayMap (degree W) hdeg hx)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (coefficientAway_comp_awayMap_of_eq W f s r x t v q
    hs hr hxq hdeg hx hq).symm

private theorem coefficientLocalMap_transition {m n : ℕ}
    (s r x : CoordinateRing W) (t v q : CoordinateRing (W.map f))
    (hsdeg : s ∈ degree W m) (hm : 0 < m) (hrdeg : r ∈ degree W n)
    (hs : coordinateCoefficientMap W f s = t)
    (hr : coordinateCoefficientMap W f r = v)
    (hxq : coordinateCoefficientMap W f x = q)
    (hx : x = s * r) (hq : q = t * v) :
    Spec.map (CommRingCat.ofHom (awayMap (degree (W.map f))
        (show v ∈ degree (W.map f) n from by
          simpa only [hr] using! coordinateCoefficientMap_mem_degree W f hrdeg) hq)) ≫
        coefficientLocalMap W f s t hsdeg hm hs =
      coefficientLocalMap W f x q (hx ▸ SetLike.mul_mem_graded hsdeg hrdeg)
        (hm.trans_le (Nat.le_add_right m n)) hxq := by
  rw [coefficientLocalMap, ← Category.assoc,
    coefficient_spec_transition W f s r x t v q hs hr hxq hrdeg hx hq,
    Category.assoc, Proj.SpecMap_awayMap_awayι]
  rfl

private theorem coefficientLocalMap_compatible (i j : Fin 2) :
    pullback.fst (coefficientChartι (W.map f) i) (coefficientChartι (W.map f) j) ≫
        coefficientLocalMap W f _ _ (coefficientChart_mem W i) (by decide)
          (coefficientChart_mapped W f i) =
      pullback.snd (coefficientChartι (W.map f) i) (coefficientChartι (W.map f) j) ≫
        coefficientLocalMap W f _ _ (coefficientChart_mem W j) (by decide)
          (coefficientChart_mapped W f j) := by
  let e := Proj.pullbackAwayιIso (degree (W.map f))
    (coefficientChart_mem (W.map f) i) (by decide)
    (coefficientChart_mem (W.map f) j) (by decide)
    (rfl : coefficientChartElem (W.map f) i * coefficientChartElem (W.map f) j = _)
  rw [← cancel_epi e.inv]
  simp only [coefficientChartι, ← Category.assoc, e,
    Proj.pullbackAwayιIso_inv_fst, Proj.pullbackAwayιIso_inv_snd]
  have hprod : coordinateCoefficientMap W f
      (coefficientChartElem W i * coefficientChartElem W j) =
        coefficientChartElem (W.map f) i * coefficientChartElem (W.map f) j := by
    rw [map_mul, coefficientChart_mapped, coefficientChart_mapped]
  rw [coefficientLocalMap_transition W f _ _ _ _ _ _
      (coefficientChart_mem W i) (by decide) (coefficientChart_mem W j)
      (coefficientChart_mapped W f i) (coefficientChart_mapped W f j) hprod rfl rfl,
    coefficientLocalMap_transition W f _ _ _ _ _ _
      (coefficientChart_mem W j) (by decide) (coefficientChart_mem W i)
      (coefficientChart_mapped W f j) (coefficientChart_mapped W f i) hprod
      (mul_comm _ _) (mul_comm _ _)]

/-- The global morphism of actual projective cubics induced by the coefficient map. -/
def projectiveCoefficientMap : projectiveScheme (W.map f) ⟶ projectiveScheme W :=
  (coefficientCover (W.map f)).glueMorphisms
    (fun i => coefficientLocalMap W f _ _ (coefficientChart_mem W i) (by decide)
      (coefficientChart_mapped W f i)) (coefficientLocalMap_compatible W f)

private theorem coefficientChartι_projectiveCoefficientMap (i : Fin 2) :
    coefficientChartι (W.map f) i ≫ projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (coefficientAway W f _ _
        (coefficientChart_mapped W f i))) ≫ coefficientChartι W i :=
  (coefficientCover (W.map f)).ι_glueMorphisms _ _ i

/-- On the actual Z-chart, the global morphism is the constructed localization map. -/
@[reassoc] theorem zAwayι_projectiveCoefficientMap :
    Proj.awayι (degree (W.map f)) (z (W.map f)) (z_mem_degree (W.map f)) (by decide) ≫
        projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (zChartCoefficientMap W f)) ≫
        Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide) := by
  exact coefficientChartι_projectiveCoefficientMap W f 1

/-- On the actual Y-chart, the global morphism is the constructed localization map. -/
@[reassoc] theorem yAwayι_projectiveCoefficientMap :
    Proj.awayι (degree (W.map f)) (y (W.map f)) (y_mem_degree (W.map f)) (by decide) ≫
        projectiveCoefficientMap W f =
      Spec.map (CommRingCat.ofHom (yChartCoefficientMap W f)) ≫
        Proj.awayι (degree W) (y W) (y_mem_degree W) (by decide) := by
  exact coefficientChartι_projectiveCoefficientMap W f 0

/-- The projective coefficient morphism retains the original `Spec(f)` base map. -/
@[reassoc] theorem projectiveCoefficientMap_over :
    projectiveCoefficientMap W f ≫ structureMorphism W =
      structureMorphism (W.map f) ≫ Spec.map (CommRingCat.ofHom f) := by
  apply (coefficientCover (W.map f)).hom_ext
  intro i
  change coefficientChartι (W.map f) i ≫
      (projectiveCoefficientMap W f ≫ structureMorphism W) =
    coefficientChartι (W.map f) i ≫
      (structureMorphism (W.map f) ≫ Spec.map (CommRingCat.ofHom f))
  rw [← Category.assoc, coefficientChartι_projectiveCoefficientMap, Category.assoc]
  simp only [structureMorphism, coefficientChartι, Category.assoc,
    Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  exact coefficientAway_fromZeroRingHom W f _ _ (coefficientChart_mapped W f i) a

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.zAwayι_projectiveCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.zAwayι_projectiveCoefficientMap_assoc
#print axioms VasiuICM.WeierstrassCubic.yAwayι_projectiveCoefficientMap
#print axioms VasiuICM.WeierstrassCubic.yAwayι_projectiveCoefficientMap_assoc
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_over
#print axioms VasiuICM.WeierstrassCubic.projectiveCoefficientMap_over_assoc
