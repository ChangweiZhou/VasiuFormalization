import RequestProject.Vasiu.WeierstrassCubicTriplingCover
import RequestProject.Vasiu.WeierstrassCubicTriplingLocalization
import Mathlib.AlgebraicGeometry.Gluing

/-! # The actual projective morphism from the degree-nine tripling tuple

The actual equal-degree localization maps glue on the proved two-chart
source cover. Their product-chart compatibility constructs a scheme map
over the coefficient ring, fixing the existing section `[0 : 1 : 0]`.
No group law or multiplication-by-an-integer object is assumed.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic.Tripling

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A] (a1 a3 : A)

/-- The target denominators are the actual Y and Z coordinates. -/
def triplingChartElem : Fin 2 → CoordinateRing (curve a1 a3) :=
  ![coord (curve a1 a3) 1, coord (curve a1 a3) 2]

theorem triplingChart_mem (i : Fin 2) :
    triplingChartElem a1 a3 i ∈ degree (curve a1 a3) 1 := by
  fin_cases i
  · exact coord_mem_degree (curve a1 a3) 1
  · exact coord_mem_degree (curve a1 a3) 2

theorem triplingChartSource_mem (i : Fin 2) :
    triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 i) ∈
      degree (curve a1 a3) 9 := by
  simpa only [mul_one] using!
    triplingCoordinate_mem_degree a1 a3 1 _ (triplingChart_mem a1 a3 i)

/-- The source chart inverts the corresponding degree-nine coordinate image. -/
def triplingChartι (i : Fin 2) :
    Spec (CommRingCat.of (Away (degree (curve a1 a3))
      (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 i)))) ⟶
        projectiveScheme (curve a1 a3) :=
  Proj.awayι (degree (curve a1 a3)) _ (triplingChartSource_mem a1 a3 i) (by decide)

instance triplingChartι_isOpenImmersion (i : Fin 2) :
    IsOpenImmersion (triplingChartι a1 a3 i) := by
  unfold triplingChartι
  infer_instance

/-- The source cover follows from nonvanishing in every homogeneous prime. -/
def triplingCover (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    (projectiveScheme (curve a1 a3)).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree (curve a1 a3))
      (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 i)))))
    (triplingChartι a1 a3) (by
      intro p
      have hp : p ∈ (triplingChartι a1 a3 0).opensRange ⊔
          (triplingChartι a1 a3 1).opensRange := by
        simp only [triplingChartι, Proj.opensRange_awayι]
        change p ∈ Proj.basicOpen (degree (curve a1 a3))
            (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 1)) ⊔
          Proj.basicOpen (degree (curve a1 a3))
            (triplingCoordinateHom a1 a3 (coord (curve a1 a3) 2))
        rw [tripling_basicOpen_cover a1 a3 hΔ]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

/-- The actual fraction substitution specialized to this cubic. -/
def triplingAwayMap (f : CoordinateRing (curve a1 a3)) :
    Away (degree (curve a1 a3)) f →+*
      Away (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 f) :=
  triplingAway (curve a1 a3) (triplingCoordinateHom a1 a3).toRingHom
    (triplingCoordinate_mem_degree a1 a3) f

/-- Pulling back `Xi/Z` gives the actual homogeneous ratio `Φ(Xi)/Φ(Z)`. -/
theorem triplingAwayMap_ratio (i : Fin 3) :
    triplingAwayMap a1 a3 (z (curve a1 a3)) (ratio (curve a1 a3) i) =
      HomogeneousLocalization.Away.mk (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 1 _ (z_mem_degree (curve a1 a3)))
        1 (triplingCoordinateHom a1 a3 (coord (curve a1 a3) i))
        (by simpa using! (triplingCoordinate_mem_degree a1 a3 1 _
          (coord_mem_degree (curve a1 a3) i))) := by
  apply congrArg HomogeneousLocalization.mk
  apply NumDenSameDeg.ext
  · rfl
  · rfl
  · exact map_pow (triplingCoordinateHom a1 a3).toRingHom _ _

/-- The source chart maps into the target chart by the actual fraction map. -/
def triplingLocalMap (f : CoordinateRing (curve a1 a3)) {m : ℕ}
    (hf : f ∈ degree (curve a1 a3) m) (hm : 0 < m) :
    Spec (CommRingCat.of (Away (degree (curve a1 a3))
      (triplingCoordinateHom a1 a3 f))) ⟶ projectiveScheme (curve a1 a3) :=
  Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 f)) ≫
    Proj.awayι (degree (curve a1 a3)) f hf hm

private theorem triplingAway_spec_transition {n : ℕ}
    (f g x : CoordinateRing (curve a1 a3))
    (hg : g ∈ degree (curve a1 a3) n) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 n g hg) (by rw [hx, map_mul]))) ≫
      Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 f)) =
    Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 x)) ≫
      Spec.map (CommRingCat.ofHom (awayMap (degree (curve a1 a3)) hg hx)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (triplingAway_comp_awayMap (curve a1 a3)
    (triplingCoordinateHom a1 a3).toRingHom
    (triplingCoordinate_mem_degree a1 a3) f g x hg hx).symm

@[reassoc] theorem triplingLocalMap_transition {m n : ℕ}
    (f g x : CoordinateRing (curve a1 a3))
    (hf : f ∈ degree (curve a1 a3) m) (hm : 0 < m)
    (hg : g ∈ degree (curve a1 a3) n) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap (degree (curve a1 a3))
        (triplingCoordinate_mem_degree a1 a3 n g hg) (by rw [hx, map_mul]))) ≫
      triplingLocalMap a1 a3 f hf hm =
    triplingLocalMap a1 a3 x (hx ▸ SetLike.mul_mem_graded hf hg)
      (hm.trans_le (Nat.le_add_right m n)) := by
  rw [triplingLocalMap, ← Category.assoc, triplingAway_spec_transition a1 a3 f g x hg hx,
    Category.assoc, Proj.SpecMap_awayMap_awayι]
  rfl

private theorem triplingLocalMap_compatible (i j : Fin 2) :
    pullback.fst (triplingChartι a1 a3 i) (triplingChartι a1 a3 j) ≫
        triplingLocalMap a1 a3 _ (triplingChart_mem a1 a3 i) (by decide) =
      pullback.snd (triplingChartι a1 a3 i) (triplingChartι a1 a3 j) ≫
        triplingLocalMap a1 a3 _ (triplingChart_mem a1 a3 j) (by decide) := by
  let e := Proj.pullbackAwayιIso (degree (curve a1 a3))
    (triplingChartSource_mem a1 a3 i) (by decide)
    (triplingChartSource_mem a1 a3 j) (by decide)
    (map_mul (triplingCoordinateHom a1 a3)
      (triplingChartElem a1 a3 i) (triplingChartElem a1 a3 j))
  rw [← cancel_epi e.inv]
  simp only [triplingChartι, ← Category.assoc, e, Proj.pullbackAwayιIso_inv_fst,
    Proj.pullbackAwayιIso_inv_snd]
  rw [triplingLocalMap_transition a1 a3 _ _ _
      (triplingChart_mem a1 a3 i) (by decide) (triplingChart_mem a1 a3 j) rfl,
    triplingLocalMap_transition a1 a3 _ _ _
      (triplingChart_mem a1 a3 j) (by decide) (triplingChart_mem a1 a3 i) (mul_comm _ _)]
/-- The actual global projective morphism induced by the degree-nine tuple. -/
def projectiveTripling (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    projectiveScheme (curve a1 a3) ⟶ projectiveScheme (curve a1 a3) :=
  (triplingCover a1 a3 hΔ).glueMorphisms
    (fun i => triplingLocalMap a1 a3 _ (triplingChart_mem a1 a3 i) (by decide))
    (triplingLocalMap_compatible a1 a3)

@[reassoc] theorem triplingChartι_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) (i : Fin 2) :
    triplingChartι a1 a3 i ≫ projectiveTripling a1 a3 hΔ =
      triplingLocalMap a1 a3 _ (triplingChart_mem a1 a3 i) (by decide) :=
  (triplingCover a1 a3 hΔ).ι_glueMorphisms _ _ i

/-- The global morphism restricts to the exact fraction substitution over target `Z ≠ 0`. -/
@[reassoc] theorem triplingZChartι_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    triplingChartι a1 a3 1 ≫ projectiveTripling a1 a3 hΔ =
      Spec.map (CommRingCat.ofHom (triplingAwayMap a1 a3 (z (curve a1 a3)))) ≫
        zChartInclusion (curve a1 a3) :=
  triplingChartι_projectiveTripling a1 a3 hΔ 1

@[reassoc] theorem triplingLocalMap_over {m : ℕ}
    (f : CoordinateRing (curve a1 a3)) (hf : f ∈ degree (curve a1 a3) m)
    (hm : 0 < m) :
    triplingLocalMap a1 a3 f hf hm ≫ structureMorphism (curve a1 a3) =
      Proj.awayι (degree (curve a1 a3)) (triplingCoordinateHom a1 a3 f)
        (triplingCoordinate_mem_degree a1 a3 m f hf)
        (Nat.mul_pos (by decide) hm) ≫ structureMorphism (curve a1 a3) := by
  simp only [triplingLocalMap, structureMorphism, Category.assoc,
    Proj.awayι_toSpecZero_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact triplingAway_comp_coefficients (curve a1 a3)
    (triplingCoordinateHom a1 a3).toRingHom
    (triplingCoordinate_mem_degree a1 a3) f (triplingCoordinateHom_algebraMap a1 a3)

/-- The constructed projective morphism is over the original coefficient ring. -/
@[reassoc] theorem projectiveTripling_over
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    projectiveTripling a1 a3 hΔ ≫ structureMorphism (curve a1 a3) =
      structureMorphism (curve a1 a3) := by
  apply (triplingCover a1 a3 hΔ).hom_ext
  intro i
  change triplingChartι a1 a3 i ≫
      (projectiveTripling a1 a3 hΔ ≫ structureMorphism (curve a1 a3)) =
    triplingChartι a1 a3 i ≫ structureMorphism (curve a1 a3)
  rw [← Category.assoc, triplingChartι_projectiveTripling, triplingLocalMap_over]
  rfl

private theorem zeroAway_mk_num (f : CoordinateRing (curve a1 a3))
    (hf : zeroCoordinateEvaluation (curve a1 a3) f = 1)
    (x : NumDenSameDeg (degree (curve a1 a3)) (Submonoid.powers f)) :
    zeroAway (curve a1 a3) f hf (HomogeneousLocalization.mk x) =
      zeroCoordinateEvaluation (curve a1 a3) x.num := by
  obtain ⟨n, a, ⟨b, hb⟩, i, rfl : _ = b⟩ := x
  exact zeroAway_mk (curve a1 a3) f hf n a i hb

/-- The actual fraction substitution fixes evaluation at the existing zero section. -/
theorem zeroAway_comp_triplingAwayMap (f : CoordinateRing (curve a1 a3))
    (hf : zeroCoordinateEvaluation (curve a1 a3) f = 1) :
    (zeroAway (curve a1 a3) (triplingCoordinateHom a1 a3 f)
      (by rw [zeroCoordinateEvaluation_triplingCoordinateHom, hf])).comp
        (triplingAwayMap a1 a3 f) = zeroAway (curve a1 a3) f hf := by
  apply RingHom.ext
  intro a
  obtain ⟨x, rfl⟩ := HomogeneousLocalization.mk_surjective a
  change zeroAway (curve a1 a3) (triplingCoordinateHom a1 a3 f)
    (by rw [zeroCoordinateEvaluation_triplingCoordinateHom, hf])
    (triplingAway (curve a1 a3) (triplingCoordinateHom a1 a3).toRingHom
      (triplingCoordinate_mem_degree a1 a3) f (HomogeneousLocalization.mk x)) = _
  rw [triplingAway_mk, zeroAway_mk_num, zeroAway_mk_num]
  exact zeroCoordinateEvaluation_triplingCoordinateHom a1 a3 x.num

/-- The global scheme morphism fixes the already constructed section `[0 : 1 : 0]`. -/
@[reassoc] theorem zeroSection_projectiveTripling
    (hΔ : IsUnit (a3 ^ 3 * (a1 ^ 3 - 27 * a3))) :
    zeroSection (curve a1 a3) ≫ projectiveTripling a1 a3 hΔ =
      zeroSection (curve a1 a3) := by
  have hY : zeroCoordinateEvaluation (curve a1 a3) (triplingChartElem a1 a3 0) = 1 := by
    simp [triplingChartElem]
  have hΦY : zeroCoordinateEvaluation (curve a1 a3)
      (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 0)) = 1 := by
    rw [zeroCoordinateEvaluation_triplingCoordinateHom, hY]
  have hsource : zeroSection (curve a1 a3) =
      Spec.map (CommRingCat.ofHom (zeroAway (curve a1 a3)
        (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 0)) hΦY)) ≫
          triplingChartι a1 a3 0 :=
    zeroSection_eq_zeroAway (curve a1 a3) _ hΦY (triplingChartSource_mem a1 a3 0) (by decide)
  have haug :
      CommRingCat.ofHom (triplingAwayMap a1 a3 (triplingChartElem a1 a3 0)) ≫
        CommRingCat.ofHom (zeroAway (curve a1 a3)
          (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 0)) hΦY) =
      CommRingCat.ofHom (zeroAway (curve a1 a3) (triplingChartElem a1 a3 0) hY) := by
    apply CommRingCat.hom_ext
    exact zeroAway_comp_triplingAwayMap a1 a3 _ hY
  calc
    _ = (Spec.map (CommRingCat.ofHom (zeroAway (curve a1 a3)
          (triplingCoordinateHom a1 a3 (triplingChartElem a1 a3 0)) hΦY)) ≫
            triplingChartι a1 a3 0) ≫ projectiveTripling a1 a3 hΔ := by rw [← hsource]
    _ = Spec.map (CommRingCat.ofHom
          (zeroAway (curve a1 a3) (triplingChartElem a1 a3 0) hY)) ≫
        Proj.awayι (degree (curve a1 a3)) (triplingChartElem a1 a3 0)
          (triplingChart_mem a1 a3 0) (by decide) := by
      rw [Category.assoc, triplingChartι_projectiveTripling, triplingLocalMap,
        ← Category.assoc, ← Spec.map_comp, haug]
    _ = _ := (zeroSection_eq_zeroAway (curve a1 a3) _ hY
      (triplingChart_mem a1 a3 0) (by decide)).symm

end VasiuICM.WeierstrassCubic.Tripling

#print axioms VasiuICM.WeierstrassCubic.Tripling.projectiveTripling
#print axioms VasiuICM.WeierstrassCubic.Tripling.projectiveTripling_over
#print axioms VasiuICM.WeierstrassCubic.Tripling.zeroSection_projectiveTripling
