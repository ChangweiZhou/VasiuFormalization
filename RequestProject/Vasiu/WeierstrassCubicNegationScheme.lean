import RequestProject.Vasiu.WeierstrassCubicNegationCover
import RequestProject.Vasiu.WeierstrassCubicNegationLocalization
import Mathlib.AlgebraicGeometry.Gluing

/-! # The actual projective negation involution

The fixed-denominator localization involutions glue on the proved invariant
two-chart cover. The resulting scheme isomorphism is over the original base.
No multiplication or group structure is used.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

def negationChartElem : Fin 2 → CoordinateRing W := ![z W, negationDenom W]
def negationChartDegree : Fin 2 → ℕ := ![1, 2]

theorem negationChart_mem (i : Fin 2) :
    negationChartElem W i ∈ degree W (negationChartDegree i) := by
  fin_cases i
  · exact z_mem_degree W
  · exact negationDenom_mem_degree W

theorem negationChart_pos (i : Fin 2) : 0 < negationChartDegree i := by
  fin_cases i <;> decide

theorem negationChart_fixed (i : Fin 2) :
    negCoordinateEquiv W (negationChartElem W i) = negationChartElem W i := by
  fin_cases i
  · exact negCoordinateEquiv_z W
  · exact negCoordinateEquiv_negationDenom W

def negationChartι (i : Fin 2) :
    Spec (CommRingCat.of (Away (degree W) (negationChartElem W i))) ⟶ projectiveScheme W :=
  Proj.awayι (degree W) (negationChartElem W i) (negationChart_mem W i) (negationChart_pos i)

instance negationChartι_isOpenImmersion (i : Fin 2) : IsOpenImmersion (negationChartι W i) := by
  unfold negationChartι
  infer_instance

def negationCover : (projectiveScheme W).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin 2)
    (fun i => Spec (CommRingCat.of (Away (degree W) (negationChartElem W i))))
    (negationChartι W) (by
      intro p
      have hp : p ∈ (negationChartι W 0).opensRange ⊔ (negationChartι W 1).opensRange := by
        simp only [negationChartι, Proj.opensRange_awayι]
        change p ∈ Proj.basicOpen (degree W) (z W) ⊔
          Proj.basicOpen (degree W) (negationDenom W)
        rw [negation_basicOpen_cover]
        trivial
      rcases hp with hp | hp
      · exact ⟨0, hp⟩
      · exact ⟨1, hp⟩) (fun _ => inferInstance)

def negationLocalMap (f : CoordinateRing W) {m : ℕ} (hf : f ∈ degree W m)
    (hm : 0 < m) (hfix : negCoordinateEquiv W f = f) :
    Spec (CommRingCat.of (Away (degree W) f)) ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (negAway W f hfix)) ≫ Proj.awayι (degree W) f hf hm

private theorem negAway_spec_transition {n : ℕ} (f g x : CoordinateRing W)
    (hf : negCoordinateEquiv W f = f) (hg : negCoordinateEquiv W g = g)
    (hxfix : negCoordinateEquiv W x = x) (hdeg : g ∈ degree W n) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap (degree W) hdeg hx)) ≫
        Spec.map (CommRingCat.ofHom (negAway W f hf)) =
      Spec.map (CommRingCat.ofHom (negAway W x hxfix)) ≫
        Spec.map (CommRingCat.ofHom (awayMap (degree W) hdeg hx)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (negAway_comp_awayMap_of_eq W f g x hf hg hxfix hdeg hx).symm

@[reassoc] theorem negationLocalMap_transition {m n : ℕ} (f g x : CoordinateRing W)
    (hf : f ∈ degree W m) (hm : 0 < m) (hg : g ∈ degree W n)
    (hfixf : negCoordinateEquiv W f = f) (hfixg : negCoordinateEquiv W g = g)
    (hfixx : negCoordinateEquiv W x = x) (hx : x = f * g) :
    Spec.map (CommRingCat.ofHom (awayMap (degree W) hg hx)) ≫
      negationLocalMap W f hf hm hfixf =
    negationLocalMap W x (hx ▸ SetLike.mul_mem_graded hf hg)
      (hm.trans_le (Nat.le_add_right m n)) hfixx := by
  rw [negationLocalMap, ← Category.assoc, negAway_spec_transition W f g x hfixf hfixg hfixx,
    Category.assoc, Proj.SpecMap_awayMap_awayι]
  rfl

private theorem negationLocalMap_compatible (i j : Fin 2) :
    pullback.fst (negationChartι W i) (negationChartι W j) ≫
        negationLocalMap W _ (negationChart_mem W i) (negationChart_pos i)
          (negationChart_fixed W i) =
      pullback.snd (negationChartι W i) (negationChartι W j) ≫
        negationLocalMap W _ (negationChart_mem W j) (negationChart_pos j)
          (negationChart_fixed W j) := by
  let e := Proj.pullbackAwayιIso (degree W) (negationChart_mem W i) (negationChart_pos i)
    (negationChart_mem W j) (negationChart_pos j)
    (rfl : negationChartElem W i * negationChartElem W j = _)
  rw [← cancel_epi e.inv]
  simp only [negationChartι, ← Category.assoc, e, Proj.pullbackAwayιIso_inv_fst,
    Proj.pullbackAwayιIso_inv_snd]
  have hfix : negCoordinateEquiv W (negationChartElem W i * negationChartElem W j) =
      negationChartElem W i * negationChartElem W j := by
    rw [map_mul, negationChart_fixed, negationChart_fixed]
  rw [negationLocalMap_transition W _ _ _ (negationChart_mem W i) (negationChart_pos i)
    (negationChart_mem W j) (negationChart_fixed W i) (negationChart_fixed W j) hfix rfl,
    negationLocalMap_transition W _ _ _ (negationChart_mem W j) (negationChart_pos j)
      (negationChart_mem W i) (negationChart_fixed W j) (negationChart_fixed W i) hfix
      (mul_comm _ _)]
  rfl

/-- The actual scheme map induced by the homogeneous negation on the invariant cover. -/
def projectiveNegation : projectiveScheme W ⟶ projectiveScheme W :=
  (negationCover W).glueMorphisms
    (fun i => negationLocalMap W _ (negationChart_mem W i) (negationChart_pos i)
      (negationChart_fixed W i)) (negationLocalMap_compatible W)

@[reassoc] theorem negationChartι_projectiveNegation (i : Fin 2) :
    negationChartι W i ≫ projectiveNegation W =
      Spec.map (CommRingCat.ofHom (negAway W _ (negationChart_fixed W i))) ≫
        negationChartι W i :=
  (negationCover W).ι_glueMorphisms _ _ i

theorem projectiveNegation_involutive :
    projectiveNegation W ≫ projectiveNegation W = 𝟙 (projectiveScheme W) := by
  apply (negationCover W).hom_ext
  intro i
  change negationChartι W i ≫ (projectiveNegation W ≫ projectiveNegation W) =
    negationChartι W i ≫ 𝟙 _
  rw [← Category.assoc, negationChartι_projectiveNegation, Category.assoc,
    negationChartι_projectiveNegation, ← Category.assoc, ← Spec.map_comp]
  have h : CommRingCat.ofHom (negAway W _ (negationChart_fixed W i)) ≫
      CommRingCat.ofHom (negAway W _ (negationChart_fixed W i)) = 𝟙 _ := by
    apply CommRingCat.hom_ext
    exact negAway_comp_self W _ (negationChart_fixed W i)
  rw [h, Spec.map_id, Category.id_comp, Category.comp_id]

/-- Projective negation as an actual scheme isomorphism. -/
def projectiveNegationIso : projectiveScheme W ≅ projectiveScheme W where
  hom := projectiveNegation W
  inv := projectiveNegation W
  hom_inv_id := projectiveNegation_involutive W
  inv_hom_id := projectiveNegation_involutive W

@[reassoc] theorem projectiveNegation_over :
    projectiveNegation W ≫ structureMorphism W = structureMorphism W := by
  apply (negationCover W).hom_ext
  intro i
  change negationChartι W i ≫ (projectiveNegation W ≫ structureMorphism W) =
    negationChartι W i ≫ structureMorphism W
  rw [← Category.assoc, negationChartι_projectiveNegation, Category.assoc]
  have h : negationChartι W i ≫ Proj.toSpecZero (degree W) =
      Spec.map (CommRingCat.ofHom
        (fromZeroRingHom (degree W) (Submonoid.powers (negationChartElem W i)))) :=
    Proj.awayι_toSpecZero ..
  simp only [structureMorphism, ← Category.assoc, h]
  congr 1
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact negAway_comp_fromZeroRingHom W _ (negationChart_fixed W i)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.projectiveNegationIso
#print axioms VasiuICM.WeierstrassCubic.projectiveNegation_over
