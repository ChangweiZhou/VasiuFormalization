import RequestProject.Vasiu.WeierstrassCubicClearedAddition
import RequestProject.Vasiu.StandardModularUniversalYChartInverse

/-! # Actual Y-chart morphisms from the cleared addition triples

Each accepted homogeneous triple defines a morphism on the principal open of
the actual affine-pair ring where its Y entry is invertible. The coordinates
U = X/Y and V = Z/Y satisfy the original Y-chart polynomial. Descent through
that polynomial gives a morphism into the original projective cubic, over
the original coefficient scheme.

The source schemes embed openly in the actual relative square. All statements
hold over arbitrary commutative rings. No coverage, agreement on overlaps,
gluing, global multiplication, or group law is asserted.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits WeierstrassCubicYChart
open scoped TensorProduct Polynomial.Bivariate

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


private abbrev clearedYRing (P : Fin 3 → SecantPairRing W) := Localization.Away (P 1)

private def clearedYBaseMap (P : Fin 3 → SecantPairRing W) : A →+* clearedYRing W P :=
  (algebraMap (SecantPairRing W) (clearedYRing W P)).comp
    (algebraMap A (SecantPairRing W))

private def clearedYCoordinate (P : Fin 3 → SecantPairRing W) (i : Fin 3) :
    clearedYRing W P :=
  algebraMap (SecantPairRing W) (clearedYRing W P) (P i) *
    IsLocalization.Away.invSelf (S := clearedYRing W P) (P 1)

private theorem clearedY_equation_scale {R : Type*} [CommRing R]
    (V : WeierstrassCurve R) (P : Fin 3 → R) (t : R)
    (hP : V.toProjective.Equation P) :
    V.toProjective.Equation (fun i => P i * t) := by
  rw [WeierstrassCurve.Projective.equation_iff] at hP ⊢
  linear_combination t ^ 3 * hP

private theorem clearedY_relation (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    (yPolynomial W).eval₂
      (Polynomial.eval₂RingHom (clearedYBaseMap W P) (clearedYCoordinate W P 0))
      (clearedYCoordinate W P 2) = 0 := by
  have hmap := WeierstrassCurve.Projective.Equation.map
    (W' := (W.map (algebraMap A (SecantPairRing W))).toProjective) (P := P)
    (algebraMap (SecantPairRing W) (clearedYRing W P)) hP
  have hm : (W.map (clearedYBaseMap W P)).toProjective.Equation
      (fun i => algebraMap (SecantPairRing W) (clearedYRing W P) (P i)) := by
    simpa only [WeierstrassCurve.toProjective, WeierstrassCurve.map_map,
      clearedYBaseMap, Function.comp_def] using! hmap
  have hs := clearedY_equation_scale (W.map (clearedYBaseMap W P))
    (fun i => algebraMap (SecantPairRing W) (clearedYRing W P) (P i))
    (IsLocalization.Away.invSelf (S := clearedYRing W P) (P 1)) hm
  have hcoords :
      (fun i => algebraMap (SecantPairRing W) (clearedYRing W P) (P i) *
        IsLocalization.Away.invSelf (S := clearedYRing W P) (P 1)) =
      ![clearedYCoordinate W P 0, 1, clearedYCoordinate W P 2] := by
    funext i
    fin_cases i
    · rfl
    · exact IsLocalization.Away.mul_invSelf (S := clearedYRing W P) (P 1)
    · rfl
  rw [hcoords, WeierstrassCurve.Projective.equation_iff] at hs
  simpa [Polynomial.eval₂_pow, yPolynomial, yDehomogenize, WeierstrassCurve.Projective.polynomial,
    WeierstrassCurve.map, WeierstrassCurve.Projective.fin3_def_ext] using hs

private def clearedYRingHom (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    YAffineRing W →+* clearedYRing W P :=
  AdjoinRoot.lift
    (Polynomial.eval₂RingHom (clearedYBaseMap W P) (clearedYCoordinate W P 0))
    (clearedYCoordinate W P 2) (clearedY_relation W P hP)

private theorem clearedYRingHom_U (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    clearedYRingHom W P hP (affineU W) = clearedYCoordinate W P 0 := by
  change AdjoinRoot.lift _ _ (clearedY_relation W P hP)
    (AdjoinRoot.of (yPolynomial W) Polynomial.X) = clearedYCoordinate W P 0
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_X _ _

private theorem clearedYRingHom_V (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    clearedYRingHom W P hP (affineV W) = clearedYCoordinate W P 2 := by
  change AdjoinRoot.lift _ _ (clearedY_relation W P hP)
    (AdjoinRoot.root (yPolynomial W)) = clearedYCoordinate W P 2
  exact AdjoinRoot.lift_root _

private theorem clearedYRingHom_base (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) (a : A) :
    clearedYRingHom W P hP ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) =
      clearedYBaseMap W P a := by
  change AdjoinRoot.lift _ _ (clearedY_relation W P hP)
    (AdjoinRoot.of (yPolynomial W) (Polynomial.C a)) = clearedYBaseMap W P a
  rw [AdjoinRoot.lift_of]
  exact Polynomial.eval₂_C _ _

private def clearedYAffinePairInclusion :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (AffineCoordinateRing W)))) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  pullback.map _ _ _ _ (affineChartInclusion W) (affineChartInclusion W)
    (𝟙 (Spec (CommRingCat.of A)))
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)
    (by simpa only [Category.comp_id] using! (affineChartInclusion_over W).symm)

private instance clearedYAffinePairInclusion_isOpenImmersion :
    IsOpenImmersion (clearedYAffinePairInclusion W) := by
  dsimp only [clearedYAffinePairInclusion]
  infer_instance

private def clearedYOpenInclusion (P : Fin 3 → SecantPairRing W) :
    Spec (CommRingCat.of (clearedYRing W P)) ⟶
      pullback (structureMorphism W) (structureMorphism W) :=
  Spec.map (CommRingCat.ofHom (algebraMap (SecantPairRing W) (clearedYRing W P))) ≫
    (pullbackSpecIso A (AffineCoordinateRing W) (AffineCoordinateRing W)).inv ≫
      clearedYAffinePairInclusion W

private instance clearedYOpenInclusion_isOpenImmersion (P : Fin 3 → SecantPairRing W) :
    IsOpenImmersion (clearedYOpenInclusion W P) := by
  dsimp only [clearedYOpenInclusion]
  infer_instance

private theorem clearedYOpenInclusion_fst (P : Fin 3 → SecantPairRing W) :
    clearedYOpenInclusion W P ≫ pullback.fst (structureMorphism W) (structureMorphism W) =
      Spec.map (CommRingCat.ofHom
        ((algebraMap (SecantPairRing W) (clearedYRing W P)).comp (tangentPairLeft W))) ≫
          affineChartInclusion W := by
  simp only [clearedYOpenInclusion, clearedYAffinePairInclusion, pullback.map,
    Category.assoc, pullback.lift_fst, pullbackSpecIso_inv_fst_assoc]
  rw [← Category.assoc, ← Spec.map_comp]
  rfl

private theorem clearedYOpenInclusion_over (P : Fin 3 → SecantPairRing W) :
    clearedYOpenInclusion W P ≫ pullback.fst (structureMorphism W) (structureMorphism W) ≫
        structureMorphism W = Spec.map (CommRingCat.ofHom (clearedYBaseMap W P)) := by
  rw [← Category.assoc, clearedYOpenInclusion_fst, Category.assoc,
    affineChartInclusion_over, ← Spec.map_comp]
  rfl

private theorem clearedYSum_over (P : Fin 3 → SecantPairRing W)
    (hP : (W.map (algebraMap A (SecantPairRing W))).toProjective.Equation P) :
    (Spec.map (CommRingCat.ofHom (clearedYRingHom W P hP)) ≫
      (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι) ≫ structureMorphism W =
        clearedYOpenInclusion W P ≫
          pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W := by
  rw [clearedYOpenInclusion_over]
  simp only [Category.assoc, yChartIso_over]
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact clearedYRingHom_base W P hP

/-- The principal open where the accepted cleared secant triple has invertible Y. -/
abbrev ClearedSecantYRing := Localization.Away (clearedSecantCoordinates W 1)

/-- The principal open where the accepted cleared tangent triple has invertible Y. -/
abbrev ClearedTangentYRing := Localization.Away (clearedTangentCoordinates W 1)

def clearedSecantYBaseMap : A →+* ClearedSecantYRing W :=
  (algebraMap (SecantPairRing W) (ClearedSecantYRing W)).comp
    (algebraMap A (SecantPairRing W))

def clearedTangentYBaseMap : A →+* ClearedTangentYRing W :=
  (algebraMap (SecantPairRing W) (ClearedTangentYRing W)).comp
    (algebraMap A (SecantPairRing W))

/-- X/Y for the actual denominator-cleared secant triple. -/
def clearedSecantYU : ClearedSecantYRing W :=
  algebraMap (SecantPairRing W) (ClearedSecantYRing W) (clearedSecantCoordinates W 0) *
    IsLocalization.Away.invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1)

/-- Z/Y for the actual denominator-cleared secant triple. -/
def clearedSecantYV : ClearedSecantYRing W :=
  algebraMap (SecantPairRing W) (ClearedSecantYRing W) (clearedSecantCoordinates W 2) *
    IsLocalization.Away.invSelf (S := ClearedSecantYRing W) (clearedSecantCoordinates W 1)

/-- X/Y for the actual denominator-cleared tangent triple. -/
def clearedTangentYU : ClearedTangentYRing W :=
  algebraMap (SecantPairRing W) (ClearedTangentYRing W) (clearedTangentCoordinates W 0) *
    IsLocalization.Away.invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1)

/-- Z/Y for the actual denominator-cleared tangent triple. -/
def clearedTangentYV : ClearedTangentYRing W :=
  algebraMap (SecantPairRing W) (ClearedTangentYRing W) (clearedTangentCoordinates W 2) *
    IsLocalization.Away.invSelf (S := ClearedTangentYRing W) (clearedTangentCoordinates W 1)

/-- The normalized secant coordinates satisfy the original Y-chart equation. -/
theorem clearedSecantY_relation :
    (yPolynomial W).eval₂
      (Polynomial.eval₂RingHom (clearedSecantYBaseMap W) (clearedSecantYU W))
      (clearedSecantYV W) = 0 :=
  clearedY_relation W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)

/-- The normalized tangent coordinates satisfy the original Y-chart equation. -/
theorem clearedTangentY_relation :
    (yPolynomial W).eval₂
      (Polynomial.eval₂RingHom (clearedTangentYBaseMap W) (clearedTangentYU W))
      (clearedTangentYV W) = 0 :=
  clearedY_relation W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)

/-- The secant coordinate map descends through the actual Y-chart quotient. -/
def clearedSecantYRingHom : YAffineRing W →+* ClearedSecantYRing W :=
  clearedYRingHom W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)

/-- The tangent coordinate map descends through the actual Y-chart quotient. -/
def clearedTangentYRingHom : YAffineRing W →+* ClearedTangentYRing W :=
  clearedYRingHom W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)

@[simp] theorem clearedSecantYRingHom_U :
    clearedSecantYRingHom W (affineU W) = clearedSecantYU W :=
  clearedYRingHom_U W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)

@[simp] theorem clearedSecantYRingHom_V :
    clearedSecantYRingHom W (affineV W) = clearedSecantYV W :=
  clearedYRingHom_V W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)

@[simp] theorem clearedSecantYRingHom_base (a : A) :
    clearedSecantYRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = clearedSecantYBaseMap W a :=
  clearedYRingHom_base W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W) a

@[simp] theorem clearedTangentYRingHom_U :
    clearedTangentYRingHom W (affineU W) = clearedTangentYU W :=
  clearedYRingHom_U W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)

@[simp] theorem clearedTangentYRingHom_V :
    clearedTangentYRingHom W (affineV W) = clearedTangentYV W :=
  clearedYRingHom_V W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)

@[simp] theorem clearedTangentYRingHom_base (a : A) :
    clearedTangentYRingHom W ((algebraMap A (YAffineRing W) : A →+* YAffineRing W) a) = clearedTangentYBaseMap W a :=
  clearedYRingHom_base W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W) a

def clearedSecantYScheme : Scheme := Spec (CommRingCat.of (ClearedSecantYRing W))

def clearedTangentYScheme : Scheme := Spec (CommRingCat.of (ClearedTangentYRing W))

/-- The secant Y-open is an actual open subscheme of the original relative square. -/
def clearedSecantYOpenInclusion :
    clearedSecantYScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  clearedYOpenInclusion W (clearedSecantCoordinates W)

/-- The tangent Y-open is an actual open subscheme of the original relative square. -/
def clearedTangentYOpenInclusion :
    clearedTangentYScheme W ⟶ pullback (structureMorphism W) (structureMorphism W) :=
  clearedYOpenInclusion W (clearedTangentCoordinates W)

instance clearedSecantYOpenInclusion_isOpenImmersion :
    IsOpenImmersion (clearedSecantYOpenInclusion W) := by
  dsimp only [clearedSecantYOpenInclusion]
  infer_instance

instance clearedTangentYOpenInclusion_isOpenImmersion :
    IsOpenImmersion (clearedTangentYOpenInclusion W) := by
  dsimp only [clearedTangentYOpenInclusion]
  infer_instance

@[reassoc] theorem clearedSecantYOpenInclusion_over :
    clearedSecantYOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (clearedSecantYBaseMap W)) :=
  clearedYOpenInclusion_over W (clearedSecantCoordinates W)

@[reassoc] theorem clearedTangentYOpenInclusion_over :
    clearedTangentYOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (clearedTangentYBaseMap W)) :=
  clearedYOpenInclusion_over W (clearedTangentCoordinates W)

/-- The cleared secant map to the original cubic through its actual standard Y-chart. -/
def clearedSecantYSum : clearedSecantYScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (clearedSecantYRingHom W)) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

/-- The cleared tangent map to the original cubic through its actual standard Y-chart. -/
def clearedTangentYSum : clearedTangentYScheme W ⟶ projectiveScheme W :=
  Spec.map (CommRingCat.ofHom (clearedTangentYRingHom W)) ≫
    (yChartIso W).inv ≫ (Proj.basicOpen (degree W) (y W)).ι

/-- The actual cleared secant map is over the original coefficient scheme. -/
@[reassoc] theorem clearedSecantYSum_over :
    clearedSecantYSum W ≫ structureMorphism W =
      clearedSecantYOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  clearedYSum_over W (clearedSecantCoordinates W) (clearedSecantCoordinates_equation W)

/-- The actual cleared tangent map is over the original coefficient scheme. -/
@[reassoc] theorem clearedTangentYSum_over :
    clearedTangentYSum W ≫ structureMorphism W =
      clearedTangentYOpenInclusion W ≫
        pullback.fst (structureMorphism W) (structureMorphism W) ≫ structureMorphism W :=
  clearedYSum_over W (clearedTangentCoordinates W) (clearedTangentCoordinates_equation W)

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.ClearedSecantYRing
#print axioms VasiuICM.WeierstrassCubic.ClearedTangentYRing
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYBaseMap
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYBaseMap
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYU
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYV
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYU
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYV
#print axioms VasiuICM.WeierstrassCubic.clearedSecantY_relation
#print axioms VasiuICM.WeierstrassCubic.clearedTangentY_relation
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYRingHom
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYRingHom
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYRingHom_U
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYRingHom_V
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYRingHom_base
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYRingHom_U
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYRingHom_V
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYRingHom_base
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYScheme
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYScheme
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYOpenInclusion
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYOpenInclusion
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYOpenInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYOpenInclusion_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYOpenInclusion_over
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYOpenInclusion_over
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYSum
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYSum
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYSum_over
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYSum_over
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYOpenInclusion_over_assoc
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYOpenInclusion_over_assoc
#print axioms VasiuICM.WeierstrassCubic.clearedSecantYSum_over_assoc
#print axioms VasiuICM.WeierstrassCubic.clearedTangentYSum_over_assoc
