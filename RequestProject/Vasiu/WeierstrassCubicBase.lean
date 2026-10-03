import RequestProject.Vasiu.WeierstrassCubicGrading

/-!+# The base and canonical Z-chart of the Weierstrass cubic

The degree-zero subring of the actual homogeneous quotient is identified with
the original coefficient ring. This constructs its genuine structure morphism
and the structure map on its standard Z-chart. The identification of this chart
with the affine Weierstrass equation is proved separately.
-/

noncomputable section
namespace VasiuICM.WeierstrassCubic

open MvPolynomial AlgebraicGeometry CategoryTheory

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private def evalZero : PolynomialRing (A := A) →ₐ[A] A :=
  MvPolynomial.aeval (fun _ => (0 : A))

private theorem cubicIdeal_le_evalZero_ker :
    cubicIdeal W ≤ RingHom.ker (evalZero (A := A)).toRingHom := by
  rw [cubicIdeal, Ideal.span_le]
  intro p hp
  rcases Set.mem_singleton_iff.mp hp with rfl
  change evalZero W.toProjective.polynomial = 0
  simp [evalZero, WeierstrassCurve.Projective.polynomial]

/-- Evaluation at the zero triple descends through the actual homogeneous relation. -/
def augmentation : CoordinateRing W →ₐ[A] A :=
  Ideal.Quotient.liftₐ (cubicIdeal W) evalZero
    (fun _ hp => cubicIdeal_le_evalZero_ker W hp)

@[simp] theorem augmentation_quotientMap (p : PolynomialRing (A := A)) :
    augmentation W (quotientMap W p) = evalZero p := rfl

@[simp] theorem augmentation_constant (a : A) :
    augmentation W (quotientMap W (C a)) = a := by
  simp

/-- The coefficient ring is exactly the degree-zero piece, by explicit inverse maps. -/
def degreeZeroEquiv : A ≃+* degree W 0 where
  toFun a := ⟨quotientMap W (C a),
    Submodule.mem_map.mpr ⟨C a, MvPolynomial.isHomogeneous_C _ _, rfl⟩⟩
  invFun x := augmentation W x
  left_inv a := augmentation_constant W a
  right_inv x := by
    obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.mp x.property
    have hp0 : p = C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mpr hp)
    apply Subtype.ext
    change quotientMap W (C (augmentation W x)) = x
    rw [← hpx, hp0]
    change quotientMap W (C (augmentation W (quotientMap W (C (p.coeff 0))))) =
      quotientMap W (C (p.coeff 0))
    rw [augmentation_constant]
  map_mul' a b := by
    apply Subtype.ext
    change quotientMap W (C (a * b)) = quotientMap W (C a) * quotientMap W (C b)
    rw [map_mul, map_mul]
  map_add' a b := by
    apply Subtype.ext
    change quotientMap W (C (a + b)) = quotientMap W (C a) + quotientMap W (C b)
    rw [map_add, map_add]

@[simp] theorem degreeZeroEquiv_coe (a : A) :
    (degreeZeroEquiv W a : CoordinateRing W) = quotientMap W (C a) := rfl

/-- The actual projective cubic over its original coefficient ring. -/
def structureMorphism : projectiveScheme W ⟶ Spec (CommRingCat.of A) :=
  Proj.toSpecZero (degree W) ≫
    Spec.map (CommRingCat.ofHom (degreeZeroEquiv W).toRingHom)

def z : CoordinateRing W := quotientMap W (X (2 : Fin 3))

theorem z_mem_degree : z W ∈ degree W 1 :=
  Submodule.mem_map.mpr ⟨X 2, MvPolynomial.isHomogeneous_X _ _, rfl⟩

abbrev ZChartRing := HomogeneousLocalization.Away (degree W) (z W)

/-- The coefficient map into the canonical degree-zero localization. -/
def zChartBaseMap : A →+* ZChartRing W :=
  (HomogeneousLocalization.fromZeroRingHom (degree W) (Submonoid.powers (z W))).comp
    (degreeZeroEquiv W).toRingHom

def zChartIso : (Proj.basicOpen (degree W) (z W)).toScheme ≅
    Spec (CommRingCat.of (ZChartRing W)) :=
  Proj.basicOpenIsoSpec (degree W) (z W) (z_mem_degree W) (by decide)

/-- The actual standard-chart map into the projective cubic. -/
def zChartInclusion : Spec (CommRingCat.of (ZChartRing W)) ⟶ projectiveScheme W :=
  (zChartIso W).inv ≫ (Proj.basicOpen (degree W) (z W)).ι

/-- The chart and projective structure maps agree on the original base ring. -/
@[reassoc] theorem zChartInclusion_over :
    zChartInclusion W ≫ structureMorphism W =
      Spec.map (CommRingCat.ofHom (zChartBaseMap W)) := by
  change (Proj.awayι (degree W) (z W) (z_mem_degree W) (by decide)) ≫
    (Proj.toSpecZero (degree W) ≫ _) = _
  rw [← Category.assoc, Proj.awayι_toSpecZero, ← Spec.map_comp]
  rfl

end VasiuICM.WeierstrassCubic

#print axioms VasiuICM.WeierstrassCubic.degreeZeroEquiv
#print axioms VasiuICM.WeierstrassCubic.zChartInclusion_over
