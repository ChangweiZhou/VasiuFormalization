import RequestProject.Vasiu.ProjectiveFormalFreeNativeTopNaturality
import RequestProject.Vasiu.ProjectiveFormalFreeTopReduction

/-! The actual native positive-top reduction diagram, through the SAME
middle-component map on differential-range quotients. This does not assert
that homology commutes with completion. -/
noncomputable section
universe u
open CategoryTheory
namespace VasiuICM
variable {R : Type u} [CommRing R]

private theorem nativeHomologyIsoSc'_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (q : ℕ) :
    HomologicalComplex.homologyMap f (q+1) ≫
      (L.homologyIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
        (CochainComplex.next ℕ (q+1))).hom =
    (K.homologyIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
      (CochainComplex.next ℕ (q+1))).hom ≫
      ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' _ _ q (q+1) (q+2)).map f) := by
  have h := (HomologicalComplex.natIsoSc' (ModuleCat R) (ComplexShape.up ℕ)
    q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
      (CochainComplex.next ℕ (q+1))).hom.naturality f
  have hh := congrArg (ShortComplex.homologyFunctor (ModuleCat R)).map h
  simpa only [Functor.map_comp] using! hh

private def nativeCochainTopIso
    (K : CochainComplex (ModuleCat.{u} R) ℕ) (q : ℕ) (hg : K.d (q+1) (q+2) = 0) :
    K.homology (q+1) ≅
      ModuleCat.of R (K.X (q+1) ⧸ LinearMap.range (K.d q (q+1)).hom) :=
  K.homologyIsoSc' q (q+1) (q+2) (CochainComplex.prev_nat_succ q)
      (CochainComplex.next ℕ (q+1)) ≪≫
    moduleCatNativeTopQuotientIso (K.sc' q (q+1) (q+2)) hg

private theorem nativeCochainTopIso_naturality
    {K L : CochainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L) (q : ℕ)
    (hK : K.d (q+1) (q+2) = 0) (hL : L.d (q+1) (q+2) = 0) :
    HomologicalComplex.homologyMap f (q+1) ≫ (nativeCochainTopIso L q hL).hom =
      (nativeCochainTopIso K q hK).hom ≫
        ModuleCat.ofHom (moduleCatConcreteOpcyclesMap
          ((HomologicalComplex.shortComplexFunctor' _ _ q (q+1) (q+2)).map f)) := by
  unfold nativeCochainTopIso
  simp only [Iso.trans_hom]
  rw [← Category.assoc,nativeHomologyIsoSc'_naturality,Category.assoc,
    moduleCatNativeTopQuotientIso_naturality,← Category.assoc]

variable (R) (I : Ideal R) (a q : ℕ) (n : ℤ)

private theorem reducedPositiveTop_d_zero :
    (orderedLaurentWeightReducedCochainComplex R (q+2) n I a).d (q+1) (q+2) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  change (orderedLaurentWeightCochainComplex (R ⧸ I ^ a) (q+2) n).d
    (q+1) (q+2) s = 0
  rw [orderedLaurentWeightCochainComplex_d]
  exact DFunLike.congr_fun
    (orderedLaurentWeightDifferential_top_zero (R ⧸ I ^ a) (q+2) n) s

private theorem originalPositiveTop_d_zero :
    (orderedLaurentWeightCochainComplex R (q+2) n).d (q+1) (q+2) = 0 := by
  rw [orderedLaurentWeightCochainComplex_d]
  apply ModuleCat.hom_ext
  exact orderedLaurentWeightDifferential_top_zero R (q+2) n

private def reducedPositiveTopRawEquiv :
    (orderedLaurentWeightReducedCochainComplex R (q+2) n I a).homology (q+1) ≃ₗ[R]
    ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).X (q+1) ⧸
      LinearMap.range ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).d q (q+1)).hom) :=
  (nativeCochainTopIso (orderedLaurentWeightReducedCochainComplex R (q+2) n I a) q
    (reducedPositiveTop_d_zero R I a q n)).toLinearEquiv

private theorem reducedPositiveTop_d_eq :
    ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).d q (q+1)).hom =
      (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n).restrictScalars R := by
  apply LinearMap.ext
  intro s
  change (orderedLaurentWeightCochainComplex (R ⧸ I ^ a) (q+2) n).d q (q+1) s =
    orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n s
  rw [orderedLaurentWeightCochainComplex_d]
  rfl

private def reducedPositiveTopRangeEquiv :
    ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).X (q+1) ⧸
      LinearMap.range ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).d q (q+1)).hom) ≃ₗ[R]
    (OrderedLaurentWeightTerm (R ⧸ I ^ a) (q+2) (q+2) n ⧸
      (LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n)).restrictScalars R) :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (reducedPositiveTop_d_eq R I a q n))

def orderedLaurentReducedPositiveTopQuotientEquiv :
    (orderedLaurentWeightReducedCochainComplex R (q+2) n I a).homology (q+1) ≃ₗ[R]
    (OrderedLaurentWeightTerm (R ⧸ I ^ a) (q+2) (q+2) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n)) :=
  (reducedPositiveTopRawEquiv R I a q n).trans
    ((reducedPositiveTopRangeEquiv R I a q n).trans
      (Submodule.Quotient.restrictScalarsEquiv R
        (LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n))))

def orderedLaurentReducedPositiveTopFiniteCoordinates :
    (orderedLaurentWeightReducedCochainComplex R (q+2) n I a).homology (q+1) ≃ₗ[R]
      (negativeLaurentWeights (q+2) n → R ⧸ I ^ a) :=
  (orderedLaurentReducedPositiveTopQuotientEquiv R I a q n).trans
    ((orderedLaurentTopQuotientFiniteCoordinates (R ⧸ I ^ a) (q+1) n).restrictScalars R)

private def originalPositiveTopRawEquiv :
    (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1) ≃ₗ[R]
    ((orderedLaurentWeightCochainComplex R (q+2) n).X (q+1) ⧸
      LinearMap.range ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1)).hom) :=
  (nativeCochainTopIso (orderedLaurentWeightCochainComplex R (q+2) n) q
    (originalPositiveTop_d_zero R q n)).toLinearEquiv

private def originalPositiveTopRangeEquiv :
    ((orderedLaurentWeightCochainComplex R (q+2) n).X (q+1) ⧸
      LinearMap.range ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1)).hom) ≃ₗ[R]
    (OrderedLaurentWeightTerm R (q+2) (q+2) n ⧸
      LinearMap.range (orderedLaurentWeightDifferential R (q+2) (q+1) n)) :=
  Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range
    (congrArg ModuleCat.Hom.hom (orderedLaurentWeightCochainComplex_d R (q+2) n q)))

private theorem originalPositiveTopEquiv_eq_raw
    (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :
    orderedLaurentPositiveTopHomologyQuotientEquiv R q n x =
      originalPositiveTopRangeEquiv R q n (originalPositiveTopRawEquiv R q n x) := rfl

private def actualPositiveTopShortMap :=
  (HomologicalComplex.shortComplexFunctor' (ModuleCat R) (ComplexShape.up ℕ)
    q (q+1) (q+2)).map (orderedLaurentNativeCochainReduction R I (q+2) n a)

private theorem actualPositiveTopRaw_naturality
    (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :
    reducedPositiveTopRawEquiv R I a q n
      (orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x) =
      moduleCatConcreteOpcyclesMap (actualPositiveTopShortMap R I a q n)
        (originalPositiveTopRawEquiv R q n x) := by
  have h := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp
    (nativeCochainTopIso_naturality
      (orderedLaurentNativeCochainReduction R I (q+2) n a) q
      (originalPositiveTop_d_zero R q n) (reducedPositiveTop_d_zero R I a q n))) x
  exact h

private theorem actualPositiveTopQuotientTransport
    (y : (orderedLaurentWeightCochainComplex R (q+2) n).X (q+1) ⧸
      LinearMap.range ((orderedLaurentWeightCochainComplex R (q+2) n).d q (q+1)).hom) :
    (Submodule.Quotient.restrictScalarsEquiv R
      (LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n)))
      (reducedPositiveTopRangeEquiv R I a q n
        (moduleCatConcreteOpcyclesMap (actualPositiveTopShortMap R I a q n) y)) =
    orderedLaurentTopQuotientReduction R (q+1) n (I ^ a)
      (originalPositiveTopRangeEquiv R q n y) := by
  letI : Module (R ⧸ I ^ a)
      ((orderedLaurentWeightReducedCochainComplex R (q+2) n I a).X (q+1)) :=
    inferInstanceAs (Module (R ⧸ I ^ a)
      (OrderedLaurentWeightTerm (R ⧸ I ^ a) (q+2) (q+2) n))
  refine Submodule.Quotient.induction_on _ y ?_
  intro s
  change Submodule.Quotient.mk
    ((orderedLaurentNativeCochainReduction R I (q+2) n a).f (q+1) s) =
      orderedLaurentTopQuotientReduction R (q+1) n (I ^ a) (Submodule.Quotient.mk s)
  rw [orderedLaurentTopQuotientReduction_mk,orderedLaurentNativeCochainReduction_apply]

theorem orderedLaurentNativePositiveTopReduction_quotient
    (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1)) :
    orderedLaurentReducedPositiveTopQuotientEquiv R I a q n
      (orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x) =
    orderedLaurentTopQuotientReduction R (q+1) n (I ^ a)
      (orderedLaurentPositiveTopHomologyQuotientEquiv R q n x) := by
  change (Submodule.Quotient.restrictScalarsEquiv R
      (LinearMap.range (orderedLaurentWeightDifferential (R ⧸ I ^ a) (q+2) (q+1) n)))
    (reducedPositiveTopRangeEquiv R I a q n
      (reducedPositiveTopRawEquiv R I a q n
        (orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x))) = _
  rw [actualPositiveTopRaw_naturality,actualPositiveTopQuotientTransport,
    originalPositiveTopEquiv_eq_raw]

theorem orderedLaurentNativePositiveTopReduction_coordinates
    (x : (orderedLaurentWeightCochainComplex R (q+2) n).homology (q+1))
    (e : negativeLaurentWeights (q+2) n) :
    orderedLaurentReducedPositiveTopFiniteCoordinates R I a q n
      (orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x) e =
      Ideal.Quotient.mk (I ^ a) (orderedLaurentPositiveTopHomologyFiniteCoordinates R q n x e) := by
  change orderedLaurentTopQuotientFiniteCoordinates (R ⧸ I ^ a) (q+1) n
    (orderedLaurentReducedPositiveTopQuotientEquiv R I a q n
      (orderedLaurentNativeHomologyReduction R I (q+2) n a (q+1) x)) e = _
  rw [orderedLaurentNativePositiveTopReduction_quotient]
  exact orderedLaurentTopQuotientReduction_coordinates R (q+1) n (I ^ a) _ e

end VasiuICM
#print axioms VasiuICM.orderedLaurentNativePositiveTopReduction_quotient
#print axioms VasiuICM.orderedLaurentNativePositiveTopReduction_coordinates
