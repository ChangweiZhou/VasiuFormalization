import RequestProject.Vasiu.NativeCubicTraceKernelOriginQuotient

/-! A literal local origin fiber Spec K is an open chart of the SAME global
scheme kernel. No replacement reduced kernel is introduced. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.WeierstrassCubic
open WeierstrassCubicYChart
variable {K R : Type u} [Field K] [CommRing R]
  (W V : WeierstrassCurve K)
  (g : projectiveScheme W ⟶ projectiveScheme V)
  (j : Spec (CommRingCat.of R) ⟶ projectiveScheme W) [IsOpenImmersion j]
  (θ : YAffineRing V →+* R)
  (hj : j ≫ g = Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion V)

-- Mathlib v4.31: the direct quotient `Semiring`/`CommSemiring` instances do not unify with
-- the ones through `CommRing` used by the Y-chart ring maps, so use only the `CommRing` path.
attribute [-instance] Ideal.Quotient.semiring Ideal.Quotient.commSemiring


/-- The canonical base change map from the literal local fiber to the global kernel. -/
def nativeTraceLocalKernelToGlobal :
    pullback (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion V) (yOriginSection V) ⟶
      pullback g (yOriginSection V) :=
  pullback.map _ _ _ _ j (𝟙 _) (𝟙 _) (by simpa using! hj.symm) (by simp)

instance nativeTraceLocalKernelToGlobal_isOpenImmersion :
    IsOpenImmersion (nativeTraceLocalKernelToGlobal W V g j θ hj) := by
  unfold nativeTraceLocalKernelToGlobal
  infer_instance

@[reassoc] theorem nativeTraceLocalKernelToGlobal_fst :
    nativeTraceLocalKernelToGlobal W V g j θ hj ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ j := by
  simp only [nativeTraceLocalKernelToGlobal, pullback.map, pullback.lift_fst]

/-- Applying the constructed origin-fiber isomorphism gives an actual open
Spec K chart in the global kernel. -/
def nativeTraceKernelPointChart
    (e : Spec (CommRingCat.of K) ≅
      pullback (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion V) (yOriginSection V)) :
    Spec (CommRingCat.of K) ⟶ pullback g (yOriginSection V) :=
  e.hom ≫ nativeTraceLocalKernelToGlobal W V g j θ hj

instance nativeTraceKernelPointChart_isOpenImmersion
    (e : Spec (CommRingCat.of K) ≅
      pullback (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion V) (yOriginSection V)) :
    IsOpenImmersion (nativeTraceKernelPointChart W V g j θ hj e) := by
  unfold nativeTraceKernelPointChart
  infer_instance

@[reassoc] theorem nativeTraceKernelPointChart_source
    (e : Spec (CommRingCat.of K) ≅
      pullback (Spec.map (CommRingCat.ofHom θ) ≫ inputYChartInclusion V) (yOriginSection V))
    (ε : R →+* K) (he : e.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom ε))
    (hε : Spec.map (CommRingCat.ofHom ε) ≫ j = yOriginSection W) :
    nativeTraceKernelPointChart W V g j θ hj e ≫ pullback.fst _ _ = yOriginSection W := by
  rw [nativeTraceKernelPointChart, Category.assoc, nativeTraceLocalKernelToGlobal_fst,
    ← Category.assoc, he, hε]
end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeTraceKernelPointChart_isOpenImmersion
#print axioms VasiuICM.WeierstrassCubic.nativeTraceKernelPointChart_source
