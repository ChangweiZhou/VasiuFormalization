import RequestProject.Vasiu.TwoOpenChartGluingOver

/-! Glue literal local maps into the produced two-chart scheme. The source
cover and the overlap compatibility are explicit; no global quotient map is
assumed. The target ground map is the native WidePushout descent. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u v
variable {X Q01 : Scheme.{u}} {Q : Fin 2 → Scheme.{u}}
variable (e : ∀ b, Q01 ⟶ Q b) [∀ b, IsOpenImmersion (e b)]
variable (C : Scheme.OpenCover.{v} X) (b : C.I₀ → Fin 2)
variable (q : ∀ i, C.X i ⟶ Q (b i))
variable (hc : ∀ i j,
  pullback.fst (C.f i) (C.f j) ≫ q i ≫ twoOpenChartInclusion e (b i) =
  pullback.snd (C.f i) (C.f j) ≫ q j ≫ twoOpenChartInclusion e (b j))

def openCoverToTwoChartGlue : X ⟶ twoOpenChartGlue e :=
  C.glueMorphisms (fun i => q i ≫ twoOpenChartInclusion e (b i)) hc

@[reassoc]
theorem openCoverToTwoChartGlue_chart (i : C.I₀) :
    C.f i ≫ openCoverToTwoChartGlue e C b q hc =
      q i ≫ twoOpenChartInclusion e (b i) :=
  C.ι_glueMorphisms _ hc i

theorem openCoverToTwoChartGlue_unique (f : X ⟶ twoOpenChartGlue e)
    (hf : ∀ i, C.f i ≫ f = q i ≫ twoOpenChartInclusion e (b i)) :
    f = openCoverToTwoChartGlue e C b q hc := by
  apply C.hom_ext
  intro i
  rw [openCoverToTwoChartGlue_chart, hf i]

variable {S : Scheme.{u}} (pX : X ⟶ S)
variable (p01 : Q01 ⟶ S) (p : ∀ j, Q j ⟶ S)
variable (hp : ∀ j, e j ≫ p j = p01)

theorem openCoverToTwoChartGlue_over
    (hq : ∀ i, q i ≫ p (b i) = C.f i ≫ pX) :
    openCoverToTwoChartGlue e C b q hc ≫ twoOpenChartGroundMap e p01 p hp = pX := by
  apply C.hom_ext
  intro i
  rw [← Category.assoc, openCoverToTwoChartGlue_chart, Category.assoc,
    twoOpenChartInclusion_ground, hq i]

end VasiuICM
#print axioms VasiuICM.openCoverToTwoChartGlue_unique
#print axioms VasiuICM.openCoverToTwoChartGlue_over
