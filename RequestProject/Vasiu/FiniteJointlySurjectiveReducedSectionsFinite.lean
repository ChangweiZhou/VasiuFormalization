import RequestProject.Vasiu.ReducedSchemePointDetection
import RequestProject.Vasiu.AffineStructuralSectionMap
import Mathlib.RingTheory.Noetherian.Basic

/-! Global sections on a reduced target inject into the sections of an actual
jointly surjective family. Finiteness is a receiver for a finite family whose
literal structural section modules are finite, not a coherence assertion. -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
namespace VasiuICM

 theorem reducedScheme_globalSections_jointlySurjective_injective
    {X : Scheme.{u}} [IsReduced X] {ι : Type v}
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ X)
    (hcover : ∀ x : X, ∃ i, ∃ y : Y i, f i y = x) :
    Function.Injective (fun s : Γ(X,⊤) => fun i => (f i).appTop s) := by
  intro s t h
  apply sub_eq_zero.mp
  apply reducedScheme_section_eq_zero_of_residueEvaluations X ⊤ (s - t)
  intro x
  obtain ⟨i,y,hy⟩ := hcover x.1
  have he : (f i).appTop (s - t) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  have hn := Scheme.Γevaluation_naturality_apply (f i) y (s - t)
  have hz : X.Γevaluation (f i y) (s - t) = 0 := by
    apply ((f i).residueFieldMap y).hom.injective
    rw [map_zero, hn, he, map_zero]
  change X.Γevaluation x.1 (s - t) = 0
  exact (congrArg (fun z : X => X.Γevaluation z (s - t) = 0) hy).mp hz

theorem finiteJointlySurjective_reducedTarget_globalSections_finite
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [IsReduced X] {ι : Type v} [Fintype ι]
    (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ X) (p : X ⟶ Spec (.of R))
    (hcover : ∀ x : X, ∃ i, ∃ y : Y i, f i y = x)
    (hfinite : ∀ i, letI := (f i ≫ p).sectionsAlgebra ⊤; Module.Finite R Γ(Y i,⊤)) :
    letI := p.sectionsAlgebra ⊤; Module.Finite R Γ(X,⊤) := by
  letI := p.sectionsAlgebra ⊤
  letI (i : ι) := (f i ≫ p).sectionsAlgebra ⊤
  letI (i : ι) : Module.Finite R Γ(Y i,⊤) := hfinite i
  let l : Γ(X,⊤) →ₗ[R] ∀ i, Γ(Y i,⊤) :=
    LinearMap.pi fun i => (affineStructuralSectionMap (f i ≫ p) p (f i) rfl).toLinearMap
  exact Module.Finite.of_injective l
    (reducedScheme_globalSections_jointlySurjective_injective Y f hcover)

end VasiuICM
#print axioms VasiuICM.reducedScheme_globalSections_jointlySurjective_injective
#print axioms VasiuICM.finiteJointlySurjective_reducedTarget_globalSections_finite
