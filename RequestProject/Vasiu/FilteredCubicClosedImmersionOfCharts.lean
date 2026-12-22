import RequestProject.Vasiu.FilteredCubicActualTargetCover
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Target-local closed immersion descent for the SAME cubic morphism.
The local maps are genuine cartesian base changes, not merely maps from
a cover of the source. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

/-- Closed immersions descend along an actual target open-immersion cover,
using the supplied cartesian squares to identify the native pullbacks. -/
theorem isClosedImmersion_of_cartesian_open_cover
    {X Y : Scheme.{u}} (g : X ⟶ Y) {ι : Type v}
    (V Z : ι → Scheme.{u}) (k : ∀ i, V i ⟶ Y)
    (a : ∀ i, Z i ⟶ X) (γ : ∀ i, Z i ⟶ V i)
    [∀ i, IsOpenImmersion (k i)] [∀ i, IsClosedImmersion (γ i)]
    (H : ∀ i, IsPullback (γ i) (a i) (k i) g)
    (hcover : (⨆ i, (k i).opensRange) = ⊤) : IsClosedImmersion g := by
  let C : Y.OpenCover :=
    { I₀ := ι
      X := V
      f := k
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        refine ⟨?_,inferInstance⟩
        intro y
        have hy : y ∈ (⨆ i, (k i).opensRange) := by rw [hcover]; trivial
        simpa only [TopologicalSpace.Opens.mem_iSup] using! hy }
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsClosedImmersion) C
  intro i
  change IsClosedImmersion (pullback.snd g (k i))
  rw [← (H i).flip.isoPullback_inv_snd]
  infer_instance

/-- Two genuine target charts suffice. Source inclusions may in particular
be the actual opens used to construct the coordinate-ring maps. -/
theorem isClosedImmersion_of_two_cartesian_open_charts
    {X Y V0 V2 Z0 Z2 : Scheme.{u}} (g : X ⟶ Y)
    (k0 : V0 ⟶ Y) (k2 : V2 ⟶ Y)
    (a0 : Z0 ⟶ X) (a2 : Z2 ⟶ X)
    (γ0 : Z0 ⟶ V0) (γ2 : Z2 ⟶ V2)
    [IsOpenImmersion k0] [IsOpenImmersion k2]
    [IsClosedImmersion γ0] [IsClosedImmersion γ2]
    (H0 : IsPullback γ0 a0 k0 g) (H2 : IsPullback γ2 a2 k2 g)
    (hcover : k0.opensRange ⊔ k2.opensRange = ⊤) : IsClosedImmersion g := by
  let V : Bool → Scheme.{u} := fun b => if b then V2 else V0
  let Z : Bool → Scheme.{u} := fun b => if b then Z2 else Z0
  let k : ∀ b, V b ⟶ Y := fun b => by cases b; exact k0; exact k2
  let a : ∀ b, Z b ⟶ X := fun b => by cases b; exact a0; exact a2
  let γ : ∀ b, Z b ⟶ V b := fun b => by cases b; exact γ0; exact γ2
  haveI : ∀ b, IsOpenImmersion (k b) := by intro b; cases b <;> infer_instance
  haveI : ∀ b, IsClosedImmersion (γ b) := by intro b; cases b <;> infer_instance
  apply isClosedImmersion_of_cartesian_open_cover g V Z k a γ
  · intro b
    cases b
    · exact H0
    · exact H2
  · simpa only [iSup_bool_eq, k, Bool.false_eq_true, if_false, if_true] using! (show k2.opensRange ⊔ k0.opensRange = ⊤ by simpa only [sup_comm] using! hcover)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual global filtered cubic needs only its zero and last quotient
charts. Closed immersion of these SAME cartesian chart maps implies closed
immersion of g; no independent choice of a model morphism occurs. -/
theorem filteredCubic_isClosedImmersion_of_cartesian_charts
    {R : Type u} [CommRing R] (a1 a2 a3 a4 a6 : R)
    {X Z0 Z2 : Scheme.{u}}
    (g : X ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (i0 : Z0 ⟶ X) (i2 : Z2 ⟶ X)
    (γ0 : Z0 ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0)))
    (γ2 : Z2 ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    [IsClosedImmersion γ0] [IsClosedImmersion γ2]
    (H0 : IsPullback γ0 i0 (homogeneousCubicChartToScheme _ _ 0) g)
    (H2 : IsPullback γ2 i2 (homogeneousCubicChartToScheme _ _ 2) g) :
    IsClosedImmersion g := by
  exact isClosedImmersion_of_two_cartesian_open_charts g
    (homogeneousCubicChartToScheme _ _ 0) (homogeneousCubicChartToScheme _ _ 2)
    i0 i2 γ0 γ2 H0 H2
    (filteredCubic_chartZero_sup_chartTwo a1 a2 a3 a4 a6)

end VasiuICM
#print axioms VasiuICM.isClosedImmersion_of_cartesian_open_cover
#print axioms VasiuICM.isClosedImmersion_of_two_cartesian_open_charts
#print axioms VasiuICM.filteredCubic_isClosedImmersion_of_cartesian_charts
