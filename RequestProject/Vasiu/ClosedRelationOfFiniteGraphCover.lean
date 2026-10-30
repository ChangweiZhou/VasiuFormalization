import RequestProject.Vasiu.UniversallyClosedOfFiniteOpenCover
import RequestProject.Vasiu.SeparatedOfUniversallyClosedDiagonal

/-! A finite actual open cover by closed graph components makes a monomorphic
relation a closed immersion. This is a receiver for the produced global graph
cover, not an assumption that a candidate relation or quotient exists. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM
universe u v
variable {A T : Scheme.{u}}

theorem isClosedImmersion_of_mono_finite_closed_cover
    (r : A ⟶ T) [Mono r] (C : Scheme.OpenCover.{v} A) [Finite C.I₀]
    (hc : ∀ i, IsClosedImmersion (C.f i ≫ r)) : IsClosedImmersion r := by
  letI : UniversallyClosed r := universallyClosed_of_finite_openCover C r
    (fun i => by letI := hc i; infer_instance)
  letI : LocallyOfFiniteType r := IsZariskiLocalAtSource.of_openCover C
    (fun i => by letI := hc i; infer_instance)
  letI : IsProper r := {}
  exact (IsClosedImmersion.iff_isProper_and_mono r).mpr ⟨inferInstance, inferInstance⟩

theorem isSeparated_of_fpqc_finite_closed_graph_relation
    {X S : Scheme.{u}} (f : X ⟶ S) (c : T ⟶ pullback f f)
    [Surjective c] [Flat c] [QuasiCompact c]
    (r : A ⟶ T) (s : A ⟶ X) (hsq : IsPullback r s c (pullback.diagonal f))
    [Mono r] (C : Scheme.OpenCover.{v} A) [Finite C.I₀]
    (hc : ∀ i, IsClosedImmersion (C.f i ≫ r)) : IsSeparated f := by
  letI : IsClosedImmersion r := isClosedImmersion_of_mono_finite_closed_cover r C hc
  exact isSeparated_of_fpqc_closed_diagonal_relation f c r s hsq

end VasiuICM
#print axioms VasiuICM.isClosedImmersion_of_mono_finite_closed_cover
#print axioms VasiuICM.isSeparated_of_fpqc_finite_closed_graph_relation
