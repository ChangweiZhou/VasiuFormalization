import RequestProject.Vasiu.IdentityDivisorExactSequence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # The actual kernel on original sections of the divisor sequence

Taking original sections preserves the first kernel. This identifies exactly
which positive-divisor sections have zero principal part, without assuming
that every principal part has a global lift.
-/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace VasiuICM.AbelianSchemeCore

variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityPrincipalPartsProjection_section_kernel
    (n : ℕ) (U : A.carrier.Opens)
    (z : Γ(A.identityDivisorModule n, U))
    (hz : Scheme.Modules.Hom.app (A.identityPrincipalPartsProjection n) U z = 0) :
    ∃ a : Γ(A.carrier, U), Scheme.Modules.Hom.app (A.unitToIdentityDivisor n) U a = z := by
  let F : A.carrier.Modules ⥤ Ab.{u} :=
    Scheme.Modules.toPresheaf A.carrier ⋙ (evaluation A.carrier.Opensᵒᵖ Ab.{u}).obj (op U)
  letI : F.PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩
  letI : PreservesFiniteLimits ((evaluation A.carrier.Opensᵒᵖ Ab.{u}).obj (op U)) :=
    ⟨fun J _ _ => evaluation_preservesLimitsOfShape (J := J) (op U)⟩
  letI : PreservesFiniteLimits F :=
    comp_preservesFiniteLimits (Scheme.Modules.toPresheaf A.carrier)
      ((evaluation A.carrier.Opensᵒᵖ Ab.{u}).obj (op U))
  have hS := A.identityDivisorShortComplex_shortExact n
  have hE : ((A.identityDivisorShortComplex n).map F).Exact :=
    hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
  exact (ShortComplex.ab_exact_iff _).mp hE z hz

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.identityPrincipalPartsProjection_section_kernel
