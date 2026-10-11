import RequestProject.Vasiu.AbelianCurveGlobalDifferentialSections
import RequestProject.Vasiu.ModuleTensorGlobalFrame
import RequestProject.Vasiu.IdentityNegativeDivisorGlobalSections

/-! # Vanishing of the actual negative identity twist of differentials

The tensor presheaf I_e^n tensor Omega is proved to be a sheaf using the
produced global differential frame on the original abelian curve. Its
original section module identifies with that of the actual ideal I_e^n.
The checked negative-divisor vanishing therefore gives H0(Omega(-n[e]))=0
for positive n, without assuming any Serre duality or H1 vanishing.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace VasiuICM.AbelianSchemeCore

variable {K : Type u} [Field K]
  (A : AbelianSchemeCore (Spec (CommRingCat.of K)))
  [SmoothOfRelativeDimension 1 A.hom]

/-- The literal tensor sheaf I_e^n tensor Omega on the original carrier.
The global frame is used only to prove that its tensor presheaf is a sheaf. -/
def negativeDifferentialTwist (n : ℕ) : A.carrier.Modules :=
  Scheme.Modules.tensorWithGlobalFrame (A.one.ker ^ n).toModules A.hom.kaehler
    A.exists_global_differential_frame.choose
    A.exists_global_differential_frame.choose_spec

/-- Sections on each open identify with the original negative-divisor sections. -/
def negativeDifferentialTwistSectionsEquiv (n : ℕ) (U : A.carrier.Opens) :
    Γ(A.negativeDifferentialTwist n, U) ≃ₗ[Γ(A.carrier, U)]
      Γ((A.one.ker ^ n).toModules, U) :=
  Scheme.Modules.tensorGlobalFrameSectionsEquiv _ _
    A.exists_global_differential_frame.choose
    A.exists_global_differential_frame.choose_spec U

/-- Every global section of the actual negative differential twist vanishes. -/
theorem negative_differential_twist_globalSection_eq_zero
    (n : ℕ) (hn : n ≠ 0) (s : Γ(A.negativeDifferentialTwist n, ⊤)) : s = 0 := by
  apply (A.negativeDifferentialTwistSectionsEquiv n ⊤).injective
  rw [map_zero]
  exact A.identity_negative_divisor_globalSection_eq_zero_of_integral_base n hn _

/-- The actual H0 module of a strictly negative identity twist is zero. -/
theorem negative_differential_twist_globalSections_subsingleton
    (n : ℕ) (hn : n ≠ 0) : Subsingleton Γ(A.negativeDifferentialTwist n, ⊤) := by
  refine ⟨fun s t => ?_⟩
  rw [A.negative_differential_twist_globalSection_eq_zero n hn s,
    A.negative_differential_twist_globalSection_eq_zero n hn t]

end VasiuICM.AbelianSchemeCore

#print axioms VasiuICM.AbelianSchemeCore.negativeDifferentialTwist
#print axioms VasiuICM.AbelianSchemeCore.negative_differential_twist_globalSection_eq_zero
#print axioms VasiuICM.AbelianSchemeCore.negative_differential_twist_globalSections_subsingleton
