import RequestProject.Vasiu.CurveClosedPoints
import RequestProject.Vasiu.StandardSmoothCurveValuation
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! Actual smooth-curve producer for the local-affine criterion. -/
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.RationalExtension

theorem dimensionLEOne_of_standardSmoothCurve
    (K S : Type u) [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [Algebra.IsStandardSmoothOfRelativeDimension 1 K S] : Ring.DimensionLEOne S := by
  classical
  obtain ⟨g, hg⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial 1 K S
  let P := MvPolynomial (Fin 1) K
  letI : Algebra P S := g.toRingHom.toAlgebra
  letI : Algebra.Etale P S := hg
  let e : P ≃ₐ[K] Polynomial K :=
    (MvPolynomial.renameEquiv K (Equiv.ofUnique (Fin 1) PUnit.{1})).trans
      (MvPolynomial.uniqueAlgEquiv K PUnit.{1})
  letI : IsPrincipalIdealRing P :=
    IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective
  exact dimensionLEOne_of_quasiFinite P S

theorem exists_affine_dimensionLEOne_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ Ring.DimensionLEOne Γ(X, V) := by
  classical
  obtain ⟨U, hU, V, hV, hx, e, hf⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 1) (f := f) x
  have hUtop : U = ⊤ := by
    ext y
    constructor
    · intro _; trivial
    · intro _
      have hfx : f x ∈ U := e hx
      simpa only [Subsingleton.elim y (f x)] using! hfx
  subst U
  letI : Field Γ(Spec (.of K), ⊤) :=
    (isField_of_isIntegral_of_subsingleton (Spec (.of K))).toField
  letI : Algebra Γ(Spec (.of K), ⊤) Γ(X, V) := (f.appLE ⊤ V e).hom.toAlgebra
  letI : Algebra.IsStandardSmoothOfRelativeDimension 1
      Γ(Spec (.of K), ⊤) Γ(X, V) := hf.toAlgebra
  letI : Nonempty V := ⟨⟨x, hx⟩⟩
  exact ⟨V, hV, hx, dimensionLEOne_of_standardSmoothCurve Γ(Spec (.of K), ⊤) Γ(X, V)⟩

theorem isClosed_singleton_of_nongeneric_of_smoothCurve
    (K : Type u) [Field K] {X : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 f]
    (x : X) (hx : x ≠ genericPoint X) : IsClosed ({x} : Set X) :=
  isClosed_singleton_of_nongeneric_of_affine_dimensionLEOne X
    (exists_affine_dimensionLEOne_of_smoothCurve K f) x hx

end VasiuICM.RationalExtension

#print axioms VasiuICM.RationalExtension.dimensionLEOne_of_standardSmoothCurve

#print axioms VasiuICM.RationalExtension.exists_affine_dimensionLEOne_of_smoothCurve

#print axioms VasiuICM.RationalExtension.isClosed_singleton_of_nongeneric_of_smoothCurve
