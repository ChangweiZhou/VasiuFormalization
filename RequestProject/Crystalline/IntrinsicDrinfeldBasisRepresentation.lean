import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Reuse.AnthropicDrinfeldBasisRepresentation

/-! # Finite representability of intrinsic full-level bases

The algebra is constructed by the closed subscheme of pairs of torsion points.
Its universal property classifies the actual intrinsic divisor condition; no
representing algebra or representability hypothesis is supplied.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

/-- A finite algebra universally classifies the genuine section/divisor basis
condition whenever the actual kernel is finite, flat, and finitely presented. -/
theorem exists_moduleFinite_represents_isDrinfeldBasisOver
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (n : ℕ) (hn : 2 ≤ n)
    [IsFinite (G.torsion n).hom] [Flat (G.torsion n).hom]
    [LocallyOfFinitePresentation (G.torsion n).hom] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C) (_ : Module.Finite R C)
      (Pu Qu : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R C))) G.hom)
      (_ : G.IsDrinfeldBasisOver n (Spec.map (CommRingCat.ofHom (algebraMap R C))) Pu Qu),
      ∀ (T : Type u) [CommRing T] [Algebra R T]
        (P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) G.hom),
        G.IsDrinfeldBasisOver n (Spec.map (CommRingCat.ofHom (algebraMap R T))) P Q ↔
          ∃! ψ : C →ₐ[R] T,
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Pu.1 = P.1 ∧
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Qu.1 = Q.1 := by
  haveI : IsFinite (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@IsFinite) n).mpr
      (inferInstanceAs (IsFinite (G.torsion n).hom))
  haveI : Flat (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@Flat) n).mpr
      (inferInstanceAs (Flat (G.torsion n).hom))
  haveI : LocallyOfFinitePresentation (G.toAnthropicRelativeGroupLaw.schemeKerStr n) :=
    (G.toAnthropicRelativeGroupLaw_schemeKerStr_property (@LocallyOfFinitePresentation) n).mpr
      (inferInstanceAs (LocallyOfFinitePresentation (G.torsion n).hom))
  exact G.toAnthropicRelativeGroupLaw.exists_moduleFinite_represents_isDrinfeldBasisOver_of_two_le n hn

end VasiuICM.CommGroupSchemeOver
