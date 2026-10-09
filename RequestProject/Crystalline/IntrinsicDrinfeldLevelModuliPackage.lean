import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliDatum
import RequestProject.Crystalline.IntrinsicDrinfeldBasisRepresentation

/-! # The finite package of the actual intrinsic basis functor

The algebra and its universal pair come from the checked closed-equalizer
construction. Pair extensionality converts its two coordinate equations into
the existing level-moduli package's genuine pointwise representability property.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

theorem exists_finite_drinfeldLevelModuliPackage
    [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
    (n : ℕ) (hn : 2 ≤ n) (j₀ : R)
    [IsFinite (G.torsion n).hom] [Flat (G.torsion n).hom]
    [LocallyOfFinitePresentation (G.torsion n).hom] :
    ∃ P : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀),
      Module.Finite R P.B₀ := by
  classical
  obtain ⟨C, hC, hAC, hfinite, Pu, Qu, hBasis, hclass⟩ :=
    G.exists_moduleFinite_represents_isDrinfeldBasisOver n hn
  letI : CommRing C := hC
  letI : Algebra R C := hAC
  let univ : G.DrinfeldPoints n C := ⟨(Pu, Qu), hBasis⟩
  let pkg : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀) :=
    { B₀ := C
      instCommRing := hC
      instAlgebra := hAC
      univ := univ
      represents := by
        intro T _ _ x
        obtain ⟨φ, hφ, huniq⟩ := (hclass T x.1.1 x.1.2).mp x.2
        refine ⟨φ, ?_, ?_⟩
        · exact G.drinfeldPoint_ext n hφ.1 hφ.2
        · intro ψ hψ
          apply huniq ψ
          exact ⟨congrArg (fun y : G.DrinfeldPoints n T => y.1.1.1) hψ,
            congrArg (fun y : G.DrinfeldPoints n T => y.1.2.1) hψ⟩ }
  exact ⟨pkg, hfinite⟩

end VasiuICM.CommGroupSchemeOver
