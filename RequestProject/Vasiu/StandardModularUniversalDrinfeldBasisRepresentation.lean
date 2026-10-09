import RequestProject.Crystalline.IntrinsicDrinfeldBasisRepresentation
import RequestProject.Vasiu.StandardModularUniversalMultiplicationEtale

/-! # Intrinsic finite full-level algebra on the actual universal elliptic curve

For every level `n ≥ 2` invertible in the actual coefficient ring, construct a
finite algebra whose algebra maps uniquely classify genuine Drinfeld bases of
the original universal abelian scheme.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory NeronModelInfra StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

theorem universalAbelianScheme_exists_moduleFinite_represents_isDrinfeldBasisOver
    (n : ℕ) (hn : 2 ≤ n) (hnunit : IsUnit (n : CoordinateRing R)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra (CoordinateRing R) C)
      (_ : Module.Finite (CoordinateRing R) C)
      (Pu Qu : SchemeHomOver
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C)))
        (universalAbelianScheme R).hom)
      (_ : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) C))) Pu Qu),
      ∀ (T : Type) [CommRing T] [Algebra (CoordinateRing R) T]
        (P Q : SchemeHomOver
          (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
          (universalAbelianScheme R).hom),
        (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
          (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q ↔
          ∃! ψ : C →ₐ[CoordinateRing R] T,
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Pu.1 = P.1 ∧
            Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ Qu.1 = Q.1 := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  haveI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  haveI : IsFinite (G.torsion n).hom :=
    universalAbelianScheme_torsion_isFinite R n hnunit
  haveI : Etale (G.torsion n).hom :=
    universalAbelianScheme_torsion_etale R n hnunit
  exact G.exists_moduleFinite_represents_isDrinfeldBasisOver n hn

end VasiuICM.StandardModularUniversalProjectiveCurve
