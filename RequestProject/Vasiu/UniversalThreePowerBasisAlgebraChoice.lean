import RequestProject.Vasiu.UniversalThreePowerBasisAlgebra

/-! Selected actual representing algebras and literal universal markings. This
bundles the proved constructor, not a representability assumption. No level
alignment or geometric surjectivity is asserted. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

structure ThreePowerBasisAlgebra (r : ℕ) where
  carrier : Type
  [ring : CommRing carrier]
  [algebra : Algebra (CoordinateRing R) carrier]
  [finite : Module.Finite (CoordinateRing R) carrier]
  first : SchemeHomOver
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) carrier)))
    (universalAbelianScheme R).hom
  second : SchemeHomOver
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) carrier)))
    (universalAbelianScheme R).hom
  basis : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
    (3^(r+1)) (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) carrier))) first second
  represents : ∀ (T : Type) [CommRing T] [Algebra (CoordinateRing R) T]
    (P Q : SchemeHomOver
      (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
      (universalAbelianScheme R).hom),
    (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
      (3^(r+1)) (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q ↔
      ∃! ψ : carrier →ₐ[CoordinateRing R] T,
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ first.val = P.val ∧
        Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ second.val = Q.val

attribute [instance] ThreePowerBasisAlgebra.ring ThreePowerBasisAlgebra.algebra
  ThreePowerBasisAlgebra.finite

def threePowerBasisAlgebra (r : ℕ) : ThreePowerBasisAlgebra R r :=
  Classical.choice (by
    obtain ⟨C,hC,hA,hf,P,Q,hb,hr⟩ := universalAbelianScheme_exists_threePower_basisAlgebra R r
    exact ⟨{
      carrier := C
      ring := hC
      algebra := hA
      finite := hf
      first := P
      second := Q
      basis := hb
      represents := hr }⟩)

namespace ThreePowerBasisAlgebra
variable {R} {r : ℕ} (C : ThreePowerBasisAlgebra R r)
variable {T : Type} [CommRing T] [Algebra (CoordinateRing R) T]
  (P Q : SchemeHomOver
    (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T)))
    (universalAbelianScheme R).hom)
  (hb : (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver
    (3^(r+1)) (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) T))) P Q)

def classify : C.carrier →ₐ[CoordinateRing R] T :=
  Classical.choose ((C.represents T P Q).mp hb)

theorem classify_spec :
    Spec.map (CommRingCat.ofHom (C.classify P Q hb).toRingHom) ≫ C.first.val = P.val ∧
    Spec.map (CommRingCat.ofHom (C.classify P Q hb).toRingHom) ≫ C.second.val = Q.val :=
  (Classical.choose_spec ((C.represents T P Q).mp hb)).1

theorem classify_unique (ψ : C.carrier →ₐ[CoordinateRing R] T)
    (hψ : Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ C.first.val = P.val ∧
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ C.second.val = Q.val) :
    ψ = C.classify P Q hb :=
  (Classical.choose_spec ((C.represents T P Q).mp hb)).2 ψ hψ

end ThreePowerBasisAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.threePowerBasisAlgebra
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra.classify_spec
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.ThreePowerBasisAlgebra.classify_unique
