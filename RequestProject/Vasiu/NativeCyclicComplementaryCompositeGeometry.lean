import RequestProject.Vasiu.NativeCyclicComplementaryQuotientData
import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent

/-! The literal composite is finite étale and surjective, by its actual two
quotient maps and the produced intervening classifier-native isomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2 ≤ d)
variable (hu : IsUnit ((d*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*(d*N))) (𝟙 _) A B)

theorem cyclicComplementaryComposite_finiteEtale_surjective :
    IsFinite (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left ∧
    Etale (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left ∧
    Surjective (cyclicComplementaryCompositeHom R0 W d N hd hu A B hb).left := by
  let f1 := nativeCyclicHigherMarkedHom W d (d*N) hd hu A B hb
  let e := (Grp.forget _).mapIso
    (classifierNativeGroupIso R0 (cyclicComplementaryMarkedSource W d N hd hu A B hb))
  let f2 := cyclicComplementarySecondHom R0 W d N hd hu A B hb
  have h1 := nativeCyclicHigherMarkedHom_finiteEtale_surjective W d (d*N) hd hu A B hb
  have h2 := nativeCyclicHigherMarkedHom_finiteEtale_surjective
    (cyclicComplementaryNativeCurve R0 W d N hd hu A B hb) d N hd
    (cyclicComplementaryNative_level_unit d N hu)
    (cyclicComplementaryNativeFirst R0 W d N hd hu A B hb)
    (cyclicComplementaryNativeSecond R0 W d N hd hu A B hb)
    (cyclicComplementaryNative_basis R0 W d N hd hu A B hb)
  letI : IsFinite f1.left := h1.1
  letI : Etale f1.left := h1.2.1
  letI : Surjective f1.left := h1.2.2
  letI : IsFinite f2.left := h2.1
  letI : Etale f2.left := h2.2.1
  letI : Surjective f2.left := h2.2.2
  let E := (Over.forget _).mapIso e
  change IsFinite (f1.left ≫ E.hom ≫ f2.left) ∧
    Etale (f1.left ≫ E.hom ≫ f2.left) ∧ Surjective (f1.left ≫ E.hom ≫ f2.left)
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicComplementaryComposite_finiteEtale_surjective
