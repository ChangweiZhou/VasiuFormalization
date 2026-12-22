import RequestProject.Vasiu.OriginalPrincipalInclusionModelStage
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Category.Ring.Constructions

/-! Exact principal localization certificates survive an actual pushout,
with the denominator mapped by the literal source leg. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM

 theorem principalMapCertificate_of_localization
    {B C : Type u} [CommRing B] [CommRing C] (φ : B →+* C) (b : B)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away b C) :
    PrincipalMapCertificate φ b := by
  letI := φ.toAlgebra
  letI := hloc
  exact ⟨IsLocalization.Away.algebraMap_isUnit b,hloc,
    IsOpenImmersion.of_isLocalization b,PrimeSpectrum.localization_away_comap_range C b⟩

 theorem principalMapCertificate_of_isPushout
    {B C B' C' : Type u} [CommRing B] [CommRing C] [CommRing B'] [CommRing C']
    (f : B →+* C) (h : B →+* B') (k : C →+* C') (g : B' →+* C')
    (H : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom h)
      (CommRingCat.ofHom k) (CommRingCat.ofHom g))
    (b : B) (hb : PrincipalMapCertificate f b) :
    PrincipalMapCertificate g (h b) := by
  letI : Algebra B C := f.toAlgebra
  letI : Algebra B B' := h.toAlgebra
  letI : Algebra C C' := k.toAlgebra
  letI : Algebra B' C' := g.toAlgebra
  letI : Algebra B C' := (g.comp h).toAlgebra
  letI : IsScalarTower B B' C' := IsScalarTower.of_algebraMap_eq' rfl
  have hw : k.comp f = g.comp h := congrArg (fun a : CommRingCat.of B ⟶ CommRingCat.of C' => a.hom) H.w
  letI : IsScalarTower B C C' := IsScalarTower.of_algebraMap_eq' hw.symm
  letI : IsLocalization.Away b C := hb.2.1
  have hp : Algebra.IsPushout B B' C C' :=
    CommRingCat.isPushout_iff_isPushout.mp H.flip
  have hl : IsLocalization (Algebra.algebraMapSubmonoid B' (Submonoid.powers b)) C' :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers b) C).mpr hp
  have haway : IsLocalization.Away (h b) C' := by
    simpa only [Algebra.algebraMapSubmonoid,Submonoid.map_powers] using! hl
  exact principalMapCertificate_of_localization g (h b) haway

end VasiuICM
#print axioms VasiuICM.principalMapCertificate_of_localization
#print axioms VasiuICM.principalMapCertificate_of_isPushout
