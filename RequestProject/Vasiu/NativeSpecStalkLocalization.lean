import RequestProject.Vasiu.ActualTensorDiagonalStalkEquation

/-! Source-only bridge: native ΓSpecIso/germ actions, actual prime
localizations, and the actual Spec-map stalk square. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TensorProduct

namespace VasiuICM

abbrev nativeSpecToStalk (R : CommRingCat.{u}) (q : PrimeSpectrum R) :
    R ⟶ (Spec R).presheaf.stalk q :=
  (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ q (by trivial)

theorem nativeSpecToStalk_eq_toStalk (R : CommRingCat.{u}) (q : PrimeSpectrum R) :
    nativeSpecToStalk R q = StructureSheaf.toStalk R q := rfl

/-- Localization for the explicitly specified ΓSpecIso.inv/germ algebra. -/
theorem nativeSpecToStalk_isLocalization (R : CommRingCat.{u}) (q : PrimeSpectrum R) :
    letI : Algebra R ((Spec R).presheaf.stalk q) := (nativeSpecToStalk R q).hom.toAlgebra
    IsLocalization.AtPrime ((Spec R).presheaf.stalk q) q.asIdeal := by
  exact StructureSheaf.IsLocalization.to_stalk R q

/-- Native localization-to-stalk equivalence, not a supplied comparison. -/
abbrev nativeSpecStalkIso (R : CommRingCat.{u}) (q : PrimeSpectrum R) :
    Localization.AtPrime q.asIdeal ≃+* (Spec R).presheaf.stalk q :=
  (StructureSheaf.stalkIso R q).toRingEquiv

theorem nativeSpecStalkIso_algebraMap (R : CommRingCat.{u}) (q : PrimeSpectrum R) (r : R) :
    nativeSpecStalkIso R q (algebraMap R (Localization.AtPrime q.asIdeal) r) =
      (nativeSpecToStalk R q).hom r :=
  (StructureSheaf.stalkIso R q).commutes r

/-- The actual geometric stalk map is the canonical localRingHom conjugated
by native map-preserving localization/stalk equivalences. -/
theorem nativeSpec_stalkMap_localRingHom {R S : CommRingCat.{u}} (f : R ⟶ S)
    (q : PrimeSpectrum S) :
    CommRingCat.ofHom (nativeSpecStalkIso R (q.comap f.hom)).symm.toRingHom ≫
      CommRingCat.ofHom
        (Localization.localRingHom (q.comap f.hom).asIdeal q.asIdeal f.hom rfl) ≫
      CommRingCat.ofHom (nativeSpecStalkIso S q).toRingHom =
      (Spec.map f).stalkMap q :=
  localRingHom_comp_stalkIso f q

theorem nativeSpec_stalkMap_square {R S : CommRingCat.{u}} (f : R ⟶ S)
    (q : PrimeSpectrum S) :
    nativeSpecToStalk R (q.comap f.hom) ≫ (Spec.map f).stalkMap q =
      f ≫ nativeSpecToStalk S q :=
  stalkMap_toStalk f q

namespace ActualTensorDiagonal

variable (K B : Type u) [CommRing K] [CommRing B] [Algebra K B]

theorem tensorToDiagonalStalk_isLocalization (q : PrimeSpectrum B) :
    letI : Algebra (B ⊗[K] B)
        ((Spec (CommRingCat.of (B ⊗[K] B))).presheaf.stalk ((diagonal K B).base q)) :=
      (tensorToDiagonalStalk K B q).hom.toAlgebra
    IsLocalization.AtPrime
      ((Spec (CommRingCat.of (B ⊗[K] B))).presheaf.stalk ((diagonal K B).base q))
      (q.comap (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom).asIdeal :=
  nativeSpecToStalk_isLocalization (CommRingCat.of (B ⊗[K] B))
    (q.comap (Algebra.TensorProduct.lmul' K : B ⊗[K] B →ₐ[K] B).toRingHom)

end ActualTensorDiagonal
end VasiuICM

#print axioms VasiuICM.nativeSpecToStalk_isLocalization
#print axioms VasiuICM.nativeSpec_stalkMap_localRingHom
#print axioms VasiuICM.ActualTensorDiagonal.tensorToDiagonalStalk_isLocalization
