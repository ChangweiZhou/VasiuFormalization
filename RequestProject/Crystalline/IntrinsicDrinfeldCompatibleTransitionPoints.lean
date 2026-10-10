import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleTower

/-! # The constructed fibre transition acts by the actual basis scaling -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace VasiuICM.CommGroupSchemeOver
variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  {r m n : ℕ}
  [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
  (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
  (b : G.DrinfeldPoints r R) (j₀ : R)
  (Pr : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum r j₀))
  (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
  (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- The geometric transition of the actual fibres is identified with scaling
the two original upper-basis sections while keeping the prescribed marking. -/
theorem compatibleDrinfeldPointToFibre_lower
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hr hn (dvd_trans hrm hmn) b T) :
    (G.compatibleDrinfeldPointToFibre hr hm hrm b j₀ Pr Pm
        (G.compatibleDrinfeldPointLower hr hm hn hrm hmn b x)).val =
      (G.compatibleDrinfeldPointToFibre hr hn (dvd_trans hrm hmn) b j₀ Pr Pn x).val ≫
        G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn := by
  let F := G.drinfeldModuliForget j₀ hm hn hmn
  have hc : Pm.classify (G.drinfeldPointLower hm hn hmn x.val) =
      (Pn.classify x.val).comp (LevelModuli.levelHom Pm Pn F) := by
    symm
    apply Pm.classify_unique
    rw [(G.drinfeldLevelModuliDatum m j₀).map_comp, LevelModuli.map_levelHom,
      ← F.forget_map, Pn.map_classify]
    rfl
  apply pullback.hom_ext
  · change _ ≫ G.drinfeldCompatibleLevelUpper hr hm hrm b j₀ Pr Pm =
      (_ ≫ G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn) ≫
        G.drinfeldCompatibleLevelUpper hr hm hrm b j₀ Pr Pm
    rw [G.compatibleDrinfeldPointToFibre_upper, Category.assoc,
      G.drinfeldCompatibleLevelTransition_upper, ← Category.assoc,
      G.compatibleDrinfeldPointToFibre_upper]
    change Spec.map (CommRingCat.ofHom
      (Pm.classify (G.drinfeldPointLower hm hn hmn x.val)).toRingHom) = _
    rw [hc]
    change Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pm Pn F).toRingHom ≫
      CommRingCat.ofHom (Pn.classify x.val).toRingHom) = _
    exact Spec.map_comp _ _
  · change _ ≫ G.drinfeldCompatibleLevelStruct hr hm hrm b j₀ Pr Pm =
      (_ ≫ G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn) ≫
        G.drinfeldCompatibleLevelStruct hr hm hrm b j₀ Pr Pm
    rw [(G.compatibleDrinfeldPointToFibre hr hm hrm b j₀ Pr Pm
      (G.compatibleDrinfeldPointLower hr hm hn hrm hmn b x)).property,
      Category.assoc, G.drinfeldCompatibleLevelTransition_over,
      (G.compatibleDrinfeldPointToFibre hr hn (dvd_trans hrm hmn) b j₀ Pr Pn x).property]

end VasiuICM.CommGroupSchemeOver
