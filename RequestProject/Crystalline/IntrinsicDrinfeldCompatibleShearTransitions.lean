import RequestProject.Crystalline.IntrinsicDrinfeldShearLowering
import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShearScheme

/-! # The actual marked-tower transitions intertwine the congruence shear

The upper represented square follows by classifying the scaled and sheared
original universal basis. Both projections then prove the square on the
original fixed-marking pullbacks. The forward coefficient is the same at
every level of this tower.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]

/-- The represented level map intertwines upper shears with the same coefficient. -/
theorem drinfeldLevelShearSchemeIso_transition {m n k : ℕ}
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : R)
    (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
    (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))
    (hk : k ≤ m) :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn
        (le_trans hk (Nat.le_of_dvd (by omega : 0 < n) hmn))).hom ≫
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
      G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn ≫
        (G.drinfeldLevelShearSchemeIso hm j₀ Pm hk).hom := by
  let F := G.drinfeldModuliForget j₀ hm hn hmn
  have hc : (G.drinfeldLevelShearHom hn j₀ Pn k).comp
        (LevelModuli.levelHom Pm Pn F) =
      (LevelModuli.levelHom Pm Pn F).comp (G.drinfeldLevelShearHom hm j₀ Pm k) := by
    apply Pm.algHom_ext
    simp only [(G.drinfeldLevelModuliDatum m j₀).map_comp, LevelModuli.map_levelHom]
    change G.drinfeldPointMap m (G.drinfeldLevelShearHom hn j₀ Pn k)
        (G.drinfeldPointLower hm hn hmn Pn.univ) =
      G.drinfeldPointMap m (LevelModuli.levelHom Pm Pn F)
        (G.drinfeldPointMap m (G.drinfeldLevelShearHom hm j₀ Pm k) Pm.univ)
    rw [G.drinfeldLevelShearHom_univ, ← G.drinfeldPointLower_map, G.drinfeldLevelShearHom_univ,
      ← G.drinfeldPointShear_map]
    change G.drinfeldPointLower hm hn hmn (G.drinfeldPointShear hn k Pn.univ) =
      G.drinfeldPointShear hm k
        ((G.drinfeldLevelModuliDatum m j₀).map (LevelModuli.levelHom Pm Pn F) Pm.univ)
    rw [LevelModuli.map_levelHom]
    exact G.drinfeldPointLower_shear_comm hm hn hmn k Pn.univ
  rw [G.drinfeldLevelShearSchemeIso_hom, G.drinfeldLevelShearSchemeIso_hom]
  change Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hn j₀ Pn k).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pm Pn F).toRingHom) =
    Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pm Pn F).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hm j₀ Pm k).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((G.drinfeldLevelShearHom hn j₀ Pn k).comp
        (LevelModuli.levelHom Pm Pn F)).toRingHom) =
    Spec.map (CommRingCat.ofHom
      ((LevelModuli.levelHom Pm Pn F).comp
        (G.drinfeldLevelShearHom hm j₀ Pm k)).toRingHom)
  rw [hc]

/-- The original fixed-marking fibre transitions intertwine the actual automorphisms. -/
theorem drinfeldCompatibleLevelShearIso_transition {r m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
    (b : G.DrinfeldPoints r R) (j₀ : R)
    (Pr : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum r j₀))
    (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
    (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀)) :
    (G.drinfeldCompatibleLevelShearIso hr hn (dvd_trans hrm hmn) b j₀ Pr Pn).hom ≫
        G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn =
      G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn ≫
        (G.drinfeldCompatibleLevelShearIso hr hm hrm b j₀ Pr Pm).hom := by
  apply pullback.hom_ext
  · change (G.drinfeldCompatibleLevelShear hr hn (dvd_trans hrm hmn) b j₀ Pr Pn ≫
          G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn) ≫
            G.drinfeldCompatibleLevelUpper hr hm hrm b j₀ Pr Pm =
        (G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn ≫
          G.drinfeldCompatibleLevelShear hr hm hrm b j₀ Pr Pm) ≫
            G.drinfeldCompatibleLevelUpper hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc,
      G.drinfeldCompatibleLevelTransition_upper, G.drinfeldCompatibleLevelTransition_upper_assoc,
      G.drinfeldCompatibleLevelShear_upper, G.drinfeldCompatibleLevelShear_upper_assoc]
    rw [G.drinfeldLevelShearSchemeIso_transition hm hn hmn j₀ Pm Pn
      (Nat.le_of_dvd (by omega : 0 < m) hrm)]
  · change (G.drinfeldCompatibleLevelShear hr hn (dvd_trans hrm hmn) b j₀ Pr Pn ≫
          G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn) ≫
            G.drinfeldCompatibleLevelStruct hr hm hrm b j₀ Pr Pm =
        (G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn ≫
          G.drinfeldCompatibleLevelShear hr hm hrm b j₀ Pr Pm) ≫
            G.drinfeldCompatibleLevelStruct hr hm hrm b j₀ Pr Pm
    simp only [Category.assoc, G.drinfeldCompatibleLevelTransition_over,
      G.drinfeldCompatibleLevelShear_over]

end VasiuICM.CommGroupSchemeOver
