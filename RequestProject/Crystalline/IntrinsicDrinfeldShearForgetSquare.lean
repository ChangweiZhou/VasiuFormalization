import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleShearEquiv
import RequestProject.Crystalline.IntrinsicDrinfeldShearScheme

/-! # The represented congruence shear fixes the actual lower-level map

The square is proved by evaluating the two algebra maps on the original
universal basis. The inverse square follows from the proved upper-level
isomorphism; neither square is assumed as additional input.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (j₀ : R)
variable (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- The literal congruence shear commutes with forgetting to the unchanged lower pair. -/
theorem drinfeldLevelShearSchemeIso_forget :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn
        (Nat.le_of_dvd (by omega : 0 < n) hmn)).hom ≫
      G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn := by
  let F := G.drinfeldModuliForget j₀ hm hn hmn
  have hc : (G.drinfeldLevelShearHom hn j₀ Pn m).comp
        (LevelModuli.levelHom Pm Pn F) = LevelModuli.levelHom Pm Pn F := by
    apply Pm.algHom_ext
    simp only [(G.drinfeldLevelModuliDatum m j₀).map_comp, LevelModuli.map_levelHom]
    change G.drinfeldPointMap m (G.drinfeldLevelShearHom hn j₀ Pn m)
        (G.drinfeldPointLower hm hn hmn Pn.univ) =
      G.drinfeldPointLower hm hn hmn Pn.univ
    rw [← G.drinfeldPointLower_map, G.drinfeldLevelShearHom_univ,
      G.drinfeldPointLower_shear]
  rw [G.drinfeldLevelShearSchemeIso_hom]
  change Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hn j₀ Pn m).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pm Pn F).toRingHom) =
    Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pm Pn F).toRingHom)
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((G.drinfeldLevelShearHom hn j₀ Pn m).comp
        (LevelModuli.levelHom Pm Pn F)).toRingHom) = _
  rw [hc]

/-- The explicit inverse has the same unchanged lower-level map. -/
theorem drinfeldLevelShearSchemeIso_inv_forget :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn
        (Nat.le_of_dvd (by omega : 0 < n) hmn)).inv ≫
      G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn := by
  let e := G.drinfeldLevelShearSchemeIso hn j₀ Pn
    (Nat.le_of_dvd (by omega : 0 < n) hmn)
  have hh : e.hom ≫ G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
      G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn :=
    G.drinfeldLevelShearSchemeIso_forget hm hn hmn j₀ Pm Pn
  change e.inv ≫ G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn = _
  calc
    e.inv ≫ G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
        e.inv ≫ (e.hom ≫ G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn) := by rw [hh]
    _ = _ := by rw [← Category.assoc, e.inv_hom_id, Category.id_comp]

end VasiuICM.CommGroupSchemeOver
