import RequestProject.Crystalline.IntrinsicDrinfeldShearForgetSquare

/-! # The actual automorphism of the original fixed-marking fibre

The proved upper-level shear restricts along the actual pullback defining the
compatible-marking scheme. The inverse restricts along the same pullback.
Classification identifies its effect with the literal compatible basis shear
over every test algebra. This concerns the current marked tower itself.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n) (b : G.DrinfeldPoints m R) (j₀ : R)
variable (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- Restrict the constructed upper shear to the original fixed-marking pullback. -/
def drinfeldCompatibleLevelShear :
    G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn ⟶
      G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn :=
  pullback.lift
    (G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
      (G.drinfeldLevelShearSchemeIso hn j₀ Pn
        (Nat.le_of_dvd (by omega : 0 < n) hmn)).hom)
    (G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn)
    (by
      rw [Category.assoc, G.drinfeldLevelShearSchemeIso_forget]
      exact G.drinfeldCompatibleLevel_condition hm hn hmn b j₀ Pm Pn)

/-- Restrict its explicit inverse to exactly the same pullback. -/
def drinfeldCompatibleLevelShearInv :
    G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn ⟶
      G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn :=
  pullback.lift
    (G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
      (G.drinfeldLevelShearSchemeIso hn j₀ Pn
        (Nat.le_of_dvd (by omega : 0 < n) hmn)).inv)
    (G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn)
    (by
      rw [Category.assoc, G.drinfeldLevelShearSchemeIso_inv_forget]
      exact G.drinfeldCompatibleLevel_condition hm hn hmn b j₀ Pm Pn)

@[reassoc] theorem drinfeldCompatibleLevelShear_upper :
    G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
      G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
        (G.drinfeldLevelShearSchemeIso hn j₀ Pn
          (Nat.le_of_dvd (by omega : 0 < n) hmn)).hom :=
  pullback.lift_fst _ _ _

@[reassoc] theorem drinfeldCompatibleLevelShearInv_upper :
    G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
      G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
        (G.drinfeldLevelShearSchemeIso hn j₀ Pn
          (Nat.le_of_dvd (by omega : 0 < n) hmn)).inv :=
  pullback.lift_fst _ _ _

@[reassoc] theorem drinfeldCompatibleLevelShear_over :
    G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
      G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn :=
  pullback.lift_snd _ _ _

@[reassoc] theorem drinfeldCompatibleLevelShearInv_over :
    G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
      G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn :=
  pullback.lift_snd _ _ _

/-- An actual scheme automorphism of the original compatible-marking fibre. -/
def drinfeldCompatibleLevelShearIso :
    G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn ≅
      G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn where
  hom := G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn
  inv := G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn
  hom_inv_id := by
    apply pullback.hom_ext
    · change (G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn ≫
          G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn) ≫
            G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
        (𝟙 _) ≫ G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn
      rw [Category.assoc, G.drinfeldCompatibleLevelShearInv_upper, ← Category.assoc,
        G.drinfeldCompatibleLevelShear_upper, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Category.id_comp]
    · change (G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn ≫
          G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn) ≫
            G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
        (𝟙 _) ≫ G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn
      rw [Category.assoc, G.drinfeldCompatibleLevelShearInv_over,
        G.drinfeldCompatibleLevelShear_over, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · change (G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn ≫
          G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn) ≫
            G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
        (𝟙 _) ≫ G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn
      rw [Category.assoc, G.drinfeldCompatibleLevelShear_upper, ← Category.assoc,
        G.drinfeldCompatibleLevelShearInv_upper, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Category.id_comp]
    · change (G.drinfeldCompatibleLevelShearInv hm hn hmn b j₀ Pm Pn ≫
          G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn) ≫
            G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
        (𝟙 _) ≫ G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn
      rw [Category.assoc, G.drinfeldCompatibleLevelShear_over,
        G.drinfeldCompatibleLevelShearInv_over, Category.id_comp]

@[reassoc] theorem drinfeldCompatibleLevelShearIso_over :
    (G.drinfeldCompatibleLevelShearIso hm hn hmn b j₀ Pm Pn).hom ≫
        G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
      G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn :=
  G.drinfeldCompatibleLevelShear_over hm hn hmn b j₀ Pm Pn

/-- The actual fibre automorphism acts by the proved natural shear on every
classified compatible basis over every test algebra. -/
theorem compatibleDrinfeldPointToFibre_shear
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
        (G.compatibleDrinfeldPointShear hm hn hmn b x)).val =
      (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).val ≫
        (G.drinfeldCompatibleLevelShearIso hm hn hmn b j₀ Pm Pn).hom := by
  apply pullback.hom_ext
  · change _ ≫ G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
      ((G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).val ≫
        G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn) ≫
          G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn
    rw [G.compatibleDrinfeldPointToFibre_upper, Category.assoc,
      G.drinfeldCompatibleLevelShear_upper, ← Category.assoc,
      G.compatibleDrinfeldPointToFibre_upper, G.drinfeldLevelShearSchemeIso_hom]
    change Spec.map (CommRingCat.ofHom
      (Pn.classify (G.drinfeldPointShear hn m x.val)).toRingHom) = _
    rw [G.drinfeldLevelShearHom_classify]
    change Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hn j₀ Pn m).toRingHom ≫
      CommRingCat.ofHom (Pn.classify x.val).toRingHom) = _
    exact Spec.map_comp _ _
  · change _ ≫ G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
      ((G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).val ≫
        G.drinfeldCompatibleLevelShear hm hn hmn b j₀ Pm Pn) ≫
          G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn
    rw [(G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
      (G.compatibleDrinfeldPointShear hm hn hmn b x)).property,
      Category.assoc, G.drinfeldCompatibleLevelShear_over,
      (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).property]

end VasiuICM.CommGroupSchemeOver
