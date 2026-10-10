import RequestProject.Crystalline.IntrinsicDrinfeldCompatibleLevel

/-!
# Level forgetting with a fixed lower marking

The actual section-scaling transitions preserve the prescribed base marking.
Thus the compatible-marking subfunctors form a nested level system, rather
than the auxiliary cover of arbitrary independent bases.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]

/-- At the prescribed base level there is exactly its given marking, after
scalar extension; no additional independent lower basis remains. -/
theorem compatibleDrinfeldPoint_base_eq {r : ℕ} [Etale (G.torsion r).hom]
    (hr : 2 ≤ r) (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : CompatibleDrinfeldPoints G hr hr (dvd_refl r) b T) :
    x.val = G.drinfeldPointMap r (Algebra.ofId R T) b := by
  have h := x.property
  rw [G.drinfeldPointLower_self hr] at h
  exact h

def compatibleDrinfeldBasePoint {r : ℕ} [Etale (G.torsion r).hom]
    (hr : 2 ≤ r) (b : G.DrinfeldPoints r R)
    (T : Type u) [CommRing T] [Algebra R T] :
    CompatibleDrinfeldPoints G hr hr (dvd_refl r) b T :=
  ⟨G.drinfeldPointMap r (Algebra.ofId R T) b,
    G.drinfeldPointLower_self hr _⟩

theorem compatibleDrinfeldBasePoint_unique {r : ℕ} [Etale (G.torsion r).hom]
    (hr : 2 ≤ r) (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : CompatibleDrinfeldPoints G hr hr (dvd_refl r) b T) :
    x = G.compatibleDrinfeldBasePoint hr b T := by
  apply Subtype.ext
  exact G.compatibleDrinfeldPoint_base_eq hr b x

/-- Actual level scaling preserves equality with the distinguished lower basis. -/
def compatibleDrinfeldPointLower {r m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
    (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : CompatibleDrinfeldPoints G hr hn (dvd_trans hrm hmn) b T) :
    CompatibleDrinfeldPoints G hr hm hrm b T :=
  ⟨G.drinfeldPointLower hm hn hmn x.val, by
    rw [← G.drinfeldPointLower_comp hr hm hn hrm hmn]
    exact x.property⟩

theorem compatibleDrinfeldPointLower_map {r m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
    (b : G.DrinfeldPoints r R)
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T')
    (x : CompatibleDrinfeldPoints G hr hn (dvd_trans hrm hmn) b T) :
    G.compatibleDrinfeldPointLower hr hm hn hrm hmn b
        (G.compatibleDrinfeldPointMap hr hn (dvd_trans hrm hmn) b φ x) =
      G.compatibleDrinfeldPointMap hr hm hrm b φ
        (G.compatibleDrinfeldPointLower hr hm hn hrm hmn b x) := by
  apply Subtype.ext
  exact G.drinfeldPointLower_map hm hn hmn φ x.val

theorem compatibleDrinfeldPointLower_self {r n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hrn : r ∣ n) (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : CompatibleDrinfeldPoints G hr hn hrn b T) :
    G.compatibleDrinfeldPointLower hr hn hn hrn (dvd_refl n) b x = x := by
  apply Subtype.ext
  exact G.drinfeldPointLower_self hn x.val

theorem compatibleDrinfeldPointLower_comp {r l m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion l).hom]
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hrl : r ∣ l) (hlm : l ∣ m) (hmn : m ∣ n) (b : G.DrinfeldPoints r R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : CompatibleDrinfeldPoints G hr hn (dvd_trans hrl (dvd_trans hlm hmn)) b T) :
    G.compatibleDrinfeldPointLower hr hl hn hrl (dvd_trans hlm hmn) b x =
      G.compatibleDrinfeldPointLower hr hl hm hrl hlm b
        (G.compatibleDrinfeldPointLower hr hm hn (dvd_trans hrl hlm) hmn b x) := by
  apply Subtype.ext
  exact G.drinfeldPointLower_comp hl hm hn hlm hmn x.val

section SchemeTransitions
variable {r m n : ℕ}
  [Etale (G.torsion r).hom] [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
  (hr : 2 ≤ r) (hm : 2 ≤ m) (hn : 2 ≤ n) (hrm : r ∣ m) (hmn : m ∣ n)
  (b : G.DrinfeldPoints r R) (j₀ : R)
  (Pr : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum r j₀))
  (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
  (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- The actual represented forgetting morphisms compose by their action on
the original universal sections. -/
theorem drinfeldLevelForgetScheme_comp :
    G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn ≫
        G.drinfeldLevelForgetScheme hr hm hrm j₀ Pr Pm =
      G.drinfeldLevelForgetScheme hr hn (dvd_trans hrm hmn) j₀ Pr Pn := by
  let Frm := G.drinfeldModuliForget j₀ hr hm hrm
  let Fmn := G.drinfeldModuliForget j₀ hm hn hmn
  let Frn := G.drinfeldModuliForget j₀ hr hn (dvd_trans hrm hmn)
  have hc : (LevelModuli.levelHom Pm Pn Fmn).comp
      (LevelModuli.levelHom Pr Pm Frm) = LevelModuli.levelHom Pr Pn Frn := by
    apply Pr.algHom_ext
    rw [(G.drinfeldLevelModuliDatum r j₀).map_comp, LevelModuli.map_levelHom,
      ← Frm.forget_map, LevelModuli.map_levelHom, LevelModuli.map_levelHom]
    exact (G.drinfeldPointLower_comp hr hm hn hrm hmn Pn.univ).symm
  unfold drinfeldLevelForgetScheme
  rw [← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom
      ((LevelModuli.levelHom Pm Pn Fmn).comp
        (LevelModuli.levelHom Pr Pm Frm)).toRingHom) =
    Spec.map (CommRingCat.ofHom (LevelModuli.levelHom Pr Pn Frn).toRingHom)
  rw [hc]

/-- The morphism between the actual compatible-marking fibres is constructed
from section scaling and the pullback universal property. -/
def drinfeldCompatibleLevelTransition :
    G.DrinfeldCompatibleLevel hr hn (dvd_trans hrm hmn) b j₀ Pr Pn ⟶
      G.DrinfeldCompatibleLevel hr hm hrm b j₀ Pr Pm :=
  pullback.lift
    (G.drinfeldCompatibleLevelUpper hr hn (dvd_trans hrm hmn) b j₀ Pr Pn ≫
      G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn)
    (G.drinfeldCompatibleLevelStruct hr hn (dvd_trans hrm hmn) b j₀ Pr Pn)
    (by
      rw [Category.assoc, G.drinfeldLevelForgetScheme_comp]
      exact G.drinfeldCompatibleLevel_condition hr hn (dvd_trans hrm hmn) b j₀ Pr Pn)

@[reassoc (attr := simp)] theorem drinfeldCompatibleLevelTransition_upper :
    G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn ≫
        G.drinfeldCompatibleLevelUpper hr hm hrm b j₀ Pr Pm =
      G.drinfeldCompatibleLevelUpper hr hn (dvd_trans hrm hmn) b j₀ Pr Pn ≫
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem drinfeldCompatibleLevelTransition_over :
    G.drinfeldCompatibleLevelTransition hr hm hn hrm hmn b j₀ Pr Pm Pn ≫
        G.drinfeldCompatibleLevelStruct hr hm hrm b j₀ Pr Pm =
      G.drinfeldCompatibleLevelStruct hr hn (dvd_trans hrm hmn) b j₀ Pr Pn :=
  pullback.lift_snd _ _ _

end SchemeTransitions

/-- Forgetting from a represented level to itself is the identity scheme map. -/
theorem drinfeldLevelForgetScheme_self {n : ℕ} [Etale (G.torsion n).hom]
    (hn : 2 ≤ n) (j₀ : R)
    (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀)) :
    G.drinfeldLevelForgetScheme hn hn (dvd_refl n) j₀ Pn Pn = 𝟙 _ := by
  have hc : LevelModuli.levelHom Pn Pn (G.drinfeldModuliForget j₀ hn hn (dvd_refl n)) =
      AlgHom.id R Pn.B₀ := by
    apply Pn.algHom_ext
    rw [LevelModuli.map_levelHom]
    change G.drinfeldPointLower hn hn (dvd_refl n) Pn.univ =
      G.drinfeldPointMap n (AlgHom.id R Pn.B₀) Pn.univ
    rw [G.drinfeldPointLower_self, G.drinfeldPointMap_id]
  unfold drinfeldLevelForgetScheme
  rw [hc]
  exact Spec.map_id _

theorem drinfeldCompatibleLevelTransition_self {r n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hn : 2 ≤ n) (hrn : r ∣ n)
    (b : G.DrinfeldPoints r R) (j₀ : R)
    (Pr : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum r j₀))
    (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀)) :
    G.drinfeldCompatibleLevelTransition hr hn hn hrn (dvd_refl n) b j₀ Pr Pn Pn = 𝟙 _ := by
  apply pullback.hom_ext
  · change _ ≫ G.drinfeldCompatibleLevelUpper hr hn hrn b j₀ Pr Pn =
      𝟙 _ ≫ G.drinfeldCompatibleLevelUpper hr hn hrn b j₀ Pr Pn
    rw [G.drinfeldCompatibleLevelTransition_upper, G.drinfeldLevelForgetScheme_self,
      Category.comp_id, Category.id_comp]
  · change _ ≫ G.drinfeldCompatibleLevelStruct hr hn hrn b j₀ Pr Pn =
      𝟙 _ ≫ G.drinfeldCompatibleLevelStruct hr hn hrn b j₀ Pr Pn
    rw [G.drinfeldCompatibleLevelTransition_over, Category.id_comp]

/-- The actual fibre transitions compose, with the same fixed base marking. -/
theorem drinfeldCompatibleLevelTransition_comp {r l m n : ℕ}
    [Etale (G.torsion r).hom] [Etale (G.torsion l).hom]
    [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
    (hr : 2 ≤ r) (hl : 2 ≤ l) (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hrl : r ∣ l) (hlm : l ∣ m) (hmn : m ∣ n)
    (b : G.DrinfeldPoints r R) (j₀ : R)
    (Pr : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum r j₀))
    (Pl : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum l j₀))
    (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
    (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀)) :
    G.drinfeldCompatibleLevelTransition hr hm hn (dvd_trans hrl hlm) hmn b j₀ Pr Pm Pn ≫
        G.drinfeldCompatibleLevelTransition hr hl hm hrl hlm b j₀ Pr Pl Pm =
      G.drinfeldCompatibleLevelTransition hr hl hn hrl (dvd_trans hlm hmn) b j₀ Pr Pl Pn := by
  apply pullback.hom_ext
  · change _ ≫ G.drinfeldCompatibleLevelUpper hr hl hrl b j₀ Pr Pl =
      _ ≫ G.drinfeldCompatibleLevelUpper hr hl hrl b j₀ Pr Pl
    rw [Category.assoc, G.drinfeldCompatibleLevelTransition_upper,
      ← Category.assoc, G.drinfeldCompatibleLevelTransition_upper,
      Category.assoc, G.drinfeldLevelForgetScheme_comp,
      G.drinfeldCompatibleLevelTransition_upper]
  · change _ ≫ G.drinfeldCompatibleLevelStruct hr hl hrl b j₀ Pr Pl =
      _ ≫ G.drinfeldCompatibleLevelStruct hr hl hrl b j₀ Pr Pl
    rw [Category.assoc, G.drinfeldCompatibleLevelTransition_over,
      G.drinfeldCompatibleLevelTransition_over, G.drinfeldCompatibleLevelTransition_over]

end VasiuICM.CommGroupSchemeOver
