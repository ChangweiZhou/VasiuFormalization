import RequestProject.Crystalline.IntrinsicDrinfeldShearLaws
import RequestProject.Concrete.LevelModuliNaturalEquiv

/-! # The represented elementary shear of the original Drinfeld level scheme

The algebra map classifies the sheared original universal basis. Its inverse
is constructed from the explicit inverse point equivalence, using only the
existing representability package and proved naturality.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
variable {n : ℕ} (hn : 2 ≤ n) (j₀ : R)
variable (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- Classify the literal sheared universal basis in the original package. -/
def drinfeldLevelShearHom (k : ℕ) : Pn.B₀ →ₐ[R] Pn.B₀ :=
  Pn.classify (G.drinfeldPointShear hn k Pn.univ)

theorem drinfeldLevelShearHom_univ (k : ℕ) :
    G.drinfeldPointMap n (G.drinfeldLevelShearHom hn j₀ Pn k) Pn.univ =
      G.drinfeldPointShear hn k Pn.univ :=
  Pn.map_classify _

/-- Every test-algebra point has exactly the expected classifying map after shearing. -/
theorem drinfeldLevelShearHom_classify (k : ℕ)
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    Pn.classify (G.drinfeldPointShear hn k x) =
      (Pn.classify x).comp (G.drinfeldLevelShearHom hn j₀ Pn k) := by
  symm
  apply Pn.classify_unique
  rw [(G.drinfeldLevelModuliDatum n j₀).map_comp]
  change G.drinfeldPointMap n (Pn.classify x)
      (G.drinfeldPointMap n (G.drinfeldLevelShearHom hn j₀ Pn k) Pn.univ) = _
  rw [G.drinfeldLevelShearHom_univ, ← G.drinfeldPointShear_map]
  change G.drinfeldPointShear hn k
      ((G.drinfeldLevelModuliDatum n j₀).map (Pn.classify x) Pn.univ) = _
  rw [Pn.map_classify]

/-- The representing algebra equivalence is constructed from the actual natural shear. -/
def drinfeldLevelShearAlgEquiv {k : ℕ} (hk : k ≤ n) : Pn.B₀ ≃ₐ[R] Pn.B₀ :=
  LevelModuli.NaturalEquivConstruction.algEquiv
    (G.drinfeldLevelModuliDatum n j₀) (G.drinfeldLevelModuliDatum n j₀)
    (fun T _ _ => G.drinfeldPointShearEquiv hn hk T)
    (fun φ x => G.drinfeldPointShear_map hn k φ x) Pn Pn

theorem drinfeldLevelShearAlgEquiv_toAlgHom {k : ℕ} (hk : k ≤ n) :
    (G.drinfeldLevelShearAlgEquiv hn j₀ Pn hk).toAlgHom =
      G.drinfeldLevelShearHom hn j₀ Pn k := rfl

theorem drinfeldLevelShearAlgEquiv_symm_toAlgHom {k : ℕ} (hk : k ≤ n) :
    (G.drinfeldLevelShearAlgEquiv hn j₀ Pn hk).symm.toAlgHom =
      G.drinfeldLevelShearHom hn j₀ Pn (n - k) := rfl

/-- An automorphism of the original represented upper-level scheme. -/
def drinfeldLevelShearSchemeIso {k : ℕ} (hk : k ≤ n) :
    Spec (CommRingCat.of Pn.B₀) ≅ Spec (CommRingCat.of Pn.B₀) :=
  Scheme.Spec.mapIso
    (G.drinfeldLevelShearAlgEquiv hn j₀ Pn hk).toRingEquiv.toCommRingCatIso.op

theorem drinfeldLevelShearSchemeIso_hom {k : ℕ} (hk : k ≤ n) :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn hk).hom =
      Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hn j₀ Pn k).toRingHom) := rfl

theorem drinfeldLevelShearSchemeIso_inv {k : ℕ} (hk : k ≤ n) :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn hk).inv =
      Spec.map (CommRingCat.ofHom (G.drinfeldLevelShearHom hn j₀ Pn (n - k)).toRingHom) := rfl

@[reassoc] theorem drinfeldLevelShearSchemeIso_over {k : ℕ} (hk : k ≤ n) :
    (G.drinfeldLevelShearSchemeIso hn j₀ Pn hk).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap R Pn.B₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R Pn.B₀)) :=
  algebraSpecMap_over (G.drinfeldLevelShearHom hn j₀ Pn k)

end VasiuICM.CommGroupSchemeOver
