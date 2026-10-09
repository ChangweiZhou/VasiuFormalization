import RequestProject.Crystalline.IntrinsicDrinfeldBasis
import RequestProject.Reuse.AnthropicDrinfeldBasisBaseChange
import RequestProject.External.FLT.LevelModuliPackage

/-!
# The actual intrinsic Drinfeld basis functor

Points are literal pairs of sections satisfying the intrinsic divisor equality.
Their functoriality follows from the checked graph-product and torsion-ideal
base-change theorem. The distinguished coordinate is an element of the original
base ring, allowing the universal-curve specialization to use its actual j.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))

abbrev DrinfeldPoints (n : ℕ) (T : Type u) [CommRing T] [Algebra R T] : Type u :=
  {PQ : SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) G.hom ×
      SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T))) G.hom //
    G.IsDrinfeldBasisOver n (Spec.map (CommRingCat.ofHom (algebraMap R T))) PQ.1 PQ.2}

theorem drinfeldPoint_ext (n : ℕ) {T : Type u} [CommRing T] [Algebra R T]
    {x y : G.DrinfeldPoints n T} (hP : x.1.1.1 = y.1.1.1)
    (hQ : x.1.2.1 = y.1.2.1) : x = y :=
  Subtype.ext (Prod.ext (Subtype.ext hP) (Subtype.ext hQ))

theorem isDrinfeldBasisOver_comp [IsSeparated G.hom] {n : ℕ}
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)}
    {t' : T' ⟶ Spec (CommRingCat.of R)} (ψ : T' ⟶ T) (hψ : ψ ≫ t = t')
    {P Q : SchemeHomOver t G.hom} (h : G.IsDrinfeldBasisOver n t P Q) :
    G.IsDrinfeldBasisOver n t' (schemeHomOverComp ψ hψ P) (schemeHomOverComp ψ hψ Q) := by
  obtain ⟨hD, hK⟩ := G.toAnthropicRelativeGroupLaw.basisDivisorOver_comap_mapOnProdOver
    n ψ hψ P Q
  exact hD.symm.trans ((congrArg
    (fun I : (pullback G.hom t).IdealSheafData =>
      I.comap (mapOnProdOver G.hom ψ hψ)) h).trans hK)

theorem algebraSpecMap_over {T T' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (φ : T →ₐ[R] T') :
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R T)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T')) := by
  rw [← Spec.map_comp]
  congr 1
  ext r
  exact φ.commutes r

variable [IsSeparated G.hom]

def drinfeldPointMap (n : ℕ) {T T' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    G.DrinfeldPoints n T' :=
  ⟨(schemeHomOverComp (Spec.map (CommRingCat.ofHom φ.toRingHom)) (algebraSpecMap_over φ) x.1.1,
    schemeHomOverComp (Spec.map (CommRingCat.ofHom φ.toRingHom)) (algebraSpecMap_over φ) x.1.2),
    G.isDrinfeldBasisOver_comp _ (algebraSpecMap_over φ) x.2⟩

@[simp] theorem drinfeldPointMap_fst (n : ℕ) {T T' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointMap n φ x).1.1.1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.1.1.1 := rfl

@[simp] theorem drinfeldPointMap_snd (n : ℕ) {T T' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] (φ : T →ₐ[R] T') (x : G.DrinfeldPoints n T) :
    (G.drinfeldPointMap n φ x).1.2.1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.1.2.1 := rfl

theorem drinfeldPointMap_id (n : ℕ) (T : Type u) [CommRing T] [Algebra R T]
    (x : G.DrinfeldPoints n T) : G.drinfeldPointMap n (AlgHom.id R T) x = x := by
  have hspec : Spec.map (CommRingCat.ofHom (AlgHom.id R T).toRingHom) =
      𝟙 (Spec (CommRingCat.of T)) := by
    change Spec.map (𝟙 (CommRingCat.of T)) = _
    exact Spec.map_id _
  apply G.drinfeldPoint_ext n
  · simp only [drinfeldPointMap_fst, hspec, Category.id_comp]
  · simp only [drinfeldPointMap_snd, hspec, Category.id_comp]

theorem drinfeldPointMap_comp (n : ℕ) {T T' T'' : Type u}
    [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    [CommRing T''] [Algebra R T''] (f : T →ₐ[R] T') (g : T' →ₐ[R] T'')
    (x : G.DrinfeldPoints n T) :
    G.drinfeldPointMap n (g.comp f) x = G.drinfeldPointMap n g (G.drinfeldPointMap n f x) := by
  have hspec : Spec.map (CommRingCat.ofHom (g.comp f).toRingHom) =
      Spec.map (CommRingCat.ofHom g.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
    change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom g.toRingHom) = _
    exact Spec.map_comp _ _
  apply G.drinfeldPoint_ext n
  · simp only [drinfeldPointMap_fst, hspec, Category.assoc]
  · simp only [drinfeldPointMap_snd, hspec, Category.assoc]

def drinfeldLevelModuliDatum (n : ℕ) (j₀ : R) : LevelModuli.LevelModuliDatum R where
  Pt T := G.DrinfeldPoints n T
  map φ x := G.drinfeldPointMap n φ x
  map_id := G.drinfeldPointMap_id n
  map_comp := G.drinfeldPointMap_comp n
  jOf {T} _ _ _ := algebraMap R T j₀
  jOf_map φ _ := (φ.commutes j₀).symm

end VasiuICM.CommGroupSchemeOver
