import RequestProject.Crystalline.IntrinsicDrinfeldLevelForget

/-! # The actual fibre of compatible Drinfeld markings

Fix a genuine lower-level basis over the original base ring. The compatible
upper-level scheme is the pullback of the actual level-forgetting morphism
along the classifying section of that basis. Its points are exactly the
genuine upper-level bases whose scaled lower pair is the base change of the
fixed basis. The construction uses the existing representing packages only
for the two unrestricted levels; no representation of the compatible functor
or comparison isomorphism is assumed.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver

variable {R : Type u} [CommRing R]
variable (G : CommGroupSchemeOver (Spec (CommRingCat.of R)))
variable [IsSeparated G.hom] [SmoothOfRelativeDimension 1 G.hom]
variable {m n : ℕ} [Etale (G.torsion m).hom] [Etale (G.torsion n).hom]
variable (hm : 2 ≤ m) (hn : 2 ≤ n) (hmn : m ∣ n)
variable (b : G.DrinfeldPoints m R)

/-- Genuine upper bases with their actual scaled lower pair fixed. -/
def CompatibleDrinfeldPoints (T : Type u) [CommRing T] [Algebra R T] : Type u :=
  {x : G.DrinfeldPoints n T //
    G.drinfeldPointLower hm hn hmn x =
      G.drinfeldPointMap m (Algebra.ofId R T) b}

/-- Base change preserves the fixed lower marking. -/
def compatibleDrinfeldPointMap
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.CompatibleDrinfeldPoints hm hn hmn b T' :=
  ⟨G.drinfeldPointMap n φ x.1, by
    rw [G.drinfeldPointLower_map, x.2, ← G.drinfeldPointMap_comp]
    have he : φ.comp (Algebra.ofId R T) = Algebra.ofId R T' := by
      exact AlgHom.ext fun r => φ.commutes r
    rw [he]⟩

@[simp] theorem compatibleDrinfeldPointMap_val
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    (G.compatibleDrinfeldPointMap hm hn hmn b φ x).1 =
      G.drinfeldPointMap n φ x.1 := rfl

theorem compatibleDrinfeldPointMap_id
    (T : Type u) [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointMap hm hn hmn b (AlgHom.id R T) x = x := by
  apply Subtype.ext
  exact G.drinfeldPointMap_id n T x.1

theorem compatibleDrinfeldPointMap_comp
    {T T' T'' : Type u} [CommRing T] [Algebra R T]
    [CommRing T'] [Algebra R T'] [CommRing T''] [Algebra R T'']
    (φ : T →ₐ[R] T') (ψ : T' →ₐ[R] T'')
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.compatibleDrinfeldPointMap hm hn hmn b (ψ.comp φ) x =
      G.compatibleDrinfeldPointMap hm hn hmn b ψ
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x) := by
  apply Subtype.ext
  exact G.drinfeldPointMap_comp n φ ψ x.1

variable (j₀ : R)
variable (Pm : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum m j₀))
variable (Pn : LevelModuli.LevelModuliPackageAbs R (G.drinfeldLevelModuliDatum n j₀))

/-- The scheme map obtained from the actual section-scaling natural map. -/
def drinfeldLevelForgetScheme :
    Spec (CommRingCat.of Pn.B₀) ⟶ Spec (CommRingCat.of Pm.B₀) :=
  Spec.map (CommRingCat.ofHom
    (LevelModuli.levelHom Pm Pn (G.drinfeldModuliForget j₀ hm hn hmn)).toRingHom)

/-- The classifying section of the chosen, genuine lower basis. -/
def drinfeldBasisSection : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of Pm.B₀) :=
  Spec.map (CommRingCat.ofHom (Pm.classify b).toRingHom)

/-- The compatible-marking scheme is an actual scheme-theoretic fibre. -/
def DrinfeldCompatibleLevel : Scheme.{u} :=
  pullback (G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn)
    (G.drinfeldBasisSection b j₀ Pm)

/-- The projection forgetting the compatibility proof. -/
def drinfeldCompatibleLevelUpper :
    G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn ⟶ Spec (CommRingCat.of Pn.B₀) :=
  pullback.fst _ _

/-- The structure map of the actual fibre over the original base. -/
def drinfeldCompatibleLevelStruct :
    G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn ⟶ Spec (CommRingCat.of R) :=
  pullback.snd _ _

@[reassoc] theorem drinfeldCompatibleLevel_condition :
    G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
      G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn ≫
        G.drinfeldBasisSection b j₀ Pm :=
  pullback.condition

theorem drinfeldLevelForgetScheme_over :
    G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn ≫
        Spec.map (CommRingCat.ofHom (algebraMap R Pm.B₀)) =
      Spec.map (CommRingCat.ofHom (algebraMap R Pn.B₀)) :=
  algebraSpecMap_over (LevelModuli.levelHom Pm Pn
    (G.drinfeldModuliForget j₀ hm hn hmn))

theorem drinfeldBasisSection_over :
    G.drinfeldBasisSection b j₀ Pm ≫
        Spec.map (CommRingCat.ofHom (algebraMap R Pm.B₀)) =
      𝟙 (Spec (CommRingCat.of R)) := by
  rw [drinfeldBasisSection, ← Spec.map_comp]
  have he : (Pm.classify b).toRingHom.comp (algebraMap R Pm.B₀) = RingHom.id R := by
    ext r
    exact (Pm.classify b).commutes r
  change Spec.map (CommRingCat.ofHom
    ((Pm.classify b).toRingHom.comp (algebraMap R Pm.B₀))) = _
  rw [he]
  exact Spec.map_id _

theorem drinfeldCompatibleLevelUpper_over :
    G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn ≫
        Spec.map (CommRingCat.ofHom (algebraMap R Pn.B₀)) =
      G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn := by
  rw [← G.drinfeldLevelForgetScheme_over hm hn hmn j₀ Pm Pn,
    ← Category.assoc, G.drinfeldCompatibleLevel_condition,
    Category.assoc, G.drinfeldBasisSection_over, Category.comp_id]

private theorem compatibleLevel_specMap_injective
    {C T : Type u} [CommRing C] [Algebra R C] [CommRing T] [Algebra R T] :
    Function.Injective (fun φ : C →ₐ[R] T =>
      Spec.map (CommRingCat.ofHom φ.toRingHom)) := by
  intro φ ψ h
  have he := Spec.map_injective h
  exact AlgHom.ext fun c => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) c

/-- The scheme square commutes precisely for the literal lower-basis equation. -/
theorem drinfeldClassifyingMap_forget_iff
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    Spec.map (CommRingCat.ofHom (Pn.classify x).toRingHom) ≫
        G.drinfeldLevelForgetScheme hm hn hmn j₀ Pm Pn =
      Spec.map (CommRingCat.ofHom (algebraMap R T)) ≫
        G.drinfeldBasisSection b j₀ Pm ↔
      G.drinfeldPointLower hm hn hmn x =
        G.drinfeldPointMap m (Algebra.ofId R T) b := by
  let F := G.drinfeldModuliForget j₀ hm hn hmn
  let α := (Pn.classify x).comp (LevelModuli.levelHom Pm Pn F)
  let β := (Algebra.ofId R T).comp (Pm.classify b)
  have hα : (G.drinfeldLevelModuliDatum m j₀).map α Pm.univ =
      G.drinfeldPointLower hm hn hmn x := by
    dsimp only [α]
    rw [(G.drinfeldLevelModuliDatum m j₀).map_comp,
      LevelModuli.map_levelHom, ← F.forget_map, Pn.map_classify]
    rfl
  have hβ : (G.drinfeldLevelModuliDatum m j₀).map β Pm.univ =
      G.drinfeldPointMap m (Algebra.ofId R T) b := by
    dsimp only [β]
    rw [(G.drinfeldLevelModuliDatum m j₀).map_comp, Pm.map_classify]
    rfl
  rw [drinfeldLevelForgetScheme, drinfeldBasisSection,
    ← Spec.map_comp, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom α.toRingHom) =
      Spec.map (CommRingCat.ofHom β.toRingHom) ↔ _
  constructor
  · intro h
    have he : α = β := compatibleLevel_specMap_injective h
    exact hα.symm.trans ((congrArg
      (fun φ => (G.drinfeldLevelModuliDatum m j₀).map φ Pm.univ) he).trans hβ)
  · intro h
    have he : α = β := Pm.algHom_ext α β (hα.trans (h.trans hβ.symm))
    exact congrArg (fun φ : Pm.B₀ →ₐ[R] T =>
      Spec.map (CommRingCat.ofHom φ.toRingHom)) he

/-- A basis has a unique lift to the actual fibre exactly when its lower
marking equals the base change of the fixed basis. Both projections are fixed. -/
theorem drinfeldCompatibleLevel_existsUnique_lift_iff
    {T : Type u} [CommRing T] [Algebra R T] (x : G.DrinfeldPoints n T) :
    (∃! f : Spec (CommRingCat.of T) ⟶
        G.DrinfeldCompatibleLevel hm hn hmn b j₀ Pm Pn,
      f ≫ G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
          Spec.map (CommRingCat.ofHom (Pn.classify x).toRingHom) ∧
        f ≫ G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
          Spec.map (CommRingCat.ofHom (algebraMap R T))) ↔
      G.drinfeldPointLower hm hn hmn x =
        G.drinfeldPointMap m (Algebra.ofId R T) b := by
  constructor
  · rintro ⟨f, hf, _⟩
    apply (G.drinfeldClassifyingMap_forget_iff hm hn hmn b j₀ Pm Pn x).mp
    rw [← hf.1, Category.assoc, G.drinfeldCompatibleLevel_condition,
      ← Category.assoc, hf.2]
  · intro hx
    let f := pullback.lift
      (Spec.map (CommRingCat.ofHom (Pn.classify x).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))
      ((G.drinfeldClassifyingMap_forget_iff hm hn hmn b j₀ Pm Pn x).mpr hx)
    refine ⟨f, ⟨pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩, ?_⟩
    intro g hg
    apply pullback.hom_ext
    · exact hg.1.trans (pullback.lift_fst _ _ _).symm
    · exact hg.2.trans (pullback.lift_snd _ _ _).symm

/-- An actual point of the fibre, over the given `R`-algebra structure on `T`. -/
abbrev DrinfeldCompatibleFibrePoints (T : Type u) [CommRing T] [Algebra R T] : Type u :=
  SchemeHomOver (Spec.map (CommRingCat.ofHom (algebraMap R T)))
    (G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn)

/-- The unique fibre point attached to a compatible, genuine basis. -/
def compatibleDrinfeldPointToFibre
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    G.DrinfeldCompatibleFibrePoints hm hn hmn b j₀ Pm Pn T :=
  ⟨pullback.lift
      (Spec.map (CommRingCat.ofHom (Pn.classify x.1).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R T)))
      ((G.drinfeldClassifyingMap_forget_iff hm hn hmn b j₀ Pm Pn x.1).mpr x.2),
    pullback.lift_snd _ _ _⟩

@[simp] theorem compatibleDrinfeldPointToFibre_upper
    {T : Type u} [CommRing T] [Algebra R T]
    (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).1 ≫
        G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
      Spec.map (CommRingCat.ofHom (Pn.classify x.1).toRingHom) :=
  pullback.lift_fst _ _ _

private theorem compatibleLevel_specMap_surjective_over
    {C T : Type u} [CommRing C] [Algebra R C] [CommRing T] [Algebra R T]
    (f : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of C))
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap R C)) =
      Spec.map (CommRingCat.ofHom (algebraMap R T))) :
    ∃ φ : C →ₐ[R] T, Spec.map (CommRingCat.ofHom φ.toRingHom) = f := by
  let ψ₀ := (Spec.preimage f).hom
  have hmap : Spec.map (CommRingCat.ofHom ψ₀) = f := Spec.map_preimage f
  have hbase : ψ₀.comp (algebraMap R C) = algebraMap R T := by
    have he : CommRingCat.ofHom (ψ₀.comp (algebraMap R C)) =
        CommRingCat.ofHom (algebraMap R T) := by
      apply Spec.map_injective
      rw [show CommRingCat.ofHom (ψ₀.comp (algebraMap R C)) =
        CommRingCat.ofHom (algebraMap R C) ≫ CommRingCat.ofHom ψ₀ from rfl,
        Spec.map_comp, hmap]
      exact hf
    exact congrArg CommRingCat.Hom.hom he
  let ψ : C →ₐ[R] T :=
    { toRingHom := ψ₀, commutes' := fun r => DFunLike.congr_fun hbase r }
  exact ⟨ψ, hmap⟩

/-- Every actual fibre point comes from exactly one compatible genuine basis. -/
theorem compatibleDrinfeldPointToFibre_bijective
    (T : Type u) [CommRing T] [Algebra R T] :
    Function.Bijective
      (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn (T := T)) := by
  constructor
  · intro x y h
    have he : Spec.map (CommRingCat.ofHom (Pn.classify x.1).toRingHom) =
        Spec.map (CommRingCat.ofHom (Pn.classify y.1).toRingHom) := by
      rw [← G.compatibleDrinfeldPointToFibre_upper hm hn hmn b j₀ Pm Pn x,
        ← G.compatibleDrinfeldPointToFibre_upper hm hn hmn b j₀ Pm Pn y, h]
    have hc : Pn.classify x.1 = Pn.classify y.1 := compatibleLevel_specMap_injective he
    apply Subtype.ext
    exact (Pn.map_classify x.1).symm.trans ((congrArg
      (fun φ => (G.drinfeldLevelModuliDatum n j₀).map φ Pn.univ) hc).trans
        (Pn.map_classify y.1))
  · intro q
    obtain ⟨φ, hφ⟩ := compatibleLevel_specMap_surjective_over
      (q.1 ≫ G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn) (by
        rw [Category.assoc, G.drinfeldCompatibleLevelUpper_over]
        exact q.2)
    let x : G.DrinfeldPoints n T := G.drinfeldPointMap n φ Pn.univ
    have hc : Pn.classify x = φ := (Pn.classify_unique x φ rfl).symm
    have hx : G.drinfeldPointLower hm hn hmn x =
        G.drinfeldPointMap m (Algebra.ofId R T) b := by
      apply (G.drinfeldClassifyingMap_forget_iff hm hn hmn b j₀ Pm Pn x).mp
      rw [hc, hφ, Category.assoc, G.drinfeldCompatibleLevel_condition,
        ← Category.assoc, q.2]
    let xc : G.CompatibleDrinfeldPoints hm hn hmn b T := ⟨x, hx⟩
    refine ⟨xc, ?_⟩
    apply Subtype.ext
    apply pullback.hom_ext
    · change (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn xc).1 ≫
          G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn = _
      rw [G.compatibleDrinfeldPointToFibre_upper]
      change Spec.map (CommRingCat.ofHom (Pn.classify x).toRingHom) = _
      rw [hc, hφ]
      rfl
    · exact (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn xc).2.trans q.2.symm

/-- The classification equivalence uses all scheme points over `Spec R`. -/
def compatibleDrinfeldPointFibreEquiv
    (T : Type u) [CommRing T] [Algebra R T] :
    G.CompatibleDrinfeldPoints hm hn hmn b T ≃
      G.DrinfeldCompatibleFibrePoints hm hn hmn b j₀ Pm Pn T :=
  Equiv.ofBijective _ (G.compatibleDrinfeldPointToFibre_bijective hm hn hmn b j₀ Pm Pn T)

/-- Classification is natural in the test algebra: base change of the basis
is precomposition of its actual fibre point. -/
theorem compatibleDrinfeldPointToFibre_natural
    {T T' : Type u} [CommRing T] [Algebra R T] [CommRing T'] [Algebra R T']
    (φ : T →ₐ[R] T') (x : G.CompatibleDrinfeldPoints hm hn hmn b T) :
    (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x)).1 =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).1 := by
  have hc : Pn.classify (G.drinfeldPointMap n φ x.1) =
      φ.comp (Pn.classify x.1) := by
    symm
    apply Pn.classify_unique
    rw [(G.drinfeldLevelModuliDatum n j₀).map_comp, Pn.map_classify]
    rfl
  apply pullback.hom_ext
  · change (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x)).1 ≫
          G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn =
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).1) ≫
            G.drinfeldCompatibleLevelUpper hm hn hmn b j₀ Pm Pn
    rw [G.compatibleDrinfeldPointToFibre_upper, Category.assoc,
      G.compatibleDrinfeldPointToFibre_upper]
    change Spec.map (CommRingCat.ofHom
      (Pn.classify (G.drinfeldPointMap n φ x.1)).toRingHom) = _
    rw [hc]
    change Spec.map (CommRingCat.ofHom (Pn.classify x.1).toRingHom ≫
      CommRingCat.ofHom φ.toRingHom) = _
    exact Spec.map_comp _ _
  · change (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
        (G.compatibleDrinfeldPointMap hm hn hmn b φ x)).1 ≫
          G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn =
        (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
          (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).1) ≫
            G.drinfeldCompatibleLevelStruct hm hn hmn b j₀ Pm Pn
    rw [(G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn
      (G.compatibleDrinfeldPointMap hm hn hmn b φ x)).2,
      Category.assoc, (G.compatibleDrinfeldPointToFibre hm hn hmn b j₀ Pm Pn x).2]
    exact (algebraSpecMap_over φ).symm

end VasiuICM.CommGroupSchemeOver
