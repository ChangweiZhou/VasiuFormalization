import RequestProject.Concrete.LevelModuliTower

/-! # Actual affine points of the represented full-level limit

The original ring colimit classifies compatible families of points of the
original finite-level moduli functors. The base condition is expressed on its
canonical ring maps, so no replacement algebra or limit is chosen.
-/

noncomputable section
universe u
namespace VasiuICM.LevelModuli.PrincipalLevelTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable {A : Type u} [CommRing A] (T : PrincipalLevelTower A)
variable (B : Type u) [CommRing B] [Algebra A B]

/-- Compatible genuine finite-level moduli points over the same algebra. -/
def CoherentPoints :=
  {x : ∀ i, (T.datum i).Pt B //
    ∀ {i j : T.Index} (h : i ≤ j), (T.forget h).forget (x j) = x i}

/-- Ring points of the original colimit respecting the given arithmetic base. -/
def LimitRingPoint :=
  {f : T.limitRing →+* B // ∀ i,
    (f.comp (colimit.ι T.ringDiagram i).hom).comp
      (algebraMap A (T.package i).B₀) = algebraMap A B}

variable {B}

def limitPointRestriction (f : T.LimitRingPoint B) (i : T.Index) :
    (T.package i).B₀ →ₐ[A] B where
  toRingHom := f.1.comp (colimit.ι T.ringDiagram i).hom
  commutes' a := congrArg (fun g : A →+* B => g a) (f.2 i)

theorem limitPointRestriction_transition (f : T.LimitRingPoint B)
    {i j : T.Index} (h : i ≤ j) :
    (T.limitPointRestriction f j).comp
      (levelHom (T.package i) (T.package j) (T.forget h)) =
        T.limitPointRestriction f i := by
  apply AlgHom.ext
  intro a
  have hw := congrArg (fun g : T.ring i ⟶ T.limitRing => f.1 (g.hom a))
    (colimit.w T.ringDiagram (homOfLE h))
  exact hw

/-- Restrict an actual limit point to all original universal basis points. -/
def limitPointToCoherent (f : T.LimitRingPoint B) : T.CoherentPoints B :=
  ⟨fun i => (T.datum i).map (T.limitPointRestriction f i) (T.package i).univ, by
    intro i j h
    rw [(T.forget h).forget_map, ← map_levelHom (T.package i) (T.package j) (T.forget h),
      ← (T.datum i).map_comp, T.limitPointRestriction_transition f h]⟩

/-- A compatible family supplies the actual cocone of its finite-level
classifying ring homomorphisms. -/
def coherentPointCocone (x : T.CoherentPoints B) : Cocone T.ringDiagram where
  pt := CommRingCat.of B
  ι :=
    { app := fun i => CommRingCat.ofHom ((T.package i).classify (x.1 i)).toRingHom
      naturality := by
        intro i j h
        simp only [Functor.const_obj_map, Category.comp_id]
        have heq : ((T.package j).classify (x.1 j)).comp
            (levelHom (T.package i) (T.package j) (T.forget (leOfHom h))) =
            (T.package i).classify (x.1 i) := by
          apply (T.package i).classify_unique
          rw [(T.datum i).map_comp, map_levelHom,
            ← (T.forget (leOfHom h)).forget_map, (T.package j).map_classify]
          exact x.2 (leOfHom h)
        exact congrArg (fun g => CommRingCat.ofHom (g : (T.package i).B₀ →ₐ[A] B).toRingHom)
          heq }

/-- The original ring-colimit universal property constructs the full marking. -/
def coherentToLimitPoint (x : T.CoherentPoints B) : T.LimitRingPoint B :=
  ⟨(colimit.desc T.ringDiagram (T.coherentPointCocone x)).hom, by
    intro i
    have hf := colimit.ι_desc (T.coherentPointCocone x) i
    apply RingHom.ext
    intro a
    have ha := congrArg (fun g : T.ring i ⟶ CommRingCat.of B =>
      g.hom (algebraMap A (T.package i).B₀ a)) hf
    exact ha.trans (((T.package i).classify (x.1 i)).commutes a)⟩

theorem coherentToLimitPoint_restriction (x : T.CoherentPoints B) (i : T.Index) :
    T.limitPointRestriction (T.coherentToLimitPoint x) i =
      (T.package i).classify (x.1 i) := by
  apply AlgHom.ext
  intro a
  exact congrArg (fun g : T.ring i ⟶ CommRingCat.of B => g.hom a)
    (colimit.ι_desc (T.coherentPointCocone x) i)

/-- The literal affine inverse limit represents compatible genuine moduli
points. In particular, every limit point carries all its actual finite-level
markings, with their original forgetting maps. -/
def limitRingPointEquiv : T.LimitRingPoint B ≃ T.CoherentPoints B where
  toFun := T.limitPointToCoherent
  invFun := T.coherentToLimitPoint
  left_inv f := by
    apply Subtype.ext
    have heq : CommRingCat.ofHom (T.coherentToLimitPoint (T.limitPointToCoherent f)).1 =
        CommRingCat.ofHom f.1 := by
      apply colimit.hom_ext
      intro i
      have hr := T.coherentToLimitPoint_restriction (T.limitPointToCoherent f) i
      have hc : (T.package i).classify
          ((T.datum i).map (T.limitPointRestriction f i) (T.package i).univ) =
          T.limitPointRestriction f i :=
        ((T.package i).classify_unique _ _ rfl).symm
      rw [show (T.limitPointToCoherent f).1 i =
        (T.datum i).map (T.limitPointRestriction f i) (T.package i).univ from rfl,
        hc] at hr
      exact congrArg (fun g => CommRingCat.ofHom
        (g : (T.package i).B₀ →ₐ[A] B).toRingHom) hr
    exact congrArg CommRingCat.Hom.hom heq
  right_inv x := by
    apply Subtype.ext
    funext i
    change (T.datum i).map (T.limitPointRestriction (T.coherentToLimitPoint x) i)
      (T.package i).univ = x.1 i
    rw [T.coherentToLimitPoint_restriction, (T.package i).map_classify]

end VasiuICM.LevelModuli.PrincipalLevelTower
