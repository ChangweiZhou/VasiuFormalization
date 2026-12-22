import RequestProject.Reuse.GroupReadbackBaseChange

/-! Thin readback calculus preserving the literal original group and maps. -/
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.TwoPatchGroupReflection.Readback

 def id {S : Scheme.{u}} (A : CommGroupSchemeOver S) :
    Readback A A (𝟙 S) (𝟙 A.carrier) where
  over := by simp
  one := by simp
  inv := by simp
  mul := by
    have hp : pullback.map A.hom A.hom A.hom A.hom
        (𝟙 A.carrier) (𝟙 A.carrier) (𝟙 S) (by simp) (by simp) =
        𝟙 (pullback A.hom A.hom) := by
      apply pullback.hom_ext <;> simp [pullback.map]
    rw [hp]
    simp

variable {S T U : Scheme.{u}}
  {A : CommGroupSchemeOver S} {B : CommGroupSchemeOver T} {C : CommGroupSchemeOver U}
  {b : S ⟶ T} {c : T ⟶ U}
  {q : A.carrier ⟶ B.carrier} {v : B.carrier ⟶ C.carrier}

 theorem comp_over (r : Readback A B b q) (t : Readback B C c v) :
    (q ≫ v) ≫ C.hom = A.hom ≫ (b ≫ c) := by
  rw [Category.assoc, t.over, ← Category.assoc, r.over, Category.assoc]

 theorem comp_pair (r : Readback A B b q) (t : Readback B C c v) :
    pullback.map A.hom A.hom C.hom C.hom (q ≫ v) (q ≫ v) (b ≫ c)
      (comp_over r t).symm (comp_over r t).symm =
    pullback.map A.hom A.hom B.hom B.hom q q b r.over.symm r.over.symm ≫
      pullback.map B.hom B.hom C.hom C.hom v v c t.over.symm t.over.symm := by
  apply pullback.hom_ext <;> simp [pullback.map, Category.assoc]

 def comp (r : Readback A B b q) (t : Readback B C c v) :
    Readback A C (b ≫ c) (q ≫ v) where
  over := comp_over r t
  one := by
    rw [Category.assoc, t.one, ← Category.assoc, r.one, Category.assoc]
  inv := by
    rw [Category.assoc, t.inv, ← Category.assoc, r.inv, Category.assoc]
  mul := by
    rw [comp_pair r t, Category.assoc, t.mul, ← Category.assoc, r.mul, Category.assoc]

/-- The actual first projection from the base change, not a transported model. -/
 def projection {S T : Scheme.{u}} (A : CommGroupSchemeOver S) (g : T ⟶ S) :
    Readback (A.baseChange g) A g (pullback.fst A.hom g) where
  over := pullback.condition
  one := (A.baseChange_one_comp_fst g).symm
  inv := (A.baseChange_inv_comp_fst g).symm
  mul := by
    simpa only [baseChangePairProjection] using! (baseChange_mul_fst A g).symm

/-- Restriction of the SAME original A along a composite. The source is
literally A.baseChange (g ≫ h), not an iterated substitute. -/
 def restriction {S T U : Scheme.{u}} (A : CommGroupSchemeOver U)
    (g : S ⟶ T) (h : T ⟶ U) :
    Readback (A.baseChange (g ≫ h)) (A.baseChange h) g
      ((id A).baseChangeMap (g ≫ h) h g (by simp)) :=
  (id A).baseChange (g ≫ h) h g (by simp)

@[reassoc] theorem restrictionMap_fst {S T U : Scheme.{u}}
    (A : CommGroupSchemeOver U) (g : S ⟶ T) (h : T ⟶ U) :
    (id A).baseChangeMap (g ≫ h) h g (by simp) ≫ pullback.fst A.hom h =
      pullback.fst A.hom (g ≫ h) := by
  simpa using! (id A).baseChangeMap_fst (g ≫ h) h g (by simp)

@[reassoc] theorem restrictionMap_snd {S T U : Scheme.{u}}
    (A : CommGroupSchemeOver U) (g : S ⟶ T) (h : T ⟶ U) :
    (id A).baseChangeMap (g ≫ h) h g (by simp) ≫ pullback.snd A.hom h =
      pullback.snd A.hom (g ≫ h) ≫ g :=
  (id A).baseChangeMap_snd (g ≫ h) h g (by simp)

end VasiuICM.TwoPatchGroupReflection.Readback
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.id
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.comp
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.projection
#print axioms VasiuICM.TwoPatchGroupReflection.Readback.restriction
