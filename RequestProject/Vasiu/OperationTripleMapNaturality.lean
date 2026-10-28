import RequestProject.Crystalline.GroupSchemeOver

/-! Literal triple-pullback maps and the two multiplication-word
comparisons. No source or target associativity law is an input. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {S T X Y : Scheme.{u}} (f : X ⟶ S) (p : Y ⟶ T)
  (b : S ⟶ T) (q : X ⟶ Y) (hq : q ≫ p = f ≫ b)

def operationTripleMap : cubeOver f ⟶ cubeOver p :=
  pullback.map (pullback.fst f f ≫ f) f (pullback.fst p p ≫ p) p
    (pullback.map f f p p q q b hq.symm hq.symm) q b
    (by simp [pullback.map,Category.assoc,hq]) hq.symm

def operationTripleTail (f : X ⟶ S) : cubeOver f ⟶ sqOver f :=
  pullback.lift (pullback.fst _ _ ≫ pullback.snd f f) (pullback.snd _ _) (by
    rw [Category.assoc,← pullback.condition (f := f) (g := f),← Category.assoc]
    exact pullback.condition (f := pullback.fst f f ≫ f) (g := f))

theorem operationTripleMap_tail :
    operationTripleMap f p b q hq ≫ operationTripleTail p =
      operationTripleTail f ≫ pullback.map f f p p q q b hq.symm hq.symm := by
  apply pullback.hom_ext <;>
    simp [operationTripleMap,operationTripleTail,pullback.map,Category.assoc]

variable (m : sqOver f ⟶ X) (n : sqOver p ⟶ Y)
  (hm : m ≫ f = pullback.fst f f ≫ f)
  (hn : n ≫ p = pullback.fst p p ≫ p)
  (h : pullback.map f f p p q q b hq.symm hq.symm ≫ n = m ≫ q)

include h in
theorem operationTripleMap_mulFirstTwo :
    operationTripleMap f p b q hq ≫ mulFirstTwo p n hn =
      mulFirstTwo f m hm ≫ pullback.map f f p p q q b hq.symm hq.symm := by
  apply pullback.hom_ext
  · simp only [mulFirstTwo,operationTripleMap,pullback.map,
      pullback.lift_fst,pullback.lift_fst_assoc,Category.assoc]
    rw [h]
  · simp [mulFirstTwo,operationTripleMap,pullback.map,Category.assoc]

include h in
theorem operationTripleMap_mulLastTwo :
    operationTripleMap f p b q hq ≫ mulLastTwo p n hn =
      mulLastTwo f m hm ≫ pullback.map f f p p q q b hq.symm hq.symm := by
  apply pullback.hom_ext
  · simp [mulLastTwo,operationTripleMap,pullback.map,Category.assoc]
  · simp only [mulLastTwo,pullback.map,pullback.lift_snd,
      pullback.lift_snd_assoc,Category.assoc]
    change operationTripleMap f p b q hq ≫ (operationTripleTail p ≫ n) =
      operationTripleTail f ≫ m ≫ q
    rw [← Category.assoc,operationTripleMap_tail,Category.assoc,h]

end VasiuICM
#print axioms VasiuICM.operationTripleMap
#print axioms VasiuICM.operationTripleMap_tail
#print axioms VasiuICM.operationTripleMap_mulFirstTwo
#print axioms VasiuICM.operationTripleMap_mulLastTwo
