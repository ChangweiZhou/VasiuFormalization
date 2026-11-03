import RequestProject.Reuse.GroupReadbackChain
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {S T Z E P : Scheme} (G : CommGroupSchemeOver S)
 (inc : G.carrier ⟶ Z) (p : Z ⟶ T) (k : S ⟶ T)
 (h : inc ≫ p = G.hom ≫ k) (e : E ⟶ pullback G.hom G.hom)
 (s : E ⟶ S) (c : E ⟶ P) (pi : P ⟶ T)
 (he : e ≫ pullback.fst G.hom G.hom ≫ G.hom = s)
 (hc : c ≫ pi = s ≫ k)
include h he hc
 theorem localProductMultiplicationGround :
   (e ≫ G.mul ≫ inc) ≫ p = c ≫ pi := by
  calc
    _ = e ≫ G.mul ≫ (inc ≫ p) := by simp only [Category.assoc]
    _ = e ≫ G.mul ≫ (G.hom ≫ k) := congrArg (fun v => e ≫ G.mul ≫ v) h
    _ = (e ≫ pullback.fst G.hom G.hom ≫ G.hom) ≫ k := by
      rw [← Category.assoc G.mul, G.mul_hom]
      simp only [Category.assoc]
    _ = s ≫ k := congrArg (· ≫ k) he
    _ = c ≫ pi := hc.symm
end VasiuICM
