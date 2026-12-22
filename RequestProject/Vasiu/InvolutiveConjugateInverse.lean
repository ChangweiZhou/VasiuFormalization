import Mathlib.CategoryTheory.Comma.Over.Basic

/-! A categorical inverse receiver for the SAME object. The fourfold
relation remains explicit until supplied by the actual finite quotient
comparison; no adelic action or quotient identity is assumed here. -/
noncomputable section
universe v u
open CategoryTheory
namespace VasiuICM
variable {C : Type u} [Category.{v} C] {X B : C}

 theorem involutive_conjugate_reverse_relation (S T : X ⟶ X)
    (hS : S ≫ S = 𝟙 X) (hTS : T ≫ S ≫ T ≫ S = 𝟙 X) :
    S ≫ T ≫ S ≫ T = 𝟙 X := by
  have h := congrArg (fun f : X ⟶ X => S ≫ f ≫ S) hTS
  simpa only [Category.assoc,hS,Category.comp_id,Category.id_comp] using! h

def involutiveConjugateInverseIso (S T : X ⟶ X)
    (hS : S ≫ S = 𝟙 X) (hTS : T ≫ S ≫ T ≫ S = 𝟙 X) : X ≅ X where
  hom := T
  inv := S ≫ T ≫ S
  hom_inv_id := hTS
  inv_hom_id := by
    simpa only [Category.assoc] using! involutive_conjugate_reverse_relation S T hS hTS

 theorem involutiveConjugateInverse_over (p : X ⟶ B) (S T : X ⟶ X)
    (hSp : S ≫ p = p) (hTp : T ≫ p = p) :
    (S ≫ T ≫ S) ≫ p = p := by
  simp only [Category.assoc,hSp,hTp]

def involutiveConjugateInverseOverIso (p : X ⟶ B) (S T : X ⟶ X)
    (hS : S ≫ S = 𝟙 X) (hTS : T ≫ S ≫ T ≫ S = 𝟙 X)
    (hTp : T ≫ p = p) : Over.mk p ≅ Over.mk p :=
  Over.isoMk (involutiveConjugateInverseIso S T hS hTS) hTp

@[simp] theorem involutiveConjugateInverseIso_hom (S T : X ⟶ X)
    (hS : S ≫ S = 𝟙 X) (hTS : T ≫ S ≫ T ≫ S = 𝟙 X) :
    (involutiveConjugateInverseIso S T hS hTS).hom = T := rfl

@[simp] theorem involutiveConjugateInverseIso_inv (S T : X ⟶ X)
    (hS : S ≫ S = 𝟙 X) (hTS : T ≫ S ≫ T ≫ S = 𝟙 X) :
    (involutiveConjugateInverseIso S T hS hTS).inv = S ≫ T ≫ S := rfl

end VasiuICM
#print axioms VasiuICM.involutive_conjugate_reverse_relation
#print axioms VasiuICM.involutiveConjugateInverseIso
#print axioms VasiuICM.involutiveConjugateInverse_over
#print axioms VasiuICM.involutiveConjugateInverseOverIso
