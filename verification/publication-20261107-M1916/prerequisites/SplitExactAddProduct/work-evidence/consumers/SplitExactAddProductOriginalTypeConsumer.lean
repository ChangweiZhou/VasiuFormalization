import RequestProject.Reuse.SplitExactAddProduct

/-! The full native original-type signature, three independent universes,
constructor body, inherited fields, and explicit forward and inverse maps. -/
open VasiuSplitExactAddProduct
universe uA uB uC

/-- This type fixes the exact order, scope, native carriers, native structures,
native map types, and every hypothesis. No supplied bijectivity is allowed. -/
def originalTypeConsumer :
    ∀ {A : Type uA} {B : Type uB} {C : Type uC}
      [AddCommGroup A] [AddCommGroup B] [AddCommGroup C],
      (i : C →+ B) → (r : B →+ C) → (j : A →+ B) → (p : B →+ A) →
      p.comp j = AddMonoidHom.id A → r.comp i = AddMonoidHom.id C →
      p.comp i = 0 → r.comp j = 0 → i.range = p.ker → (B ≃+ A × C) :=
  @splitExactAddProductEquiv.{uA, uB, uC}

variable {A : Type uA} {B : Type uB} {C : Type uC}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
  (hpj : p.comp j = AddMonoidHom.id A)
  (hri : r.comp i = AddMonoidHom.id C)
  (hpi : p.comp i = 0) (hrj : r.comp j = 0)
  (hexact : i.range = p.ker)

example : @splitExactAddProductEquiv.{uA, uB, uC} A B C
    (inferInstance : AddCommGroup A) (inferInstance : AddCommGroup B)
    (inferInstance : AddCommGroup C) i r j p hpj hri hpi hrj hexact =
    originalTypeConsumer i r j p hpj hri hpi hrj hexact := rfl

example : (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).toFun =
    (fun b : B => (p b, r b)) := rfl

example : (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).invFun =
    (fun q : A × C => j q.1 + i q.2) := rfl

example : (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).toEquiv =
    ({ toFun := fun b : B => (p b, r b)
       invFun := fun q : A × C => j q.1 + i q.2
       left_inv := fun b => coordinateHom_injective i r p hri hexact
         (coordinateHom_sum i r j p hpj hri hpi hrj (p b) (r b))
       right_inv := fun q => coordinateHom_sum i r j p hpj hri hpi hrj q.1 q.2 } :
      B ≃ A × C) := rfl

example : splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact =
    ({ toFun := fun b : B => (p b, r b)
       invFun := fun q : A × C => j q.1 + i q.2
       left_inv := fun b => coordinateHom_injective i r p hri hexact
         (coordinateHom_sum i r j p hpj hri hpi hrj (p b) (r b))
       right_inv := fun q => coordinateHom_sum i r j p hpj hri hpi hrj q.1 q.2
       map_add' := fun b b' => Prod.ext (p.map_add b b') (r.map_add b b') } :
      B ≃+ A × C) := rfl

example : (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).toAddMonoidHom =
    ({ toFun := fun b : B => (p b, r b)
       map_zero' := Prod.ext p.map_zero r.map_zero
       map_add' := fun b b' => Prod.ext (p.map_add b b') (r.map_add b b') } :
      B →+ A × C) := rfl

example (b : B) : j (p b) + i (r b) = b :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).left_inv b

example (q : A × C) : (p (j q.1 + i q.2), r (j q.1 + i q.2)) = q :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).right_inv q

example (b b' : B) : (p (b + b'), r (b + b')) =
    (p b, r b) + (p b', r b') :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).map_add' b b'

set_option pp.universes true in
#check @splitExactAddProductEquiv
#print axioms originalTypeConsumer
