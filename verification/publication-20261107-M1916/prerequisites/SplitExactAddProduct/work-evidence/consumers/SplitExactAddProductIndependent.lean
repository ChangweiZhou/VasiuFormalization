import RequestProject.Reuse.SplitExactAddProduct

/-! Independent native consumers. No local alias changes the carrier, the
AddCommGroup instances, or either map in the exported equivalence. -/
open VasiuSplitExactAddProduct
universe uA uB uC
variable {A : Type uA} {B : Type uB} {C : Type uC}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
  (hpj : p.comp j = AddMonoidHom.id A)
  (hri : r.comp i = AddMonoidHom.id C)
  (hpi : p.comp i = 0) (hrj : r.comp j = 0)
  (hexact : i.range = p.ker)

example : Function.Injective (fun b : B => (p b, r b)) :=
  coordinateHom_injective i r p hri hexact

example : Function.Surjective (fun b : B => (p b, r b)) :=
  coordinateHom_surjective i r j p hpj hri hpi hrj

example : B ≃+ A × C := splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact

example (b : B) : splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact b =
    (p b, r b) := rfl

example (q : A × C) :
    (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).symm q =
      j q.1 + i q.2 := rfl

example (b : B) : j (p b) + i (r b) = b :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).left_inv b

example (a : A) (c : C) : (p (j a + i c), r (j a + i c)) = (a, c) :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).right_inv (a, c)

example (b b' : B) :
    splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact (b + b') =
      splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact b +
      splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact b' :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).map_add b b'

example :
    (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).toAddMonoidHom =
      coordinateHom p r := rfl

example :
    Function.LeftInverse (fun q : A × C => j q.1 + i q.2)
      (fun b : B => (p b, r b)) :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).left_inv

example :
    Function.RightInverse (fun q : A × C => j q.1 + i q.2)
      (fun b : B => (p b, r b)) :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).right_inv

#print axioms VasiuSplitExactAddProduct.splitExactAddProductEquiv
