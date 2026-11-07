import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-!
# An explicit product equivalence for a split exact row of additive groups

This is generic additive algebra only. It does not identify an actual Vasiu
G-functor or supply geometric, Witt-coordinate, or functorial splitting data.
The exactness hypothesis is the native subgroup equality `i.range = p.ker`.
No bijectivity or decomposition identity is assumed.
-/

namespace VasiuSplitExactAddProduct

universe uA uB uC
variable {A : Type uA} {B : Type uB} {C : Type uC}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The native additive homomorphism with the two prescribed coordinates. -/
def coordinateHom (p : B →+ A) (r : B →+ C) : B →+ A × C where
  toFun b := (p b, r b)
  map_zero' := Prod.ext p.map_zero r.map_zero
  map_add' b b' := Prod.ext (p.map_add b b') (r.map_add b b')

/-- Exactness and a retraction of the kernel inclusion make the coordinates
jointly injective. Neither coordinate is assumed injective. -/
theorem coordinateHom_injective
    (i : C →+ B) (r : B →+ C) (p : B →+ A)
    (hri : r.comp i = AddMonoidHom.id C) (hexact : i.range = p.ker) :
    Function.Injective (coordinateHom p r) := by
  intro b b' h
  have hp : p b = p b' := congrArg Prod.fst h
  have hr : r b = r b' := congrArg Prod.snd h
  have hk : b - b' ∈ p.ker := by
    change p (b - b') = 0
    rw [map_sub, hp, sub_self]
  have hi : b - b' ∈ i.range := by
    rw [hexact]
    exact hk
  obtain ⟨c, hc⟩ := hi
  have hc0 : c = 0 := by
    calc
      c = r (i c) := (DFunLike.congr_fun hri c).symm
      _ = r (b - b') := congrArg r hc
      _ = r b - r b' := map_sub r b b'
      _ = 0 := by rw [hr, sub_self]
  have hdiff : b - b' = 0 := by
    rw [← hc, hc0, map_zero]
  exact sub_eq_zero.mp hdiff

/-- The four split identities compute the prescribed inverse formula. -/
theorem coordinateHom_sum
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0) (a : A) (c : C) :
    coordinateHom p r (j a + i c) = (a, c) := by
  have hpj' : p (j a) = a := DFunLike.congr_fun hpj a
  have hri' : r (i c) = c := DFunLike.congr_fun hri c
  have hpi' : p (i c) = 0 := DFunLike.congr_fun hpi c
  have hrj' : r (j a) = 0 := DFunLike.congr_fun hrj a
  apply Prod.ext
  · change p (j a + i c) = a
    rw [map_add, hpj', hpi', add_zero]
  · change r (j a + i c) = c
    rw [map_add, hrj', hri', zero_add]

/-- Surjectivity is proved from the explicit preimage, not supplied as data. -/
theorem coordinateHom_surjective
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0) :
    Function.Surjective (coordinateHom p r) := by
  rintro ⟨a, c⟩
  exact ⟨j a + i c, coordinateHom_sum i r j p hpj hri hpi hrj a c⟩

/-- A native additive equivalence with forward map `b ↦ (p b, r b)` and
inverse map `(a,c) ↦ j a + i c`. Its left inverse is proved using exactness;
its right inverse is proved using the four split identities. -/
def splitExactAddProductEquiv
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0)
    (hexact : i.range = p.ker) : B ≃+ A × C where
  toFun := coordinateHom p r
  invFun q := j q.1 + i q.2
  left_inv b := coordinateHom_injective i r p hri hexact
    (coordinateHom_sum i r j p hpj hri hpi hrj (p b) (r b))
  right_inv q := coordinateHom_sum i r j p hpj hri hpi hrj q.1 q.2
  map_add' := (coordinateHom p r).map_add

@[simp] theorem splitExactAddProductEquiv_apply
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0)
    (hexact : i.range = p.ker) (b : B) :
    splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact b = (p b, r b) := rfl

@[simp] theorem splitExactAddProductEquiv_symm_apply
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0)
    (hexact : i.range = p.ker) (q : A × C) :
    (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).symm q =
      j q.1 + i q.2 := rfl

/-- The decomposition identity is a conclusion, not a splitting hypothesis. -/
theorem splitExact_decomposition
    (i : C →+ B) (r : B →+ C) (j : A →+ B) (p : B →+ A)
    (hpj : p.comp j = AddMonoidHom.id A)
    (hri : r.comp i = AddMonoidHom.id C)
    (hpi : p.comp i = 0) (hrj : r.comp j = 0)
    (hexact : i.range = p.ker) (b : B) : j (p b) + i (r b) = b :=
  (splitExactAddProductEquiv i r j p hpj hri hpi hrj hexact).left_inv b

end VasiuSplitExactAddProduct

#print axioms VasiuSplitExactAddProduct.coordinateHom_injective
#print axioms VasiuSplitExactAddProduct.coordinateHom_surjective
#print axioms VasiuSplitExactAddProduct.splitExactAddProductEquiv
#print axioms VasiuSplitExactAddProduct.splitExact_decomposition
