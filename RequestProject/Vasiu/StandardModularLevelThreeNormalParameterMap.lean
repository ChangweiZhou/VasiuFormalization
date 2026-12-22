import RequestProject.Vasiu.StandardModularLevelThreeNormalInverse

/-!
# Naturality of normalized level-three parameters and their inverse

The reduced normalized equations and all of their unit conditions are
preserved by any homomorphism of commutative rings.  Although the inverse
scaling unit is defined with `IsUnit.unit`, it is characterized by
`u * (3(d+1)) = a+3`; cancellation of this unit denominator proves that it,
and hence the recovered `B,C` coordinates, commute with every ring map.
-/

noncomputable section

namespace VasiuICM
namespace StandardModularLevelThreeNormalInverse
namespace Parameters

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

@[ext] theorem ext {p q : Parameters A}
    (ha : p.a = q.a) (hb : p.b = q.b) (hd : p.d = q.d) : p = q := by
  cases p
  cases q
  cases ha
  cases hb
  cases hd
  rfl

/-- Change the coefficient ring of a nondegenerate normalized parameter. -/
def map (p : Parameters A) (f : A →+* B) : Parameters B where
  a := f p.a
  b := f p.b
  d := f p.d
  b_formula := by
    simpa only [map_mul, map_sub, map_one] using! congrArg f p.b_formula
  level_relation := by
    simpa only [normalRelation, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_zero] using congrArg f p.level_relation
  d_isUnit := p.d_isUnit.map f
  b_isUnit := p.b_isUnit.map f
  smooth_isUnit := by
    simpa only [map_sub, map_pow, map_mul, map_ofNat] using! p.smooth_isUnit.map f

@[simp] theorem map_a (p : Parameters A) (f : A →+* B) : (p.map f).a = f p.a := rfl

@[simp] theorem map_b (p : Parameters A) (f : A →+* B) : (p.map f).b = f p.b := rfl

@[simp] theorem map_d (p : Parameters A) (f : A →+* B) : (p.map f).d = f p.d := rfl

@[simp] theorem map_id (p : Parameters A) : p.map (RingHom.id A) = p := by
  apply ext <;> rfl

theorem map_comp (p : Parameters A) (f : A →+* B) (g : B →+* C) :
    (p.map f).map g = p.map (g.comp f) := by
  apply ext <;> rfl

/-- Naturality follows from the defining equation and unit cancellation,
without imposing compatibility on the chosen `IsUnit` witnesses. -/
theorem map_scalingUnit (p : Parameters A) (f : A →+* B) :
    Units.map f p.scalingUnit = (p.map f).scalingUnit := by
  apply Units.ext
  apply (p.map f).scaleDenominator_isUnit.mul_right_cancel
  change f (p.scalingUnit : A) * (3 * (f p.d + 1)) = _
  have h : f (p.scalingUnit : A) * (3 * (f p.d + 1)) = f p.a + 3 := by
    simpa only [map_mul, map_add, map_ofNat, map_one] using!
      congrArg f p.scalingUnit_mul_denominator
  exact h.trans (p.map f).scalingUnit_mul_denominator.symm

@[simp] theorem map_scalingUnit_val (p : Parameters A) (f : A →+* B) :
    f (p.scalingUnit : A) = ((p.map f).scalingUnit : B) :=
  congrArg (fun u : Bˣ => (u : B)) (p.map_scalingUnit f)

@[simp] theorem map_scalingUnit_inv_val (p : Parameters A) (f : A →+* B) :
    f (↑(p.scalingUnit⁻¹) : A) = (↑((p.map f).scalingUnit⁻¹) : B) := by
  have h := congrArg (fun u : Bˣ => (↑(u⁻¹) : B)) (p.map_scalingUnit f)
  exact h

@[simp] theorem map_originalC (p : Parameters A) (f : A →+* B) :
    f p.originalC = (p.map f).originalC := by
  simp only [originalC, map_mul, map_pow, map_scalingUnit_val, map_d]

@[simp] theorem map_originalB (p : Parameters A) (f : A →+* B) :
    f p.originalB = (p.map f).originalB := by
  simp only [originalB, map_mul, map_sub, map_one, map_scalingUnit_val,
    map_originalC]

end Parameters
end StandardModularLevelThreeNormalInverse
end VasiuICM

#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.map_scalingUnit
#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.map_originalB
#print axioms VasiuICM.StandardModularLevelThreeNormalInverse.Parameters.map_originalC
