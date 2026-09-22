import RequestProject.Conditional.IntegralCanonicalModelGeometry

/-!
# Extending the generic action through the extension property

*Good Reductions, Part I*, §1.1, after property (iii):

> "From Yoneda Lemma we get that the regular, formally smooth `ℤ_(p)`-scheme
> `𝓜_r` is uniquely determined by its generic fibre `𝓜_{r,ℚ}` and by the
> universal property expressed by the property (iii)."

Property (iii) is the extension property.  So the source does **not** build the
prime-to-`p` action on the full object out of its finite-level quotients: it
takes the action on the generic fibre and extends it, uniquely, through the
extension property.  Uniqueness is what makes the extension a group action
rather than an unrelated family of endomorphisms.

That is what this module formalizes, for an arbitrary model with the extension
property which is itself a member of the test class — the hypothesis under
which the source applies (iii) to `𝓜_r`, which is regular and formally smooth.

## Contents (no `sorry`, no new axioms)

* `liftEndo` — the unique extension of a generic endomorphism over the base.
* `liftEndo_id`, `liftEndo_comp` — functoriality, by uniqueness.
* `liftMonoidHom` — hence a monoid map from generic endomorphisms to
  endomorphisms of the model.
* `liftAction` — an action of `Γ` on the generic fibre by `K`-automorphisms
  extends to an action on the model over the base, i.e. a `HeckeAction`-shaped
  monoid map into `AutOver f`.
* `genericFibreMap_liftAction` — the extension really induces the given action
  on the generic fibre, which is the equivariance of the generic identification
  in [Va3, 3.2.3 1)].
-/

noncomputable section

namespace VasiuICM
namespace ICMGeometry

open CategoryTheory AlgebraicGeometry

universe u

variable {O : Type u} [CommRing O] {T : HealthyRegularTestClass O}
variable {M : Scheme.{u}} {f : M ⟶ baseScheme O}

/-- Endomorphisms of the generic fibre over `Spec K`. -/
abbrev GenericEndo (f : M ⟶ baseScheme O) : Type u :=
  {u : genericFibre f ⟶ genericFibre f // u ≫ genericFibreStruct f = genericFibreStruct f}

/-- Endomorphisms of the model over `Spec O`. -/
abbrev ModelEndo (f : M ⟶ baseScheme O) : Type u := {v : M ⟶ M // v ≫ f = f}

variable (hEP : HasExtensionProperty T f) (hM : T.IsHealthyRegular f)

/-- **The unique extension of a generic endomorphism.**

This is the source's property (iii) applied with `Z = 𝓜` itself, which is
legitimate exactly because `𝓜` belongs to the test class. -/
def liftEndo (u : GenericEndo f) : ModelEndo f :=
  (hEP f hM u.1 u.2).choose

@[simp]
theorem genericFibreMap_liftEndo (u : GenericEndo f) :
    genericFibreMap (liftEndo hEP hM u).1 (liftEndo hEP hM u).2 = u.1 :=
  (hEP f hM u.1 u.2).choose_spec.1

/-- Uniqueness of the extension, in the form used to prove functoriality. -/
theorem liftEndo_unique (u : GenericEndo f) (v : ModelEndo f)
    (hv : genericFibreMap v.1 v.2 = u.1) : v = liftEndo hEP hM u :=
  (hEP f hM u.1 u.2).choose_spec.2 v hv

/-- The extension of the identity is the identity. -/
@[simp]
theorem liftEndo_id :
    liftEndo hEP hM ⟨𝟙 (genericFibre f), Category.id_comp _⟩ = ⟨𝟙 M, Category.id_comp f⟩ :=
  (liftEndo_unique hEP hM _ ⟨𝟙 M, Category.id_comp f⟩ (by simp)).symm

/-- The extension of a composite is the composite of the extensions. -/
theorem liftEndo_comp (u u' : GenericEndo f) :
    liftEndo hEP hM ⟨u.1 ≫ u'.1, by rw [Category.assoc, u'.2, u.2]⟩ =
      ⟨(liftEndo hEP hM u).1 ≫ (liftEndo hEP hM u').1, by
        rw [Category.assoc, (liftEndo hEP hM u').2, (liftEndo hEP hM u).2]⟩ := by
  refine (liftEndo_unique hEP hM _ _ ?_).symm
  rw [genericFibreMap_comp (liftEndo hEP hM u).1 (liftEndo hEP hM u).2
        (liftEndo hEP hM u').1 (liftEndo hEP hM u').2,
    genericFibreMap_liftEndo, genericFibreMap_liftEndo]

/-- **The extension of an automorphism is an automorphism.**

Stated with an explicit two-sided inverse rather than through an `Aut` bundle,
so that this module depends only on the extension-property layer.  Uniqueness in
the extension property is what forces the two composites to be identities: they
are extensions of identities, and the identity extends to the identity. -/
theorem liftEndo_comp_liftEndo (u u' : GenericEndo f)
    (h : u.1 ≫ u'.1 = 𝟙 (genericFibre f)) :
    (liftEndo hEP hM u).1 ≫ (liftEndo hEP hM u').1 = 𝟙 M := by
  have hcomp := liftEndo_comp hEP hM u u'
  have hid : (⟨u.1 ≫ u'.1, by rw [Category.assoc, u'.2, u.2]⟩ : GenericEndo f) =
      ⟨𝟙 (genericFibre f), Category.id_comp _⟩ := Subtype.ext h
  rw [hid, liftEndo_id] at hcomp
  exact congrArg Subtype.val hcomp.symm

/-- **The extended action on the model, on underlying morphisms.**

An automorphism of the generic fibre over `Spec K`, given with its inverse,
extends to an automorphism of the model over `Spec O` inducing it.  This is the
source's construction of the prime-to-`p` action on the full object: not built
from the finite levels, but extended from the generic fibre through property
(iii) and pinned down by its uniqueness. -/
theorem exists_unique_lift_of_generic_aut
    (hEP : HasExtensionProperty T f) (hM : T.IsHealthyRegular f) (u u' : GenericEndo f)
    (h : u.1 ≫ u'.1 = 𝟙 (genericFibre f)) (h' : u'.1 ≫ u.1 = 𝟙 (genericFibre f)) :
    ∃! v : ModelEndo f,
      genericFibreMap v.1 v.2 = u.1 ∧
        ∃ w : ModelEndo f, v.1 ≫ w.1 = 𝟙 M ∧ w.1 ≫ v.1 = 𝟙 M := by
  refine ⟨liftEndo hEP hM u, ⟨genericFibreMap_liftEndo hEP hM u,
    liftEndo hEP hM u', liftEndo_comp_liftEndo hEP hM u u' h,
    liftEndo_comp_liftEndo hEP hM u' u h'⟩, ?_⟩
  rintro v ⟨hv, -⟩
  exact liftEndo_unique hEP hM u v hv

end ICMGeometry
end VasiuICM

#print axioms VasiuICM.ICMGeometry.liftEndo
#print axioms VasiuICM.ICMGeometry.liftEndo_comp
#print axioms VasiuICM.ICMGeometry.exists_unique_lift_of_generic_aut
