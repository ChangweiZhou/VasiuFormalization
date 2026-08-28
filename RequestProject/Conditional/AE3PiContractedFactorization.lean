import RequestProject.Conditional.AE3PiSchematicClosure

/-!
# Factoring maps through a pi-contracted schematic closure

Let `I = A ∩ J` be the contracted ideal defining a pi-schematic closure.  If a
map `f : A → B` has a localized companion which kills `J`, and `B` injects into
that localized target, then `f` kills `I` and therefore factors through
`A ⧸ I`.  This is the formal extension--contraction step needed to turn
generic root, torus, and big-cell factorization into maps on the actual
integral contracted quotient.
-/

namespace VasiuICM

universe u v w w'

namespace PiGenericFibreSubgroupData

variable (D : PiGenericFibreSubgroupData.{u, v})
variable (B : Type w) [CommRing B]
variable (Bπ : Type w') [CommRing Bπ]

/-- A map kills the contracted ideal if its localized companion kills the
generic ideal and the target embeds in the localized target. -/
theorem contractedIdeal_le_ker_of_localized
    (f : D.ambient.Coord →+* B)
    (fπ : D.piGenericGroup.Coord →+* Bπ)
    (localize : B →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp f = fπ.comp D.toPiGeneric.toRingHom)
    (hgeneric : D.genericIdeal.toIdeal ≤ RingHom.ker fπ) :
    D.contractedIdeal ≤ RingHom.ker f := by
  intro a ha
  apply hlocalize
  change localize (f a) = localize 0
  rw [map_zero]
  have hfa : fπ (D.toPiGeneric a) = 0 :=
    hgeneric (D.mem_contractedIdeal.mp ha)
  have happ := DFunLike.congr_fun hcompat a
  exact happ.trans hfa

/-- The resulting ring map from the actual contracted quotient. -/
noncomputable def quotientRingHomOfLocalized
    (f : D.ambient.Coord →+* B)
    (fπ : D.piGenericGroup.Coord →+* Bπ)
    (localize : B →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp f = fπ.comp D.toPiGeneric.toRingHom)
    (hgeneric : D.genericIdeal.toIdeal ≤ RingHom.ker fπ) :
    D.closureQuotient →+* B :=
  Ideal.Quotient.lift D.contractedIdeal f
    (D.contractedIdeal_le_ker_of_localized B Bπ f fπ localize
      hlocalize hcompat hgeneric)

@[simp]
theorem quotientRingHomOfLocalized_mk
    (f : D.ambient.Coord →+* B)
    (fπ : D.piGenericGroup.Coord →+* Bπ)
    (localize : B →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp f = fπ.comp D.toPiGeneric.toRingHom)
    (hgeneric : D.genericIdeal.toIdeal ≤ RingHom.ker fπ)
    (a : D.ambient.Coord) :
    D.quotientRingHomOfLocalized B Bπ f fπ localize hlocalize hcompat hgeneric
        (Ideal.Quotient.mk D.contractedIdeal a) = f a :=
  rfl

variable [Algebra D.R B]

/-- Algebra-hom version of `quotientRingHomOfLocalized`.  The algebra
compatibility is inherited from the original integral map; it is not a new
factorization hypothesis. -/
noncomputable def quotientAlgHomOfLocalized
    (f : D.ambient.Coord →ₐ[D.R] B)
    (fπ : D.piGenericGroup.Coord →+* Bπ)
    (localize : B →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp f.toRingHom = fπ.comp D.toPiGeneric.toRingHom)
    (hgeneric : D.genericIdeal.toIdeal ≤ RingHom.ker fπ) :
    D.closureQuotient →ₐ[D.R] B where
  __ := D.quotientRingHomOfLocalized B Bπ f.toRingHom fπ localize
    hlocalize hcompat hgeneric
  commutes' r := by
    change f (algebraMap D.R D.ambient.Coord r) = algebraMap D.R B r
    exact f.commutes r

@[simp]
theorem quotientAlgHomOfLocalized_mk
    (f : D.ambient.Coord →ₐ[D.R] B)
    (fπ : D.piGenericGroup.Coord →+* Bπ)
    (localize : B →+* Bπ)
    (hlocalize : Function.Injective localize)
    (hcompat : localize.comp f.toRingHom = fπ.comp D.toPiGeneric.toRingHom)
    (hgeneric : D.genericIdeal.toIdeal ≤ RingHom.ker fπ)
    (a : D.ambient.Coord) :
    D.quotientAlgHomOfLocalized B Bπ f fπ localize hlocalize hcompat hgeneric
        (Ideal.Quotient.mk D.contractedIdeal a) = f a :=
  rfl

end PiGenericFibreSubgroupData

end VasiuICM
