import RequestProject.Reuse.IdealCoefficientHodgeCoordinates

noncomputable section
namespace VasiuICM
universe uS uT ul ut
variable (S : Type uS) (T : Type uT) [CommRing S] [CommRing T]
  (g : S →+* T) (K J : Ideal S) (KT JT : Ideal T)
  (hK : K ≤ Ideal.comap g KT) (hJ : J ≤ Ideal.comap g JT)
  (l : Type ul) (t : Type ut)

/-- The coefficient map on the two literal Hodge coordinate blocks. -/
def idealCoefficientHodgeMap :
    ((l → K) × (t → ↥(K ⊓ J))) →ₛₗ[g] ((l → KT) × (t → ↥(KT ⊓ JT))) where
  toFun x := (fun a => ⟨g (x.1 a), hK (x.1 a).property⟩,
    fun b => ⟨g (x.2 b), ⟨hK (x.2 b).property.1, hJ (x.2 b).property.2⟩⟩)
  map_add' x y := by
    apply Prod.ext <;> funext a <;> apply Subtype.ext <;> exact map_add g _ _
  map_smul' a x := by
    apply Prod.ext <;> funext b <;> apply Subtype.ext <;> exact map_mul g _ _

theorem idealCoefficientHodgeMap_fst (x : (l → K) × (t → ↥(K ⊓ J))) (a : l) :
    ((idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x).1 a : T) =
      g (x.1 a) := rfl

theorem idealCoefficientHodgeMap_snd (x : (l → K) × (t → ↥(K ⊓ J))) (b : t) :
    ((idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x).2 b : T) =
      g (x.2 b) := rfl

/-- Separate coefficient lifts imply surjectivity, without a ring section. -/
theorem idealCoefficientHodgeMap_surjective
    (hKlift : ∀ y : KT, ∃ x : K, g x = (y : T))
    (hKJlift : ∀ y : ↥(KT ⊓ JT), ∃ x : ↥(K ⊓ J), g x = (y : T)) :
    Function.Surjective (idealCoefficientHodgeMap S T g K J KT JT hK hJ l t) := by
  classical
  intro y
  choose a ha using fun i : l => hKlift (y.1 i)
  choose b hb using fun i : t => hKJlift (y.2 i)
  refine ⟨(a, b), ?_⟩
  apply Prod.ext
  · funext i
    exact Subtype.ext (ha i)
  · funext i
    exact Subtype.ext (hb i)

/-- The kernel is exactly the coordinatewise coefficient kernel. -/
theorem idealCoefficientHodgeMap_kernel_iff
    (x : (l → K) × (t → ↥(K ⊓ J))) :
    idealCoefficientHodgeMap S T g K J KT JT hK hJ l t x = 0 ↔
      (∀ a : l, (x.1 a : S) ∈ RingHom.ker g) ∧
      (∀ b : t, (x.2 b : S) ∈ RingHom.ker g) := by
  constructor
  · intro hx
    constructor
    · intro a
      exact congrArg (fun y : (l → KT) × (t → ↥(KT ⊓ JT)) => (y.1 a : T)) hx
    · intro b
      exact congrArg (fun y : (l → KT) × (t → ↥(KT ⊓ JT)) => (y.2 b : T)) hx
  · rintro ⟨ha, hb⟩
    apply Prod.ext
    · funext a
      exact Subtype.ext (ha a)
    · funext b
      exact Subtype.ext (hb b)
end VasiuICM
set_option pp.universes true
#check @VasiuICM.idealCoefficientHodgeMap
#print axioms VasiuICM.idealCoefficientHodgeMap_surjective
#print axioms VasiuICM.idealCoefficientHodgeMap_kernel_iff
