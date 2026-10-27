import RequestProject.Vasiu.SurjectiveLocalRingQuotient
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Actual localization of a surjective single-equation presentation,
with its multiplication square. All maps are native localRingHom maps. -/
noncomputable section
namespace VasiuICM
variable {C D B : Type*} [CommRing C] [CommRing D] [CommRing B]

theorem localRingHom_surjective_of_surjective_eq
    (f : C →+* D) (hf : Function.Surjective f)
    (p : Ideal C) (q : Ideal D) [p.IsPrime] [q.IsPrime] (hp : p = q.comap f) :
    Function.Surjective (Localization.localRingHom p q f hp) := by
  subst p
  exact localRingHom_surjective_of_surjective f hf q

theorem localRingHom_ker_of_surjective_eq
    (f : C →+* D) (hf : Function.Surjective f)
    (p : Ideal C) (q : Ideal D) [p.IsPrime] [q.IsPrime] (hp : p = q.comap f) :
    RingHom.ker (Localization.localRingHom p q f hp) =
      (RingHom.ker f).map (algebraMap C (Localization.AtPrime p)) := by
  subst p
  exact localRingHom_ker_of_surjective f hf q

theorem exists_localized_quotient_multiplication_square
    (f : C →+* D) (hf : Function.Surjective f) (r : C)
    (hker : RingHom.ker f = Ideal.span {r})
    (μC : C →+* B) (μD : D →+* B) (hμ : μD.comp f = μC)
    (q : Ideal B) [q.IsPrime] :
    let p := q.comap μC
    let qD := q.comap μD
    let L := Localization.AtPrime p
    let M := Localization.AtPrime qD
    let T := Localization.AtPrime q
    let μCL := Localization.localRingHom p q μC rfl
    let μDM := Localization.localRingHom qD q μD rfl
    let rL := algebraMap C L r
    ∃ hr : μCL rL = 0,
    ∃ E : L ⧸ Ideal.span {rL} ≃+* M,
      (∀ c : C, E (Ideal.Quotient.mk (Ideal.span {rL}) (algebraMap C L c)) =
        algebraMap D M (f c)) ∧
      μDM.comp E.toRingHom =
        Ideal.Quotient.lift (Ideal.span {rL}) μCL
          (by
            change Ideal.span {rL} ≤ RingHom.ker μCL
            apply Ideal.span_le.mpr
            intro x hx
            obtain rfl := Set.mem_singleton_iff.mp hx
            exact hr) := by
  let p := q.comap μC
  let qD := q.comap μD
  let L := Localization.AtPrime p
  let M := Localization.AtPrime qD
  let T := Localization.AtPrime q
  let μCL := Localization.localRingHom p q μC rfl
  let μDM := Localization.localRingHom qD q μD rfl
  let rL := algebraMap C L r
  have hp : p = qD.comap f := by
    change q.comap μC = (q.comap μD).comap f
    rw [Ideal.comap_comap,hμ]
  let G := Localization.localRingHom p qD f hp
  have hG : Function.Surjective G :=
    localRingHom_surjective_of_surjective_eq f hf p qD hp
  have hkerG : RingHom.ker G = Ideal.span {rL} := by
    rw [localRingHom_ker_of_surjective_eq f hf p qD hp,hker,
      Ideal.map_span,Set.image_singleton]
  have hrC : μC r = 0 := by
    have hfr : f r = 0 := by
      change r ∈ RingHom.ker f
      rw [hker]
      exact Ideal.mem_span_singleton_self r
    rw [← hμ,RingHom.comp_apply,hfr,map_zero]
  have hr : μCL rL = 0 := by
    change Localization.localRingHom p q μC rfl (algebraMap C L r) = 0
    rw [Localization.localRingHom_to_map,hrC,map_zero]
  let E := (Ideal.quotEquivOfEq hkerG.symm).trans (G.quotientKerEquivOfSurjective hG)
  have hE : ∀ x : L, E (Ideal.Quotient.mk (Ideal.span {rL}) x) = G x :=
    fun x => RingHom.quotientKerEquivOfSurjective_apply_mk hG x
  have hcomp : μDM.comp G = μCL := by
    apply (Localization.localRingHom_unique p q μC rfl (j := μDM.comp G) ?_).symm
    intro c
    change Localization.localRingHom qD q μD rfl
      (Localization.localRingHom p qD f hp (algebraMap C L c)) =
        algebraMap B T (μC c)
    rw [Localization.localRingHom_to_map,Localization.localRingHom_to_map]
    exact congrArg (algebraMap B T) (RingHom.congr_fun hμ c)
  dsimp only
  refine ⟨hr,E,?_,?_⟩
  · intro c
    rw [hE]
    exact Localization.localRingHom_to_map p qD f hp c
  · apply RingHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    change μDM (E (Ideal.Quotient.mk (Ideal.span {rL}) x)) = μCL x
    rw [hE]
    exact RingHom.congr_fun hcomp x

end VasiuICM
#print axioms VasiuICM.exists_localized_quotient_multiplication_square

