import RequestProject.Vasiu.LocalizedNoetherImage
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A surjective original ring map yields the actual quotient presentation
of its induced prime-local map, with all original numerator formulas. -/
noncomputable section
namespace VasiuICM
variable {C D : Type*} [CommRing C] [CommRing D]

theorem localRingHom_surjective_of_surjective (f : C →+* D)
    (hf : Function.Surjective f) (q : Ideal D) [q.IsPrime] :
    Function.Surjective (Localization.localRingHom (q.comap f) q f rfl) := by
  intro y
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq q.primeCompl y
  obtain ⟨a',ha⟩ := hf a
  obtain ⟨s',hs⟩ := hf (s : D)
  have hs' : s' ∈ (q.comap f).primeCompl := by
    change f s' ∉ q
    rw [hs]
    exact s.property
  refine ⟨IsLocalization.mk' (Localization.AtPrime (q.comap f)) a' ⟨s',hs'⟩,?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext hs

theorem exists_localRingHom_quotient_equiv (f : C →+* D)
    (hf : Function.Surjective f) (q : Ideal D) [q.IsPrime] :
    let L := Localization.AtPrime (q.comap f)
    let M := Localization.AtPrime q
    let J := (RingHom.ker f).map (algebraMap C L)
    ∃ E : L ⧸ J ≃+* M,
      ∀ x : L, E (Ideal.Quotient.mk J x) =
        Localization.localRingHom (q.comap f) q f rfl x := by
  let L := Localization.AtPrime (q.comap f)
  let M := Localization.AtPrime q
  let J := (RingHom.ker f).map (algebraMap C L)
  let G := Localization.localRingHom (q.comap f) q f rfl
  have hG : Function.Surjective G := localRingHom_surjective_of_surjective f hf q
  have hker : RingHom.ker G = J := localRingHom_ker_of_surjective f hf q
  let E := (Ideal.quotEquivOfEq hker.symm).trans (G.quotientKerEquivOfSurjective hG)
  refine ⟨E,?_⟩
  intro x
  exact RingHom.quotientKerEquivOfSurjective_apply_mk hG x

end VasiuICM
#print axioms VasiuICM.localRingHom_surjective_of_surjective
#print axioms VasiuICM.exists_localRingHom_quotient_equiv

