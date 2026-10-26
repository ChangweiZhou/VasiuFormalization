import RequestProject.Vasiu.FiniteIdealAnnihilatorLocalization
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! The actual induced localization map and the literal Noether image.
Surjectivity is used only to identify its kernel; no domain or injective
denominator hypothesis is imposed. -/
noncomputable section
namespace VasiuICM
variable {R S : Type*} [CommRing R] [CommRing S]

def noetherDiagonalImage (f : R →+* S) : Ideal S :=
  (RingHom.ker f).annihilator.map f

theorem localRingHom_ideal_image (f : R →+* S) (q : Ideal S) [q.IsPrime]
    (I : Ideal R) :
    (I.map f).map (algebraMap S (Localization.AtPrime q)) =
      (I.map (algebraMap R (Localization.AtPrime (q.comap f)))).map
        (Localization.localRingHom (q.comap f) q f rfl) := by
  rw [Ideal.map_map,Ideal.map_map]
  congr 1
  apply RingHom.ext
  intro a
  exact (Localization.localRingHom_to_map (q.comap f) q f rfl a).symm

theorem localRingHom_ker_of_surjective
    (f : R →+* S) (hf : Function.Surjective f) (q : Ideal S) [q.IsPrime] :
    RingHom.ker (Localization.localRingHom (q.comap f) q f rfl) =
      (RingHom.ker f).map (algebraMap R (Localization.AtPrime (q.comap f))) := by
  apply (IsLocalization.orderEmbedding (q.comap f).primeCompl
    (Localization.AtPrime (q.comap f))).injective
  ext a
  change Localization.localRingHom (q.comap f) q f rfl
      (algebraMap R (Localization.AtPrime (q.comap f)) a) = 0 ↔
    algebraMap R (Localization.AtPrime (q.comap f)) a ∈
      (RingHom.ker f).map (algebraMap R (Localization.AtPrime (q.comap f)))
  rw [Localization.localRingHom_to_map,
    IsLocalization.map_eq_zero_iff q.primeCompl (Localization.AtPrime q),
    IsLocalization.algebraMap_mem_map_algebraMap_iff (q.comap f).primeCompl]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨r,hr⟩ := hf (c:S)
    refine ⟨r,?_,?_⟩
    · change f r ∉ q
      rw [hr]
      exact c.property
    · change f (r*a) = 0
      rw [map_mul,hr]
      exact hc
  · rintro ⟨r,hr,ha⟩
    refine ⟨⟨f r,hr⟩,?_⟩
    change f (r*a) = 0 at ha
    rw [map_mul] at ha
    exact ha

theorem noetherDiagonalImage_localization
    (f : R →+* S) (hf : Function.Surjective f)
    (hfg : (RingHom.ker f).FG) (q : Ideal S) [q.IsPrime] :
    (noetherDiagonalImage f).map (algebraMap S (Localization.AtPrime q)) =
      noetherDiagonalImage (Localization.localRingHom (q.comap f) q f rfl) := by
  change (((RingHom.ker f).annihilator).map f).map
      (algebraMap S (Localization.AtPrime q)) = _
  rw [localRingHom_ideal_image,
    finiteIdeal_annihilator_localization (q.comap f).primeCompl (RingHom.ker f) hfg,
    ← localRingHom_ker_of_surjective f hf q]
  rfl

end VasiuICM
#print axioms VasiuICM.localRingHom_ker_of_surjective
#print axioms VasiuICM.noetherDiagonalImage_localization

