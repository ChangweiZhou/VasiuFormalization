import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-! Own coordinatewise descent proof. The target algebra B is arbitrary,
including the actual infinite full-level coordinate ring. The local data are
actual ring maps to A_m, compared through the canonical localized map A -> S.
No Noetherian affine-chart, finite-presentation, or global extension premise
is used. The intended S is A[1/t]. -/
noncomputable section
namespace VasiuICM

variable (A S : Type*) [CommRing A] [CommRing S] [Algebra A S]

/-- The actual localization of the structural linear map A -> S at m. -/
def affineLocalCoefficientMap (m : Ideal A) [m.IsPrime] :
    Localization.AtPrime m →ₗ[A] LocalizedModule m.primeCompl S :=
  IsLocalizedModule.map m.primeCompl
    (Algebra.linearMap A (Localization.AtPrime m))
    (LocalizedModule.mkLinearMap m.primeCompl S) (Algebra.linearMap A S)

@[simp] theorem affineLocalCoefficientMap_algebraMap (m : Ideal A) [m.IsPrime]
    (a : A) :
    affineLocalCoefficientMap A S m (algebraMap A (Localization.AtPrime m) a) =
      LocalizedModule.mkLinearMap m.primeCompl S (algebraMap A S a) :=
  IsLocalizedModule.map_apply _ _ _ _ _

/-- A coordinate whose image lies in the actual local image at every maximal
ideal lies in A. This is membership detection, not a DVR-separation assumption. -/
theorem affineCoordinate_mem_range_of_maximal_local_lifts (x : S)
    (hx : ∀ (m : Ideal A) [m.IsMaximal],
      ∃ a : Localization.AtPrime m,
        affineLocalCoefficientMap A S m a =
          LocalizedModule.mkLinearMap m.primeCompl S x) :
    ∃ a : A, algebraMap A S a = x := by
  have hmem : x ∈ LinearMap.range (Algebra.linearMap A S) := by
    apply Submodule.mem_of_localization_maximal
      (fun (m : Ideal A) (hm : m.IsMaximal) =>
        letI : m.IsMaximal := hm
        LocalizedModule m.primeCompl S)
      (fun (m : Ideal A) (hm : m.IsMaximal) =>
        letI : m.IsMaximal := hm
        LocalizedModule.mkLinearMap m.primeCompl S)
    intro m hm
    rw [← LinearMap.range_localizedMap_eq_localized₀_range m.primeCompl
      (Algebra.linearMap A (Localization.AtPrime m))
      (LocalizedModule.mkLinearMap m.primeCompl S) (Algebra.linearMap A S)]
    exact hx m
  exact hmem

/-- Descend an arbitrary B -> S ring hom from compatible actual maximal-local
ring maps B -> A_m. No common neighborhood for infinitely many generators is
needed: coordinates descend individually and injectivity proves the ring laws. -/
theorem affineRingHom_existsUnique_of_maximal_local_lifts
    {B : Type*} [CommRing B] (f : B →+* S)
    (hinj : Function.Injective (algebraMap A S))
    (hlocal : ∀ (m : Ideal A) [m.IsMaximal],
      ∃ g : B →+* Localization.AtPrime m, ∀ b : B,
        affineLocalCoefficientMap A S m (g b) =
          LocalizedModule.mkLinearMap m.primeCompl S (f b)) :
    ∃! g : B →+* A, (algebraMap A S).comp g = f := by
  have hcoords : ∀ b : B, ∃ a : A, algebraMap A S a = f b := by
    intro b
    apply affineCoordinate_mem_range_of_maximal_local_lifts A S
    intro m hm
    obtain ⟨g,hg⟩ := hlocal m
    exact ⟨g b,hg b⟩
  choose g hg using hcoords
  let G : B →+* A :=
    { toFun := g
      map_one' := hinj (by simp only [hg,map_one])
      map_mul' := fun b c => hinj (by simp only [hg,map_mul])
      map_zero' := hinj (by simp only [hg,map_zero])
      map_add' := fun b c => hinj (by simp only [hg,map_add]) }
  refine ⟨G,?_,?_⟩
  · ext b
    exact hg b
  · intro G' hG'
    ext b
    apply hinj
    exact (DFunLike.congr_fun hG' b).trans (hg b).symm

/-- The affine generic-open case, with its actual localization A[1/t]. -/
theorem affineAwayRingHom_existsUnique_of_maximal_local_lifts (t : A)
    {B : Type*} [CommRing B] (f : B →+* Localization.Away t)
    (hinj : Function.Injective (algebraMap A (Localization.Away t)))
    (hlocal : ∀ (m : Ideal A) [m.IsMaximal],
      ∃ g : B →+* Localization.AtPrime m, ∀ b : B,
        affineLocalCoefficientMap A (Localization.Away t) m (g b) =
          LocalizedModule.mkLinearMap m.primeCompl (Localization.Away t) (f b)) :
    ∃! g : B →+* A,
      (algebraMap A (Localization.Away t)).comp g = f :=
  affineRingHom_existsUnique_of_maximal_local_lifts A (Localization.Away t) f hinj hlocal

end VasiuICM
#print axioms VasiuICM.affineCoordinate_mem_range_of_maximal_local_lifts
#print axioms VasiuICM.affineRingHom_existsUnique_of_maximal_local_lifts
#print axioms VasiuICM.affineAwayRingHom_existsUnique_of_maximal_local_lifts
