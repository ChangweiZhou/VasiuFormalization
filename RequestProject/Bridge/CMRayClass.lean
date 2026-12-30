import RequestProject.Bridge.TauCetiArtin
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField
import TauCeti.RingTheory.Frobenius

/-!
# The geometric Artin map restricted to an abelian extension

TauCeti's `finiteIdeleArtinMap K a` is the inverse of the absolute global Artin symbol of the idele
class of `a` (geometric normalisation), while `ideleClassArtinMap K L` and the ray-class Artin map
are arithmetic. So an element `g` of `G_K` representing `finiteIdeleArtinMap K a` restricts on a
finite abelian `L/K` to the inverse of the arithmetic Artin symbol of `[a]`. This is the sign
bookkeeping of CM-4e.
-/

set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped nonZeroDivisors

namespace VasiuICM.TauCetiBridge.RayClass

variable {K : Type} [Field K] [NumberField K] {L : Type} [Field L] [NumberField L] [Algebra K L]

/-- **Geometric versus arithmetic.** If `g` represents `finiteIdeleArtinMap K a`, its restriction
to a finite abelian `L/K` is the inverse of the arithmetic Artin symbol of the class of `a`. -/
theorem restrictNormalHom_eq_inv_ideleClassArtinMap [IsAbelianGalois K L]
    (ι : L →ₐ[K] SeparableClosure K) (a : (FiniteAdeleRing (𝓞 K) K)ˣ)
    {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = finiteIdeleArtinMap K a) :
    ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g) =
      (ideleClassArtinMap K L (IdeleGroup.ofFiniteIdele (𝓞 K) K a : IdeleClassGroup (𝓞 K) K))⁻¹ := by
  have hg' : ((g⁻¹ : Field.absoluteGaloisGroup K) : Field.absoluteGaloisGroupAbelianization K) =
      absoluteGlobalArtinMap K (IdeleGroup.ofFiniteIdele (𝓞 K) K a : IdeleClassGroup (𝓞 K) K) := by
    rw [QuotientGroup.mk_inv, hg, finiteIdeleArtinMap_apply, inv_inv]
  rw [ideleClassArtinMap_eq_of_mk_eq_absoluteGlobalArtinMap K L ι hg', map_inv, map_inv, inv_inv]

/-- **The ray class of a Frobenius idele.** Let `g` represent `finiteIdeleArtinMap K a`, and let its
restriction to a finite abelian `L/K` with injective ray-class Artin map at `𝔪` (the ray class
field) be the arithmetic Frobenius at a prime `Q` above a prime `I` prime to `𝔪`, unramified.
Then the ray class of `a` is the inverse of the class of `I`. -/
theorem rayClassQuotient_eq_inv_idealClass [IsAbelianGalois K L] {𝔪 : Modulus K}
    (h : IsAdmissibleModulus K L 𝔪) (hinj : Function.Injective (rayClassArtinMap 𝔪 h))
    (ι : L →ₐ[K] SeparableClosure K) (a : (FiniteAdeleRing (𝓞 K) K)ˣ)
    {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = finiteIdeleArtinMap K a)
    (I : integralIdealsPrimeTo 𝔪) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (I : Ideal (𝓞 K))] [Algebra.IsUnramifiedAt (𝓞 K) Q]
    (hfr : IsArithFrobAt (𝓞 K) (ι.restrictNormalHom (absoluteGaloisGroupRestrictEquiv K g)) Q) :
    rayClassQuotient 𝔪 (IdeleGroup.ofFiniteIdele (𝓞 K) K a : IdeleClassGroup (𝓞 K) K) =
      (idealClass 𝔪 I)⁻¹ := by
  let _ : FaithfulSMul (L ≃ₐ[K] L) (𝓞 L) := IsGaloisGroup.faithful (𝓞 K)
  have hQ : Q.primeCompl ≤ (𝓞 L)⁰ := fun x hx ↦
    mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hx (h0 ▸ Q.zero_mem)
  have heq := IsArithFrobAt.eq_of_isUnramifiedAt hQ hfr
    (isArithFrobAt_rayClassArtinMap_idealClass h I Q)
  rw [restrictNormalHom_eq_inv_ideleClassArtinMap ι a hg, ← rayClassArtinMap_rayClassQuotient h,
    ← map_inv] at heq
  rw [← hinj heq, inv_inv]

/-- **The idele-level form.** If the ray class of `[a]` is the inverse of the class of a prime `v`
prime to `𝔪`, then `[a]` times the class of a uniformizer at `v` lies in the ray subgroup: it is
the class of an idele congruent to one modulo `𝔪`. -/
theorem mul_ofAdicCompletion_mem_raySubgroup {𝔪 : Modulus K} (c : IdeleClassGroup (𝓞 K) K)
    {v : HeightOneSpectrum (𝓞 K)} {π : (v.adicCompletion K)ˣ}
    (hπ : IsUniformizer (v.adicCompletion K) π) (I : idealsPrimeTo 𝔪)
    (hI : ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
      (v.asIdeal : FractionalIdeal (𝓞 K)⁰ K))
    (hc : rayClassQuotient 𝔪 c = (rayClassMk 𝔪 I)⁻¹) :
    c * IdeleClassGroup.ofAdicCompletion (𝓞 K) K v π ∈ raySubgroup 𝔪 := by
  rw [← ker_rayClassQuotient, MonoidHom.mem_ker, map_mul, hc,
    rayClassQuotient_ofAdicCompletion_of_isUniformizer hπ I hI, inv_mul_cancel]

end VasiuICM.TauCetiBridge.RayClass
