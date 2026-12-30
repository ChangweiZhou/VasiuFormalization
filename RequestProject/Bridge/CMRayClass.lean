import RequestProject.Bridge.TauCetiArtin
import TauCeti.NumberTheory.ClassFieldTheory.Global.AdmissibleModulus.Reciprocity

/-!
# The geometric Artin map restricted to an abelian extension

TauCeti's `finiteIdeleArtinMap K a` is the inverse of the absolute global Artin symbol of the idele
class of `a` (geometric normalisation), while `ideleClassArtinMap K L` and the ray-class Artin map
are arithmetic. So an element `g` of `G_K` representing `finiteIdeleArtinMap K a` restricts on a
finite abelian `L/K` to the inverse of the arithmetic Artin symbol of `[a]`. This is the sign
bookkeeping of CM-4e.
-/

set_option backward.isDefEq.respectTransparency true

open IsDedekindDomain NumberField TauCeti TauCeti.ClassFieldTheory

namespace VasiuICM.TauCetiBridge.RayClass

variable {K : Type} [Field K] [NumberField K] {L : Type*} [Field L] [NumberField L] [Algebra K L]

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

end VasiuICM.TauCetiBridge.RayClass
