import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Extension
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Bridge to TauCeti: the Artin map on `(𝔸_f ⊗ E)ˣ`

For a number field `E`, the global Artin map on finite ideles in the **geometric** normalisation
(uniformizers go to geometric Frobenius elements), which is the map `art_E` of Milne, *Introduction
to Shimura varieties*, (59), read on `(𝔸_f ⊗_ℚ E)ˣ`. It is TauCeti's
`TauCeti.ClassFieldTheory.finiteIdeleArtinMap`.
-/

noncomputable section

open TensorProduct IsDedekindDomain NumberField

namespace VasiuICM.TauCetiBridge

variable (E : Type) [Field E] [NumberField E]

/-- The `ℚ`-algebra structure on `𝔸_{E,f}` through `E`. -/
noncomputable instance instAlgebraRatFiniteAdeleRing : Algebra ℚ (FiniteAdeleRing (𝓞 E) E) :=
  Algebra.compHom _ (algebraMap ℚ E)

instance : IsScalarTower ℚ E (FiniteAdeleRing (𝓞 E) E) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The comparison map `𝔸_f ⊗ E → 𝔸_{E,f}`, `a ⊗ x ↦ a·x`. -/
def finiteAdeleTensorHom : FiniteAdeleRing ℤ ℚ ⊗[ℚ] E →ₐ[ℚ] FiniteAdeleRing (𝓞 E) E :=
  Algebra.TensorProduct.lift
    { finiteAdeleExtension ℤ ℚ (𝓞 E) E with
      commutes' := fun q => by
        change finiteAdeleExtension ℤ ℚ (𝓞 E) E (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) = _
        rw [finiteAdeleExtension_algebraMap]
        exact (IsScalarTower.algebraMap_apply ℚ E (FiniteAdeleRing (𝓞 E) E) q).symm }
    (IsScalarTower.toAlgHom ℚ E (FiniteAdeleRing (𝓞 E) E))
    (fun _ _ => Commute.all _ _)

/-- The global Artin map of `E` on `(𝔸_f ⊗ E)ˣ`, geometric normalisation. -/
def finiteArtinMap :
    (FiniteAdeleRing ℤ ℚ ⊗[ℚ] E)ˣ →* Field.absoluteGaloisGroupAbelianization E :=
  (TauCeti.ClassFieldTheory.finiteIdeleArtinMap E).comp
    (Units.map (finiteAdeleTensorHom E).toRingHom.toMonoidHom)

end VasiuICM.TauCetiBridge
#print axioms VasiuICM.TauCetiBridge.finiteArtinMap
