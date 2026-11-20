import RequestProject.External.FLT.Artin.IdelicArtinReciprocity
import RequestProject.Vasiu.ModularCurveCMGaussianArithmetic

/-!
# Admissible moduli for abelian extensions of the actual CM field

Va3 §2.7 composes the reflex norm of the standard modular CM pair with the
(inverse of the) Artin reciprocity map of the reflex field. For the standard
modular pair the reflex field is the CM field `K = ℚ(i)` of
`CMCocharacterDescent`, and the reciprocity input needed by
`ModularCurveCMReciprocity` / `ModularCurveCMReflexNormQuotient` is, for every
finite abelian extension `F/K`, the idelic Artin map
`𝔸_K^× → Gal(F/K)`: surjective, with kernel `K^× · N_{F/K}(𝔸_F^×)`, sending a
uniformiser at an unramified prime to the arithmetic Frobenius
(the geometric convention of Va3 §2.7 is its inverse, see
`RequestProject/External/FLT/GeometricArtinAdapter.lean`).

The FLT donor proves exactly this
(`NumberField.exists_idelicArtinMap_ker_eq_and_surjective_and_eq_finprod_artinFrob_of_isAdmissibleModulusOfDegree_finrank`)
under an admissible-modulus hypothesis. Its port to Lean 4.28 is in progress in
`RequestProject/External/FLT/Artin` (status recorded there); the reciprocity
theorem itself is **not** available yet and nothing here asserts it.

This module records the part that is already proved on 4.28: the admissibility
hypothesis of the donor theorem is always satisfiable for abelian (indeed for
all Galois) extensions of the actual CM field `K`.  The comparison of the
donor's ideles `(AdeleRing (𝓞 K) K)ˣ` with the source `(K ⊗[ℚ] 𝔸_f)ˣ` of the
reflex norm is the separate finite-adelic comparison begun in
`ModularCurveCMFiniteAdeleComparison`.
-/

namespace VasiuICM.CMArtinAdmissibleModulus

open CMCocharacterDescent NumberField

/-- For every finite Galois (in particular every finite abelian) extension `F` of the actual CM
field `K = ℚ(i)`, there is an ideal of `𝓞 K` that is an admissible modulus of degree `[F : K]`
in the sense of the FLT donor's idelic Artin reciprocity theorem. -/
theorem exists_isAdmissibleModulusOfDegree_finrank (F : Type*) [Field F] [NumberField F]
    [Algebra K F] [IsGalois K F] :
    ∃ 𝔣 : Ideal (𝓞 K),
      NumberField.NormIndex.IsAdmissibleModulusOfDegree K F (Module.finrank K F) 𝔣 :=
  VasiuFLT.ArtinReciprocity.exists_isAdmissibleModulusOfDegree K F _

end VasiuICM.CMArtinAdmissibleModulus
