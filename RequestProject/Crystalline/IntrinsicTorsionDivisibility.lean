import RequestProject.Crystalline.TorsionScheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-! # The actual inclusion of lower intrinsic torsion

Divisibility of the multipliers gives a canonical closed immersion between
the literal kernels. Over an étale upper kernel this inclusion is also open.
These are the subobjects used when forgetting an actual full level.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.MonObj

namespace VasiuICM.CommGroupSchemeOver

variable {S : Scheme.{u}} (G : CommGroupSchemeOver S)

@[reassoc (attr := simp)] theorem one_comp_mulByN (n : ℕ) :
    G.one ≫ G.mulByN n = G.one := by
  exact congrArg (fun q => q.left) (IsMonHom.one_hom (G.mulByNOver n))

/-- The canonical inclusion of the actual kernels when `m` divides `n`. -/
def torsionInclusionOfDvd {m n : ℕ} (hmn : m ∣ n) :
    (G.torsion m).carrier ⟶ (G.torsion n).carrier :=
  pullback.lift (G.torsionIncl m) (G.torsionStruct m) (by
    obtain ⟨d, rfl⟩ := hmn
    rw [G.mulByN_mul, ← Category.assoc, G.torsionIncl_comp_mulByN,
      Category.assoc, G.one_comp_mulByN])

@[reassoc (attr := simp)] theorem torsionInclusionOfDvd_incl {m n : ℕ}
    (hmn : m ∣ n) :
    G.torsionInclusionOfDvd hmn ≫ G.torsionIncl n = G.torsionIncl m :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem torsionInclusionOfDvd_over {m n : ℕ}
    (hmn : m ∣ n) :
    G.torsionInclusionOfDvd hmn ≫ (G.torsion n).hom = (G.torsion m).hom :=
  pullback.lift_snd _ _ _

instance torsionInclusionOfDvd_isClosedImmersion [IsSeparated G.hom]
    {m n : ℕ} (hmn : m ∣ n) : IsClosedImmersion (G.torsionInclusionOfDvd hmn) := by
  haveI : IsClosedImmersion (G.torsionInclusionOfDvd hmn ≫ G.torsionIncl n) := by
    rw [G.torsionInclusionOfDvd_incl]
    infer_instance
  exact IsClosedImmersion.of_comp _ (G.torsionIncl n)

instance torsionInclusionOfDvd_isOpenImmersion [IsSeparated G.hom]
    {m n : ℕ} (hmn : m ∣ n) [Etale (G.torsion m).hom]
    [Etale (G.torsion n).hom] : IsOpenImmersion (G.torsionInclusionOfDvd hmn) := by
  haveI : Etale (G.torsionInclusionOfDvd hmn ≫ (G.torsion n).hom) := by
    rw [G.torsionInclusionOfDvd_over]
    infer_instance
  haveI : Etale (G.torsionInclusionOfDvd hmn) :=
    Etale.of_comp _ (G.torsion n).hom
  exact IsOpenImmersion.of_flat_of_mono _

end VasiuICM.CommGroupSchemeOver
