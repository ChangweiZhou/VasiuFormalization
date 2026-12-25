import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree
import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
import TauCeti.NumberTheory.ClassFieldTheory.Global.Reciprocity
import TauCeti.Geometry.Shimura.ShimuraData.SpecialPair

/-! # Bridge to TauCeti

Only the files `RequestProject/Bridge/TauCeti*.lean` import `TauCeti` (TauCetiProject/TauCeti at its
tag `v4.37.0`, commit `8da081f38942c3b2b4930ac863f772106d6ef9d8`, built on the same Mathlib). They
import single files, never the whole library; see `docs/TAUCETI_DEPENDENCY.md`. This file is the
check that the inputs of roadmap steps 2–4 are present with standard axioms.

What it makes available for the roadmap `docs/VASIU_ROADMAP_20261225.md`:

* step 2: the naive full level three moduli problem over an arbitrary base is represented by the
  universal level-three normal form
  (`TauCeti.AlgebraicGeometry.ModuliProblem.gammaNaiveThreeRepresentableBy`), and `[Γ₁(N)]` for
  `4 ≤ N` (`ModuliProblem.gammaOneRepresentableBy`);
* step 3: pure Shimura data with the axioms SV1–SV3 and special pairs
  (`TauCeti.Shimura.PureDatum`, `PureDatum.SpecialPair`);
* step 4: the global Artin map (`TauCeti.ClassFieldTheory.ideleClassArtinMap_surjective`).

The comparison with this project's own level-three scheme is in `Bridge/TauCetiLevelThree*.lean`.
-/

universe u

namespace VasiuICM.TauCetiBridge

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

/-- **The universal property of level three, for arbitrary families** over an arbitrary base `B`:
the naive full level three problem on elliptic curves over `B`-schemes is representable, by the
universal level-three normal form. Restated from TauCeti as a check that the import is usable. -/
theorem gammaNaiveThree_representableBy (B : Scheme.{u}) :
    Nonempty ((ModuliProblem.gammaNaive B 3).RepresentableBy (EllObj.universalLevelThree B)) :=
  ⟨ModuliProblem.gammaNaiveThreeRepresentableBy B⟩

end VasiuICM.TauCetiBridge
#print axioms VasiuICM.TauCetiBridge.gammaNaiveThree_representableBy
#print axioms TauCeti.AlgebraicGeometry.ModuliProblem.gammaOneRepresentableBy
#print axioms TauCeti.ClassFieldTheory.ideleClassArtinMap_surjective
#print axioms TauCeti.Shimura.PureDatum.SpecialPair
