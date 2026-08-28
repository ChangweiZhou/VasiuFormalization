import RequestProject.Crystalline.MessingDieudonneCarrier

/-!
# The reconciliation target: Hom–Witt candidate versus `D_Messing`

Informal source references.

* Vasiu, `Va3_src/Va3_2003.tex`, §5.2.2: the crystal is the dual of the Lie
  algebra of the universal vector extension.
* W. Messing, *The crystals associated to Barsotti–Tate groups*, LNM 264,
  Ch. IV: for a `BT₁` group `G₁` over a perfect field `k` of characteristic `p`,
  the classical (contravariant) Dieudonné module of `G₁` is
  `Lie(E(G₁))^∨`, a `k`-vector space of dimension `log_p |G₁|`; and for a
  `p`-divisible group `G` the Dieudonné module `D(G)` over `W(k)` satisfies
  `D(G)/pD(G) ≅ D(G[p])`.

This file states — and does **not** prove or assume — the single reconciliation
statement between the two carriers this project now has:

* the quarantined `Hom`-into-Witt candidate
  `Va3.Dieudonne.perfectFieldHomWittCandidateModule`, a `W(k)`-module with `F`
  and `V`, whose identification with the classical Dieudonné module is *not*
  established (see `DIEUDONNE_SOURCE_FIDELITY_AUDIT.md`); and
* the source-facing carrier `Va3.Dieudonne.Messing.dMessing`, actually
  constructed as `Lie(E)^∨` for an actual **Messing** (fppf-exact, locally free
  kernel) universal vector extension `E`, in
  `RequestProject/Crystalline/MessingDieudonneCarrier.lean` (rounds M-CRYS
  5C/5D).

Classical theory does assert a comparison of this shape: the mod-`p` reduction
of the Dieudonné module of `G` is the dual Lie algebra of the universal vector
extension of `G[p]`.  The statement below is therefore *not* vacuous and *not*
a fantasy; it is the theorem which, if proved, would certify the Hom–Witt
candidate as Vasiu's object.  It is deliberately left unproved: proving it
requires Messing's theory, which is not formalised here.

Nothing in the project consumes this proposition as a hypothesis.
-/

universe u

open CategoryTheory AlgebraicGeometry VasiuICM Va3.Lie

noncomputable section

namespace Va3
namespace Dieudonne
namespace Messing

variable (p : ℕ) [hp : Fact p.Prime]
variable (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

local notation "𝕎" => WittVector p

/-- **The reconciliation statement (stated only).**

Let `G` be an actual `p`-divisible group over `Spec k`, let `M = D_cand(G)` be
the `Hom`-into-Witt candidate `W(k)`-module of
`RequestProject/Crystalline/HomWittCandidatePerfectField.lean`, and let `X` be an
actual **Messing** universal vector extension of the level-one group
`G[p] = G.stage 1`: fppf-exact, with a finite locally free vector group as
kernel (`VasiuICM.IsVectorGroupLocally`).  The carrier uses the intrinsic
`Va3.Lie.LieTangent`, so no affineness of the total space is required.  The
statement asserts that the mod-`p` reduction

```text
M / p M
```

of the candidate is isomorphic, semilinearly along the canonical surjection
`W(k) ↠ k`, to the source-facing carrier

```text
D_Messing(X) = Lie(X.E)^∨
```

of Va3 §5.2.2.  This is the shape of the comparison provided by classical
theory (Messing, LNM 264, Ch. IV); it is **not** proved here and **not**
assumed anywhere. -/
def HomWittCandidateComparesToDMessing
    (Co : HomWittCoefficients (specOfField k) (𝕎 k) (WittBase.sigma p k) p)
    (G : PDivisibleGroup (specOfField k) p)
    (X : MessingVectorExtension (G.stage 1))
    (_hX : IsUniversalMessingVectorExtension X) : Prop :=
  letI : Module k (dMessing X) :=
    inferInstanceAs (Module ((CommRingCat.of k : CommRingCat.{u}) : Type u) (dMessing X))
  ∃ proj : 𝕎 k →+* k, Function.Surjective proj ∧ proj (p : 𝕎 k) = 0 ∧
    ∃ e : ((perfectFieldHomWittCandidateModule p k Co G).carrier ⧸
        LinearMap.range ((p : 𝕎 k) •
          (LinearMap.id : (perfectFieldHomWittCandidateModule p k Co G).carrier →ₗ[𝕎 k]
            (perfectFieldHomWittCandidateModule p k Co G).carrier)))
        ≃+ dMessing X,
      ∀ (a : 𝕎 k) (m), e (a • m) = proj a • e m

end Messing
end Dieudonne
end Va3
