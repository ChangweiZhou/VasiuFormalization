import RequestProject.Conditional.SeparatedHodgeTensorData
import RequestProject.Concrete.ReductiveGroupScheme

/-!
# Open steps isolated by the recovery-versus-invariance probe

This module records, as **precise but unproved** `Prop`-valued definitions, the
three inputs that the probe of
`docs/reports/RECOVERY_VS_INVARIANCE_PROBE.md` identified as standing between
what this repository proves and the stabilizer-*recovery* equality
(stabilizer of the tensor family **equals** the target), as opposed to
stabilizer-*invariance* (the target is merely **contained** in the stabilizer).

Nothing here is proved, nothing here is used by any endpoint, and none of these
is a claim that `PC` fails to supply the input.  On the contrary: items 1 and 2
are exactly the inputs `PC` §5.1.2 (Step 1) does supply and this formalization
has not formalized; item 3 is the join between the represented AE.3 layer and
the abstract tensor scaffold.

## Source

`sources/Va3_src/Va3_2003.tex` (`PC` = *Integral Canonical Models of Shimura
Varieties of Preabelian Type*):

* §5.1.2 Step 1: "The subgroup of `GSp(W,ψ)` fixing `(v_α)_{α∈𝒥₀}` might not be
  `G`.  Let `(v_α)_{α∈𝒥}`, with `𝒥 ⊃ 𝒥₀`, be an enlarged family of tensors such
  that `G` is the subgroup of `GSp(W,ψ)` fixing them.  If `𝒥 ∖ 𝒥₀` is finite (we
  can assume this, cf. [De3, 3.1], but it is irrelevant for what follows), then
  the family of tensors `(v_α)_{α∈𝒥}` is essentially finite."
* §4.3.4/(4.3.5): the definition of an `O`-well positioned family, which is
  about reductivity of Zariski closures and contains **no** stabilizer-equality
  clause.

## Main declarations

* `VasiuICM.OpenRecovery.deligne_tensor_stabilizer_recovery`
* `VasiuICM.OpenRecovery.lie_recovery_of_group_recovery`
* `VasiuICM.OpenRecovery.wellPositioned_representedForm`
-/

universe u v uK uH uM uI

namespace VasiuICM.OpenRecovery

open VasiuICM

/-- **Open (`PC` §5.1.2 Step 1, citing Deligne [De3, 3.1]): enlargement to a
family whose stabilizer is exactly the group.**

`PC` does not claim that the *admissible* (well positioned) family `(v_α)_{α∈𝒥₀}`
has `G` as its stabilizer — it says the opposite, and enlarges the family.  The
enlargement is the char-0 fact that a reductive subgroup of `GL(W)` is the exact
stabilizer of a finite family of tensors.  This repository does not formalize
it; it is recorded here as the input the source supplies and we do not.

Modeled abstractly: `IsReductiveSubgroup` selects the groups in question,
`Stabilizer` sends a family of tensors to the subgroup fixing it, and the open
statement is the existence, for each such group, of a finite family recovering
it exactly. -/
def deligne_tensor_stabilizer_recovery {Grp Tensor : Type*}
    (IsReductiveSubgroup : Grp → Prop) (Stabilizer : Set Tensor → Grp) : Prop :=
  ∀ G : Grp, IsReductiveSubgroup G →
    ∃ S : Set Tensor, S.Finite ∧ Stabilizer S = G

/-- **Open: from group-level recovery to Lie-level recovery.**

`PC`'s enlarged family recovers `G` as a *group* stabilizer.  Every recovery
equality in this repository is instead an equality of **infinitesimal**
stabilizers (`MixedTensorFamily.infinitesimalStabilizerLie`), which is what
`SeparatedHodgeTensorData.locusNoExtraInfinitesimalSymmetries` asserts.  In
characteristic zero the passage from the group statement to the Lie statement is
standard (apply `Lie` to the equality of smooth group schemes), but neither the
group-level notion nor the differentiation step exists in this tree, so the
implication is stated with the group-level equality as an abstract hypothesis
`GroupLevelStabilizerEq`.

Discharging this item, together with
`deligne_tensor_stabilizer_recovery`, is exactly what would turn
`locusNoExtraInfinitesimalSymmetries` from a supplied field into a derived
theorem. -/
def lie_recovery_of_group_recovery
    {k : Type uK} {H : Type uH} {M : Type uM}
    [Field k] [LieRing H] [LieAlgebra k H] [AddCommGroup M] [Module k M]
    (A : AmbientLieRepresentation k H M)
    {ι : Type uI} [Fintype ι] (T : MixedTensorFamily k M ι)
    (target : LieSubalgebra k H) (GroupLevelStabilizerEq : Prop) : Prop :=
  GroupLevelStabilizerEq → T.infinitesimalStabilizerLie A ≤ target

/-- **Open (`PC` §4.3.4/(4.3.5)): the represented form of "well positioned".**

`Tensors.AdmissibleAtP` carries `IntegrallyReductiveOverZp` as an abstract
`Prop`.  Its intended meaning is condition (4.3.5): *for every faithfully flat
integral (resp. reduced) `ℤ_(p)`-algebra `R` and every free `R`-module `M`
enveloping the family, the Zariski closure of `H_{R[1/p]}` in `GSp(M,ψ)` is a
reductive `R`-group scheme.*  The represented layer of `Concrete/` and
`Conditional/` produces reductive-closure conclusions about actual
`AffineGroupHopf` objects, but for particular bases, not with this universal
quantification, and the two are not joined.

Modeled with the actual predicate: `Datum` indexes the pairs `(R, M)` of
(4.3.5), `base d` is the ring `R`, `closure d` the actual represented Zariski
closure over it, and `IsEnvelopingDatum` the enveloping condition; the open
statement is reductivity of every such closure, in the sense of the actual
definition `VasiuICM.AffineGroupHopf.IsReductive`. -/
def wellPositioned_representedForm {Datum : Type*} (base : Datum → Type u)
    [∀ d, CommRing (base d)]
    (closure : (d : Datum) → AffineGroupHopf.{u, v} (base d))
    (IsEnvelopingDatum : Datum → Prop) : Prop :=
  ∀ d : Datum, IsEnvelopingDatum d → AffineGroupHopf.IsReductive (closure d)

end VasiuICM.OpenRecovery
