import RequestProject.Vasiu.StandardModularVa3BaseChangeCompatibility
import RequestProject.Vasiu.StandardModularToricTargetPrimeToPLevel

/-!
# The finite-adelic component action on the actual toric target

Informal source references.

* `Va3_src/Va3_2003.tex`, §3.2.7(3): the *toric-part replacement*.  The target
  Shimura pair is `(G₁ × 𝔾ₘ, X₁ × {pt})`, and the toric factor contributes to
  `Sh_{H₂}(G₂,X₂)` exactly the idele class set `ℚ^× \ 𝔸_f^× / H₂^{tor}`, one
  copy of the Hodge cover for each class.
* `Va3_src/Va3_2003.tex`, Lemma 3.3.2, as used inside Lemma 6.2.3: the
  finite-adelic group acts transitively on the set of connected components of
  the generic Shimura variety.
* `Va3_src/Va3_2003.tex`, Lemma 6.2.3: `𝒽` is the subgroup of `G₂(𝔸_f^p)`
  preserving the chosen connected component `C`, and `𝒽₀ ⊆ 𝒽` is a compact
  open subgroup contained in the kernel of `G₂(𝔸_f^p) → G(𝔸_f^p)`.

## What this module constructs

The actual toric-target generic Shimura variety of this development is the
actual coproduct `∐_{c ∈ ℚ^× \ 𝔸_f^× / H^{tor}} Y`, `Y` the fine level-three
modular scheme (`StandardModularExactGenericObjects.targetGenericObject`).  Its
connected components are therefore indexed by the toric class set, and the
finite-adelic toric group `𝔾ₘ(𝔸_f)` — the toric factor of `G₂(𝔸_f)`, the factor
on which the determinant/Weil-pairing invariant of a component lives — acts on
them by **right translation on the class set**.  That is the component action
formalized here:

* `adelicEquivalent_translate`, `translateHom` — right translation by a
  finite-adelic point descends to the adelic double quotient of a *commutative*
  point group, and is an actual group homomorphism into the permutations of the
  class set.  (For a noncommutative group right translation only maps the
  quotient at one level to the quotient at the conjugate level, which is
  `adelicDoubleQuotientRightTranslate`; commutativity of the toric factor is
  what turns this into an action.)
* `sigmaPermAction` — a permutation of the index set of an actual coproduct of
  schemes over a base is an actual automorphism of that coproduct over the
  base, functorially.
* `toricComponentAction` — the resulting actual Hecke action of `𝔾ₘ(𝔸_f)` on
  the actual toric-target generic Shimura variety.
* `translateHom_surjective_onto_classes` — the class-set translation action is
  **transitive** on the class set: this is Va3 Lemma 3.3.2 at the toric target,
  and it is a theorem about the double quotient, not an assumption.
* `toricComponentAction_eq_one` — at the exact production level the action is
  nevertheless the identity, because the toric class set is a singleton
  (`toricClassSet_subsingleton`, i.e. `ℚ^× \ 𝔸_f^× / H^{tor} = {1}`).  This is
  a *theorem about the actual objects*, not a definitional choice: the ambient
  group and the action are the actual ones, and the arithmetic of the exact
  production level is what collapses the component set to a point.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 800000
set_option maxHeartbeats 1600000

namespace VasiuICM
namespace StandardModularVa3ComponentAction

open CategoryTheory AlgebraicGeometry Limits
open AffineGroupHopf
open StandardModularExactGenericObjects

/-! ## 1. Right translation on the adelic double quotient of a commutative
group -/

section Translate

variable {G : AffineGroupHopf.{0, 0} ℚ} (Dom : RationalHodgeDomain G)
  (Hlev : FiniteAdelicLevel G)
  (hcomm : ∀ x y : G.Points RationalFiniteAdeleRing, x * y = y * x)

include hcomm in
/-- **Right translation preserves the adelic double-coset relation** when the
finite-adelic point group is commutative.  For a general group the translate of
a class lies in the quotient at the conjugate level
(`adelicEquivalent_rightTranslate`); here the conjugate level is the level
itself. -/
theorem adelicEquivalent_translate (g : G.Points RationalFiniteAdeleRing)
    {a b : Dom.carrier × G.Points RationalFiniteAdeleRing}
    (hab : adelicEquivalent G Dom Hlev a b) :
    adelicEquivalent G Dom Hlev (a.1, a.2 * g) (b.1, b.2 * g) := by
  obtain ⟨q, h, hD, hA⟩ := hab
  refine ⟨q, h, hD, ?_⟩
  show b.2 * g = rationalPointToFiniteAdele G q * (a.2 * g) * h.1
  rw [hA]
  calc rationalPointToFiniteAdele G q * a.2 * h.1 * g
      = rationalPointToFiniteAdele G q * a.2 * (h.1 * g) := mul_assoc _ _ _
    _ = rationalPointToFiniteAdele G q * a.2 * (g * h.1) := by rw [hcomm (h.1) g]
    _ = rationalPointToFiniteAdele G q * (a.2 * g) * h.1 := by
          rw [← mul_assoc, mul_assoc (rationalPointToFiniteAdele G q)]

/-- Right translation by a finite-adelic point, as a map of the actual adelic
double quotient to itself. -/
def translateFun (g : G.Points RationalFiniteAdeleRing) :
    AdelicDoubleQuotient G Dom Hlev → AdelicDoubleQuotient G Dom Hlev :=
  Quotient.map (fun a => (a.1, a.2 * g))
    (fun _ _ hab => adelicEquivalent_translate Dom Hlev hcomm g hab)

@[simp] theorem translateFun_mk (g : G.Points RationalFiniteAdeleRing)
    (a : Dom.carrier × G.Points RationalFiniteAdeleRing) :
    translateFun Dom Hlev hcomm g (Quotient.mk _ a) =
      Quotient.mk _ (a.1, a.2 * g) := rfl

/-- Right translation by a finite-adelic point, as an actual permutation of the
actual class set. -/
def translate (g : G.Points RationalFiniteAdeleRing) :
    Equiv.Perm (AdelicDoubleQuotient G Dom Hlev) where
  toFun := translateFun Dom Hlev hcomm g
  invFun := translateFun Dom Hlev hcomm g⁻¹
  left_inv := by
    refine Quotient.ind ?_
    intro a
    simp [translateFun, mul_assoc]
  right_inv := by
    refine Quotient.ind ?_
    intro a
    simp [translateFun, mul_assoc]

@[simp] theorem translate_mk (g : G.Points RationalFiniteAdeleRing)
    (a : Dom.carrier × G.Points RationalFiniteAdeleRing) :
    translate Dom Hlev hcomm g (Quotient.mk _ a) =
      Quotient.mk _ (a.1, a.2 * g) := rfl

/-- **The actual translation action of the finite-adelic point group on the
actual adelic class set.** -/
def translateHom :
    G.Points RationalFiniteAdeleRing →* Equiv.Perm (AdelicDoubleQuotient G Dom Hlev) where
  toFun := translate Dom Hlev hcomm
  map_one' := by
    apply Equiv.ext
    refine Quotient.ind ?_
    intro a
    simp
  map_mul' g g' := by
    apply Equiv.ext
    refine Quotient.ind ?_
    intro a
    show Quotient.mk _ (a.1, a.2 * (g * g')) = Quotient.mk _ (a.1, a.2 * g' * g)
    rw [hcomm g g', ← mul_assoc]

/-- **Va3 Lemma 3.3.2 at the toric factor: the translation action is transitive
on the actual class set.**  For a one-point Hodge domain — which is exactly the
situation of Va3 §3.2.7(3), the `𝔾ₘ`-component of the target Deligne morphism
being trivial — every class is carried to every other by an actual
finite-adelic point, namely `a⁻¹b`. -/
theorem translateHom_transitive [Subsingleton Dom.carrier]
    (x y : AdelicDoubleQuotient G Dom Hlev) :
    ∃ g : G.Points RationalFiniteAdeleRing, translateHom Dom Hlev hcomm g x = y := by
  refine Quotient.inductionOn₂ x y ?_
  intro a b
  refine ⟨a.2⁻¹ * b.2, ?_⟩
  show Quotient.mk _ (a.1, a.2 * (a.2⁻¹ * b.2)) = Quotient.mk _ b
  have hpair : (a.1, a.2 * (a.2⁻¹ * b.2)) = b := by
    refine Prod.ext ?_ ?_
    · exact Subsingleton.elim _ _
    · simpa using! mul_inv_cancel_left a.2 b.2
  rw [hpair]

end Translate

/-! ## 2. Permutations of the index set of a coproduct of schemes -/

section SigmaPerm

variable {iota : Type} {X S : Scheme.{0}} (f : X ⟶ S)

/-- The endomorphism of `∐_{i ∈ ι} X` relabelling the summands by a permutation
of the index set. -/
def sigmaPermHom (e : Equiv.Perm iota) :
    (∐ fun _ : iota => X) ⟶ (∐ fun _ : iota => X) :=
  Sigma.desc fun i => Sigma.ι (fun _ : iota => X) (e i)

@[reassoc (attr := simp)]
theorem sigma_ι_sigmaPermHom (e : Equiv.Perm iota) (i : iota) :
    Sigma.ι (fun _ : iota => X) i ≫ sigmaPermHom (iota := iota) (X := X) e =
      Sigma.ι (fun _ : iota => X) (e i) := by
  simp [sigmaPermHom]

theorem sigmaPermHom_one :
    sigmaPermHom (iota := iota) (X := X) (1 : Equiv.Perm iota) = 𝟙 _ := by
  refine Sigma.hom_ext _ _ fun i => ?_
  simp

theorem sigmaPermHom_comp (e e' : Equiv.Perm iota) :
    sigmaPermHom (iota := iota) (X := X) e ≫ sigmaPermHom (iota := iota) (X := X) e' =
      sigmaPermHom (iota := iota) (X := X) (e' * e) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  simp only [← Category.assoc, sigma_ι_sigmaPermHom]
  rfl

/-- The relabelling endomorphism is a morphism over the base, the structure
morphism of the coproduct being the codiagonal of a constant family. -/
@[reassoc]
theorem sigmaPermHom_over (e : Equiv.Perm iota) :
    sigmaPermHom (iota := iota) (X := X) e ≫ Sigma.desc (fun _ : iota => f) =
      Sigma.desc (fun _ : iota => f) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  simp only [← Category.assoc, sigma_ι_sigmaPermHom]
  simp

/-- **A permutation of the index set of a coproduct is an actual automorphism
of that coproduct over the base.** -/
def sigmaPermAut (e : Equiv.Perm iota) :
    FiniteLevel.AutOver (Sigma.desc fun _ : iota => f) :=
  Over.isoMk
    { hom := sigmaPermHom (iota := iota) (X := X) e
      inv := sigmaPermHom (iota := iota) (X := X) e⁻¹
      hom_inv_id := by
        rw [sigmaPermHom_comp, inv_mul_cancel, sigmaPermHom_one]
        rfl
      inv_hom_id := by
        rw [sigmaPermHom_comp, mul_inv_cancel, sigmaPermHom_one]
        rfl }
    (sigmaPermHom_over f e)

@[simp] theorem sigmaPermAut_toHom (e : Equiv.Perm iota) :
    (sigmaPermAut f e).toHom = sigmaPermHom (iota := iota) (X := X) e := rfl

/-- **The actual action of the permutation group of the index set on the
coproduct, by automorphisms over the base.** -/
def sigmaPermAction :
    Equiv.Perm iota →* FiniteLevel.AutOver (Sigma.desc fun _ : iota => f) where
  toFun := sigmaPermAut f
  map_one' := by
    apply FiniteLevel.AutOver.toHom_injective
    simp [sigmaPermHom_one]
  map_mul' e e' := by
    apply FiniteLevel.AutOver.toHom_injective
    show sigmaPermHom (iota := iota) (X := X) (e * e') =
      sigmaPermHom (iota := iota) (X := X) e' ≫ sigmaPermHom (iota := iota) (X := X) e
    rw [sigmaPermHom_comp]

@[simp] theorem sigmaPermAction_apply (e : Equiv.Perm iota) :
    sigmaPermAction f e = sigmaPermAut f e := rfl

/-- If the index set is a subsingleton there is only one relabelling, so the
action is the identity. -/
theorem sigmaPermAction_eq_one [Subsingleton iota] (e : Equiv.Perm iota) :
    sigmaPermAction f e = 1 := by
  have he : e = 1 := Equiv.ext fun i => Subsingleton.elim _ _
  rw [he, map_one]

end SigmaPerm

/-! ## 3. The actual component action at the modular toric target -/

variable (p : ℕ) (hp : p.Prime)

/-- **The actual finite-adelic toric group `𝔾ₘ(𝔸_f)`**, the toric factor of the
target group `G₂ = GL₂ × 𝔾ₘ` of Va3 §3.2.7(3).  It is the factor of `G₂(𝔸_f)`
that moves the connected components of the target Shimura variety: the
components are indexed by the toric class set, on which this group acts by
translation. -/
abbrev ToricIdeleGroup : Type :=
  MultiplicativeFiniteAdeleGroup.Points RationalFiniteAdeleRing

/-- The actual translation action of `𝔾ₘ(𝔸_f)` on the actual toric class set
`ℚ^× \ 𝔸_f^× / H^{tor}`. -/
def toricClassAction : ToricIdeleGroup →* Equiv.Perm (ToricClassSet p hp) :=
  translateHom (toricPointDomain) (toricComponentLevel p hp)
    (StandardModularMultiplicativePoints.points_mul_comm)

/-- **Va3 Lemma 3.3.2 at the actual toric target**: the actual finite-adelic
toric group acts transitively on the actual toric class set, i.e. on the index
set of the connected components of the target generic Shimura variety. -/
theorem toricClassAction_transitive (x y : ToricClassSet p hp) :
    ∃ g : ToricIdeleGroup, toricClassAction p hp g x = y := by
  haveI : Subsingleton (toricPointDomain).carrier :=
    inferInstanceAs (Subsingleton PUnit)
  exact translateHom_transitive _ _ _ x y

/-- **The actual Hecke action of the finite-adelic toric group on the actual
toric-target generic Shimura variety.**

The target object is the actual coproduct of copies of the Hodge cover indexed
by the toric class set, and the group acts by relabelling those copies along
its translation action on the class set. -/
def toricComponentAction :
    ToricIdeleGroup →*
      FiniteLevel.AutOver (targetGenericObject p hp).structureMorphism :=
  (sigmaPermAction (iota := ToricClassSet p hp)
    (coverGenericObject p hp).structureMorphism).comp (toricClassAction p hp)

/-- **At the exact production level the component action is the identity.**

This is not a definitional choice: the group and the action are the actual
ones, and the reason the action is trivial is the arithmetic theorem
`ℚ^× \ 𝔸_f^× / H^{tor} = {1}` (`toricClassSet_subsingleton`) — the toric target
has exactly one connected component, so there is nothing for the actual
translation action to permute. -/
theorem toricComponentAction_eq_one (hp5 : 5 ≤ p) (g : ToricIdeleGroup) :
    toricComponentAction p hp g = 1 := by
  haveI := toricClassSet_subsingleton p hp hp5
  exact sigmaPermAction_eq_one _ _

end StandardModularVa3ComponentAction
end VasiuICM
