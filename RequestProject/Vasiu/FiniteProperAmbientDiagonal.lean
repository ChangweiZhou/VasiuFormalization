import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Data.Fintype.Option

/-! A finite proper ambient with literal coordinate projections and a
common-source diagonal, constructed by actual iterated fiber products.
No projective embedding, compactification, or group law is assumed. -/
noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable {S T : Scheme.{u}} (t : T ⟶ S)

private abbrev FiniteProperAmbientStatement (ι : Type v) : Prop :=
  ∀ (Z : ι → Scheme.{u}) (q : ∀ i, Z i ⟶ S) (a : ∀ i, T ⟶ Z i),
    (∀ i, IsProper (q i)) → (∀ i, a i ≫ q i = t) →
    ∃ (P : Scheme.{u}) (p : P ⟶ S) (d : T ⟶ P), IsProper p ∧ d ≫ p = t ∧
      ∀ i, ∃ ρ : P ⟶ Z i, ρ ≫ q i = p ∧ d ≫ ρ = a i

private theorem finiteProperAmbientStatement (ι : Type v) [Finite ι] :
    FiniteProperAmbientStatement t ι := by
  apply Finite.induction_empty_option (P := FiniteProperAmbientStatement t) ?_ ?_ ?_ ι
  · intro α β e ih Z q a hq ha
    obtain ⟨P,p,d,hp,hd,hρ⟩ := ih (fun i => Z (e i)) (fun i => q (e i))
      (fun i => a (e i)) (fun i => hq (e i)) (fun i => ha (e i))
    refine ⟨P,p,d,hp,hd,?_⟩
    intro i
    obtain ⟨k,rfl⟩ := e.surjective i
    exact hρ k
  · intro Z q a hq ha
    refine ⟨S,𝟙 S,t,inferInstance,by simp,?_⟩
    intro i
    exact PEmpty.elim i
  · intro α hα ih Z q a hq ha
    obtain ⟨P,p,d,hp,hd,hρ⟩ := ih (fun i => Z (some i)) (fun i => q (some i))
      (fun i => a (some i)) (fun i => hq (some i)) (fun i => ha (some i))
    letI : IsProper p := hp
    letI : IsProper (q none) := hq none
    let d' : T ⟶ pullback p (q none) := pullback.lift d (a none) (hd.trans (ha none).symm)
    refine ⟨pullback p (q none),pullback.fst p (q none) ≫ p,d',inferInstance,?_,?_⟩
    · simpa [d',Category.assoc] using! hd
    · intro i
      cases i with
      | none =>
        exact ⟨pullback.snd p (q none),(pullback.condition).symm,by simp [d']⟩
      | some i =>
        obtain ⟨ρ,hρq,hdρ⟩ := hρ i
        refine ⟨pullback.fst p (q none) ≫ ρ,?_,?_⟩
        · simpa only [Category.assoc,hρq]
        · simpa [d',Category.assoc] using! hdρ

/-- The finite proper ambient is an actual iterated fiber product. These
are genuine scheme morphisms with exact structural and diagonal readbacks. -/
theorem exists_finite_proper_ambient_diagonal {ι : Type v} [Finite ι]
    (Z : ι → Scheme.{u}) (q : ∀ i, Z i ⟶ S) (a : ∀ i, T ⟶ Z i)
    (hq : ∀ i, IsProper (q i)) (ha : ∀ i, a i ≫ q i = t) :
    ∃ (P : Scheme.{u}) (p : P ⟶ S) (d : T ⟶ P) (ρ : ∀ i, P ⟶ Z i),
      IsProper p ∧ d ≫ p = t ∧ ∀ i, ρ i ≫ q i = p ∧ d ≫ ρ i = a i := by
  classical
  obtain ⟨P,p,d,hp,hd,hρ⟩ := finiteProperAmbientStatement t ι Z q a hq ha
  choose ρ hρq hdρ using hρ
  exact ⟨P,p,d,ρ,hp,hd,fun i => ⟨hρq i,hdρ i⟩⟩

end VasiuICM
#print axioms VasiuICM.exists_finite_proper_ambient_diagonal
