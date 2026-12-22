import RequestProject.Vasiu.StandardModularPGL2FppfSurjective
import RequestProject.Vasiu.StandardModularPGL2SplitReductive

/-!
# Torus-and-root generation for the standard integral PGL₂ quotient

The exact represented quotient `GL₂ → PGL₂` is fppf-surjective by its two
principal Laurent charts.  Its faithful flatness makes the coordinate map
injective.  That schematic dominance is used below to descend the standard
`GL₂` torus-and-root generation theorem to the represented integral `PGL₂`,
giving a genuine split reductive datum at the production index.
-/

namespace VasiuICM
namespace StandardModularIntegralPGL2Reductivity

open GL2AdjointBase

variable (p : ℕ) (hp : p.Prime)

local notation "O" => IntLocalizedAt p hp
local notation "GL2" => GeneralLinearCoordinate.affineGroup (Fin 2) O
local notation "PGL2" => GL2AdjointIntegralModel.integralPGL2 p hp
local notation "Q" => GL2AdjointIntegralModel.integralAdjointQuotient p hp

/-- Faithful flatness of the completed quotient charts gives schematic
dominance of the actual represented integral quotient. -/
theorem integralAdjointQuotient_injective_of_fppf (five_le_p : 5 ≤ p) :
    Function.Injective (Q : (PGL2).Coord → (GL2).Coord) :=
  (GL2AdjointIntegralModel.integralAdjointQuotient_isFppfSurjective
    p hp five_le_p).coord_injective

/-- A closed subgroup of the represented integral `PGL₂` containing its
split torus and opposite roots is all of `PGL₂`.  The final descent from its
pullback in `GL₂` uses schematic dominance supplied by the completed fppf
quotient theorem.  This is supporting closed-subgroup generation mathematics,
not genuine reductivity: the legacy weighted-root-generation predicates are
not used or concluded here. -/
theorem generated_by_torus_and_roots_of_fppf
    (five_le_p : 5 ≤ p)
    (H : (PGL2).ClosedSubgroup)
    (hTorus : ∀ a ∈ H.ideal.toIdeal,
      StandardModularPGL2SplitReductive.torusEmb p hp a = 0)
    (hUpper : ∀ a ∈ H.ideal.toIdeal,
      StandardModularPGL2SplitReductive.upperRoot p hp a = 0)
    (hLower : ∀ a ∈ H.ideal.toIdeal,
      StandardModularPGL2SplitReductive.lowerRoot p hp a = 0) :
    H.ideal.toIdeal = ⊥ := by
  let HPull : (GL2).ClosedSubgroup :=
    ⟨HopfIdeal.map Q H.ideal⟩
  have hPullIdeal : HPull.ideal.toIdeal = ⊥ := by
    apply GL2SplitReductive.generated_by_diagonal_and_roots HPull
    · intro b hb
      let f : (GL2).Coord →ₐ[O] (splitTorus O 2).Coord :=
        (GL2SplitReductive.diagonalTorus (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change GL2SplitReductive.diagonalTorus (R := O) (Q x) = 0
        calc
          GL2SplitReductive.diagonalTorus (R := O) (Q x) =
              StandardModularPGL2SplitReductive.ratioAlgHom p hp
                (StandardModularPGL2SplitReductive.torusEmb p hp x) :=
            AlgHom.congr_fun
              (StandardModularPGL2SplitReductive.diagonal_comp_quotient_eq_ratio_comp_torus
                p hp) x
          _ = 0 := by rw [hTorus x hx, map_zero]
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[O] Polynomial O :=
        (GL2SplitReductive.upperRoot (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change StandardModularPGL2SplitReductive.upperRoot p hp x = 0
        exact hUpper x hx
      exact RingHom.mem_ker.1 (hle hb)
    · intro b hb
      let f : (GL2).Coord →ₐ[O] Polynomial O :=
        (GL2SplitReductive.lowerRoot (R := O)).toSchemeHom
      show f b = 0
      have hle : HPull.ideal.toIdeal ≤ RingHom.ker f.toRingHom := by
        show Ideal.map _ _ ≤ _
        refine Ideal.map_le_iff_le_comap.2 (fun x hx => ?_)
        simp only [Ideal.mem_comap, RingHom.mem_ker]
        change StandardModularPGL2SplitReductive.lowerRoot p hp x = 0
        exact hLower x hx
      exact RingHom.mem_ker.1 (hle hb)
  apply bot_unique
  intro a ha
  have hmem : Q a ∈ HPull.ideal.toIdeal := Ideal.mem_map_of_mem _ ha
  rw [hPullIdeal] at hmem
  have hzero : Q a = 0 := by
    simpa only [Ideal.mem_bot] using! hmem
  exact (integralAdjointQuotient_injective_of_fppf p hp five_le_p)
    (hzero.trans (map_zero Q).symm)

end StandardModularIntegralPGL2Reductivity
end VasiuICM
