# Tan's surjectivity route and the prior ChatGPT Jacobian work

**12 November 2026**

This memo reviews the earlier ChatGPT project material on the plane Jacobian conjecture: the `aristotle` archive and the recovered replies-and-sources ZIP. It explains why Tan's surjectivity route is a dead end, and records the few results worth keeping. The plane conjecture remains open. Dimension 3 is settled by an explicit map, recorded in §4. The (72,108) degree case is out of scope here: it is treated as already ruled out.

## 1. The route

Tan's account, a memoir dated 16 August 2025, has two steps:

1. A second-Chern-number or "degree" formula implies that every complex plane Keller map is surjective.
2. Surjective plus unramified implies a topological covering, and hence injectivity.

Both steps fail for structural reasons, not technical ones.

## 2. Step 1: no global formula can detect an omitted value

The formula itself was never published. The project's best reconstruction is Orevkov's identity in finite-normalization notation:

    d − 1 = Σ eᵢ nᵢ + η,      η ≥ 0.

Its pointwise form counts the preimages of a target point y:

    #F⁻¹(y) = d − Σ eᵢ nᵢ rᵢ(y) − η_y,

where rᵢ(y) is the number of branches of the i-th boundary image curve through y.

A point y is omitted exactly when the boundary terms at y use up all d sheets. That requires a boundary image curve with several branches through y: a self-crossing, or two such curves meeting there.

An Euler or c₂ identity sums over the whole target. Each boundary image curve enters only through χ(𝔸¹) = 1. A missed point is a single point where branches meet, and changing the branch pattern there does not change these sums. So configurations with an omitted value satisfy every such identity as well as configurations without one.

**A concrete case.** In degree-six family JC6-S3 (ramification indices 2 and 3, η = 0), the identity holds exactly. A self-crossing of the index-3 image curve takes 3 + 3 = 6 sheets, so the fiber over it is empty.

The archive claims a Lean check of the general statement for every d ≥ 3 (`JC.Ledger.nogo`). That check was not rebuilt for this memo. The degree-six case above was checked by hand.

**This is the expected situation.** Nguyen Van Chau's theorem says that no component of the non-proper set of a plane Keller map is isomorphic to 𝔸¹. The boundary image curves are therefore singular, and their singular points are exactly where an omitted value could sit.

**The later attempts do not escape this:**

- The omitted-value pencil gives only lower bounds on the number of degenerate members. A contradiction would need an upper bound.
- The B4–B6 "engine" rounds (v1–v31) classified local configurations as input to the same kind of identity. Even a complete classification could not decide surjectivity. The case grammar was also never proved complete, and some rounds worked on a degree-four case the literature already excludes.

## 3. Step 2: the covering step is the whole conjecture

Tan retracted this step, and it cannot be repaired.

- **It is false.** A covering needs path lifting, which fails over non-proper values, where a sheet escapes to infinity. Surjectivity says nothing about those values. The dimension-3 map of §4 is unramified and is not a covering.
- **It is circular.** ℂ² is simply connected, so a covering of it by a connected space is a homeomorphism. Proving "Keller ⇒ covering" is the same as proving the conjecture.

## 4. Step 1 would not be enough even if it succeeded

Surjectivity does not imply invertibility:

- In characteristic p there are surjective Keller maps that are not automorphisms (Borisov–Gabber–Vasiu).
- In the degree-six register, families JC6-S1 and JC6-S2 survive under the surjectivity hypothesis.

So a second step as hard as the original conjecture would still be needed.

**The dimension-3 counterexample.** Let A = 1 + xy and B = A²z + y²(4 + 3xy), and set

    F = (AB, y + 3xB, 2x − 3x²y − x³z).

Then det JF = −2, and (0, 0, −1/4), (1, −3/2, 13/2) and (−1, 3/2, 13/2) all map to (−1/4, 0, 0). The geometric degree is 3. These facts were rechecked independently with exact arithmetic. Tao's exposition of 21 July 2026 gives the same formula.

## 5. What would revive the route

The route would need a global input that can detect a self-crossing of a boundary image curve over a point. No formula built only from Euler characteristics or Chern numbers can do that.

The fiber count in §6.1 is the kind of input that could, because it ties ramification to the coordinate degrees of the boundary curves. Using it would be a different method, not a recovery of Tan's formula.

## 6. Material worth keeping

### 6.1 Riemann–Hurwitz count on the fibers of P

Source: `tan_bgv_branch_fibre_audit.tex`. It uses neither Tan's claims nor surjectivity.

**Setting.** For general c, the closure of {P = c} in the finite completion is a connected degree-d cover of the Q-line.

- The affine part is unramified, because the Jacobian condition makes dQ nonzero along the fiber.
- A crossing with a boundary component Dᵢ has local form (z, t) ↦ (z^{eᵢ}, t) and contributes eᵢ − 1. There are nᵢ·aᵢ such crossings, where aᵢ is the degree of P on the image of Dᵢ and nᵢ is the degree of Dᵢ over that image.
- Over Q = ∞ there are s_P points, contributing d − s_P.

**The count.** With g_P the genus of the general fiber of P:

    Σ (eᵢ − 1) nᵢ aᵢ = d + 2g_P − 2 + s_P,

and the same holds with bᵢ, g_Q and s_Q. Combined with Orevkov's identity:

    Σ nᵢ ((eᵢ − 1) aᵢ − eᵢ) = η + 2g_P + s_P − 1 ≥ η.

The derivation has been reviewed. The count excludes cases without assuming surjectivity. For example, in degree six with a single boundary component of ramification index 3, it forces a₁, b₁ ≥ 3.

It has not yet been applied to the four surviving degree-six families (JC6-A, S1, S2, S3). Doing that, together with Abhyankar–Moh-type constraints on curves with one place at infinity, is the recommended next step.

### 6.2 Genus one is impossible when the fibers of P are irreducible

Source: `tan_bgv_low_genus_recovery.tex`. Assume (P, Q) is Keller and every P − a is irreducible.

- Then the generic fiber V of P has only constant units.
- dQ is a nowhere-vanishing basis of the relative differentials on V.
- In genus 1, a holomorphic differential ω has no zeros, so dQ/ω is a constant unit.
- dQ would then be holomorphic on the whole completion. This contradicts the pole of Q.

The proof has been reviewed and is correct. The genus-zero case is Razar's theorem, and the result is probably known (Chau). Extending it to reducible fibers, where the unit group is computed in the same note, is a well-posed small problem.

### 6.3 An infinite family of dimension-3 maps

Source: `bgv_plane_construction_search_20260928.tex`. With h = 1 + xy, b and P, Q, R as in §4, and d ≥ 4, set

    F_d = (P, Q + d h² x^(d−2) b^d (4P+1), R − (d−2) x^d b^d (4P+1)).

For d = 4 and d = 5 the determinant was recomputed as −2, and the same three points collide.

The note's "root cover" description, with ramification complement 𝔸³, explains why the construction works in dimension 3. Restricting such maps to surfaces failed in 85,293 tested families. This raises a direct question: which part of the construction needs three dimensions?

### 6.4 Degree-six exception register

Source: `jc2_exception_case_register.md`. The integer enumeration reruns as stated: 9 layouts, 5 excluded, 4 surviving.

Its geometric inputs are cited, not proved. They are Orevkov's identity and Lemma 5.2, Nguyen Van Chau's theorem, and a Lin–Zaidenberg argument that an irreducible branch curve has a noninjective normalization. That last argument is only sketched. In particular, the step that needs at least two points in the fiber over the cusp still has to be justified.

## 7. Dead ends to archive

- The Tan B4–B6 engines, roadmaps and iterations.
- The omitted-value pencil and the target blow-up ledgers, apart from their correct identities.
- The reverse (mixed-characteristic) lifting strategy, and the depth-63 search with its demonstrated false negatives.
- The 85,293-family plane construction search, which is weak negative evidence only.

No Lean formalization is planned at this stage.
