import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Card

/-!
# Thomassé's directed path conjecture — specification (definitions only)

Independent Mathlib-native statement of the main theorem of
J. Brukhman, *An elementary proof of Thomassé's directed path conjecture*,
arXiv:2612.09406. This file contains **no proofs**; reviewers should be able to
check the meaning of the theorem from this file alone.

* An *oriented graph* is a digraph with no pair of opposite arcs
  (this also excludes loops, taking `u = v`).
* The out-degree of `v` is the number of out-neighbours of `v`.
* A *directed path of length `ℓ`* is a sequence of `ℓ + 1` pairwise distinct
  vertices with an arc from each to the next (length counts arcs).
-/

namespace ThomasseClub

variable {V : Type*}

/-- `G` is oriented: no two vertices are joined by arcs in both directions.
With `u = v` this also forbids loops. -/
def IsOriented (G : Digraph V) : Prop :=
  ∀ u v, G.Adj u v → ¬ G.Adj v u

/-- Out-degree of `v`: the number of out-neighbours (finite when `V` is finite). -/
noncomputable def outdeg (G : Digraph V) (v : V) : ℕ :=
  {w | G.Adj v w}.ncard

/-- `G` contains a directed path with `ℓ` arcs, i.e. `ℓ + 1` distinct vertices
`p 0 → p 1 → ⋯ → p ℓ`. -/
def HasDirectedPath (G : Digraph V) (ℓ : ℕ) : Prop :=
  ∃ p : Fin (ℓ + 1) → V, Function.Injective p ∧
    ∀ i : Fin ℓ, G.Adj (p i.castSucc) (p i.succ)

/-- The statement of Thomassé's conjecture (the main theorem of the paper). -/
def ThomasseStatement : Prop :=
  ∀ (V : Type) [Finite V] [Nonempty V] (G : Digraph V) (d : ℕ),
    IsOriented G → 1 ≤ d → (∀ v, d ≤ outdeg G v) → HasDirectedPath G (2 * d)

/-- Sharpness: for every `d ≥ 1` some finite oriented graph that is `d`-out-regular
has a path with `2d` arcs but none with `2d + 1` arcs. -/
def SharpnessStatement : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ (V : Type) (_ : Finite V) (G : Digraph V),
    IsOriented G ∧ (∀ v, outdeg G v = d) ∧
      HasDirectedPath G (2 * d) ∧ ¬ HasDirectedPath G (2 * d + 1)

end ThomasseClub
