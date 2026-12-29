import ThomasseClub.Statement
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype
import Thomasse.AllDegrees.Main

/-!
# Proof of the main theorem

Bridges the Mathlib specification in `ThomasseClub.Statement` to the
paper's formal proof `Thomasse.AllDegrees.finitePath` (vendored from
github.com/jbrukh/thomasse-path-conjecture, commit in
`vendor-thomasse/UPSTREAM_COMMIT`), which follows §§2–5 of the paper.
-/

open Finset

namespace ThomasseClub

theorem finRange_filter_length' {n : ℕ} (f : Fin n → Bool) :
    ((List.finRange n).filter f).length = (univ.filter (fun i => f i = true)).card := by
  rw [Finset.card_def, Finset.filter_val, Fin.univ_def]
  simp [Multiset.filter_coe]

/-- **Thomassé's directed path conjecture** (Brukhman, arXiv:2612.09406, Theorem):
every finite nonempty oriented graph of minimum out-degree `d ≥ 1` contains a
directed path of length `2d`. -/
theorem thomasse {V : Type*} [Finite V] [Nonempty V] (G : Digraph V)
    (hG : IsOriented G) {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v, d ≤ outdeg G v) :
    HasDirectedPath G (2 * d) := by
  classical
  haveI : Fintype V := Fintype.ofFinite V
  set n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let arc : Fin n → Fin n → Bool := fun i j => decide (G.Adj (e.symm i) (e.symm j))
  have hn : 0 < n := Fintype.card_pos
  have orient : ∀ x y, arc x y = true → arc y x = false := by
    intro x y h
    simp only [arc, decide_eq_true_eq, decide_eq_false_iff_not] at h ⊢
    exact hG _ _ h
  have deg : ∀ x, d ≤ ((List.finRange n).filter (arc x)).length := by
    intro x
    rw [finRange_filter_length']
    have h1 : outdeg G (e.symm x) = (univ.filter (G.Adj (e.symm x))).card := by
      unfold outdeg
      rw [Set.ncard_eq_toFinset_card']
      congr 1
      ext w; simp
    refine le_trans (hdeg (e.symm x)) (le_of_eq ?_)
    rw [h1]
    refine Finset.card_bij (fun v _ => e v) ?_ ?_ ?_
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      simpa [arc] using hv
    · intro a _ b _ h; exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      simpa [arc] using hj
  obtain ⟨p, inj, step⟩ := Thomasse.AllDegrees.finitePath hn hd arc orient deg
  refine ⟨fun i => e.symm (p i), ?_, ?_⟩
  · intro i j h
    exact inj i j (e.symm.injective h)
  · intro i
    simpa [arc] using step i

theorem thomasseStatement : ThomasseStatement :=
  fun _ _ _ G _ hG hd hdeg => thomasse G hG hd hdeg

end ThomasseClub
