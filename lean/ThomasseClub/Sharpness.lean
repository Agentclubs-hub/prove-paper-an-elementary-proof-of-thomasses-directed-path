import ThomasseClub.Statement
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sharpness (Mathlib-native, independent of the vendored library)

The cyclic tournament on `ZMod (2d+1)`: `i → j` iff `(j - i).val ∈ [1, d]`.
-/

open Finset

namespace ThomasseClub

/-- Cyclic tournament: each residue points to the next `d` residues. -/
def cyclicTournament (d : ℕ) : Digraph (ZMod (2 * d + 1)) where
  Adj i j := 1 ≤ (j - i).val ∧ (j - i).val ≤ d

theorem cyclicTournament_oriented (d : ℕ) : IsOriented (cyclicTournament d) := by
  rintro u v ⟨h1, h2⟩ ⟨h3, h4⟩
  have hne : v - u ≠ 0 := by
    intro h; rw [h, ZMod.val_zero] at h1; omega
  have : u - v = -(v - u) := by ring
  rw [this, ZMod.neg_val, if_neg hne] at h3 h4
  omega

theorem cyclicTournament_outdeg (d : ℕ) (v : ZMod (2 * d + 1)) :
    outdeg (cyclicTournament d) v = d := by
  classical
  unfold outdeg
  have hset : {w | (cyclicTournament d).Adj v w} =
      ((Icc 1 d).image (fun k : ℕ => v + (k : ZMod (2 * d + 1))) : Set _) := by
    ext w
    simp only [Set.mem_setOf_eq, coe_image, coe_Icc, Set.mem_image, Set.mem_Icc,
      cyclicTournament]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(w - v).val, ⟨h1, h2⟩, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      have : v + (k : ZMod (2 * d + 1)) - v = k := by ring
      rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact ⟨hk1, hk2⟩
  rw [hset, Set.ncard_coe_Finset, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    simp only [coe_Icc, Set.mem_Icc] at ha hb
    have := congrArg ZMod.val (add_left_cancel hab)
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this

theorem cyclicTournament_path {d : ℕ} (hd : 1 ≤ d) :
    HasDirectedPath (cyclicTournament d) (2 * d) := by
  refine ⟨fun i => (i.val : ZMod (2 * d + 1)), ?_, ?_⟩
  · intro i j h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at this
    rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
    exact Fin.ext this
  · intro i
    simp only [cyclicTournament, Fin.coe_castSucc, Fin.val_succ]
    have : ((i.val + 1 : ℕ) : ZMod (2 * d + 1)) - ((i.val : ℕ) : ZMod (2 * d + 1)) =
        ((1 : ℕ) : ZMod (2 * d + 1)) := by
      push_cast; ring
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cyclicTournament_noLonger (d : ℕ) :
    ¬ HasDirectedPath (cyclicTournament d) (2 * d + 1) := by
  rintro ⟨p, hp, -⟩
  have := Fintype.card_le_of_injective p hp
  simp [ZMod.card] at this

theorem sharpness : SharpnessStatement := fun d hd =>
  ⟨ZMod (2 * d + 1), inferInstance, cyclicTournament d, cyclicTournament_oriented d,
    cyclicTournament_outdeg d, cyclicTournament_path hd, cyclicTournament_noLonger d⟩

end ThomasseClub
