import White.Check
import Black.Final
/-!
# The longest forced mate with king and queen against a lone king on an m x n board

For all 8 ≤ m ≤ n it takes at most `n + m/2 - 3` moves (m/2 rounded down), plus 1 if m is odd and n is m or m + 1, plus 1 on the 8x8 board,
and some position needs exactly that many.

To see what the theorem says, read `Rules.lean`: it defines the board, the moves, `Win` and `LongestMate`.

The theorem here has two conditions, `whiteCheck 41 = true` and `blackCheck 40 9 = true`. They are two long computations without variables.
Run them with `lake exe checks`. `Final.lean` removes the two conditions by letting Lean do both computations itself.
-/
namespace QMate

theorem longest_mate_of_checks (hW : whiteCheck 41 = true) (hB : QBlack.blackCheck 40 9 = true) {m n : Nat} (hm : 8 ≤ m) (hmn : m ≤ n) :
    LongestMate m n (n + m / 2 - 3 + (if m % 2 = 1 ∧ n ≤ m + 1 then 1 else 0) + (if m = 8 ∧ n = 8 then 1 else 0)) := by
  constructor
  · -- White's side: every legal position is won in time
    intro W Q B hL
    obtain ⟨hC, hE⟩ := checked_of_check hW
    by_cases hne : m % 2 = 0 ∧ m = n
    · obtain ⟨h0, rfl⟩ := hne
      refine upper_even hC hE hm (s := m / 2) (by omega) ?_ W Q B hL
      split <;> split <;> split <;> omega
    · refine upper_of_checked hC hm hmn hne ?_ W Q B hL
      unfold F
      split <;> split <;> split <;> omega
  · -- Black's side: some legal position is not won with one move less
    obtain ⟨⟨S, hS, hf, hs⟩, h8⟩ := QBlack.blackCheck_spec hB
    by_cases c : m = 8 ∧ n = 8
    · obtain ⟨rfl, rfl⟩ := c
      exact ⟨_, _, _, QBlack.eight_start h8⟩
    · obtain ⟨W, Q, B, h⟩ := QBlack.start_all hf hs hm hmn c
      exact ⟨W, Q, B, QBlack.start_lost hS h⟩

/-- `LongestMate m n L` cannot hold for two different positive numbers L -/
theorem longest_unique {m n L L' : Nat} (h : LongestMate m n L) (h' : LongestMate m n L') (h0 : 0 < L) (h0' : 0 < L') : L = L' := by
  obtain ⟨a, W, Q, B, l, w⟩ := h
  obtain ⟨a', W', Q', B', l', w'⟩ := h'
  have h1 : ¬ L ≤ L' - 1 := fun c => w' ((a W' Q' B' l').mono c)
  have h2 : ¬ L' ≤ L - 1 := fun c => w ((a' W Q B l).mono c)
  omega

end QMate

/-- info: 'QMate.longest_mate_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms QMate.longest_mate_of_checks
