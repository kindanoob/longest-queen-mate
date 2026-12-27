import QueenMate
/-!
The theorem without conditions. Lean itself does the two long computations here, with compiled code (`native_decide`).
Allow half an hour.
-/
namespace QMate

theorem white_ok : whiteCheck 41 = true := by native_decide
theorem black_ok : QBlack.blackCheck 40 9 = true := by native_decide

theorem longest_mate {m n : Nat} (hm : 8 ≤ m) (hmn : m ≤ n) :
    LongestMate m n (n + m / 2 - 3 + (if m % 2 = 1 ∧ n ≤ m + 1 then 1 else 0) + (if m = 8 ∧ n = 8 then 1 else 0)) :=
  longest_mate_of_checks white_ok black_ok hm hmn

/-- the usual chessboard: ten moves -/
theorem chessboard : LongestMate 8 8 10 := longest_mate (by decide) (by decide)

end QMate

#print axioms QMate.longest_mate
