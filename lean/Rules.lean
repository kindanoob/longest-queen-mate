/-
King and queen against a lone king on a board with m files and n ranks.
Squares are pairs of integers, files 0 .. m-1 and ranks 0 .. n-1.  W = White's king, Q = White's queen, B = Black's king.
No library beyond Lean itself is used.

The definitions of the moves and of `Win` are adapted from the formal statement for square boards (OEIS A225551) on Left to Solve,
https://github.com/lefttosolve2/open-math-agents, Apache License 2.0 (its header says: Credit: Sudharsan Rajendiran).  See the file NOTICE.
-/
namespace QMate

abbrev Sq := Int × Int

/-- `p` is a square of the board. -/
def OnBoard (m n : Nat) (p : Sq) : Prop := 0 ≤ p.1 ∧ p.1 < m ∧ 0 ≤ p.2 ∧ p.2 < n

/-- `a` and `b` are the same square or neighbours. -/
def Near (a b : Sq) : Prop := a.1 - b.1 ≤ 1 ∧ b.1 - a.1 ≤ 1 ∧ a.2 - b.2 ≤ 1 ∧ b.2 - a.2 ≤ 1

/-- One of the eight directions. -/
def Dir (d : Sq) : Prop := -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 ∧ ¬(d.1 = 0 ∧ d.2 = 0)

/-- `t` lies on a queen line from `q`, and no square strictly between them is `x`. -/
def Sees (x q t : Sq) : Prop :=
  ∃ d : Sq, Dir d ∧ ∃ k : Nat, 0 < k ∧ t.1 = q.1 + k * d.1 ∧ t.2 = q.2 + k * d.2 ∧
    ∀ j : Nat, 0 < j → j < k → ¬(x.1 = q.1 + j * d.1 ∧ x.2 = q.2 + j * d.2)

/-- A legal position with White to move: three different squares, kings apart, Black not in check. -/
def Legal (m n : Nat) (W Q B : Sq) : Prop :=
  OnBoard m n W ∧ OnBoard m n Q ∧ OnBoard m n B ∧ W ≠ Q ∧ Q ≠ B ∧ ¬Near W B ∧ ¬Sees W Q B

/-- A legal move of White, from (W, Q) to (W', Q'). -/
def WMove (m n : Nat) (W Q B W' Q' : Sq) : Prop :=
  (Q' = Q ∧ OnBoard m n W' ∧ Near W' W ∧ W' ≠ W ∧ W' ≠ Q ∧ ¬Near W' B) ∨
  (W' = W ∧ OnBoard m n Q' ∧ Q' ≠ W ∧ Q' ≠ B ∧ Sees W Q Q' ∧ Sees B Q Q')

/-- A legal move of Black's king, from B to B'.  Taking an unprotected queen is the case B' = Q. -/
def BMove (m n : Nat) (W Q B B' : Sq) : Prop :=
  OnBoard m n B' ∧ Near B' B ∧ B' ≠ B ∧ ¬Near W B' ∧ ¬Sees W Q B'

/-- White, to move, can force checkmate within `k` moves.  After White's move Black must be in check or have a legal move
(stalemate is a draw), and no reply may take the queen. -/
def Win (m n : Nat) : Nat → Sq → Sq → Sq → Prop
  | 0, _, _, _ => False
  | k+1, W, Q, B => ∃ W' Q', WMove m n W Q B W' Q' ∧
      (Sees W' Q' B ∨ ∃ B', BMove m n W' Q' B B') ∧
      ∀ B', BMove m n W' Q' B B' → B' ≠ Q' ∧ Win m n k W' Q' B'

/-- `L` is the length of the longest forced mate on the m × n board. -/
def LongestMate (m n L : Nat) : Prop :=
  (∀ W Q B, Legal m n W Q B → Win m n L W Q B) ∧ ∃ W Q B, Legal m n W Q B ∧ ¬Win m n (L - 1) W Q B

theorem Win.succ {m n : Nat} : ∀ {k : Nat} {W Q B : Sq}, Win m n k W Q B → Win m n (k+1) W Q B
  | 0, _, _, _, h => h.elim
  | _+1, _, _, _, ⟨W', Q', mv, live, all⟩ => ⟨W', Q', mv, live, fun B' hb => ⟨(all B' hb).1, (all B' hb).2.succ⟩⟩

theorem Win.mono {m n k l : Nat} {W Q B : Sq} (h : Win m n k W Q B) (hl : k ≤ l) : Win m n l W Q B := by
  induction hl with
  | refl => exact h
  | step _ ih => exact ih.succ

end QMate
