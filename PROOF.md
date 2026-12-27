# How the proof works

The proof itself is the Lean project in the folder `lean`. This text only explains the idea and leaves out many details.

Notation: the board has m columns and n rows, 8 ≤ m ≤ n, and s = ⌊m/2⌋. The formula is

> F = n + s − 3, plus 1 if m is odd and n is m or m + 1, plus 1 on the 8×8 board.

A distance between two squares is counted in king moves.

## Where the formula comes from

This section is a rule of thumb, not part of the proof.

![A mate in 15 on an 8×14 board: the start, and the position after White's 8th move](idea.png)

The queen is fast. White's king is slow, and White cannot mate without it. So Black's king wants to stay far away from White's king, and also from the edges. On a long board a good place to wait is in a middle column, about s rows below the top edge.

The picture shows an example with best play on both sides. It starts with White's king on a1, the queen on b1 and Black's king on e12. White needs 15 moves, and no position on this board takes longer.

1. **Arrive.** White's king walks to a square two rows below Black's king. From the bottom row this takes n − s − 2 moves, 8 in the picture.
2. **Finish.** Black's king, which moves next, is s − 1 steps from the top edge. Count two moves for each step and one for the mate. This makes 2(s − 1) + 1 moves, 7 in the picture.

Together this is n + s − 3. The real number also depends on where the queen stands. The extra move on some boards does not come out of this count. It showed up in the computed values, and the proof confirms it.

## What has to be proved

- **White's half:** from every legal position White can force mate in at most F moves.
- **Black's half:** from some legal position White cannot force mate in F − 1 moves.

The difficulty is that there are infinitely many boards. Both halves solve it in the same way. They look at the board from Black's king: where is White's king, where is the queen, how far away are the four edges, and how many moves are left? Edges that are far away all count the same, and of a piece that is far away only a few things matter. So finitely many cases remain, and a computer can go through them.

## White's half

### Far apart: White's king walks

While the kings are far apart, White's king walks towards a target square. The target is at most two steps from Black's king, on the side of the middle of the board. When Black's king moves one step, the target moves at most one step in each direction. Black's king can run away for a while, so the kings do not have to get closer on every move. What counts is how far White's king has already come and how many moves are left.

The queen normally stands still during the walk. There are three complications:

- **The queen stands in the way of White's king.** Usually the king goes around it, and this costs nothing. On some square or nearly square boards there may be no move to spare. Then the queen may have to move out of the way.
- **Squares with an even side, from 10×10 on.** If White's king starts in or next to the corner, there may be no move to spare. If the queen also stands badly, it first goes to a better square, where it takes part of the board away from Black's king. If Black's king prevents this, White's king moves first.
- **Stalemate.** White must not leave Black without a move by accident. While the kings are at least four squares apart, this can only happen in a corner, with the queen a knight's move away. This case is handled separately.

For the proof, the positions of the walk are sorted into a short list of types. Lean checks that from each type White has a move after which every answer of Black leads to a type on the list again, with one move less to go. This goes on until the kings are close. This part is ordinary reasoning about whole numbers, for all board sizes at once.

### Close together: a table

When the kings are about six squares apart, a table takes over. For a number k of moves left and given distances to the four edges, it stores a set of placements of White's king and queen around Black's king. From every legal position in the set White can force mate within k moves. The program computes the sets for k = 0, 1, 2 and so on, each from the one before, and Lean proves that this is correct.

Three facts keep the table finite:

- Edges that are far away compared to k do not matter, and all count as "far". The same goes for a queen eight or more squares away in some direction.
- If an edge is very close compared to k, that edge is enough for the mate. Four fixed sets, one for each edge, cover these cases.
- From k = 40 on the stored sets are used again: the set for k moves also serves when every edge is one step farther away and White has two moves more. The program checks this once, and Lean proves by induction that the sets stay correct for all larger k. The table need not contain every winning position, only enough of them.

### The hand-over

It remains to show that every position in which the walk can end is in the table. The program checks this for k up to 41. For larger k the table repeats, and Lean proves that this check is enough for all boards.

## Black's half

Here we need one position on each board where Black survives F − 1 moves. No clever defence has to be described. Instead a second table lists positions that are "safe with k moves left", and two things are checked:

1. In a safe position with k ≥ 1 moves left, whatever White plays, Black can take the queen, or is stalemated, or has a move to a position that is safe with k − 1 moves left.
2. For every board except 8×8 some legal starting position is safe with F − 1 moves left.

With no moves left White cannot mate any more. So by induction White cannot mate in time from that starting position.

This table is finite too. What counts is not k itself but the number of moves left minus the distance between the kings. This is roughly the time White still has after the king arrives. The table has 12 rows for this number, and larger numbers use the last two rows again. Pieces near Black's king are stored exactly. For pieces farther away only a few things are kept, such as the direction of White's king and the line on which the queen passes Black's king closely. The first check above comes down to about five thousand cases. Each case covers all queen squares and many edge distances at once.

The starting positions for m ≤ 20 are listed in `Black/Small.lean` up to n = 36, and longer boards follow from the shorter ones. For m ≥ 21 there are five patterns, with White's king always in the bottom row. Columns and rows are counted from 0.

| Boards | White's king | Queen | Black's king |
|---|---|---|---|
| m = 2s | (s − 1, 0) | (s − 7, 0) | (s − 1, D), where D is the odd one of n + 1 − s and n + 2 − s |
| m = 2s + 1, n ≥ m + 2 | (s, 0) | (s − 6, 0) | (s, n + 1 − s) |
| m = n = 2s + 1, s even | (0, 0) | (s + 2, s − 10) | (s + 1, s) |
| m = n = 2s + 1, s odd | (0, 0) | (s − 1, s − 9) | (s, s) |
| m = 2s + 1, n = m + 1 | (0, 0) | (s − 2, s − 5) | (s, s + 1) for even s, (s, s + 2) for odd s |

On the 8×8 board Black survives one move longer than Black's table shows, so Lean checks that board directly. Its starting position is the one in the picture in the README: White's king on a1, the queen on b2, Black's king on f5.

## What is computed and what is reasoned

| Part | How it is checked | Files in `lean` |
|---|---|---|
| Rules and the meaning of "longest mate" | read it yourself | `Rules.lean` |
| White's king walks, all board sizes | reasoning | `White/Walk.lean`, `Walk2`, `Walk3`, `WalkWin`, for even squares `EvenWalk`, `EvenWalk2`, `EvenWin` |
| Stalemate in the corner, mirror images | reasoning | `White/Stale.lean`, `Corner`, `Geom` |
| One step of White's table is correct | reasoning | `White/Bits.lean`, `Cell`, `Step`, `Sound`, `CellSound`, `Cells` |
| White's table and why it is correct for every k | reasoning | `White/Table.lean`, `Induct`, `Full` |
| White's table repeats, and the walk ends inside it | **computation 1**, `whiteCheck 41` | `White/EdgeData.lean` (the four fixed sets), `Run`, `NearRun`, `EvenCheck`, `Check` |
| Computation 1 is enough for all boards | reasoning | `White/Near.lean`, `EvenNear`, `Reduce`, `Hit`, `Upper` |
| Black's classes, and how the table is found | definitions; nothing has to be proved about the search | `Black/Defs.lean`, `Gen` |
| Black's table is closed, the starts are safe, and the 8×8 board | **computation 2**, `blackCheck 40 9` | `Black/Check.lean`, `Small`, `Families`, `Eight`, `Final` |
| Computation 2 is enough for all boards | reasoning | `Black/Sets.lean`, `Geom`, `Reduce`, `Step`, `Queen`, `Answer`, `Induct`, `Start` |
| Both halves together | reasoning | `QueenMate.lean`, and `Final.lean` without conditions |

"Reasoning" means that Lean's small trusted core checks every step. The two computations are run as compiled code. In `QueenMate.lean` they appear as conditions of the theorem. `Checks.lean` runs them as a normal program. In `Final.lean` Lean runs them itself and the conditions disappear.

Some data came from other programs: the four fixed sets for a single near edge, and the list of starting positions. The proof does not trust where they came from. The computations check them.

## Questions people may ask

**Is a proof with a computer a real proof?**
Yes, if you trust the computer part. Here it has two layers. Lean checks the reasoning with a small core that many people use and test. The two long computations also rely on Lean's compiler, and this is stated openly. Anyone can run both again.

**What if the rules were typed in wrongly?**
Then the theorem would be about a different game. That is why `lean/Rules.lean` is short and worth reading first. `check.py` helps here, because it has the rules written in another way and in another language, and its values agree with the formula on 35 boards.

**Why are boards with fewer than 8 columns left out?**
The proof needs m ≥ 8 in many places, and the formula does not always hold there. On long boards with 3, 4, 5 or 7 columns the computed mates are one move longer than the formula says.

**Does Black's king have to start in the middle?**
No. The formula gives the worst case over all legal positions. From other positions White is often faster.

**Is it really the first?**
For squares, no: Dexiu Zhang and Michael Bilenko proved them earlier in December 2026. For boards that are not square, searches on 27 December 2026 found no earlier formula or proof. They covered the web, GitHub, arXiv, Google Scholar, Zenodo, OEIS A225551 and Kotěšovec's booklet *Fairy chess endings on an n×n chessboard* (2013 and 2017). So it is probably the first, but no search can prove that.

**What did the AI do?**
Claude, an AI model made by Anthropic, found the formula from computed values, worked out the proof, wrote the Lean project and `check.py`, tested them, and drafted these texts.

I chose this problem from a list Claude suggested and decided to publish it. On my own computer I ran the small check and the full Lean check, and both passed.
