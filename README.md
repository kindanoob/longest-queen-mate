# The longest queen mate on rectangular boards

[![DOI](https://zenodo.org/badge/github/1514343906.svg)](https://doi.org/10.5281/zenodo.25699970)

This DOI always leads to the newest archived version.

White has a king and a queen. Black has only a king. White moves first. How many moves does White need to force mate from the hardest starting position?

On the normal 8×8 board the answer is 10. This repository gives the answer for every board with at least 8 rows and 8 columns. Only White's moves are counted, and there are no draws by repetition or by the 50-move rule.

![White needs exactly ten moves here](board.png)

*White to move. White can force mate in 10 moves here, but not in 9. No position on the 8×8 board takes longer.*

## The formula

Take a board with m columns and n rows (files and ranks in chess language), where 8 ≤ m ≤ n. On most boards the longest mate takes

> **n + ⌊m/2⌋ − 3 moves**

Here ⌊m/2⌋ means m/2 rounded down. These boards need one move more:

- the 8×8 board,
- boards where m is odd and n is m or m + 1, such as 9×9 and 9×10.

| Board | Longest mate |
|---|---|
| 8×8 | 10 |
| 8×20 | 21 |
| 9×10 | 12 |
| 12×20 | 23 |
| 19×21 | 27 |
| 100×1000 | 1047 |

For squares this was already known and proved. For boards that are not square, searches on 27 December 2026 found no earlier formula or proof, so this is probably the first.

The proof is written in Lean, so that a computer can check it. No mathematician has reviewed it yet. See "How AI was used" below.

## Exactly what is proved

"The longest mate takes L moves" means two things:

1. From every legal position White can force mate in at most L moves.
2. From at least one legal position White cannot do it in L − 1 moves.

A position is legal here if the three pieces stand on different squares, the kings are not next to each other, and Black is not in check. It does not matter whether the position could come up in a real game. White moves first. Only White's moves are counted, and the mating move counts. Stalemate is a draw, and so is losing the queen. Draws by repetition or by the 50-move or 75-move rule are left out.

The Lean statement is `longest_mate` in [`lean/Final.lean`](lean/Final.lean). To see that it says the same as this page, read that statement and the short file [`lean/Rules.lean`](lean/Rules.lean), which defines the words used in it.

## What was known before

- Václav Kotěšovec computed square boards, and in 2013 the values were published as [OEIS A225551](https://oeis.org/A225551) together with a conjectured formula, 2n − 3 − ⌊n/2⌋ for n×n boards with n > 8. It gives the same numbers as the formula above.
- The project [xegtb](https://github.com/farshim/xegtb) computed most square boards up to 60×60 in September 2026 and found the same values.
- Dexiu Zhang published a [Lean proof for square boards](https://github.com/felayerlatos/kqk-a225551) on 14 December 2026.
- Michael Bilenko's separate Lean proof for square boards was accepted on [Left to Solve](https://lefttosolve.com/p/oeis-a225551) on 20 December 2026. On 29 December the site was still verifying the formal statement.
- Thotsaporn Thanatipanonda studied a king and a **rook** against a king on m×n boards: [one starting position on each board](https://arxiv.org/abs/math/0606251) (2006), and [3×n boards, with a conjecture for larger ones](https://arxiv.org/abs/1403.4966) (2014).
- Eiko Bleicher and Ingo Althöfer [computed](https://althofer.de/chess-kq-kr.pdf) queen against rook on boards up to 16×14 (2012).

Squares are proved again here, because the same proof covers them.

## How the proof works

The queen is fast, so the slow piece is White's king. The formula is roughly the time it needs to get close to Black's king, plus the time needed to push Black's king to an edge and mate.

Once White's king is close, what matters is where the pieces stand around Black's king and how far away the four edges are. Edges that are far enough away all count the same, so only finitely many cases remain. A proof for infinitely many boards then becomes two finite tables that a computer can check: one with positions where White wins in time, and one with positions where Black survives.

[PROOF.md](PROOF.md) explains this in more detail and says what each file proves.

## Check it yourself

### 1. The numbers, in a few minutes

You need Python 3.6 or newer and nothing else. Open a terminal in this folder and run:

```
python check.py
```

This program uses only the rules of chess, not the proof. It works out the longest mate on 35 boards from 8×8 to 12×16, compares each one with the formula and ends with `ALL AGREE`. For another board, add its size, for example `python check.py 9 20`.

This checks the formula on small boards. It does not prove it for all boards.

### 2. The proof

You need [Lean](https://lean-lang.org/), about 6 GB of free memory and a few GB of disk space. On Windows, open PowerShell and run Lean's official installer, elan. Press Enter when it asks how to install:

```
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1
```

On Linux or macOS:

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
```

Then open a new terminal window and go to this folder. The first command below also downloads the right version of Lean, about 1 GB.

```
cd lean
lake build
lake exe checks
```

- `lake build` checks the proof itself. It takes 4 to 8 minutes on four cores and should end with `Build completed successfully`. What it proves is: if two long computations both give `true`, the formula holds for all boards.
- `lake exe checks` runs these two computations as a normal program. It takes about half an hour on four cores and should end with `BOTH TRUE`.

Instead of the last step you can let Lean do both computations itself. Then you get the theorem without any condition:

```
lake build Final
```

This takes about as long as `lake exe checks`. Near the end it lists what the theorem relies on: Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and one `native_decide` entry for each of the two computations.

What was tested with Lean 4.37.1: `lake build` and `lake build Final` on Linux, and `lake build` and `lake exe checks` with the Windows version of Lean. I ran `check.py`, `lake build` and `lake exe checks` on my own Windows PC. All passed, and the two computations took 16 minutes. On 29 December 2026 `lake build Final` also passed on Windows, in a check by Claude.

## Limits

- **The proof trusts Lean's compiler and runtime in two places.** The two long computations are run as compiled code (`native_decide`), not in Lean's small trusted core. This also relies on the C compiler and on Lean's built-in code for large numbers, arrays and parallel tasks. Everything else is checked by the core. Zhang's proof for squares does not need this extra trust.
- **Boards with fewer than 8 columns are not covered.** The rules of chess are the same there, but the formula does not always hold. These values were computed (`check.py` can repeat this), but nothing here proves that they go on for longer boards:

  | Board | Longest mate | Computed for |
  |---|---|---|
  | 3×n | n − 1 | n = 7 to 40 |
  | 4×n | n | n = 4 to 40 |
  | 5×n | n | n = 6 to 38 |
  | 6×n | n | n = 7 to 31 |
  | 7×n | n + 1 | n = 7 to 27 |

- **No mathematician has reviewed the proof.** The first thing to check is whether `lean/Rules.lean` describes chess correctly.

## Files

| File | What it is |
|---|---|
| `PROOF.md` | The proof in words, with answers to likely questions |
| `check.py` | Works out the longest mate on small boards from the rules of chess |
| `lean/Rules.lean` | The rules and the meaning of "longest mate" |
| `lean/QueenMate.lean` | The theorem with the two computations as conditions |
| `lean/Final.lean` | The theorem without conditions |
| `lean/Checks.lean` | The program that runs the two computations |
| `lean/White/`, `lean/Black/` | The two halves of the proof |
| `board.png`, `idea.png` | Pictures used in the texts |
| `LICENSE`, `NOTICE` | Apache 2.0 licence, and whose work this builds on |

## Credits

- **Václav Kotěšovec** computed the square boards and conjectured their formula.
- **Dexiu Zhang** started and directed the earliest proof for squares that I know of. Its README says that an AI system produced the proof itself. White's half of the proof here started from its method: first bring the king closer, then use stored sets of winning positions around Black's king.
- **Michael Bilenko** published a separate proof for squares.
- **Left to Solve** (Guillaume Baud and contributors) published the formal statement for squares, which credits **Sudharsan Rajendiran**. The definitions in `lean/Rules.lean` are adapted from it.
- **Thotsaporn Thanatipanonda** asked the same kind of question for a rook on m×n boards, long before this.

If you know an earlier formula or proof for boards that are not square, please open an issue and I will correct this page.

## How AI was used

This project was developed under my direction with extensive assistance from Claude (Anthropic): finding the formula, drafting the proof, the Lean and Python code, and drafting the texts. OpenAI Codex checked the proof, the programs and the texts, and found mistakes in one picture and in the wording.

After the release of version 1.0.0, Claude checked the whole repository again in a separate session, with its own solver. It reported no error in the mathematics and suggested changes to the wording, which led to version 1.0.1.

I chose the problem, ran `check.py`, `lake build` and `lake exe checks` on my own computer, had the work checked by Codex, and decided what to publish. I read the formal problem statement and the proof, and I looked through the code. I did not verify every step of the proof myself. I take full responsibility for this repository.

The theorem for 8 ≤ m ≤ n is mechanically checked by Lean 4. `lake build` proves it on condition that two computations return `true`. `lake build Final` runs them as compiled code and removes the condition. `lake exe checks` runs the same two computations as a normal program. `check.py` separately compares the formula with computed values on 35 boards.

Author: Evgenii Pavlov
