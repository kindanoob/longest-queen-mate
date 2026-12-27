# Finds the longest mate with king and queen against a lone king by working through every position of a board,
# and compares it with the formula. It uses only the rules of chess and nothing from the proof.
# Run:  python check.py            (all boards from 8x8 to 12x16, a few minutes)
#       python check.py 9 20       (one board: 9 files, 20 ranks)
# It prints ALL AGREE only if every board gives exactly the number in the formula. Otherwise it stops with DIFFERENT.
import sys


def formula(m, n):
    """Longest mate on m files and n ranks, for 8 <= m <= n."""
    extra = 0
    if m % 2 == 1 and n in (m, m + 1):
        extra = 1
    if m == n == 8:
        extra = 1
    return n + m // 2 - 3 + extra


def longest_mate(m, n):
    """The number of moves White needs in the worst position, found by working backwards from the mates."""
    # A set of squares is one whole number. The square on file x and rank y (counted from 0) is bit y*m + x.
    size = m * n
    board = (1 << size) - 1
    first = sum(1 << (y * m) for y in range(n))             # the first file
    last = first << (m - 1)                                 # the last file

    def next_to(s):                                         # all squares one king's step away from a square of s
        side = (s & ~first) >> 1 | (s & ~last) << 1
        three = s | side
        return (side | three << m | three >> m) & board

    near = [1 << s | next_to(1 << s) for s in range(size)]  # a square and its neighbours

    def lines(q):                                           # the squares in each of the queen's eight directions
        for dx in (-1, 0, 1):
            for dy in (-1, 0, 1):
                x, y, line = q % m + dx, q // m + dy, []
                while (dx or dy) and 0 <= x < m and 0 <= y < n:
                    line.append(y * m + x)
                    x, y = x + dx, y + dy
                yield line

    lines_from = [list(lines(q)) for q in range(size)]
    places = [(w, q) for w in range(size) for q in range(size) if w != q]    # White's king on w, queen on q

    attacked, to_move, king_moves, queen_moves = {}, {}, {}, {}
    for w, q in places:
        moves = []
        for line in lines_from[q]:
            moves += line[:line.index(w)] if w in line else line       # she cannot jump over her own king
        # The squares she attacks. Those behind Black's king count too, because he cannot flee along her line.
        attacked[w, q] = sum(1 << t for t in moves)
        # Black's possible squares when White is to move. He is not in check, so he never stands in the queen's way.
        to_move[w, q] = board & ~near[w] & ~attacked[w, q] & ~(1 << q)
        king_moves[w, q] = [v for v in range(size) if near[w] >> v & 1 and v != w and v != q]
        queen_moves[w, q] = moves

    # won[w, q]: Black's squares from which White, to move, forces mate within k moves
    won = {place: 0 for place in places}
    k = 0
    while won != to_move:
        k += 1
        lost = {}                                           # Black's squares, Black to move, where the mate still works
        for w, q in places:
            safe = board & ~near[w] & ~attacked[w, q]       # where Black's king may go; this includes taking the queen
            rescue = safe & ~won[w, q]                      # where he is not mated in time, or has taken the queen
            stands = board & ~near[w] & ~(1 << q)
            # he has no rescue, and he is in check or has a move (no check and no move is stalemate, a draw)
            lost[w, q] = stands & ~next_to(rescue) & (attacked[w, q] | next_to(safe))
        better = {}
        for w, q in places:
            s = 0
            for v in king_moves[w, q]:
                s |= lost[v, q]
            for t in queen_moves[w, q]:
                s |= lost[w, t]
            better[w, q] = s & to_move[w, q]
        if better == won:
            sys.exit(f"DIFFERENT: on {m}x{n} White cannot mate from every position")
        won = better
    return k


if len(sys.argv) == 1:
    boards = [(m, n) for m in range(8, 13) for n in range(m, 17)]
elif len(sys.argv) == 3 and sys.argv[1].isdigit() and sys.argv[2].isdigit():
    boards = [(int(sys.argv[1]), int(sys.argv[2]))]
else:
    sys.exit("Use: python check.py   or   python check.py FILES RANKS")
if any(m < 3 or n < m for m, n in boards):
    sys.exit("The number of files must be at least 3 and not larger than the number of ranks")

for m, n in boards:
    found = longest_mate(m, n)
    if m < 8:
        print(f"{m}x{n}: {found} moves (the formula is only for 8 or more files)")
        continue
    print(f"{m}x{n}: {found} moves, formula {formula(m, n)}", flush=True)
    if found != formula(m, n):
        sys.exit("DIFFERENT")
if boards[0][0] >= 8:
    print("ALL AGREE")
