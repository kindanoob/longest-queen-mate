import White.Cells
/-!
The table.  A layer belongs to a number k of White moves.  Its entries are indexed by the distances (r, u, l, d) from Black's king to the
right, upper, left and lower wall.  Distances above `cap k` are all treated alike.  If some wall is nearer than `lo k`, one edge is enough,
and a fixed set for the nearest wall is used instead.
-/
namespace QMate

def cap (k : Nat) : Nat := max 8 ((k + 7) / 2)
def lo (k : Nat) : Nat := (k - 12) / 2
def wid (k : Nat) : Nat := cap k + 2 - lo k

/-- the four one-edge sets -/
structure Edge where
  r : Nat
  u : Nat
  l : Nat
  d : Nat

abbrev Tab := Array (Array Nat)

/-- union of the one-edge sets of the walls at distance x -/
def edgeS (E : Edge) (x r u l d : Nat) : Nat :=
  (if r = x then E.r else 0) ||| (if u = x then E.u else 0) ||| (if l = x then E.l else 0) ||| (if d = x then E.d else 0)

def lookC (E : Edge) (L : Tab) (k r u l d : Nat) : Nat :=
  let x := min (min r u) (min l d)
  if x < lo k then edgeS E x r u l d
  else (L.getD (r - lo k) #[]).getD (((u - lo k) * wid k + (l - lo k)) * wid k + (d - lo k)) 0

/-- distance as the table of layer k sees it -/
def code (k v : Nat) : Nat := min v (cap k + 1)

def look (E : Edge) (L : Tab) (k r u l d : Nat) : Nat := lookC E L k (code k r) (code k u) (code k l) (code k d)

/-- distances one move later, in layer k, when the distance in layer k+1 was e and Black's king moved t steps towards the wall -/
def opt (k e : Nat) (t : Int) : List Nat :=
  if e ≤ cap (k+1) then [((e : Int) - t).toNat]
  else if t = 1 ∧ cap (k+1) = cap k then [cap k, cap k + 1] else [cap k + 1]

def meetL : List Nat → Nat
  | [] => full
  | [x] => x
  | x :: xs => x &&& meetL xs

def nextS (E : Edge) (L : Tab) (k r u l d i : Nat) : Nat :=
  meetL ((opt k r (D1 i)).flatMap fun r' => (opt k u (D2 i)).flatMap fun u' => (opt k l (-D1 i)).flatMap fun l' =>
    (opt k d (-D2 i)).map fun d' => look E L k r' u' l' d')

def cellAt (E : Edge) (L : Tab) (k r u l d : Nat) : Nat :=
  if r + l < 7 ∨ u + d < 7 then full else cell ⟨min 8 r, min 8 u, min 8 l, min 8 d⟩ (nextS E L k r u l d)

/-- layer k+1 from layer k; the rows are computed in parallel -/
def layer (E : Edge) (L : Tab) (k : Nat) : Tab :=
  let N := wid (k+1)
  let o := lo (k+1)
  (Array.ofFn (n := N) fun r => Task.spawn fun _ => Array.ofFn (n := N * N * N) fun j =>
    cellAt E L k (o + r.1) (o + j.1 / N / N) (o + j.1 / N % N) (o + j.1 % N)).map Task.get

def layer0 : Tab :=
  Array.ofFn (n := wid 0) fun r => Array.ofFn (n := wid 0 * wid 0 * wid 0) fun j =>
    ofM ⟨min 8 r.1, min 8 (j.1 / wid 0 / wid 0), min 8 (j.1 / wid 0 % wid 0), min 8 (j.1 % wid 0)⟩

def tb (E : Edge) : Nat → Tab
  | 0 => layer0
  | k+1 => layer E (tb E k) k

/-! ### reading an entry -/

theorem wid_pos (k : Nat) : lo k ≤ cap k ∧ wid k = cap k - lo k + 2 := by unfold wid cap lo; omega

theorem mix_lt {a b c N : Nat} (ha : a < N) (hb : b < N) (hc : c < N) : (a * N + b) * N + c < N * N * N := by
  have h1 : a * N + b + 1 ≤ N * N := by
    calc a * N + b + 1 ≤ a * N + N := by omega
      _ = (a + 1) * N := by rw [Nat.add_mul]; omega
      _ ≤ N * N := Nat.mul_le_mul_right N ha
  calc (a * N + b) * N + c < (a * N + b) * N + N := by omega
    _ = (a * N + b + 1) * N := by rw [Nat.add_mul (a * N + b) 1 N]; omega
    _ ≤ N * N * N := Nat.mul_le_mul_right N h1

theorem mix_dec {a b c N : Nat} (hb : b < N) (hc : c < N) :
    ((a * N + b) * N + c) / N / N = a ∧ ((a * N + b) * N + c) / N % N = b ∧ ((a * N + b) * N + c) % N = c := by
  have hN : 0 < N := by omega
  have e1 : ((a * N + b) * N + c) / N = a * N + b := by
    rw [Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hc]; omega
  have e2 : ((a * N + b) * N + c) % N = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  refine ⟨?_, ?_, e2⟩
  · rw [e1, Nat.mul_comm, Nat.mul_add_div hN, Nat.div_eq_of_lt hb]; omega
  · rw [e1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

theorem ofFn_get {α : Type} (f : Nat → α) (d : α) {n i : Nat} (h : i < n) : (Array.ofFn (n := n) fun r => f r.1).getD i d = f i := by
  simp [Array.getD, h]

theorem rows_get (f : Nat → Nat → Nat) {N M i j : Nat} (hi : i < N) (hj : j < M) :
    (((Array.ofFn (n := N) fun r => Task.spawn fun _ => Array.ofFn (n := M) fun j => f r.1 j.1).map Task.get).getD i #[]).getD j 0 = f i j := by
  have : (Array.ofFn (n := N) fun r => Task.spawn fun _ => Array.ofFn (n := M) fun j => f r.1 j.1).map Task.get =
      Array.ofFn (n := N) fun r => Array.ofFn (n := M) fun j => f r.1 j.1 := by
    apply Array.ext
    · simp
    · intro i h1 h2; simp; rfl
  rw [this, ofFn_get (fun r => Array.ofFn (n := M) fun j => f r j.1) #[] hi, ofFn_get (fun j => f i j) 0 hj]

theorem layer_get (E : Edge) (L : Tab) (k r u l d : Nat) (hr : lo (k+1) ≤ r ∧ r ≤ cap (k+1) + 1) (hu : lo (k+1) ≤ u ∧ u ≤ cap (k+1) + 1)
    (hl : lo (k+1) ≤ l ∧ l ≤ cap (k+1) + 1) (hd : lo (k+1) ≤ d ∧ d ≤ cap (k+1) + 1) :
    lookC E (layer E L k) (k+1) r u l d = cellAt E L k r u l d := by
  have hw := wid_pos (k+1)
  have a1 : r - lo (k+1) < wid (k+1) := by omega
  have a2 : u - lo (k+1) < wid (k+1) := by omega
  have a3 : l - lo (k+1) < wid (k+1) := by omega
  have a4 : d - lo (k+1) < wid (k+1) := by omega
  have hx : ¬ (min (min r u) (min l d) < lo (k+1)) := by omega
  unfold lookC
  simp only [hx, ite_false]
  have hj := mix_lt a2 a3 a4
  obtain ⟨m1, m2, m3⟩ := mix_dec (a := u - lo (k+1)) a3 a4
  have key := rows_get (fun r j => cellAt E L k (lo (k+1) + r) (lo (k+1) + j / wid (k+1) / wid (k+1)) (lo (k+1) + j / wid (k+1) % wid (k+1))
    (lo (k+1) + j % wid (k+1))) a1 hj
  refine Eq.trans key ?_
  simp only [m1, m2, m3]
  have b1 : lo (k+1) + (r - lo (k+1)) = r := by omega
  have b2 : lo (k+1) + (u - lo (k+1)) = u := by omega
  have b3 : lo (k+1) + (l - lo (k+1)) = l := by omega
  have b4 : lo (k+1) + (d - lo (k+1)) = d := by omega
  rw [b1, b2, b3, b4]

theorem layer0_get (E : Edge) (r u l d : Nat) (hr : r ≤ cap 0 + 1) (hu : u ≤ cap 0 + 1) (hl : l ≤ cap 0 + 1) (hd : d ≤ cap 0 + 1) :
    lookC E layer0 0 r u l d = ofM ⟨min 8 r, min 8 u, min 8 l, min 8 d⟩ := by
  have hw := wid_pos 0
  have h0 : lo 0 = 0 := by unfold lo; omega
  rw [h0] at hw
  have a1 : r < wid 0 := by omega
  have a2 : u < wid 0 := by omega
  have a3 : l < wid 0 := by omega
  have a4 : d < wid 0 := by omega
  unfold lookC
  simp only [h0, Nat.not_lt_zero, ite_false, Nat.sub_zero]
  have hj := mix_lt a2 a3 a4
  obtain ⟨m1, m2, m3⟩ := mix_dec (a := u) a3 a4
  unfold layer0
  rw [ofFn_get (fun r => Array.ofFn (n := wid 0 * wid 0 * wid 0) fun j =>
    ofM ⟨min 8 r, min 8 (j.1 / wid 0 / wid 0), min 8 (j.1 / wid 0 % wid 0), min 8 (j.1 % wid 0)⟩) #[] a1,
    ofFn_get (fun j => ofM ⟨min 8 r, min 8 (j / wid 0 / wid 0), min 8 (j / wid 0 % wid 0), min 8 (j % wid 0)⟩) 0 hj]
  simp only [m1, m2, m3]

end QMate
