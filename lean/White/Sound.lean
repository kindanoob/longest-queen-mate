import White.Step
namespace QMate

/-! ### the masks -/

def zz (g : Geo) : Nat :=
  (if g.r = 0 then 1 else 0) + (if g.u = 0 then 2 else 0) + (if g.l = 0 then 4 else 0) + (if g.d = 0 then 8 else 0)

/-- same as `usable`, in terms of the four bits "wall directly at the right / above / at the left / below" -/
def usz (z i : Nat) : Bool :=
  !(D1 i == 1 && z % 2 == 1) && !(D2 i == 1 && z / 2 % 2 == 1) && !(D1 i == -1 && z / 4 % 2 == 1) && !(D2 i == -1 && z / 8 % 2 == 1)

theorem zz_bits (g : Geo) : zz g < 16 ∧ (zz g % 2 = 1 ↔ g.r = 0) ∧ (zz g / 2 % 2 = 1 ↔ g.u = 0) ∧ (zz g / 4 % 2 = 1 ↔ g.l = 0) ∧
    (zz g / 8 % 2 = 1 ↔ g.d = 0) := by
  unfold zz
  by_cases h1 : g.r = 0 <;> by_cases h2 : g.u = 0 <;> by_cases h3 : g.l = 0 <;> by_cases h4 : g.d = 0 <;> simp [h1, h2, h3, h4]

theorem usz_iff (g : Geo) (i : Nat) : usz (zz g) i = true ↔
    (D1 i = 1 → g.r ≠ 0) ∧ (D2 i = 1 → g.u ≠ 0) ∧ (D1 i = -1 → g.l ≠ 0) ∧ (D2 i = -1 → g.d ≠ 0) := by
  obtain ⟨_, h1, h2, h3, h4⟩ := zz_bits g
  unfold usz
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, h1, h2, h3, h4]
  by_cases a1 : D1 i = 1 <;> by_cases a2 : D2 i = 1 <;> by_cases a3 : D1 i = -1 <;> by_cases a4 : D2 i = -1 <;> simp [a1, a2, a3, a4]

/-- a corner, or a board with only one row or column -/
def corner (z : Nat) : Bool := (z % 2 == 1 || z / 4 % 2 == 1) && (z / 2 % 2 == 1 || z / 8 % 2 == 1) || z == 5 || z == 10

def baseP (w1 w2 c1 c2 : Int) : Bool := !near w1 w2 0 0 && !decide (c1 = w1 ∧ c2 = w2) && !decide (c1 = 0 ∧ c2 = 0)
def passP (i : Nat) (w1 w2 c1 c2 : Int) : Bool :=
  decide (-7 ≤ w1 - D1 i ∧ w1 - D1 i ≤ 7 ∧ -7 ≤ w2 - D2 i ∧ w2 - D2 i ≤ 7) && !decide (c1 = D1 i ∧ c2 = D2 i)
def blkP (i : Nat) (w1 w2 c1 c2 : Int) : Bool :=
  near w1 w2 (D1 i) (D2 i) || (!decide (c1 = D1 i ∧ c2 = D2 i) && att w1 w2 c1 c2 (D1 i) (D2 i))
def anyD (f : Nat → Bool) : Nat → Bool | 0 => f 0 | n+1 => anyD f n || f (n+1)
def noStP (z : Nat) (w1 w2 c1 c2 : Int) : Bool :=
  att w1 w2 c1 c2 0 0 || (if inn c1 && inn c2 then anyD (fun i => usz z i && !near w1 w2 (D1 i) (D2 i) && !att w1 w2 c1 c2 (D1 i) (D2 i)) 7 else !corner z)
def kinP (i : Nat) (w1 w2 _ _ : Int) : Bool := decide (-7 ≤ w1 + D1 i ∧ w1 + D1 i ≤ 7 ∧ -7 ≤ w2 + D2 i ∧ w2 + D2 i ≤ 7)
def cinP (i : Nat) (_ _ c1 c2 : Int) : Bool := decide (-8 ≤ c1 + D1 i ∧ c1 + D1 i ≤ 8 ∧ -8 ≤ c2 + D2 i ∧ c2 + D2 i ≤ 8)
def staP (i : Nat) (_ _ c1 c2 : Int) : Bool :=
  (inn c1 && inn c2) || (decide (D2 i = 0) && (inn c1 || decide (c1 = -8 * D1 i))) || (decide (D1 i = 0) && (inn c2 || decide (c2 = -8 * D2 i)))
def vacP (w1 w2 c1 c2 : Int) : Bool := !baseP w1 w2 c1 c2 || att w1 w2 c1 c2 0 0
def onRP (r : Nat) (w1 _ c1 _ : Int) : Bool := decide (r < 8 → w1 ≤ r ∧ c1 ≤ r)
def onUP (r : Nat) (_ w2 _ c2 : Int) : Bool := decide (r < 8 → w2 ≤ r ∧ c2 ≤ r)
def onLP (r : Nat) (w1 _ c1 _ : Int) : Bool := decide (r < 8 → -(r : Int) ≤ w1 ∧ -(r : Int) ≤ c1)
def onDP (r : Nat) (_ w2 _ c2 : Int) : Bool := decide (r < 8 → -(r : Int) ≤ w2 ∧ -(r : Int) ≤ c2)

/-- a list of masks, stored once -/
def tab (f : Nat → Nat) (n : Nat) : Array Nat := Array.ofFn (n := n) (fun i => f i.1)
theorem tab_get (f : Nat → Nat) {n i : Nat} (h : i < n) : (tab f n).getD i 0 = f i := by
  unfold tab; simp [Array.getD, h]

attribute [irreducible] tab

def baseM : Nat := mk baseP
def vacM : Nat := mk vacP
def passM : Array Nat := tab (fun i => mk (passP i)) 8
def blkM : Array Nat := tab (fun i => mk (blkP i)) 8
def noStM : Array Nat := tab (fun z => mk (noStP z)) 16
def kinM : Array Nat := tab (fun i => mk (kinP i)) 8
def cinM : Array Nat := tab (fun i => mk (cinP i)) 8
def staM : Array Nat := tab (fun i => mk (staP i)) 8
def onRM : Array Nat := tab (fun i => mk (onRP i)) 9
def onUM : Array Nat := tab (fun i => mk (onUP i)) 9
def onLM : Array Nat := tab (fun i => mk (onLP i)) 9
def onDM : Array Nat := tab (fun i => mk (onDP i)) 9
def ofRM : Array Nat := tab (fun i => mk (fun a b c d => !onRP i a b c d)) 9
def ofUM : Array Nat := tab (fun i => mk (fun a b c d => !onUP i a b c d)) 9
def ofLM : Array Nat := tab (fun i => mk (fun a b c d => !onLP i a b c d)) 9
def ofDM : Array Nat := tab (fun i => mk (fun a b c d => !onDP i a b c d)) 9

/-! ### one cell -/

/-- both pieces on the board and on allowed squares -/
def okM (g : Geo) : Nat := baseM &&& onRM.getD g.r 0 &&& onUM.getD g.u 0 &&& onLM.getD g.l 0 &&& onDM.getD g.d 0
def ofM (g : Geo) : Nat := vacM ||| ofRM.getD g.r 0 ||| ofUM.getD g.u 0 ||| ofLM.getD g.l 0 ||| ofDM.getD g.d 0

/-- Black to move and lost; V i is the winning set after Black's king has stepped in direction i -/
def lostS (g : Geo) (V : Nat → Nat) : Nat :=
  okM g &&& noStM.getD (zz g) 0 &&&
    meet (fun i => if usz (zz g) i then (shi (trk i (V i)) (-(289 * D1 i + 4335 * D2 i)) &&& passM.getD i 0) ||| blkM.getD i 0 else full) 7

def kings (L : Nat) : Nat := join (fun i => shi L (289 * D1 i + 4335 * D2 i) &&& kinM.getD i 0) 7

def ray (i L fo : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => shi (L ||| (ray i L fo n &&& fo)) (D1 i + 17 * D2 i) &&& cinM.getD i 0

def queens (L fo : Nat) : Nat := join (fun i => ray i L fo 16 &&& staM.getD i 0) 7

def cell (g : Geo) (V : Nat → Nat) : Nat :=
  let L := lostS g V
  ofM g ||| kings L ||| queens L (okM g)

/-! ### what the sets mean -/

/-- every placement in S is won for White within k moves, when Black's king is on b -/
def SoundS (m n k : Nat) (b : Sq) (S : Nat) : Prop :=
  ∀ w1 w2 q1 q2 : Int, (-7 ≤ w1 ∧ w1 ≤ 7 ∧ -7 ≤ w2 ∧ w2 ≤ 7) → mem S w1 w2 (clamp q1) (clamp q2) = true →
    Legal m n (b.1 + w1, b.2 + w2) (b.1 + q1, b.2 + q2) b → Win m n k (b.1 + w1, b.2 + w2) (b.1 + q1, b.2 + q2) b

/-- Black to move and lost within k further White moves -/
def LostP (m n k : Nat) (W Q B : Sq) : Prop :=
  OnBoard m n W ∧ W ≠ Q ∧ Q ≠ B ∧ ¬Near W B ∧ (Sees W Q B ∨ ∃ B', BMove m n W Q B B') ∧
    ∀ B', BMove m n W Q B B' → B' ≠ Q ∧ Win m n k W Q B'

def GeoOK (m n : Nat) (b : Sq) (g : Geo) : Prop :=
  (g.r : Int) = min 8 (m - 1 - b.1) ∧ (g.u : Int) = min 8 (n - 1 - b.2) ∧ (g.l : Int) = min 8 b.1 ∧ (g.d : Int) = min 8 b.2

theorem sees_tr {b1 b2 x1 x2 q1 q2 t1 t2 : Int} :
    Sees (b1 + x1, b2 + x2) (b1 + q1, b2 + q2) (b1 + t1, b2 + t2) ↔ Sees (x1, x2) (q1, q2) (t1, t2) := by
  constructor
  · rintro ⟨d, hd, k, k0, e1, e2, h⟩
    simp only at e1 e2 h
    exact ⟨d, hd, k, k0, by simp only; omega, by simp only; omega, fun j a b c => h j a b (by simp only at c; omega)⟩
  · rintro ⟨d, hd, k, k0, e1, e2, h⟩
    simp only at e1 e2 h
    exact ⟨d, hd, k, k0, by simp only; omega, by simp only; omega, fun j a b c => h j a b (by simp only at c; omega)⟩

end QMate
