import White.Near
import White.Run
/-! The hand-over check for one layer of the table. -/
namespace QMate

/-- the numbers of the check, from the wall distances of Black's king -/
def invAt (k r u l d : Nat) (w1 w2 : Int) : Inv :=
  let s : Int := ((l + r + 1) / 2 : Nat)
  let odd : Bool := (l + r + 1) % 2 == 1
  let g : Int := (d : Int) + u - l - r
  let zx : Int := (l : Int) - r
  let zy : Int := (d : Int) - u
  { w1 := w1, w2 := w2
    A := (k : Int) + 2 + w2 - u - s - (if odd = true ∧ g ≤ 1 then 1 else 0)
    Z := l + w1 - d - w2
    dx := w1 - tt zx
    dy := w2 - tt zy
    H := u + 1 - s - w2
    l9 := min (l : Int) 9
    sp := decide ((odd = false ∧ g ≤ 1) ∨ (odd = true ∧ (g = 0 ∨ g = 2)))
    xp := decide (tt (zx + 2) = tt zx)
    xm := decide (tt (zx - 2) = tt zx)
    yp := decide (tt (zy + 2) = tt zy)
    ym := decide (tt (zy - 2) = tt zy) }

/-- hand-over offsets of White's king -/
def handW (w1 w2 : Int) : Bool :=
  decide (((w1 ≤ -5 ∨ 5 ≤ w1 ∨ w2 ≤ -5 ∨ 5 ≤ w2) ∧ ¬(w1 = -6 ∧ w2 = -6)) ∨ (w1 = -4 ∧ w2 = -4))
/-- offsets of kings that start close together -/
def closeW (w1 w2 : Int) : Bool :=
  decide (-4 ≤ w1 ∧ w1 ≤ 4 ∧ -4 ≤ w2 ∧ w2 ≤ 4 ∧ (w1 ≤ -2 ∨ 2 ≤ w1 ∨ w2 ≤ -2 ∨ 2 ≤ w2))

/-- all placements with one of these offsets -/
def handM : Nat := mk fun w1 w2 _ _ => decide (-6 ≤ w1 ∧ w1 ≤ 6 ∧ -6 ≤ w2 ∧ w2 ≤ 6) && (handW w1 w2 || closeW w1 w2)

/-- the claimed bound, from the wall distances -/
def bound (r u l d : Nat) : Nat := d + u + (l + r + 1) / 2 - 2 + (if (l + r + 1) % 2 = 1 ∧ d + u ≤ l + r + 1 then 1 else 0)

def cellOK (S : Nat) (k r u l d : Nat) : Bool :=
  (S &&& handM == handM) ||
  (List.range 13).all fun i => (List.range 13).all fun j =>
    let w1 : Int := (i : Int) - 6
    let w2 : Int := (j : Int) - 6
    (!handW w1 w2 || nearOK (slice S w1 w2) (invAt k r u l d w1 w2)) &&
    (!closeW w1 w2 || !decide (bound r u l d ≤ k) || slice S w1 w2 == full289)

/-- boards and places of Black's king for which the bound can matter in layer k -/
def pre (k r u l d : Nat) : Bool :=
  decide (8 ≤ l + r + 1 ∧ l + r ≤ d + u ∧ ¬((l + r + 1) % 2 = 0 ∧ l + r = d + u) ∧
    ((u + (l + r + 1) / 2 ≤ k ∧ (d ≤ cap k + 1 ∨ d + u ≤ l + r + 3 ∨ d + u + (l + r + 1) / 2 ≤ k + l + 5)) ∨ d + u + (l + r + 1) / 2 + 1 ≤ k + l ∨ d + u + (l + r + 1) / 2 ≤ k + 2))

def rng (k : Nat) (f : Nat → Bool) : Bool := (List.range (2 * k + 21 - lo k)).all fun i => f (lo k + i)

def chkN (E : Edge) (k : Nat) (L : Tab) : Bool :=
  ((List.range (2 * k + 21 - lo k)).map fun i => Task.spawn fun _ => rng k fun l =>
    if k + 2 < (l + (lo k + i) + 1) / 2 then true
    else rng k fun u => rng k fun d => !pre k (lo k + i) u l d || cellOK (look E L k (lo k + i) u l d) k (lo k + i) u l d).all Task.get

/-- the corner lemma needs layers 4 and 5 -/
def chkC (E : Edge) (k : Nat) (L : Tab) : Bool :=
  if k = 4 ∨ k = 5 then
    (List.range 2).all fun b => (List.range 3).all fun r => (List.range 4).all fun u => (List.range 7).all fun X => (List.range 7).all fun Y =>
      !decide (max X Y = k + 1 ∧ 7 ≤ u + 6 + b) || mem (look E L k (r + 7) (u + 6) 0 b) X ((Y : Int) - b) 1 (3 - (b : Int))
  else true

end QMate
