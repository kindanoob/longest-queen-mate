import Rules
/-!
Black's side of the longest king+queen mate on m x n boards: the finite table and the finite check.

Everything is relative to Black's king.  w = White's king, q = White's queen, |.| = max norm, k = moves White has left, T = k - |w|.
A set of wall distances is one natural number with 4096 bits: bit a + 8 b + 64 c + 512 d stands for the codes (a, b, c, d) of the
distances to the left, right, upper and lower wall, where the code of a distance e is min 7 (e - hh T) (and e < hh T is never safe).
-/
namespace QBlack

def nrm (x y : Int) : Int := max (max x (-x)) (max y (-y))

/-- (x,y) and (a,b) are on a common file, rank or diagonal -/
def onl (x y a b : Int) : Bool := decide (x = a ∨ y = b ∨ x - a = y - b ∨ x - a = b - y)

def DX : Nat → Int | 0 => 1 | 1 => 1 | 2 => 0 | 3 => -1 | 4 => -1 | 5 => -1 | 6 => 0 | _ => 1
def DY : Nat → Int | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 1 | 4 => 0 | 5 => -1 | 6 => -1 | _ => -1

/-! ### classes -/

/-- smallest wall distance that can be safe at time T -/
def hh (T : Int) : Int := (max T (-3) + 1) / 2 - 2

/-- row of the table: T = -3, ..., 8; earlier rows are like -3, later ones repeat with period 2 -/
def row (T : Int) : Nat := if T ≤ 8 then (max T (-3) + 3).toNat else (10 + (T + 1) % 2).toNat

def sg (x : Int) : Int := if x < 0 then -1 else if x = 0 then 0 else 1

/-- class of White's king: exact up to distance 3; else side + sign of the smaller coordinate, or corner + difference; and the parity -/
def cls (x y : Int) : Nat :=
  if nrm x y ≤ 3 then ((x + 3) * 7 + (y + 3)).toNat
  else
    let a := max x (-x)
    let b := max y (-y)
    let p := nrm x y % 2
    if a - b ≤ 3 ∧ b - a ≤ 3 then (49 + (a - b + 3) + 7 * (sg x + 1) + 21 * (sg y + 1) + 63 * p).toNat
    else if a < b then (175 + (sg x + 1) + 3 * (sg y + 1) + 9 * p).toNat
    else (193 + (sg y + 1) + 3 * (sg x + 1) + 9 * p).toNat
def nCls : Nat := 211

/-- class of the queen: exact up to distance 12; else the one line with offset at most 6; else none -/
def qcls (x y : Int) : Nat :=
  if nrm x y ≤ 12 then ((x + 12) * 25 + (y + 12)).toNat
  else if -6 ≤ x ∧ x ≤ 6 then (631 + x).toNat
  else if -6 ≤ y ∧ y ≤ 6 then (644 + y).toNat
  else if -6 ≤ x - y ∧ x - y ≤ 6 then (657 + (x - y)).toNat
  else if -6 ≤ x + y ∧ x + y ≤ 6 then (670 + (x + y)).toNat
  else 677
def nQ : Nat := 678

/-- finer class of the queen, used when Black is to move: exact up to 15; else files and ranks with offset at most 7,
diagonals with offset at most 8 (one step of Black's king changes these offsets by at most 1 and 2) -/
def fine (x y : Int) : Nat :=
  if nrm x y ≤ 15 then ((x + 15) * 31 + (y + 15)).toNat
  else if -7 ≤ x ∧ x ≤ 7 then (968 + x).toNat
  else if -7 ≤ y ∧ y ≤ 7 then (983 + y).toNat
  else if -8 ≤ x - y ∧ x - y ≤ 8 then (999 + (x - y)).toNat
  else if -8 ≤ x + y ∧ x + y ≤ 8 then (1016 + (x + y)).toNat
  else 1025
def nF : Nat := 1026

/-- a square of the given fine class -/
def rep (f : Nat) : Int × Int :=
  if f < 961 then ((f / 31 : Nat) - 15, (f % 31 : Nat) - 15)
  else if f < 976 then ((f : Int) - 968, 40)
  else if f < 991 then (40, (f : Int) - 983)
  else if f < 1008 then (40, 40 - ((f : Int) - 999))
  else if f < 1025 then (40, ((f : Int) - 1016) - 40)
  else (40, 17)

/-! ### sets of codes -/

def mkN (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => mkN f n ||| (if f n then 1 <<< n else 0)

/-- digit i of the index c -/
def dig (i c : Nat) : Nat := c / 8 ^ i % 8

def FULL : Nat := mkN (fun _ => true) 4096
def E7 : Array Nat := Array.ofFn (n := 4) fun i => mkN (fun c => dig i c == 7) 4096
def N7 : Array Nat := Array.ofFn (n := 4) fun i => mkN (fun c => dig i c != 7) 4096
def N0 : Array Nat := Array.ofFn (n := 4) fun i => mkN (fun c => dig i c != 0) 4096

/-- codes c for which c + 1 (in digit i) is in S -/
def up (i S : Nat) : Nat := ((S >>> 8 ^ i) &&& N7.getD i 0) ||| (S &&& E7.getD i 0)
/-- codes c for which c - 1 (in digit i) is in S -/
def dn (i S : Nat) : Nat := ((S <<< 8 ^ i) &&& N0.getD i 0) &&& (S ||| N7.getD i 0)

def pl (i : Nat) (s : Int) (S : Nat) : Nat :=
  if s = 0 then S else if s = 1 then up i S else if s = -1 then dn i S else if s = 2 then up i (up i S) else 0

/-- codes (a,b,c,d) for which (a+s1, b+s2, c+s3, d+s4) is in S -/
def pull (s1 s2 s3 s4 : Int) (S : Nat) : Nat := pl 3 s4 (pl 2 s3 (pl 1 s2 (pl 0 s1 S)))

/-- codes with digit i equal to z -/
def eqD (i z : Nat) : Nat := mkN (fun c => dig i c == z) 4096
def ZW : Array Nat := Array.ofFn (n := 28) fun j => eqD (j.1 / 7) (j.1 % 7)
/-- codes at time T for which the distance to wall i is 0 -/
def zw (T : Int) (i : Nat) : Nat := if -6 ≤ hh T ∧ hh T ≤ 0 then ZW.getD (i * 7 + (-hh T).toNat) 0 else 0

def subs (a b : Nat) : Bool := a &&& b == a

/-! ### the table -/

abbrev Tab := Array (Array Nat)
def get (S : Tab) (r c q : Nat) : Nat := (S.getD (r * nCls + c) #[]).getD q 0

/-! ### Black to move: White's king on w (after White's move, k moves left before it, T0 = k - |w|), queen on (x,y) -/

/-- codes for which one of Black's steps in the list leads to a safe position -/
def replies (S : Tab) (T0 wx wy x y : Int) (i : Nat) : Nat :=
  let a := DX i
  let b := DY i
  if nrm (wx - a) (wy - b) < 2 ∨ onl x y a b = true then 0
  else
    let T1 := T0 - 1 + nrm wx wy - nrm (wx - a) (wy - b)
    let s := hh T0 - hh T1
    pull (s + a) (s - a) (s - b) (s + b) (get S (row T1) (cls (wx - a) (wy - b)) (qcls (x - a) (y - b)))

/-- codes for which the square in direction i is outside the board -/
def offb (T0 : Int) (i : Nat) : Nat :=
  (if DX i = -1 then zw T0 0 else 0) ||| (if DX i = 1 then zw T0 1 else 0) ||| (if DY i = 1 then zw T0 2 else 0) |||
    (if DY i = -1 then zw T0 3 else 0)

def staleAt (T0 wx wy x y : Int) (i : Nat) : Nat :=
  if nrm (wx - DX i) (wy - DY i) < 2 ∨ onl x y (DX i) (DY i) = true then FULL else offb T0 i

def join (f : Nat → Nat) : Nat → Nat | 0 => f 0 | n+1 => join f n ||| f (n+1)
def meet (f : Nat → Nat) : Nat → Nat | 0 => f 0 | n+1 => meet f n &&& f (n+1)

/-- codes for which Black has a good answer -/
def gset (S : Tab) (T0 wx wy x y : Int) : Nat :=
  if nrm x y = 1 ∧ 2 ≤ nrm (wx - x) (wy - y) then FULL
  else if nrm x y = 2 ∧ onl x y 0 0 = false then join (replies S T0 wx wy x y) 7 ||| meet (staleAt T0 wx wy x y) 7
  else join (replies S T0 wx wy x y) 7

end QBlack
