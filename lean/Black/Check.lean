import Black.Defs
/-! The finite check: the table is closed under "White moves, Black has a good answer". -/
namespace QBlack

/-- queen class of the square standing for fine class f -/
def qc (f : Nat) : Nat := qcls (rep f).1 (rep f).2
def QC : Array Nat := Array.ofFn (n := nF) fun f => qc f.1

def allG (S : Tab) (T0 wx wy : Int) : Array Nat := Array.ofFn (n := nF) fun f => gset S T0 wx wy (rep f.1).1 (rep f.1).2

/-- White's king came to (wx,wy) by the step i -/
def kingOK (S : Tab) (G : Array Nat) (T0 wx wy : Int) (i : Nat) : Bool :=
  let vx := wx - DX i
  let vy := wy - DY i
  if nrm vx vy < 2 then true
  else
    let T := T0 + nrm wx wy - nrm vx vy
    let s := hh T - hh T0
    let A := S.getD (row T * nCls + cls vx vy) #[]
    (List.range nF).all fun f => let a := A.getD (QC.getD f 0) 0; a == 0 || subs a (pull s s s s (G.getD f 0))

/-- squares (as fine classes) reached from the square with exact class q in direction i -/
def ray (q i : Nat) : List Nat :=
  ((List.range 33).map fun (t : Nat) => fine ((q / 25 : Nat) - 12 + ((t : Int) + 1) * DX i) ((q % 25 : Nat) - 12 + ((t : Int) + 1) * DY i)).eraseDups
def RAY : Array (List Nat) := Array.ofFn (n := 5000) fun j => ray (j.1 / 8) (j.1 % 8)

def meetG (G : Array Nat) : List Nat → Nat → Nat
  | [], a => a
  | f :: fs, a => meetG G fs (a &&& G.getD f 0)

/-- moves of a queen whose square is known, White's king does not block -/
def nearOK (A G : Array Nat) (q : Nat) : Bool :=
  let a := A.getD q 0
  a == 0 || (List.range 8).all fun i => subs a (meetG G (RAY.getD (q * 8 + i) []) a)

/-- the same with White's king next to Black's king's neighbours: the queen stops before it -/
def nearW (A G : Array Nat) (wx wy : Int) (q : Nat) : Bool :=
  let a := A.getD q 0
  let x : Int := (q / 25 : Nat) - 12
  let y : Int := (q % 25 : Nat) - 12
  let j := nrm (wx - x) (wy - y)
  a == 0 || (List.range 8).all fun i => (List.range 33).all fun (t : Nat) =>
    decide (wx - x = j * DX i ∧ wy - y = j * DY i ∧ 1 ≤ j ∧ j ≤ (t : Int) + 1) ||
      subs a (G.getD (fine (x + ((t : Int) + 1) * DX i) (y + ((t : Int) + 1) * DY i)) 0)

/-- squares every far queen may reach -/
def wideF (f : Nat) : Bool := decide (961 ≤ f) || decide (7 ≤ max (rep f).1 (-(rep f).1) + max (rep f).2 (-(rep f).2))
def WIDE : List Nat := (List.range nF).filter wideF
def CORE : List Nat := (List.range nF).filter fun f => !wideF f

def farOK (A G : Array Nat) (wx wy : Int) : Bool :=
  let g := meetG G WIDE FULL
  ((List.range 53).all fun c => subs (A.getD (625 + c) 0) g) &&
  CORE.all fun f => let x := (rep f).1; let y := (rep f).2; let h := G.getD f 0
    decide (x = wx ∧ y = wy) || (subs (A.getD (631 + x).toNat 0) h && subs (A.getD (644 + y).toNat 0) h &&
      subs (A.getD (657 + (x - y)).toNat 0) h && subs (A.getD (670 + (x + y)).toNat 0) h)

def queenOK (S : Tab) (G : Array Nat) (T0 wx wy : Int) : Bool :=
  let A := S.getD (row T0 * nCls + cls wx wy) #[]
  farOK A G wx wy && (if nrm wx wy ≤ 2 then (List.range 625).all (nearW A G wx wy) else (List.range 625).all (nearOK A G))

/-- everything for one position of White's king after White's move -/
def cellOK (S : Tab) (T0 wx wy : Int) : Bool :=
  let G := allG S T0 wx wy
  (List.range 8).all (kingOK S G T0 wx wy) && queenOK S G T0 wx wy

/-- is the pair (T0, w) needed? -/
def need (T0 wx wy : Int) : Bool := decide (2 ≤ nrm wx wy ∧ (5 ≤ nrm wx wy ∨ 1 ≤ T0 + nrm wx wy))

def cellJ (S : Tab) (j : Nat) : Bool :=
  let T0 : Int := (j / 361 : Nat) - 4
  let wx : Int := (j % 361 / 19 : Nat) - 9
  let wy : Int := (j % 19 : Nat) - 9
  !need T0 wx wy || cellOK S T0 wx wy

/-- codes at row r with all distances at least 0 -/
def VAL : Array Nat := Array.ofFn (n := 12) fun r => mkN (fun c => (List.range 4).all fun i => decide (-hh ((r.1 : Int) - 3) ≤ (dig i c : Nat))) 4096

def validOK (S : Tab) : Bool :=
  (List.range 12).all fun r => (List.range nCls).all fun c => (List.range nQ).all fun q => subs (get S r c q) (VAL.getD r 0)

def checkAll (S : Tab) : Bool :=
  ((List.range (361 * 15)).map fun j => Task.spawn fun _ => cellJ S j).all Task.get && validOK S

end QBlack
