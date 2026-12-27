import Black.Check
/-! How the table is found: start with everything, remove what is not closed, row by row, until nothing changes.
Nothing is proved about this; the result is checked by `checkAll`. -/
namespace QBlack

def onLineQ (q : Nat) : Bool :=
  if q < 625 then onl ((q / 25 : Nat) - 12) ((q % 25 : Nat) - 12) 0 0 else q == 631 || q == 644 || q == 657 || q == 670

def tab0 : Tab := Array.ofFn (n := 12 * nCls) fun j => Array.ofFn (n := nQ) fun q => if onLineQ q.1 then 0 else VAL.getD (j.1 / nCls) 0

/-- what the pair (T0, w) demands from the table: list of (index, sets) -/
def demands (S : Tab) (T0 wx wy : Int) : List (Nat × Array Nat) := Id.run do
  let G := allG S T0 wx wy
  let mut res := []
  for i in [0:8] do
    let vx := wx - DX i
    let vy := wy - DY i
    if nrm vx vy ≥ 2 then
      let T := T0 + nrm wx wy - nrm vx vy
      let s := hh T - hh T0
      let mut B := Array.replicate nQ FULL
      for f in [0:nF] do
        let q := QC.getD f 0
        if !onLineQ q then B := B.modify q (· &&& pull s s s s (G.getD f 0))
      res := (row T * nCls + cls vx vy, B) :: res
  let g := meetG G WIDE FULL
  let mut B := Array.replicate nQ FULL
  for c in [0:53] do B := B.modify (625 + c) (· &&& g)
  for f in CORE do
    let x := (rep f).1
    let y := (rep f).2
    if !(x == wx && y == wy) then
      let h := G.getD f 0
      B := B.modify (631 + x).toNat (· &&& h)
      B := B.modify (644 + y).toNat (· &&& h)
      B := B.modify (657 + (x - y)).toNat (· &&& h)
      B := B.modify (670 + (x + y)).toNat (· &&& h)
  let blk := decide (nrm wx wy ≤ 2)
  for q in [0:625] do
    if !onLineQ q then
      let mut a := FULL
      let x : Int := (q / 25 : Nat) - 12
      let y : Int := (q % 25 : Nat) - 12
      let j := nrm (wx - x) (wy - y)
      for i in [0:8] do
        if blk then
          for t in [0:33] do
            if !decide (wx - x = j * DX i ∧ wy - y = j * DY i ∧ 1 ≤ j ∧ j ≤ (t : Int) + 1) then
              a := a &&& G.getD (fine (x + ((t : Int) + 1) * DX i) (y + ((t : Int) + 1) * DY i)) 0
        else a := meetG G (RAY.getD (q * 8 + i) []) a
      B := B.set! q a
  return (row T0 * nCls + cls wx wy, B) :: res

def sweepRow (S : Tab) (r : Nat) : Tab := Id.run do
  let T0 : Int := (r : Int) - 4
  let mut ts := #[]
  for j in [0:361] do
    let wx : Int := (j / 19 : Nat) - 9
    let wy : Int := (j % 19 : Nat) - 9
    if need T0 wx wy then ts := ts.push (Task.spawn fun _ => demands S T0 wx wy)
  let mut S := S
  for t in ts do
    for (i, B) in t.get do
      S := S.modify i fun A => Array.zipWith (· &&& ·) A B
  return S

def sweep (S : Tab) : Tab := (List.range 15).foldl sweepRow S
/-- number of sets that differ -/
def diff (S S' : Tab) : Nat := (List.range S.size).foldl (fun n i => (List.range nQ).foldl (fun n q => if (S.getD i #[]).getD q 0 = (S'.getD i #[]).getD q 0 then n else n+1) n) 0

/-- repeat until nothing changes, at most i times -/
def findTable : Nat → Tab → Tab
  | 0, S => S
  | i+1, S => let S' := sweep S; if diff S S' = 0 then S' else findTable i S'

end QBlack
