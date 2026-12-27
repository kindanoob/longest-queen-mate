import QueenMate
/-! Runs the two long computations of the proof as an ordinary program. -/

def report (name : String) (run : Unit → Bool) : IO Bool := do
  IO.println s!"{name}: running, this takes a few minutes ..."
  (← IO.getStdout).flush
  let start ← IO.monoMsNow
  let ok := run ()
  IO.println s!"{name}: {if ok then "true" else "FALSE"} ({((← IO.monoMsNow) - start) / 1000} seconds)"
  (← IO.getStdout).flush
  return ok

def main : IO UInt32 := do
  let white ← report "White's side, whiteCheck 41" fun _ => QMate.whiteCheck 41
  let black ← report "Black's side, blackCheck 40 9" fun _ => QBlack.blackCheck 40 9
  if white && black then
    IO.println "BOTH TRUE"
    return 0
  IO.println "NOT PROVED: a computation gave false"
  return 1
