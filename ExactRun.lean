import YatzyExact
def main (args : List String) : IO Unit := do
  let n := (args.headD "15").toNat!
  let start ← IO.monoMsNow
  let ans := Yatzy.Exact.solve n
  IO.println s!"{ans} / {6^(15*n)}"
  IO.println s!"scaled by 10^12 (floor) = {ans * 10^12 / 6^(15*n)}"
  IO.println s!"{(← IO.monoMsNow) - start} ms"
