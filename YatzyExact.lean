import Yatzy

/-! Exact backward induction in the multiset model of solitaire Yatzy.
Each turn reserves three independent five-die draws. Unused dice are
dummy draws, so the common denominator for n turns is 6^(15*n).
The table stores only future points, including the terminal bonus. -/
namespace Yatzy.Exact

-- The original model uses an initial draw and 45 further draw slots.
-- This excludes literal equality even independently of the numerical solver.
theorem impossible_decimal (mass : Nat) :
    mass * 1000000 ≠ 248439989 * 6^(5*46) := by
  intro h
  have e := congrArg (· % 5) h
  dsimp only at e
  rw [Nat.mul_mod] at e
  simp at e

def hands : Nat → Nat → List Hand
  | 0, _ => [[]]
  | n+1, lo => (faces.filter (· ≥ lo)).flatMap fun d =>
      (hands n d).map (d :: ·)

def full := (hands 5 1).toArray
def partials := [4,3,2,1,0].flatMap (hands · 1)
def allHands := full.toList ++ partials
def index (h : Hand) := allHands.idxOf (h.mergeSort)
def children := (partials.map fun h => (faces.map fun d => index (d::h)).toArray).toArray

-- Generate all keeps by *position*, then identify equal retained hands.
def subsets : Hand → List Hand
  | [] => [[]]
  | d::ds => let ss := subsets ds; ss ++ ss.map (d :: ·)
def options := full.map fun h => ((subsets h).eraseDups.map index).toArray
def payouts := full.map fun h => ((List.range 15).map (points h)).toArray
def openBoxes (m : Nat) := (List.range 15).filter (m.testBit ·)
def extra (c p : Nat) := if c < 6 then p else 0
def cap (u : Nat) := min u 63

-- A partial hand has one child per face, including duplicate resulting
-- multisets reached via different paths. Sum before padding.
def draw (v : Array Nat) : Array Nat := Id.run do
  let mut a := v
  for c in children do
    let x := a[c[0]!]! + a[c[1]!]! + a[c[2]!]! + a[c[3]!]! + a[c[4]!]! + a[c[5]!]!
    a := a.push x
  return a

def padding := (allHands.map fun h => 6^h.length : List Nat).toArray

def reroll (v : Array Nat) : Array Nat := Id.run do
  let raw := draw v
  let mut q := Array.emptyWithCapacity raw.size
  for i in [:raw.size] do
    q := q.push (raw[i]! * padding[i]!)
  let mut result := Array.emptyWithCapacity full.size
  for ks in options do
    let mut best := 0
    for k in ks do
      best := max best q[k]!
    result := result.push best
  return result

abbrev Table := Array (Array Nat)

-- Group subtotals by how many attainable future sums miss the bonus.
def sums (m : Nat) : List Nat := Id.run do
  let mut s := [0]
  for c in openBoxes (m%64) do
    s := (s.flatMap fun x => (List.range 6).map fun i => x+(c+1)*i).eraseDups
  return s

def reps (m : Nat) : Array Nat := Id.run do
  let possible := sums m
  let mut a := #[]
  for u in [:64] do
    let misses := (possible.filter fun x => u+x < 63).length
    a := a.push misses
  return a.map (fun k => a.toList.idxOf k)

def rowPlan (m : Nat) : Array Nat × Array Nat := Id.run do
  let r := reps m
  let needed := ((sums (63-m)).map fun u => r[cap u]!).eraseDups
  return (needed.toArray, r.map fun u => needed.idxOf u)

def plans := (Array.range 64).map rowPlan

def row (t : Table) (unit m : Nat) : Array Nat := Id.run do
  let (needed,idx) := plans[m%64]!
  let mut results := #[]
  let cats := (openBoxes m).toArray
  let next := cats.map fun c => t[m-2^c]!
  let pays := (Array.range 51).map (· * unit)
  for u in needed do
    let mut scores := Array.emptyWithCapacity full.size
    for hand in payouts do
      let mut best := 0
      for i in [:cats.size] do
        let c := cats[i]!
        let p := hand[c]!
        let value := pays[p]! + next[i]![cap (u + extra c p)]!
        best := max best value
      scores := scores.push best
    results := results.push (draw (reroll (reroll scores))).back!
  -- Unreachable entries have no callers.
  return idx.map (fun i => results[i]?.getD 0)

def terminal := (Array.range 64).map fun u => if u ≥ 63 then 50 else 0

def solve (n : Nat) : Nat := Id.run do
  let mut table : Table := (Array.replicate (2^n) #[]).set! 0 terminal
  for count in [:n] do
    let unit := 6^(15*count)
    let masks := (Array.range (2^n)).filter fun m => (openBoxes m).length == count+1
    let mut jobs := #[]
    for i in [:masks.size:16] do
      let chunk := masks.extract i (i+16)
      let old := table
      jobs := jobs.push (Task.spawn fun _ => chunk.map fun m => (m,row old unit m))
    let rows := jobs.map Task.get
    for chunk in rows do
      for (m,r) in chunk do
        table := table.set! m r
  return table.back![0]!

end Yatzy.Exact
