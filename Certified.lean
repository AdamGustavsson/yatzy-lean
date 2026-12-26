import YatzyExact
import YatzyRoll
namespace Yatzy.Exact.Cert

@[inline] def rd {α} [Inhabited α] (a : Array α) (i : Nat) : α := a[i]?.getD default

@[inline] def peak {α} (xs : List α) (f : α → Nat) :=
  xs.foldl (fun b x => max b (f x)) 0

def loc (h : Hand) := (hands h.length 1).idxOf h.mergeSort

def edges := (Array.range 6).map fun n =>
  (hands (5-n) 1).toArray.map fun h =>
    (faces.map fun d => loc (h ++ [d])).toArray

abbrev Vec := Array Nat

def extend (n : Nat) (v : Vec) : Vec :=
  (rd edges n).map fun c =>
    rd v (rd c 0) + rd v (rd c 1) + rd v (rd c 2) +
    rd v (rd c 3) + rd v (rd c 4) + rd v (rd c 5)

def level (v : Vec) : Nat → Vec
  | 0 => v
  | n+1 => extend (n+1) (level v n)

def key (h : Hand) := (5-h.length,loc h)
def keeps := full.map fun d => ((List.range 32).map fun k => key (held d k)).eraseDups

def stages (v : Vec) :=
  let a := extend 1 v
  let b := extend 2 a
  let c := extend 3 b
  let d := extend 4 c
  #[v,a,b,c,d,extend 5 d]

def weighted (v : Vec) :=
  let a := stages v
  (Array.range 6).map fun n =>
  let w := 6^(5-n)
  (rd a n).map (· * w)

def redo (v : Vec) :=
  let q := weighted v
  keeps.map fun ks => peak ks fun k => rd (rd q k.1) k.2

def finish (v : Vec) := rd (level (redo (redo v)) 5) (loc [])

def needed (b : Nat) := (rd plans b).1
def slot (b u : Nat) := rd (rd plans b).2 (cap u)
def readCard (t : Table) (m u : Nat) := rd (rd t m) (slot (m%64) u)

def scoreVec (t : Table) (n m r : Nat) : Vec :=
  let rewards := (Array.range 51).map fun p => p * (6^5)^(3*n)
  let cats := openBoxes m
  payouts.map fun h => peak cats fun c =>
    let p := rd h c
    readCard t (m-2^c) (r+extra c p) + rd rewards p

def layer (t : Table) (n : Nat) : Table :=
  let jobs := (Array.range 32768).map fun m =>
    if (openBoxes m).length = n+1 then
      Task.spawn fun _ => (needed (m%64)).map fun r => finish (scoreVec t n m r)
    else Task.pure #[]
  jobs.map Task.get

def cards : Nat → Table
  | 0 => #[(needed 0).map fun r => if r ≥ 63 then 50 else 0]
  | n+1 => layer (cards n) n

end Yatzy.Exact.Cert
