import YatzyExact
import YatzyRoll
/-! Local correspondence checks against the ordered dice and scorecard rules.
These are independent of any computed game values. -/
namespace Yatzy.Exact

-- Use a zero as the fresh die in an actual positional reroll, then discard
-- zeroes. Faces run from 1 through 6, so the remaining dice are exactly held.
def physicalKeep (d : Hand) (k : Nat) :=
  index ((Yatzy.reroll d [0,0,0,0,0] k).filter (· != 0))

def checkHand (d : Hand) : Bool :=
  let h := index d
  h < full.size && full[h]! == d.mergeSort &&
  payouts[h]! == ((List.range 15).map (points d)).toArray &&
  (payouts[h]!).all (· ≤ 50) &&
  let masks := List.range 32
  masks.all (fun k => physicalKeep d k == index (held d k)) &&
  let physical := ((List.range 32).map (physicalKeep d)).eraseDups
  physical.mergeSort == options[h]!.toList.mergeSort &&
  options[h]!.all (· < allHands.length)

theorem all_physical_hands : (throws 5).all checkHand = true := by native_decide

def checkChildren (i : Nat) : Bool :=
  let h := partials[i]!
  let k := full.size+i
  children[i]!.size == 6 &&
  (List.range 6).all fun j =>
    let next := children[i]![j]!
    next < k && allHands[next]! == ((j+1)::h).mergeSort

theorem dice_graph :
    full.size = 252 ∧ partials.length = 210 ∧ allHands.getLast? = some [] ∧
    children.size = partials.length ∧ (List.range 210).all checkChildren = true := by
  native_decide

-- The grouping must commute with every individual scoring transition,
-- even when the representative is not itself a reachable subtotal.
def checkPlan (m : Nat) : Bool :=
  let (needed,idx) := plans[m]!
  let live := (sums (63-m)).map cap
  idx.size == 64 && live.all (fun u => idx[u]! < needed.size) &&
  (List.range 64).all fun u =>
    if idx[u]! ≥ needed.size then true else
    let r := needed[idx[u]!]!
    r < 64 && idx[r]! == idx[u]! &&
    terminal[u]! == terminal[r]! &&
    (openBoxes m).all fun c =>
      let (after,lookup) := plans[m-2^c]!
      (List.range 6).all fun n =>
        let gain := (c+1)*n
        let a := lookup[cap (u+gain)]!
        let b := lookup[cap (r+gain)]!
        a < after.size && a == b

theorem bonus_classes : (List.range 64).all checkPlan = true := by native_decide

def checkBoxes (m : Nat) : Bool :=
  let cs := openBoxes m
  (cs.isEmpty == (m == 0)) &&
  cs.all fun c =>
    let n := m-2^c
    n < m && openBoxes n == cs.erase c &&
      n%64 == (if c < 6 then m%64-2^c else m%64)

theorem scorecards : (List.range 32768).all checkBoxes = true := by native_decide

theorem cap_add (x y : Nat) : cap (cap x + y) = cap (x + y) := by
  unfold cap
  omega

theorem dummy_draw (kept : Nat) (h : kept ≤ 5) :
    6^(5-kept) * 6^kept = (6^5 : Nat) := by
  rw [← Nat.pow_add, Nat.sub_add_cancel h]

-- Keeping all five exactly implements the option of using fewer rolls.
theorem keep_all : (Array.range full.size).all (fun i => options[i]!.contains i) = true := by
  native_decide

end Yatzy.Exact

namespace Yatzy.Exact

-- Link the unrounded claim to the same attaining policy from Yatzy.lean.
def policyMass (p : Policy) :=
  ((throws 5).map (fun d => play p 45 [] (start d))).sum

theorem literal_false :
    policyMass greedy * 1000000 ≠ 248439989 * 6^(5*46) :=
  impossible_decimal _

theorem original_optimum :
    (∀ p : Policy, (∀ h s, legal s ≠ [] → p h s ∈ legal s) →
      policyMass p ≤ policyMass greedy) ∧
    policyMass greedy * 1000000 ≠ 248439989 * 6^(5*46) :=
  ⟨beats_every_legal_policy, literal_false⟩

#print axioms original_optimum

-- Check payout inputs and the ranges used by the bonus transition checks.
def checkGains (c : Nat) : Bool :=
  if c < 6 then
    ((full.toList.map (points · c)).eraseDups.mergeSort ==
      (List.range 6).map (fun n => (c+1)*n))
  else full.all fun d => extra c (points d c) == 0

theorem gains : (List.range 15).all checkGains = true := by native_decide
end Yatzy.Exact
