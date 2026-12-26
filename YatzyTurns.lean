import YatzyPadding

/-! The reference turn recurrence. No score tables, caches or sorted dice.
Its units are the same as those of the compressed numerical computation. -/
namespace Yatzy.Exact

abbrev CardValue := List Nat → Nat → Nat
abbrev D : Nat := 6^5

def beginTurn (cs : List Nat) (u : Nat) (d : Hand) : State :=
  ⟨d, cs, 2, u, 0⟩

def takeBest (s : State) (q : Move → Nat) : Nat :=
  match legal s with
  | [] => 0
  | a::as => q (best q a as)

-- n further turns, r rerolls still available on this turn.
def scoreValue (v : CardValue) (n r : Nat) (s : State) (c : Nat) :=
  let p := points s.hand c
  (v (s.free.erase c) (s.upper + if c < 6 then p else 0) +
    p * D^(3*n)) * D^r

def choose (v : CardValue) (n : Nat) : Nat → State → Nat
  | 0, s => takeBest s fun
    | .score c => scoreValue v n 0 s c
    | .keep _ => 0
  | r+1, s => takeBest s fun
    | .score c => scoreValue v n (r+1) s c
    | .keep k => mass (choose v n r) s (.keep k)

def turns : Nat → CardValue
  | 0 => fun _ u => if u ≥ 63 then 50 else 0
  | n+1 => fun cs u =>
    ((throws 5).map fun d => choose (turns n) n 2 (beginTurn cs u d)).sum

def Represents (n : Nat) (v : CardValue) : Prop :=
  ∀ cs : List Nat, cs.length = n → ∀ u : Nat,
    ((throws 5).map fun d => optimal (3*n) (beginTurn cs u d)).sum = v cs u * D

theorem score_correct {n : Nat} {v : CardValue} (hv : Represents n v)
    (r : Nat) (s : State) (len : s.free.length = n+1)
    (zero : s.total = 0) (c : Nat) (mem : c ∈ s.free) :
    mass (optimal (3*n+r)) s (.score c) = scoreValue v n r s c * D := by
  let cs := s.free.erase c
  let p := points s.hand c
  let u := s.upper + if c < 6 then p else 0
  have hc : cs.length = n := by simp [cs,List.length_erase_of_mem mem,len]
  have same (d : Hand) : step s (.score c) d = addPoints (beginTurn cs u d) p := by
    simp [step,addPoints,beginTurn,cs,p,u,zero]
  have one (d : Hand) :
      optimal (3*n+r) (step s (.score c) d) =
        (optimal (3*n) (beginTurn cs u d) + p*D^(3*n)) * D^r := by
    rw [same,horizon _ (3*n) r, past_points]
    simp [budget,addPoints,beginTurn,hc]
  unfold mass
  rw [scale_sum _ _ _ _ one,offset_sum _ (fun d => optimal (3*n) (beginTurn cs u d))
      _ (p*D^(3*n)) (fun _ => rfl),hv cs hc u,throws_count]
  change (v cs u * D + p * D^(3*n) * D) * D^r = (v cs u + p * D^(3*n)) * D^r * D
  rw [← Nat.add_mul,Nat.mul_right_comm]

theorem best_scaled (s : State) (ne : s.free ≠ []) (n : Nat) (q : Move → Nat)
    (h : ∀ a ∈ legal s, mass (optimal n) s a = q a * D) :
    optimal (n+1) s = takeBest s q * D := by
  rw [optimal,takeBest]
  cases e : legal s with
  | nil => simp [legal,ne] at e
  | cons a as =>
    rw [e] at h
    exact best_transform q (mass (optimal n) s) (· * D) (fun _ _ hle => Nat.mul_le_mul_right _ hle) a as h

theorem choose_correct {n : Nat} {v : CardValue} (hv : Represents n v)
    (r : Nat) (s : State) (len : s.free.length = n+1)
    (zero : s.total = 0) (left : s.rolls = r) :
    optimal (3*n+r+1) s = choose v n r s * D := by
  have ne : s.free ≠ [] := by intro e; simp [e] at len
  induction r generalizing s with
  | zero =>
    rw [choose]
    apply best_scaled s ne
    intro a ha
    cases a with
    | score c => exact score_correct hv 0 s len zero c (by simpa [legal,ne,left] using ha)
    | keep k => simp [legal,ne,left] at ha
  | succ r ih =>
    rw [choose]
    apply best_scaled s ne
    intro a ha
    cases a with
    | score c => exact score_correct hv (r+1) s len zero c (by simpa [legal,ne,left] using ha)
    | keep k =>
      rw [← Nat.add_assoc]
      apply scale_sum
      intro d
      exact ih (step s (.keep k) d) len zero (by simp [step,left]) ne

theorem turns_correct (n : Nat) : Represents n (turns n) := by
  induction n with
  | zero =>
    intro cs _ u
    have e (d : Hand) : optimal (3*0) (beginTurn cs u d) = 0 + turns 0 cs u := by
      simp [optimal,beginTurn,payoff,turns]
    rw [offset_sum _ (fun _ => 0) _ _ e,throws_count]
    have z (ds : List Hand) : (ds.map fun _ => (0:Nat)).sum = 0 := by
      induction ds <;> simp_all only [List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Nat.zero_add]
    rw [z,Nat.zero_add]
  | succ n ih =>
    intro cs len u
    rw [show 3*(n+1) = 3*n+2+1 by omega,turns]
    apply scale_sum
    intro d
    exact choose_correct ih 2 (beginTurn cs u d) len rfl rfl

def referenceMass := turns 15 (List.range 15) 0

theorem transfer (f g : State → Nat) (a b : Hand → State) (x : Nat)
    (fg : f = g) (ab : a = b)
    (h : ((throws 5).map fun d => g (b d)).sum = x * D) :
    ((throws 5).map fun d => f (a d)).sum = x * D := by
  rw [fg,ab,h]

theorem attained_turns :
    ((throws 5).map (fun d => play greedy 45 [] (start d))).sum = turns 15 (List.range 15) 0 * D := by
  have eq : play greedy 45 [] = optimal 45 := funext fun s => attained 45 [] s rfl
  have same : optimal 45 = optimal (3*15) := congrArg optimal (show 45 = 3*15 from rfl)
  exact transfer (play greedy 45 []) (optimal (3*15)) start (beginTurn (List.range 15) 0)
    (turns 15 (List.range 15) 0) (eq.trans same) rfl (turns_correct 15 (List.range 15) (by simp) 0)

theorem turn_bound (p : Policy) (ok : ∀ h s, legal s ≠ [] → p h s ∈ legal s) :
    ((throws 5).map (fun d => play p 45 [] (start d))).sum ≤ turns 15 (List.range 15) 0 * D := by
  exact Nat.le_trans (beats_every_legal_policy p ok) (Nat.le_of_eq attained_turns)

#print axioms attained_turns
#print axioms turn_bound
end Yatzy.Exact
