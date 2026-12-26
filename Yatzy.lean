import Std
/-!
A finite Yatzy game. A roll draws five independent faces, ignoring fresh dice
at kept positions. Unused random draws pad all paths to the same length.
Mass is total payoff over equally weighted draw sequences. Dividing every
mass by the same positive number of sequences yields the expected score.
-/
namespace Yatzy

abbrev Hand := List Nat
def faces := [1,2,3,4,5,6]
def throws : Nat → List Hand
  | 0 => [[]]
  | n+1 => faces.flatMap fun d => (throws n).map (d :: ·)

def points (h : Hand) (c : Nat) : Nat :=
  let groups := fun k => faces.reverse.filter fun d => h.count d >= k
  let pairs := groups 2
  if c < 6 then (c+1) * h.count (c+1) else
  match c with
  | 6 => 2 * pairs.headD 0
  | 7 => if pairs.length >= 2 then 2 * (pairs.take 2).sum else 0
  | 8 => 3 * (groups 3).headD 0
  | 9 => 4 * (groups 4).headD 0
  | 10 => if pairs.length = 2 ∧ (groups 3).length = 1 then h.sum else 0
  | 11 => if [1,2,3,4,5].all (h.contains ·) then 15 else 0
  | 12 => if [2,3,4,5,6].all (h.contains ·) then 20 else 0
  | 13 => h.sum
  | 14 => if (groups 5).isEmpty then 0 else 50
  | _ => 0

structure State where
  hand : Hand
  free : List Nat
  rolls : Nat
  upper : Nat
  total : Nat

def payoff (s : State) := s.total + if s.upper >= 63 then 50 else 0

inductive Move where
  | score (category : Nat)
  | keep (bits : Nat)

def legal (s : State) : List Move :=
  if s.free.isEmpty then [] else
    s.free.map Move.score ++
    (if s.rolls = 0 then [] else (List.range 32).map Move.keep)

def reroll : Hand → Hand → Nat → Hand
  | d::ds, x::xs, k => (if k%2=1 then d else x) :: reroll ds xs (k/2)
  | _, _, _ => []

def step (s : State) (a : Move) (draw : Hand) : State :=
  match a with
  | .keep k => {s with hand := reroll s.hand draw k, rolls := s.rolls-1}
  | .score c =>
    let p := points s.hand c
    ⟨draw, s.free.erase c, 2, s.upper + (if c<6 then p else 0), s.total+p⟩

-- A choice from any nonempty finite list, with its maximality proof.
def best (f : Move → Nat) (a : Move) : List Move → Move
  | [] => a
  | b::bs => best f (if f a ≥ f b then a else b) bs

theorem maximal (f : Move → Nat) (x : Move) (bs : List Move) (a : Move)
    (hx : x ∈ a::bs) : f x ≤ f (best f a bs) := by
  induction bs generalizing a x with
  | nil =>
    simp at hx
    subst x
    exact Nat.le_refl _
  | cons b bs ih =>
    rw [best]
    have h := ih (if f a ≥ f b then a else b) (if f a ≥ f b then a else b) (by simp)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · apply Nat.le_trans _ h
      split <;> omega
    · apply Nat.le_trans _ h
      split <;> omega
    · exact ih x _ (List.mem_cons_of_mem _ hx)

theorem best_legal (f : Move → Nat) (a : Move) (bs : List Move) :
    best f a bs ∈ a::bs := by
  induction bs generalizing a with
  | nil => simp [best]
  | cons b bs ih =>
    rw [best]
    specialize ih (if f a ≥ f b then a else b)
    simp only [List.mem_cons] at *
    by_cases hb : f a ≥ f b
    · simp only [if_pos hb] at ih ⊢
      exact ih.imp_right Or.inr
    · simp only [if_neg hb] at ih ⊢
      exact Or.inr ih

def mass (v : State → Nat) (s : State) (a : Move) :=
  ((throws 5).map fun d => v (step s a d)).sum

def optimal : Nat → State → Nat
  | 0, s => payoff s
  | n+1, s =>
    match legal s with
    | [] => payoff s * (6^5)^(n+1)
    | a::as => let q := mass (optimal n) s
               q (best q a as)

-- A rival may change its decision based on the complete past.
abbrev History := List (State × Move)
abbrev Policy := History → State → Move

def play (p : Policy) : Nat → History → State → Nat
  | 0, _, s => payoff s
  | n+1, h, s =>
    match legal s with
    | [] => payoff s * (6^5)^(n+1)
    | _::_ =>
      let m := p h s
      mass (play p n ((s,m)::h)) s m

theorem sum_mono (f g : Hand → Nat) (xs : List Hand) (h : ∀ d, f d ≤ g d) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons d ds ih => simpa only [List.map_cons,List.sum_cons] using Nat.add_le_add (h d) ih

theorem optimal_bound (p : Policy)
    (ok : ∀ h s, legal s ≠ [] → p h s ∈ legal s)
    (n : Nat) (h : History) (s : State) :
    play p n h s ≤ optimal n s := by
  induction n generalizing h s with
  | zero => simp [play,optimal]
  | succ n ih =>
    rw [play,optimal]
    cases e : legal s with
    | nil => simp
    | cons a as =>
      have valid := ok h s (by simp [e])
      rw [e] at valid
      apply Nat.le_trans _ (maximal (mass (optimal n) s) (p h s) as a valid)
      exact sum_mono _ _ _ (fun d => ih _ _)

def start (d : Hand) : State := ⟨d,List.range 15,2,0,0⟩

theorem whole_game (p : Policy)
    (ok : ∀ h s, legal s ≠ [] → p h s ∈ legal s) :
    ((throws 5).map (fun d => play p 45 [] (start d))).sum ≤
    ((throws 5).map (fun d => optimal 45 (start d))).sum :=
  sum_mono _ _ _ (fun d => optimal_bound p ok 45 [] (start d))

-- A concrete attaining policy computes the number of remaining decision
-- slots from the history. An unused slot is a dummy draw at terminal.
def greedy (h : History) (s : State) : Move :=
  match legal s with
  | [] => .score 0
  | a::as => best (mass (optimal (44-h.length)) s) a as

theorem greedy_legal (h : History) (s : State) (hne : legal s ≠ []) :
    greedy h s ∈ legal s := by
  unfold greedy
  cases e : legal s with
  | nil => contradiction
  | cons a as => exact best_legal _ _ _

theorem attained (n : Nat) (h : History) (s : State) (len : n+h.length=45) :
    play greedy n h s = optimal n s := by
  induction n generalizing h s with
  | zero => rfl
  | succ n ih =>
    rw [play,optimal]
    cases e : legal s with
    | nil => rfl
    | cons a as =>
      have next : play greedy n ((s,greedy h s)::h) = optimal n := by
        funext t
        exact ih _ t (by simp; omega)
      have choice : greedy h s = best (mass (optimal n) s) a as := by
        simp [greedy,e,show 44-h.length=n by omega]
      change mass (play greedy n ((s,greedy h s)::h)) s (greedy h s) = _
      rw [next,choice]

theorem beats_every_legal_policy (p : Policy)
    (ok : ∀ h s, legal s ≠ [] → p h s ∈ legal s) :
    ((throws 5).map (fun d => play p 45 [] (start d))).sum ≤
    ((throws 5).map (fun d => play greedy 45 [] (start d))).sum := by
  have eq : play greedy 45 [] = optimal 45 := funext fun s => attained 45 [] s rfl
  rw [eq]
  exact whole_game p ok

-- No legal game is cut short by the decision limit.
def budget (s : State) := 3 * s.free.length + s.rolls - 2

theorem decreases (s : State) (a : Move) (d : Hand) (ok : a ∈ legal s) :
    budget (step s a d) < budget s := by
  have ne : s.free ≠ [] := by
    intro e
    simp [legal,e] at ok
  have pos : 0 < s.free.length := by cases h : s.free <;> simp_all
  simp [legal,ne] at ok
  cases a with
  | score c =>
    have mem : c ∈ s.free := by
      simpa using ok
    simp only [budget,step,List.length_erase_of_mem mem]
    omega
  | keep k =>
    have nz : s.rolls ≠ 0 := by
      intro e
      simp [e] at ok
    simp only [budget,step]
    omega

theorem throws_count (n : Nat) : (throws n).length = 6^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [throws,faces,ih,Nat.pow_succ]
    omega

theorem no_categories_left (s : State) (h : budget s = 0) : s.free = [] := by
  unfold budget at h
  have : s.free.length = 0 := by omega
  exact List.length_eq_zero_iff.mp this

theorem initial_budget (d : Hand) : budget (start d) = 45 := by simp [budget,start]
example : reroll [1,2,3,4,4] [6,6,6,6,5] 15 = [1,2,3,4,5] := by decide
example : points [1,2,3,4,5] 11 = 15 := by decide
#print axioms beats_every_legal_policy
#print axioms decreases
end Yatzy
