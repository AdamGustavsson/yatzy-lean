import Yatzy
namespace Yatzy.Exact

def held : Hand → Nat → Hand
  | [], _ => []
  | d::ds, k =>
    if k%2=1 then d :: held ds (k/2) else held ds (k/2)

def total (n : Nat) (f : Hand → Nat) := ((throws n).map f).sum

theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem split (n : Nat) (f : Hand → Nat) :
    total (n+1) f = (faces.map fun d => total n (fun t => f (d::t))).sum := by
  simp [total, throws, faces, List.map_append, sum_append, Function.comp_def]

theorem move_front (x : Nat) (xs ys : Hand) :
    (x :: (xs ++ ys)).Perm (xs ++ x::ys) := by
  induction xs with
  | nil => exact .refl _
  | cons a as ih => exact (List.Perm.swap a x _).trans (ih.cons a)

def Symmetric (f : Hand → Nat) := ∀ a b, a.Perm b → f a = f b

theorem held_length (ds : Hand) (k : Nat) : (held ds k).length ≤ ds.length := by
  induction ds generalizing k with
  | nil => simp [held]
  | cons d ds ih =>
    specialize ih (k/2)
    rw [held]
    split <;> simp only [List.length_cons] <;> omega

theorem factor (a : Nat) (f : Nat → Nat) (xs : List Nat) :
    (xs.map fun d => a * f d).sum = a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

-- Sum over physical dice, including draws ignored at kept positions.
-- For any permutation-invariant continuation the same sum is obtained
-- by drawing only the missing dice and padding with a power of six.
theorem ordered_reroll (ds : Hand) (k : Nat) (f : Hand → Nat) (hf : Symmetric f) :
    total ds.length (fun fresh => f (Yatzy.reroll ds fresh k)) =
    6^(held ds k).length * total (ds.length - (held ds k).length)
      (fun fresh => f (held ds k ++ fresh)) := by
  induction ds generalizing k f with
  | nil => simp [total,throws,held,Yatzy.reroll]
  | cons d ds ih =>
    have step (x : Nat) := ih (k/2) (fun xs => f (x::xs))
      (fun _ _ hp => hf _ _ (hp.cons x))
    rw [List.length_cons,split,held]
    by_cases keep : k%2=1
    · simp only [keep, if_true, Yatzy.reroll, List.length_cons, List.cons_append,
        Nat.succ_sub_succ_eq_sub, step d, Nat.pow_succ]
      simp only [faces,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      rw [Nat.mul_right_comm]
      omega
    · have len := held_length ds (k/2)
      have e : ds.length+1 - (held ds (k/2)).length =
          ds.length - (held ds (k/2)).length + 1 := by omega
      simp only [keep, if_false, Yatzy.reroll, e, step]
      rw [factor, split]
      congr 2
      apply List.map_congr_left
      intro x _
      exact congrArg (total _) (funext fun ys => hf _ _ (move_front x _ ys))

#print axioms ordered_reroll
end Yatzy.Exact
