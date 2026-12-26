import Yatzy
namespace Yatzy.Exact

-- A common additive or multiplicative change in every legal action's value
-- passes through maximization, even when actions tie.
theorem best_transform (v w : Move → Nat) (f : Nat → Nat)
    (mono : ∀ i j, i ≤ j → f i ≤ f j) (a : Move) (as : List Move)
    (h : ∀ x ∈ a::as, w x = f (v x)) :
    w (best w a as) = f (v (best v a as)) := by
  apply Nat.le_antisymm
  · rw [h _ (best_legal w a as)]
    exact mono _ _ (maximal v _ as a (best_legal w a as))
  · rw [← h _ (best_legal v a as)]
    exact maximal w _ as a (best_legal v a as)

theorem scale_sum (ds : List Hand) (v w : Hand → Nat) (m : Nat)
    (h : ∀ d, w d = v d * m) :
    (ds.map w).sum = (ds.map v).sum * m := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp only [List.map_cons,List.sum_cons,ih,h,Nat.add_mul]

-- Shortening the unused suffix of a game cannot affect its expectation.
theorem horizon (s : State) (n k : Nat) (h : budget s ≤ n) :
    optimal (n+k) s = optimal n s * (6^5)^k := by
  induction n generalizing s with
  | zero =>
    have e : legal s = [] := by simp [legal,no_categories_left s (by omega)]
    cases k <;> simp [optimal,e]
  | succ n ih =>
    rw [Nat.succ_add, optimal]
    conv => rhs; rw [optimal]
    cases e : legal s with
    | nil => simp [Nat.succ_add,Nat.pow_add,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
    | cons a as =>
      apply best_transform (mass (optimal n) s) (mass (optimal (n+k)) s)
        (fun z => z * (6^5)^k) (fun _ _ hle => Nat.mul_le_mul_right _ hle)
      intro x hx
      rw [← e] at hx
      apply scale_sum
      intro d
      have := decreases s x d hx
      exact ih _ (by omega)

theorem offset_sum (ds : List Hand) (v w : Hand → Nat) (m : Nat)
    (h : ∀ d, w d = v d + m) :
    (ds.map w).sum = (ds.map v).sum + m * ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons,ih,h,List.length_cons,Nat.mul_succ]
    omega

def addPoints (s : State) (p : Nat) := {s with total := s.total+p}

theorem past_points (s : State) (n p : Nat) :
    optimal n (addPoints s p) = optimal n s + p*(6^5)^n := by
  induction n generalizing s with
  | zero => simp [optimal,payoff,addPoints,Nat.add_right_comm]
  | succ n ih =>
    rw [optimal,show legal (addPoints s p) = legal s from rfl]
    conv => rhs; rw [optimal]
    cases e : legal s with
    | nil =>
      simp only [payoff,addPoints,Nat.add_mul]
      omega
    | cons a as =>
      apply best_transform (mass (optimal n) s) (mass (optimal n) (addPoints s p))
        (fun z => z + p*(6^5)^(n+1)) (fun _ _ hle => Nat.add_le_add_right hle _)
      intro x _
      unfold mass
      rw [Nat.pow_succ,← Nat.mul_assoc p,← throws_count 5]
      apply offset_sum
      intro d
      have same : step (addPoints s p) x d = addPoints (step s x d) p := by
        cases x <;> simp [step,addPoints,Nat.add_right_comm]
      rw [same,ih,throws_count]

#print axioms horizon
#print axioms past_points
end Yatzy.Exact
