import Certified
import YatzyTurns
namespace Yatzy.Exact.Cert

theorem foldBound {α} (xs : List α) (f : α → Nat) (z b : Nat) :
    xs.foldl (fun a x => max a (f x)) z ≤ b ↔ z ≤ b ∧ ∀ x ∈ xs, f x ≤ b := by
  induction xs generalizing z with
  | nil => simp
  | cons x xs ih => simp [ih,show max z (f x) ≤ b ↔ z ≤ b ∧ f x ≤ b by omega, and_assoc]

theorem peakBound {α} (xs : List α) (f : α → Nat) (b : Nat) :
    peak xs f ≤ b ↔ ∀ x ∈ xs, f x ≤ b := by simp [peak,foldBound]

theorem below {α} (xs : List α) (f : α → Nat) (x : α) (mem : x ∈ xs) :
    f x ≤ peak xs f := (peakBound xs f _).mp (Nat.le_refl _) x mem

theorem takeBound (s : State) (q : Move → Nat) (b : Nat) :
    takeBest s q ≤ b ↔ ∀ a ∈ legal s, q a ≤ b := by
  unfold takeBest
  cases e : legal s with
  | nil => simp
  | cons a as =>
    exact ⟨fun le x hx => Nat.le_trans (maximal q x as a hx) le,
      fun h => h _ (best_legal q a as)⟩

theorem takeBelow (s : State) (q : Move → Nat) (a : Move) (ha : a ∈ legal s) :
    q a ≤ takeBest s q := (takeBound s q _).mp (Nat.le_refl _) a ha

theorem byBounds (x y : Nat) (h : ∀ b, x ≤ b ↔ y ≤ b) : x = y :=
  Nat.le_antisymm ((h y).mpr (Nat.le_refl _)) ((h x).mp (Nat.le_refl _))

end Yatzy.Exact.Cert
