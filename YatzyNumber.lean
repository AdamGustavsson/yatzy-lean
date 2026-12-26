import Compare
namespace Yatzy.Exact

def denominator : Nat := 6^(15*15)
def optimumMass : Nat := solve 15

theorem comparison_spec (x y : Nat) (ok : comparison x y = true) :
    x = y ∧ x * 10^11 / denominator = 24843998937785 := by
  simpa only [comparison, Bool.and_eq_true, beq_iff_eq, denominator] using ok

theorem identical : optimumMass = candidate :=
  (comparison_spec (solve 15) candidate compared).1

-- This single computation uses no floating-point operations or saved table.
theorem numerical : optimumMass * 10^11 / denominator = 24843998937785 := by
  exact (comparison_spec optimumMass candidate compared).2

theorem round_quotient (x : Nat) (h : x * 10^11 / denominator = 24843998937785) :
    (x * 1000000 + denominator / 2) / denominator = 248439989 := by
  unfold denominator at *
  omega

theorem rounded : (optimumMass * 1000000 + denominator / 2) / denominator = 248439989 :=
  round_quotient optimumMass numerical

#print axioms numerical
#print axioms impossible_decimal
#print axioms rounded
end Yatzy.Exact
