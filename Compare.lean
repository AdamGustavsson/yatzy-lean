import Certified
namespace Yatzy.Exact

def candidate := Cert.readCard (Cert.cards 15) 32767 0

def comparison (x y : Nat) : Bool :=
  x == y && x * 10^11 / (6^(15*15)) == 24843998937785

theorem compared : comparison (solve 15) candidate = true := by native_decide
#print axioms compared
end Yatzy.Exact
