import EndToEnd

-- Check the public statement independently of the proof's intermediate names.
open Yatzy Yatzy.Exact

example :
    (∀ h s, legal s ≠ [] → greedy h s ∈ legal s) ∧
    (∀ p : Policy, (∀ h s, legal s ≠ [] → p h s ∈ legal s) →
      policyMass p ≤ policyMass greedy) ∧
    (policyMass greedy * 1000000 + 6^(5*46)/2) / 6^(5*46) = 248439989 :=
  end_to_end

#print axioms Yatzy.Exact.end_to_end
#print axioms Yatzy.Exact.optimal_interval
#print axioms Yatzy.Exact.equivalence
