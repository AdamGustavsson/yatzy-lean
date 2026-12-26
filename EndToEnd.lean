import YatzyNumber
import TurnProof
import YatzyChecks

namespace Yatzy.Exact

-- Both masses reserve 15 physical dice per turn, even if scoring early.
theorem equivalence : referenceMass = optimumMass :=
  Eq.trans Cert.root.symm identical.symm

-- The original model reserves one additional dummy five-die roll.
theorem original_value : policyMass greedy = optimumMass * D :=
  Eq.trans attained_turns (congrArg (fun x => x * D) equivalence)

theorem rescale (x y : Nat) (h : x = y * D)
    (q : y * 10^11 / denominator = 24843998937785) :
    (x * 1000000 + 6^(5*46)/2) / 6^(5*46) = 248439989 := by
  unfold D at h
  unfold denominator at q
  omega

theorem optimal_rounded :
    (policyMass greedy * 1000000 + 6^(5*46)/2) / 6^(5*46) = 248439989 :=
  rescale _ _ original_value numerical

-- Inclusive lower and strict upper endpoints, expressed without division.
theorem intervalFromQuotient (x y : Nat) (h : x = y * D)
    (q : y * 10^11 / denominator = 24843998937785) :
    24843998937785 * 6^(5*46) ≤ x * 10^11 ∧
    x * 10^11 < 24843998937786 * 6^(5*46) := by
  unfold D at h
  unfold denominator at q
  omega

theorem optimal_interval :
    24843998937785 * 6^(5*46) ≤ policyMass greedy * 10^11 ∧
    policyMass greedy * 10^11 < 24843998937786 * 6^(5*46) :=
  intervalFromQuotient _ _ original_value numerical

-- The policy is legal, attains the stated rounded score, and dominates
-- every legal deterministic policy, including history-dependent policies.
theorem end_to_end :
    (∀ h s, legal s ≠ [] → greedy h s ∈ legal s) ∧
    (∀ p : Policy, (∀ h s, legal s ≠ [] → p h s ∈ legal s) →
      policyMass p ≤ policyMass greedy) ∧
    (policyMass greedy * 1000000 + 6^(5*46)/2) / 6^(5*46) = 248439989 :=
  ⟨greedy_legal, beats_every_legal_policy, optimal_rounded⟩

#print axioms equivalence
#print axioms optimal_interval
#print axioms end_to_end
end Yatzy.Exact
