import FactData
namespace Yatzy.Exact.Cert
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem graph : ∀ n ∈ List.range 6, ∀ h ∈ throws (5-n),
    (loc h < (if n = 0 then 252 else (rd edges n).size)) ∧
    (n = 0 ∨ ∀ i ∈ List.range 6,
     rd (rd (rd edges n) (loc h)) i = loc (h ++ [(i+1 : Nat)])) := of_decide_eq_true (show graphTest = true by native_decide)

theorem scoreFacts : ∀ d ∈ throws 5, loc d < payouts.size ∧
    ∀ c ∈ List.range 15,
    rd (rd payouts (loc d)) c = points d c ∧ points d c < 51 ∧
    (c < 6 → ∃ k ∈ List.range 6, points d c = (c+1)*k) := of_decide_eq_true (show scoreFactsTest = true by native_decide)

theorem sizes : payouts.size = 252 ∧ keeps.size = 252 := of_decide_eq_true (show sizesTest = true by native_decide)

theorem keepFacts : ∀ d ∈ throws 5, loc d < keeps.size ∧
    (∀ k ∈ List.range 32, key (held d k) ∈ rd keeps (loc d) ∧
       held d k ∈ throws (held d k).length) ∧
    (∀ x ∈ rd keeps (loc d), x ∈ ((List.range 32).map fun k => key (held d k))) ∧
    held d 31 = d := of_decide_eq_true (show keepFactsTest = true by native_decide)

theorem maskFacts : ∀ m ∈ List.range 32768,
    (openBoxes m = [] → m = 0) ∧
    ∀ c ∈ openBoxes m, c ∈ List.range 15 ∧ m-2^c < 32768 ∧
      openBoxes (m-2^c) = (openBoxes m).erase c ∧
      (m-2^c)%64 = (if c < 6 then m%64-2^c else m%64) ∧
      (c < 6 → c ∈ openBoxes (m%64)) := of_decide_eq_true (show maskFactsTest = true by native_decide)

theorem planFacts : ∀ b ∈ List.range 64, ∀ u ∈ List.range 64, good b u →
    ((rep b u ≥ 63) ↔ (u ≥ 63)) ∧
    slot b (rep b u) = slot b u ∧
    ∀ c ∈ openBoxes b, ∀ k ∈ List.range 6,
      good (b-2^c) (u+(c+1)*k) ∧
      slot (b-2^c) (rep b u + (c+1)*k) = slot (b-2^c) (u+(c+1)*k) := of_decide_eq_true (show planFactsTest = true by native_decide)

theorem initial : openBoxes 32767 = List.range 15 ∧ good (32767%64) 0 := of_decide_eq_true (show initialTest = true by native_decide)

end Yatzy.Exact.Cert
