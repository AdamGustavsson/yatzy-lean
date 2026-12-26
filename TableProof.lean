import DiceProof
import MaxProof
namespace Yatzy.Exact.Cert
set_option maxHeartbeats 1500000

theorem slotCap (b u p : Nat) : slot b (cap u+p) = slot b (u+p) := by
  unfold slot
  rw [show cap (cap u + p) = cap (u+p) by unfold cap; omega]

theorem plan {b u : Nat} (hb : b < 64) (hu : good b u) :
    ((rep b u ≥ 63) ↔ (u ≥ 63)) ∧ slot b (rep b u) = slot b u ∧
    ∀ c ∈ openBoxes b, ∀ k ∈ List.range 6,
      good (b-2^c) (u+(c+1)*k) ∧
      slot (b-2^c) (rep b u + (c+1)*k) = slot (b-2^c) (u+(c+1)*k) := by
  have capEq : slot b (cap u) = slot b u := by simpa using slotCap b u 0
  have hr : rep b (cap u) = rep b u := by unfold rep; rw [capEq]
  have ok : good b (cap u) := by unfold good; rw [capEq]; exact hu
  have h := planFacts b (List.mem_range.mpr hb) (cap u)
    (List.mem_range.mpr (by unfold cap; omega)) ok
  rw [hr,capEq,show cap u ≥ 63 ↔ u ≥ 63 by unfold cap; omega] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro c hc k hk
  have h := h.2.2 c hc k hk
  unfold good at *
  rwa [slotCap] at h

theorem advance {m u c p : Nat} (hm : m < 32768) (hu : good (m%64) u)
    (hc : c ∈ openBoxes m) (hp : c < 6 → ∃ k ∈ List.range 6, p = (c+1)*k) :
    good ((m-2^c)%64) (u+extra c p) ∧
    slot ((m-2^c)%64) (rep (m%64) u+extra c p) =
      slot ((m-2^c)%64) (u+extra c p) := by
  obtain ⟨_,_,_,he,hb⟩ := (maskFacts m (List.mem_range.mpr hm)).2 c hc
  have cert := plan (Nat.mod_lt m (by decide : 0 < 64)) hu
  rw [he]
  by_cases low : c < 6
  · obtain ⟨k,hk,rfl⟩ := hp low
    simp only [extra,if_pos low]
    exact cert.2.2 c (hb low) k hk
  · simp only [extra,if_neg low,Nat.add_zero]
    exact ⟨hu,cert.2.1⟩

def Matches (n : Nat) (t : Table) :=
  ∀ m u : Nat, m < 32768 → (openBoxes m).length = n → good (m%64) u →
    readCard t m u = turns n (openBoxes m) u

theorem base : Matches 0 (cards 0) := by
  intro m u hm len hu
  have mz := (maskFacts m (List.mem_range.mpr hm)).1 (List.eq_nil_of_length_eq_zero len)
  subst m
  have cert := (plan (Nat.mod_lt 0 (by decide : 0 < 64)) hu).1
  have fst (v : Vec) : rd #[v] 0 = v := rfl
  rw [readCard,cards,fst,readMap _ _ _ hu,turns]
  change (if rep 0 u ≥ 63 then 50 else 0) = _
  simp only [cert]

theorem layerRead (t : Table) (n m : Nat) (hm : m < 32768)
    (len : (openBoxes m).length = n+1) :
    rd (layer t n) m = (needed (m%64)).map (fun r => finish (scoreVec t n m r)) := by
  unfold layer
  rw [readMap _ _ _ (by simpa using hm),readRange _ _ _ hm,if_pos len]
  rfl
