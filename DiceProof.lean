import VerifiedFacts
namespace Yatzy.Exact.Cert
set_option maxHeartbeats 1500000

theorem readMap {α β} [Inhabited α] [Inhabited β] (a : Array α)
    (f : α → β) (i : Nat) (hi : i < a.size) :
    rd (a.map f) i = f (rd a i) := by
  simp only [rd,Array.getElem?_map,Array.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
  rfl

theorem readRange {β} [Inhabited β] (n : Nat) (f : Nat → β) (i : Nat)
    (hi : i < n) : rd ((Array.range n).map f) i = f i := by
  simp [rd,Array.getElem?_map,Array.getElem?_range,hi]

theorem invariant {a b : Hand} (h : a.Perm b) : loc a = loc b := by
  have sorted (l : Hand) : List.Pairwise (fun i j => decide (i ≤ j) = true) l.mergeSort :=
    List.sorted_mergeSort (by simp; intros; omega) (by simp; intros; omega) l
  have eq := List.Perm.eq_of_sorted (by simp; intros; omega) (sorted a) (sorted b)
    (((List.mergeSort_perm a _).trans h).trans (List.mergeSort_perm b _).symm)
  unfold loc
  rw [h.length_eq,eq]

theorem dieLen {n : Nat} {h : Hand} (hh : h ∈ throws n) : h.length = n := by
  induction n generalizing h with
  | zero => simp [throws] at hh; simp [hh]
  | succ n ih =>
    rw [throws,List.mem_flatMap] at hh
    obtain ⟨x,_,m⟩ := hh
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
    simp [ih hy]

theorem snoc {n : Nat} {h : Hand} (hh : h ∈ throws n) (x : Nat) (hx : x ∈ faces) :
    h ++ [x] ∈ throws (n+1) := by
  induction n generalizing h with
  | zero =>
    simp [throws] at hh
    subst h
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨[],by simp [throws],rfl⟩⟩
  | succ n ih =>
    obtain ⟨d,hd,m⟩ := List.mem_flatMap.mp hh
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨d,hd,List.mem_map.mpr ⟨ys++[x],ih hy,rfl⟩⟩

theorem freshValid {n : Nat} {d t : Hand} (hd : d ∈ throws n) (ht : t ∈ throws n) (k : Nat) :
    Yatzy.reroll d t k ∈ throws n := by
  induction n generalizing d t k with
  | zero => simp [throws] at *; simp [hd,ht,Yatzy.reroll]
  | succ n ih =>
    obtain ⟨x,hx,a⟩ := List.mem_flatMap.mp hd
    obtain ⟨y,hy,b⟩ := List.mem_flatMap.mp ht
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp a
    obtain ⟨ys,hys,rfl⟩ := List.mem_map.mp b
    rw [Yatzy.reroll]
    exact List.mem_flatMap.mpr ⟨_,show (if k%2=1 then x else y) ∈ faces by split <;> assumption,
      List.mem_map.mpr ⟨_,ih hxs hys (k/2),rfl⟩⟩

theorem levelSize (v : Vec) (sz : v.size = 252) (n : Nat) :
    (level v n).size = if n = 0 then 252 else (rd edges n).size := by
  cases n <;> simp [level,extend,sz]

theorem get0 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 0 = a := rfl
theorem get1 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 1 = b := rfl
theorem get2 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 2 = c := rfl
theorem get3 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 3 = d := rfl
theorem get4 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 4 = e := rfl
theorem get5 (a b c d e f : Vec) : rd #[a,b,c,d,e,f] 5 = f := rfl
theorem stagesLevel (v : Vec) (n : Nat) (hn : n ≤ 5) : rd (stages v) n = level v n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp only [stages,level,get0,get1,get2,get3,get4,get5]
  | _+6 => omega

theorem draw_sum (v : Vec) (n : Nat) (hn : n ≤ 5) (h : Hand) (hh : h ∈ throws (5-n)) :
    rd (level v n) (loc h) = total n (fun t => rd v (loc (h ++ t))) := by
  induction n generalizing h with
  | zero => simp [level,total,throws]
  | succ n ih =>
    obtain ⟨bound,links⟩ := graph (n+1) (List.mem_range.mpr (by omega)) h hh
    rw [if_neg (Nat.succ_ne_zero _)] at bound
    have one (i : Nat) (hi : i < 6) :
        rd (level v n) (rd (rd (rd edges (n+1)) (loc h)) i) =
        total n (fun t => rd v (loc (h ++ ((i+1)::t)))) := by
      have mem : i+1 ∈ faces := by simp [faces]; omega
      have hx := snoc hh _ mem
      rw [show 5-(n+1)+1 = 5-n by omega] at hx
      rw [(links.resolve_left (by omega)) i (List.mem_range.mpr hi),ih (by omega) _ hx]
      simp only [List.append_assoc,List.cons_append,List.nil_append]
    rw [level,extend,readMap _ _ _ bound,split]
    simp only [one 0 (by decide),one 1 (by decide),one 2 (by decide),
      one 3 (by decide),one 4 (by decide),one 5 (by decide),faces,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem distribution (v : Vec) (sz : v.size = 252) (d : Hand) (hd : d ∈ throws 5)
    (k : Nat) (hk : k ∈ List.range 32) :
    rd (rd (weighted v) (key (held d k)).1) (key (held d k)).2 =
      total 5 (fun t => rd v (loc (Yatzy.reroll d t k))) := by
  have sym : Symmetric (fun h => rd v (loc h)) := fun _ _ hp => congrArg (rd v) (invariant hp)
  have eql := ordered_reroll d k _ sym
  rw [dieLen hd] at eql
  rw [eql]
  have len := held_length d k
  rw [dieLen hd] at len
  have mem := ((keepFacts d hd).2.1 k hk).2
  have h : held d k ∈ throws (5-(5-(held d k).length)) := by rwa [Nat.sub_sub_self len]
  have hn : 5-(held d k).length ≤ 5 := by omega
  have ix := (graph (5-(held d k).length) (List.mem_range.mpr (by omega)) _ h).1
  rw [← levelSize v sz] at ix
  unfold key
  dsimp only
  unfold weighted
  rw [readRange _ _ _ (by omega),stagesLevel _ _ hn,readMap _ _ _ ix,draw_sum v _ hn _ h,
    Nat.sub_sub_self len,Nat.mul_comm]

end Yatzy.Exact.Cert
