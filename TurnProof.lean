import TableProof
namespace Yatzy.Exact.Cert
set_option maxHeartbeats 1500000

def state (cs : List Nat) (u r : Nat) (d : Hand) : State := ⟨d,cs,r,u,0⟩

def Fits (v : Vec) (cs : List Nat) (u n r : Nat) :=
  v.size = 252 ∧ ∀ d ∈ throws 5,
    rd v (loc d) = choose (turns n) n r (state cs u r d)

theorem scoreCell {n m u : Nat} {t : Table} (ih : Matches n t)
    (hm : m < 32768) (len : (openBoxes m).length = n+1) (hu : good (m%64) u)
    {d : Hand} (hd : d ∈ throws 5) {c : Nat} (hc : c ∈ openBoxes m) :
    let p := rd (rd payouts (loc d)) c
    readCard t (m-2^c) (rep (m%64) u+extra c p) +
      rd ((Array.range 51).map fun a => a * (6^5)^(3*n)) p =
    scoreValue (turns n) n 0 (state (openBoxes m) u 0 d) c := by
  obtain ⟨hc',hm',erase,_,_⟩ := (maskFacts m (List.mem_range.mpr hm)).2 c hc
  obtain ⟨eq,lim,low⟩ := (scoreFacts d hd).2 c hc'
  obtain ⟨ok,same⟩ := advance hm hu hc low
  have length : (openBoxes (m-2^c)).length = n := by
    rw [erase,List.length_erase_of_mem hc,len,Nat.add_sub_cancel]
  dsimp only
  rw [eq,readRange _ _ _ lim]
  have move := ih _ _ hm' length ok
  unfold readCard at move ⊢
  rw [same,move,erase]
  simp only [scoreValue,state,extra,D,Nat.pow_zero,Nat.mul_one]

theorem fits0 {n m u : Nat} {t : Table} (ih : Matches n t)
    (hm : m < 32768) (len : (openBoxes m).length = n+1) (hu : good (m%64) u) :
    Fits (scoreVec t n m (rep (m%64) u)) (openBoxes m) u n 0 := by
  constructor
  · simp only [scoreVec,Array.size_map,sizes.1]
  intro d hd
  unfold scoreVec
  rw [readMap _ _ _ (scoreFacts d hd).1,choose]
  apply byBounds
  intro b
  rw [peakBound,takeBound]
  have ne : openBoxes m ≠ [] := by intro e; simp [e] at len
  simp only [legal,state,ne,List.isEmpty_iff,if_false,if_true,List.append_nil,
    List.forall_mem_map]
  apply forall_congr'
  intro c
  apply forall_congr'
  intro hc
  rw [scoreCell ih hm len hu hd hc]
  rfl

def holdValue (v : Vec) (x : Nat × Nat) := rd (rd (weighted v) x.1) x.2

theorem holdCorrect {v : Vec} {cs : List Nat} {u n r : Nat}
    (hv : Fits v cs u n r) {d : Hand} (hd : d ∈ throws 5)
    (k : Nat) (hk : k ∈ List.range 32) :
    holdValue v (key (held d k)) =
    mass (choose (turns n) n r) (state cs u (r+1) d) (.keep k) := by
  rw [holdValue,distribution v hv.1 d hd k hk]
  unfold total mass
  refine congrArg List.sum ?_
  apply List.map_congr_left
  intro t ht
  exact hv.2 _ (freshValid hd ht k)

theorem keepFive {v : Vec} {d : Hand} (hd : d ∈ throws 5) (sz : v.size = 252) :
    holdValue v (key (held d 31)) = rd v (loc d) * D := by
  have e := (keepFacts d hd).2.2.2
  have ix := (scoreFacts d hd).1
  rw [sizes.1,← sz] at ix
  rw [e,holdValue,key,dieLen hd]
  change rd (rd (weighted v) 0) (loc d) = _
  unfold weighted
  rw [readRange _ _ _ (by decide),stagesLevel _ _ (by decide),level,
      readMap _ _ _ ix]

theorem canScore (cs : List Nat) (ne : cs ≠ []) (u n r : Nat) (d : Hand)
    (c : Nat) (hc : c ∈ cs) :
    scoreValue (turns n) n r (state cs u r d) c ≤
      choose (turns n) n r (state cs u r d) := by
  have mem : Move.score c ∈ legal (state cs u r d) := by
    simp [legal,state,ne,hc]
  cases r with
  | zero =>
    rw [choose]
    exact takeBelow _ (fun
      | .score a => scoreValue (turns n) n 0 (state cs u 0 d) a
      | .keep _ => 0) (.score c) mem
  | succ r =>
    rw [choose]
    exact takeBelow _ (fun
      | .score a => scoreValue (turns n) n (r+1) (state cs u (r+1) d) a
      | .keep k => mass (choose (turns n) n r) (state cs u (r+1) d) (.keep k))
      (.score c) mem

theorem fitsNext {v : Vec} {cs : List Nat} {u n r : Nat} (ne : cs ≠ [])
    (hv : Fits v cs u n r) : Fits (redo v) cs u n (r+1) := by
  constructor
  · simp only [redo,Array.size_map,sizes.2]
  intro d hd
  obtain ⟨ix,forward,back,_⟩ := keepFacts d hd
  unfold redo
  rw [readMap _ _ _ ix,choose]
  apply byBounds
  intro b
  rw [peakBound,takeBound]
  change (∀ x ∈ rd keeps (loc d), holdValue v x ≤ b) ↔ _
  constructor
  · intro hb a ha
    cases a with
    | score c =>
      have hc : c ∈ cs := by simpa [state,legal,ne] using ha
      have bound := hb _ (forward 31 (by decide)).1
      rw [keepFive hd hv.1,hv.2 d hd] at bound
      have old := Nat.le_trans (Nat.mul_le_mul_right D (canScore cs ne u n r d c hc)) bound
      simpa only [scoreValue,state,Nat.pow_succ,Nat.mul_assoc] using old
    | keep k =>
      have hk : k ∈ List.range 32 := by simpa [state,legal,ne] using ha
      have bound := hb _ (forward k hk).1
      rw [holdCorrect hv hd k hk] at bound
      exact bound
  · intro hb x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp (back x hx)
    rw [holdCorrect hv hd k hk]
    exact hb (.keep k) (by simpa [legal,state,ne] using hk)

theorem finishCorrect {v : Vec} {cs : List Nat} {u n : Nat} (ne : cs ≠ [])
    (hv : Fits v cs u n 0) : finish v = turns (n+1) cs u := by
  have two := fitsNext ne (fitsNext ne hv)
  rw [finish,draw_sum _ 5 (by decide) [] (by simp [throws]),turns]
  unfold total
  refine congrArg List.sum ?_
  apply List.map_congr_left
  intro d hd
  exact two.2 d hd

theorem tables (n : Nat) : Matches n (cards n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    intro m u hm len hu
    have ne : openBoxes m ≠ [] := by intro e; simp [e] at len
    rw [readCard,cards,layerRead _ _ _ hm len,readMap _ _ _ hu]
    exact finishCorrect ne (fits0 ih hm len hu)

theorem root : readCard (cards 15) 32767 0 = turns 15 (List.range 15) 0 := by
  have f := tables 15 32767 0 (by decide) (by rw [initial.1]; simp) initial.2
  exact f.trans (congrArg (fun cs => turns 15 cs 0) initial.1)
#print axioms root
end Yatzy.Exact.Cert
