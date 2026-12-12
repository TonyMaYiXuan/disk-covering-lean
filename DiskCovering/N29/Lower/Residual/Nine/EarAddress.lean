module

public import DiskCovering.N29.Lower.Residual.Nine.EarScreen
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action selected)
open Bridge.Receiver.BridgeLeaf (Slot rest)
open DiskCovering.N29.Lower.Residual.Receiver (budget offset)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular Fin.NatCast
open scoped BigOperators Classical
noncomputable section

def alphabet (s : Fin 9) (i : Slot) : List ℕ := if i∈gapSet s then [0] else [1,2,3]
def token (a : ℕ) : ℕ := if a=3 then 1 else 0

/-- Numeric order of the source's lexicographically sorted words. The remaining
shell lap and the number of unused double providers prune the tree before descent. -/
def fill (s : Fin 9) : List Slot→ℕ→ℕ→ List (List ℕ)
  | [],m,_ => if m=0 then [[]] else []
  | i::is,m,d => (alphabet s i).flatMap fun a =>
      if a-1≤m ∧ token a≤d ∧ m-(a-1) ≤ is.length+(d-token a) then
        (fill s is (m-(a-1)) (d-token a)).map (a::·) else []

def cost (w : Slot→ℕ) (xs : List Slot) := (xs.map (fun i => w i-1)).sum
def doubles (w : Slot→ℕ) (xs : List Slot) := (xs.filter (fun i => w i==3)).length

private theorem cost_le {s : Fin 9} {w : Slot→ℕ} (d : ∀ i,w i∈alphabet s i) (xs : List Slot) :
    cost w xs≤xs.length+doubles w xs := by
  induction xs with
  | nil => simp [cost,doubles]
  | cons i is ih =>
    have h := d i
    have hi : w i≤3 := by
      unfold alphabet at h
      split at h
      · simp only [List.mem_singleton] at h
        omega
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with e|e|e <;> omega
    by_cases eq : w i=3
    · simp only [doubles,List.filter_cons,beq_iff_eq,eq,↓reduceIte,List.length_cons] at ih ⊢
      simp only [cost,List.map_cons,List.sum_cons,eq] at ih ⊢;omega
    · simp [cost,doubles,eq] at ih ⊢;omega

private theorem digits_mem {s : Fin 9} {w : Slot→ℕ} (d : ∀ i,w i∈alphabet s i)
    (xs : List Slot) (budget : ℕ) (le : doubles w xs≤budget) :
    xs.map w∈fill s xs (cost w xs) budget := by
  induction xs generalizing budget with
  | nil => simp [fill,cost]
  | cons i is ih =>
    simp only [fill,List.mem_flatMap,List.map_cons]
    refine ⟨w i,d i,?_⟩
    have offset : doubles w (i::is)=token (w i)+doubles w is := by
      by_cases eq : w i=3 <;> simp [doubles,token,eq,Nat.add_comm]
    have spent : cost w (i::is)=(w i-1)+cost w is := rfl
    rw [offset] at le
    have rest := cost_le d is
    have ok : w i-1≤cost w (i::is) ∧ token (w i)≤budget ∧
        cost w (i::is)-(w i-1) ≤ is.length+(budget-token (w i)) := by omega
    rw [ite_eq_left ok,spent,Nat.add_sub_cancel_left]
    exact List.mem_map.mpr ⟨_,ih _ (by omega),rfl⟩

def chosen (s : Fin 9) (l : List ℕ) : Bool :=
  let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read l
  decide (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey w≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (w∘reflection s)) && DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.check w

def live (s : Fin 9) : List (List ℕ) := (fill s (List.finRange 17) 9 1).filter (chosen s)

def liveNative (s : Fin 9) : List (List ℕ) :=
  DiskCovering.N29.Lower.NativeKernel.EarExt.liveWords s.val

private theorem pow4_eq_shift (k : ℕ) : 1 <<< (2 * k) = 4 ^ k := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]; norm_num

private theorem reflection_val : ∀ (s : Fin 9) (i : Slot),
    (reflection s i).val = (s.val + 17 - i.val) % 17 := by decide

private theorem alphabet17_eq : ∀ (s : Fin 9) (i : Slot),
    DiskCovering.N29.Lower.NativeKernel.EarExt.alphabet17 s.val i.val = alphabet s i := by decide

private theorem read_toList_eq (cur : Array ℕ) (hsz : cur.size = 17) (i : Slot) :
    DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList i = cur.getD i.val 0 := by
  have hi : i.val < cur.size := by omega
  unfold DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read
  rw [Array.getD_eq_getD_getElem?, List.getElem?_eq_getElem (by simp [hi]),
    Array.getElem?_eq_getElem hi, Option.getD_some, Option.getD_some]
  rfl

private theorem array_ofFn_read (cur : Array ℕ) (hsz : cur.size = 17) :
    (Array.ofFn fun i : Slot => DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList i) = cur := by
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2
    have hi17 : i < 17 := by omega
    rw [Array.getElem_ofFn, read_toList_eq cur hsz ⟨i, hi17⟩, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi2, Option.getD_some]

private theorem wordKey17Aux_eq (cur : Array ℕ) :
    ∀ k ≤ 17, DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17Aux cur k =
      ∑ i ∈ Finset.range k, cur.getD i 0 * 4 ^ (16 - i)
  | 0, _ => by simp [DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17Aux]
  | k + 1, hk => by
    rw [DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17Aux, wordKey17Aux_eq cur k (by omega),
      Finset.sum_range_succ, pow4_eq_shift]

private theorem wordKey17_eq (cur : Array ℕ) (hsz : cur.size = 17) :
    DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17 cur =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList) := by
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey
  rw [wordKey17Aux_eq cur 17 le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [read_toList_eq cur hsz i]

private theorem reflWordKey17Aux_eq (s : Fin 9) (cur : Array ℕ) :
    ∀ k ≤ 17, DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17Aux s.val cur k =
      ∑ i ∈ Finset.range k, cur.getD ((s.val + 17 - i) % 17) 0 * 4 ^ (16 - i)
  | 0, _ => by simp [DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17Aux]
  | k + 1, hk => by
    rw [DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17Aux, reflWordKey17Aux_eq s cur k (by omega),
      Finset.sum_range_succ, pow4_eq_shift]

private theorem reflWordKey17_eq (s : Fin 9) (cur : Array ℕ) (hsz : cur.size = 17) :
    DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17 s.val cur =
      DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList ∘ reflection s) := by
  unfold DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17 DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey
  rw [reflWordKey17Aux_eq s cur 17 le_rfl, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, read_toList_eq cur hsz (reflection s i), reflection_val s i]

private theorem range17_map_getD (cur : Array ℕ) (hsz : cur.size = 17) :
    (List.range 17).map (fun i => cur.getD i 0) = cur.toList := by
  apply List.ext_getElem
  · simp [hsz]
  · intro i h1 h2
    have hi : i < cur.size := by simp at h1; omega
    simp only [List.getElem_map, List.getElem_range, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hi, Option.getD_some]
    rfl

private theorem foldl_append_map {α β : Type*} (f : α → List β) (g : Array β → α → Array β)
    (hg : ∀ acc x, (g acc x).toList = acc.toList ++ f x) :
    ∀ (l : List α) (acc : Array β), (l.foldl g acc).toList = acc.toList ++ l.flatMap f
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.flatMap_cons, foldl_append_map f g hg xs (g acc x),
      hg acc x, List.append_assoc]

private theorem finRange17_drop_eq (idx : ℕ) (hidx : idx < 17) :
    (List.finRange 17).drop idx = ⟨idx, hidx⟩ :: (List.finRange 17).drop (idx + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

private theorem fillLiveAux_eq (s : Fin 9) :
    ∀ (k : ℕ), k ≤ 17 → ∀ (m d : ℕ) (cur : Array ℕ), cur.size = 17 → ∀ (acc : Array (List ℕ)),
      (DiskCovering.N29.Lower.NativeKernel.EarExt.fillLiveAux s.val k m d cur acc).toList =
        acc.toList ++
          ((fill s ((List.finRange 17).drop (17 - k)) m d).map
            (fun suf => (List.range (17 - k)).map (fun i => cur.getD i 0) ++ suf)).filter (chosen s)
  | 0, _, m, d, cur, hsz, acc => by
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.fillLiveAux
    have hdrop : (List.finRange 17).drop 17 = [] := by decide
    rw [Nat.sub_zero, hdrop, fill]
    by_cases hm : m = 0
    · subst hm
      simp only [beq_self_eq_true, ite_true, List.map_cons, List.map_nil, List.append_nil,
        range17_map_getD cur hsz]
      have hch : (decide (DiskCovering.N29.Lower.NativeKernel.EarExt.wordKey17 cur ≤
            DiskCovering.N29.Lower.NativeKernel.EarExt.reflWordKey17 s.val cur) &&
          DiskCovering.N29.Lower.NativeKernel.EarExt.screenCheckFast cur) = chosen s cur.toList := by
        have hscr : DiskCovering.N29.Lower.NativeKernel.EarExt.screenCheckFast cur =
            DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.check (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList) := by
          conv_lhs => rw [← array_ofFn_read cur hsz]
          exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.screenCheckFast_eq (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read cur.toList)
        unfold chosen
        rw [wordKey17_eq cur hsz, reflWordKey17_eq s cur hsz, hscr]
      rw [hch]
      cases hval : chosen s cur.toList
      · simp [hval]
      · simp [hval]
    · have hbf : (m == 0) = false := beq_false_of_ne hm
      simp [hm, hbf]
  | k + 1, hk, m, d, cur, hsz, acc => by
    unfold DiskCovering.N29.Lower.NativeKernel.EarExt.fillLiveAux
    set idx := 16 - k
    have hidx : idx < 17 := by omega
    have hsub1 : 17 - (k + 1) = idx := by omega
    have hsub2 : 17 - k = idx + 1 := by omega
    have halph : DiskCovering.N29.Lower.NativeKernel.EarExt.alphabet17 s.val idx = alphabet s ⟨idx, hidx⟩ :=
      alphabet17_eq s ⟨idx, hidx⟩
    rw [hsub1, finRange17_drop_eq idx hidx, fill]
    dsimp only
    rw [halph]
    have hlen : ((List.finRange 17).drop (idx + 1)).length = k := by simp; omega
    have htok : ∀ a, DiskCovering.N29.Lower.NativeKernel.EarExt.token17 a = token a := by
      intro a; unfold DiskCovering.N29.Lower.NativeKernel.EarExt.token17 token
      by_cases h3 : a = 3 <;> simp [h3]
    rw [List.map_flatMap, List.filter_flatMap]
    apply foldl_append_map
    intro acc' a
    have hcond :
        (decide (a - 1 ≤ m) && decide (DiskCovering.N29.Lower.NativeKernel.EarExt.token17 a ≤ d) &&
          decide (m - (a - 1) ≤ k + (d - DiskCovering.N29.Lower.NativeKernel.EarExt.token17 a))) = true ↔
        (a - 1 ≤ m ∧ token a ≤ d ∧ m - (a - 1) ≤ ((List.finRange 17).drop (idx + 1)).length + (d - token a)) := by
      simp [htok, hlen, and_assoc]
    by_cases hok : a - 1 ≤ m ∧ token a ≤ d ∧
        m - (a - 1) ≤ ((List.finRange 17).drop (idx + 1)).length + (d - token a)
    · rw [ite_eq_left (hcond.mpr hok), ite_eq_left hok, htok]
      have hset_sz : (cur.set! idx a).size = 17 := by simp [Array.set!, hsz]
      rw [fillLiveAux_eq s k (by omega) (m - (a - 1)) (d - token a) (cur.set! idx a) hset_sz acc', hsub2]
      congr 1
      have hpref : (List.range (idx + 1)).map (fun i => (cur.set! idx a).getD i 0) =
          (List.range idx).map (fun i => cur.getD i 0) ++ [a] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
        congr 1
        · apply List.map_congr_left
          intro i hi
          have hilt : i < idx := List.mem_range.mp hi
          rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
            Array.getElem?_setIfInBounds, ite_eq_right (by omega)]
        · rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
            ite_eq_left rfl, ite_eq_left (by omega), Option.getD_some]
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro suf _
      simp only [Function.comp_apply, hpref, List.append_assoc, List.cons_append, List.nil_append]
    · have hcf : ¬((decide (a - 1 ≤ m) && decide (DiskCovering.N29.Lower.NativeKernel.EarExt.token17 a ≤ d) &&
          decide (m - (a - 1) ≤ k + (d - DiskCovering.N29.Lower.NativeKernel.EarExt.token17 a))) = true) :=
        fun ht => hok (hcond.mp ht)
      rw [ite_eq_right hcf, ite_eq_right hok]
      simp

@[csimp] theorem live_eq_native : @live = @liveNative := by
  funext s
  unfold live liveNative DiskCovering.N29.Lower.NativeKernel.EarExt.liveWords
  rw [fillLiveAux_eq s 17 le_rfl 9 1 (Array.replicate 17 0) (by simp) #[]]
  simp
def groups (e : ℕ) : List (Fin 9) := if e=1 then [0] else [2,3,4,5,6,7,8]
def words (e : ℕ) : List (List ℕ) := (groups e).flatMap live
def count (s : Fin 9) : ℕ := if s=0 then 1 else 2

private theorem total (w : Slot→ℕ) : cost w (List.finRange 17)=cursor w 17 := by
  have t (j : ℕ) : ((List.range j).map (fun i : ℕ => w (i:Slot)-1)).sum=cursor w j := by
    induction j with
    | zero => simp [cursor]
    | succ j ih => simp only [List.range_succ,List.map_append,List.map_singleton,List.sum_append,
        List.sum_singleton,ih,cursor,Finset.sum_range_succ]
  rw [(by decide : List.finRange 17=(List.range 17).map (fun i : ℕ => (i:Slot)))]
  simpa only [cost,List.map_map,Function.comp_def] using t 17

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {B : Placed A Q hb P hs}

set_option maxHeartbeats 500000 in
theorem original (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ j : ℕ,(words (count K.sep))[j]?=some (List.ofFn K.w) := by
  let w := K.w
  have digs (i : Slot) : w i∈alphabet K.sep i := by
    have hi := B.max_digit (own K.action i)
    by_cases zero : i∈gapSet K.sep
    · simp only [alphabet,ite_eq_left zero,List.mem_singleton];exact (K.zeros i).2 zero
    · have z := mt (K.zeros i).1 zero
      change w i≠0 at z;change w i≤3 at hi
      simp [alphabet,zero];omega
  have distinct : doubles w (List.finRange 17)≤1 := by
    let l := (List.finRange 17).filter (fun i => w i==3)
    have nodup : l.Nodup := (by decide : (List.finRange 17).Nodup).filter _
    change l.length≤1
    rw [←List.toFinset_card_of_nodup nodup,Finset.card_le_one]
    intro p hp q hq
    have get (i : Slot) (h : i∈l.toFinset) : B.word (own K.action i)=3 := by
      exact beq_iff_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp h)).2
    have eq := Finset.card_le_one.mp B.doubles (own K.action p) (by simp [get p hp])
      (own K.action q) (by simp [get q hq])
    exact (by decide : ∀ a : OwnerAction,Function.Injective (own a)) K.action eq
  have member := digits_mem digs (List.finRange 17) 1 distinct
  have mass := (total w).trans K.mass
  have L : (List.finRange 17).map w=List.ofFn w := List.ofFn_eq_map.symm
  rw [mass,L] at member
  have read : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read (List.ofFn w)=w := by
    funext i
    have lt : i.val<(List.ofFn w).length := by simpa only [List.length_ofFn] using i.isLt
    rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  have same : w∘reflection K.sep=B.word∘own (mirrored K.sep K.action) := by
    funext i;simp only [Function.comp_apply,reflect_action];rfl
  have selected : chosen K.sep (List.ofFn w)=true := by
    have order : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey w≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (B.word∘own (mirrored K.sep K.action)) := K.order
    rw [chosen,read,same,decide_eq_true order,Bool.true_and]
    exact DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.necessary K hc hu
  have here : K.sep∈groups (count K.sep) :=
    (by decide : ∀ s : Fin 9,(s=0 ∨ 2≤s.val) → s∈groups (count s)) K.sep K.range
  apply List.mem_iff_getElem?.mp
  exact List.mem_flatMap.mpr ⟨K.sep,here,List.mem_filter.mpr ⟨member,selected⟩⟩

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Index
