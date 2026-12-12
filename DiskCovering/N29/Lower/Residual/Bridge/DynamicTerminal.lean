module

public import DiskCovering.N29.Lower.Residual.Bridge.GaussianProposal
public import DiskCovering.N29.Lower.Residual.Bridge.CentralTariff
public import DiskCovering.N29.Lower.Residual.Bridge.TerminalRoute

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
open DiskCovering.N29.Lower.Residual.Receiver (joint outer)
open Geometry.Basic (length)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 Twelve.Receiver.BridgeLeaf.Angles Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators Classical Fin.NatCast

def sourceKey (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key := ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i).toNat:DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key)
def costThreshold := Root.cap^2+17*epsilon+1/10^10
def numericCond (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) : Bool :=
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i=k.val ∧ 0<mass k ∧ (∀ e,0≤coins k e) ∧ realFaces (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) ∧
    (∀ j,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).get j)∈centers (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ∧
    (∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair,¬p.1<p.2 → w p=(0,0)))
def numeric (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) :=
  numericCond i k w && pd (residual i k w)
def prices (d : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) := decide (∀ t,costThreshold≤coefficient d w t)
def listedDegree (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) : Kind :=
  if DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.sourceKind k=2 then .gram else DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.family k

def automatic (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : Bool :=
  let k := sourceKey i
  match Gaussian.run i k with
  | none => false
  | some a =>
    let w := Gaussian.price a
    numeric i k w && (prices (listedDegree k) w || prices (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.second k) w)

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17} {x : Fin n} {g : Run→ℕ}

theorem automatic_excludes (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (paid : automatic i=true) (R : Physical D x g) (T : Remaining D Q hb x)
    (f : Bool) (same : sourceFor g f=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) (ok : «matches» g f=true)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9)
    (ports : ∀ h : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H,DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.cost h (fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.inside R f j)))≤r^2) : False := by
  let k := sourceKey i
  cases a : Gaussian.run i k with
  | none => simp [automatic,show Gaussian.run i (sourceKey i)=none from a] at paid
  | some z =>
    let w := Gaussian.price z
    have parts : numeric i k w=true ∧ (prices (listedDegree k) w || prices (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.second k) w)=true :=
      Bool.and_eq_true_iff.mp (by simpa only [automatic,show Gaussian.run i (sourceKey i)=some z from a] using paid)
    obtain ⟨rows,joint⟩ := Bool.and_eq_true_iff.mp parts.1
    unfold numericCond at rows
    obtain ⟨_,positive,non,physical,real,upper⟩ := of_decide_eq_true rows
    have own := full_wallet R T f ok A M hn P hs (same.symm ▸ physical)
    have val : (39*(areaCap:ℝ)-(tax (sourceFor g f):ℝ))=(full i:ℝ) := by rw [same];simp [full]
    rw [val] at own
    obtain ⟨y,angle,ord,caps⟩ := placed_at R T f i same ok A M W hu hn P hs ports central (full i)
      (central_wallet R T f ok A M hu hn P hs) own real
    have full0 : 0<(full i:ℝ) := by unfold full tax areaCap;split_ifs <;> norm_num
    have cent0 : 0<(central:ℝ) := by norm_num [central,areaCap]
    have cap (e : Tag) : value y (cell i e)≤r^2 := by
      have unit : multiplierAt i central (full i) e=1 := by
        unfold multiplierAt;split_ifs <;> first | rfl | exact div_self (by exact_mod_cast cent0.ne' : central≠0) |
          exact div_self (by exact_mod_cast full0.ne' : full i≠0)
      simpa only [unit,Rat.cast_one,one_mul] using caps e
    have high : value y (weighted i k)≤(mass k:ℝ)*r^2 := by
      simp only [weighted,value_all,value_weight,mass,Rat.cast_sum,Finset.sum_mul]
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (cap j) (by exact_mod_cast non j))
    obtain ⟨k',feasible⟩ : ∃ h : Kind,prices h w=true := by
      rcases Bool.or_eq_true_iff.mp parts.2 with m|m
      · exact ⟨_,m⟩
      · exact ⟨_,m⟩
    have floor := price k' w costThreshold upper (of_decide_eq_true feasible) ord
    apply impossible_when i k w y ord (mass k) (1/10^10) positive positive.le (by norm_num) M.covering.1 hu high joint
    simpa only [div_self positive.ne',one_mul,costThreshold] using floor

theorem remaining (S : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreScope (fun i => i≠3300) D Q x) (T : Remaining D Q hb x)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hn : n=29) (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) :
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.CoreScope (fun i => i≠3300 ∧ automatic i=false) D Q x := by
  obtain ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,top⟩ := S
  refine ⟨i,k,g,f,id,fail,other,src,mirror,R,L,counts,?_⟩
  rcases top with ⟨ne,fit,port⟩|low
  · have failed : automatic i=false := by
      cases h : automatic i
      · rfl
      · exact (automatic_excludes i h R T f src mirror A M W hu hn P hs port).elim
    exact Or.inl ⟨⟨ne,failed⟩,fit,port⟩
  · exact Or.inr low

end

private theorem centers_has_outer (g : Run → ℕ) :
    ∀ t ∈ centers g, ∃ j : Slot, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.outer j ∈ t := by
  intro t ht
  rcases Finset.mem_union.mp ht with hside | hswitch
  · obtain ⟨j, _, hk⟩ := Finset.mem_biUnion.mp hside
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨((startAt g j + k : ℕ) : Slot), by simp⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hswitch
    exact ⟨((startAt g j + g j : ℕ) : Slot), by simp⟩

private theorem table_mem_centers_of_length {g : Run → ℕ}
    (hlen : 28 ≤ (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).length) (j : Fin 28) :
    DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.row ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table g).get j) ∈ centers g := by
  have hj : j.val < (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).length := j.isLt.trans_le hlen
  have hget : (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table g).get j = (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g)[j.val]'hj := by
    change (Vector.ofFn (fun k : Fin 28 => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).toArray.getD k.val (0, 0, 0)))[j.val] =
      (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g)[j.val]'hj
    simp only [Vector.getElem_ofFn]
    change (if h : j.val < (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).toArray.size then (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).toArray[j.val] else (0, 0, 0)) =
      (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g)[j.val]'hj
    rw [dite_eq_left (by rw [List.size_toArray]; exact hj)]
    rfl
  have hmem : (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table g).get j ∈ DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g := by
    rw [hget]
    exact List.getElem_mem hj
  unfold DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples at hmem
  simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
  rcases hmem with ⟨a, b, hab⟩
  split_ifs at hab with hlt
  · simp only [List.mem_filterMap, List.mem_finRange, true_and] at hab
    rcases hab with ⟨c, hbc⟩
    split_ifs at hbc with hc
    · simp only [Option.some.injEq] at hbc
      rw [← hbc]
      exact hc.2
  · simp at hab

@[no_expose] private def decodedCoinBlocks : Array (Thunk (Array ℤ)) :=
  DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.coinBlocks.map fun p => Thunk.mk fun _ => (Exact.Certificate.PackedData.decode p).getD #[]

private theorem decodedCoinBlocks_get (idx : Nat) :
    (match decodedCoinBlocks[idx]? with | some t => t.get | none => #[]) =
      ((DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.coinBlocks[idx]?).bind Exact.Certificate.PackedData.decode).getD #[] := by
  unfold decodedCoinBlocks
  rw [Array.getElem?_map]
  cases DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.coinBlocks[idx]? <;> rfl

@[no_expose] private def coinsFast (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (e : Tag) : ℚ :=
  let block := match decodedCoinBlocks[k.val / 16]? with
    | some t => t.get
    | none => #[]
  ((block.getD (124 * (k.val % 16) + e.val) 0 : ℤ) : ℚ)

private theorem coinsFast_eq (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (e : Tag) : coinsFast k e = coins k e := by
  unfold coinsFast coins DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.original
  rw [decodedCoinBlocks_get]

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp [ih, add_assoc]

@[no_expose] private def massFast (ck : Vector ℚ 124) : ℚ :=
  (List.finRange 124).foldl (fun s e => s + ck[e.val]) 0

private theorem massFast_eq (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (ck : Vector ℚ 124)
    (hck : ∀ e : Tag, ck[e.val] = coins k e) : massFast ck = mass k := by
  unfold massFast mass
  rw [foldl_add_eq_sum, zero_add]
  have hmap : (List.finRange 124).map (fun e => ck[e.val]) = (List.finRange 124).map (coins k) :=
    List.map_congr_left fun e _ => hck e
  rw [hmap, Fin.sum_univ_def]

@[no_expose] private def cellFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (tbl : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Table) (e : Tag) : Terms 72 :=
  if h : e.val < 118 then
    let edge := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.edge tbl ⟨e.val, h⟩
    atom (.sq edge.1 edge.2)
  else if e = 118 then weight (1 / central) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly shellN)
  else if e = 119 then weight (1 / full i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.BridgeArea.poly ownerN)
  else portForm ((e.val - 120 : ℕ) : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.H)

private theorem cellFast_eq (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (e : Tag) :
    cellFast i (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) e = cell i e := rfl

@[no_expose] private def weightedFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (tbl : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Table) (ck : Vector ℚ 124) : Terms 72 :=
  all fun e : Tag => weight ck[e.val] (cellFast i tbl e)

private theorem weightedFast_eq (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (tbl : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Table) (ck : Vector ℚ 124)
    (htbl : tbl = DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i))
    (hck : ∀ e : Tag, ck[e.val] = coins k e) :
    weightedFast i tbl ck = weighted i k := by
  exact congrArg all (funext fun e => by rw [hck e, htbl, cellFast_eq])

@[no_expose] def numericCondFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) : Bool :=
  let g := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i
  let cs := centers g
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i = k.val) &&
  decide (0 < mass k) &&
  (List.finRange 124).all (fun e => decide (0 ≤ coins k e)) &&
  decide (cs.card = 28) &&
  decide ((cs.filter fun t => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9 ∈ t).card = g 1 + 2) &&
  decide (28 ≤ (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g).length) &&
  (List.finRange 17).all (fun a => (List.finRange 17).all fun b => if a < b then true else decide (w (a, b) = (0, 0)))

private theorem numericCond_of_fast {i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id} {k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key} {w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ}
    (h : numericCondFast i k w = true) : numericCond i k w = true := by
  unfold numericCondFast at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies] at h
  rcases h with ⟨⟨⟨⟨⟨⟨haddr, hmass⟩, hcoins⟩, hcard⟩, hfilt⟩, hlen⟩, htri⟩
  refine decide_eq_true ⟨haddr, hmass, hcoins, ⟨hcard, centers_has_outer _, hfilt⟩, table_mem_centers_of_length hlen, ?_⟩
  intro p hp
  rcases p with ⟨a, b⟩
  simpa [hp] using htri a b

@[no_expose] private def numericCondCached (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key)
    (g : Run → ℕ) (trs : List DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Triple) (ck : Vector ℚ 124) (m : ℚ)
    (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) : Bool :=
  let cs := centers g
  decide (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.address i = k.val) &&
  decide (0 < m) &&
  (List.finRange 124).all (fun e => decide (0 ≤ ck[e.val])) &&
  decide (cs.card = 28) &&
  decide ((cs.filter fun t => DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Window.inner 9 ∈ t).card = g 1 + 2) &&
  decide (28 ≤ trs.length) &&
  (List.finRange 17).all (fun a => (List.finRange 17).all fun b => if a < b then true else decide (w (a, b) = (0, 0)))

private theorem numericCond_of_cached {i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id} {k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key}
    {ck : Vector ℚ 124} {m : ℚ} {w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ}
    (hck : ∀ e : Tag, ck[e.val] = coins k e) (hm : m = mass k)
    (h : numericCondCached i k (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)) ck m w = true) :
    numericCond i k w = true := by
  apply numericCond_of_fast
  unfold numericCondFast
  simpa [numericCondCached, hck, hm] using h

@[no_expose] def numericFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) : Bool :=
  numericCondFast i k w && Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN 72 (residual i k w)

@[no_expose] def pricesFast (d : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ) : Bool :=
  match d with
  | .quartic => quarticCheckFast w costThreshold
  | _ => prices d w

@[no_expose] private def pricesPairFast (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) : Bool :=
  match listedDegree k, DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.second k with
  | .quartic, d2 => pricesFast .quartic w || pricesFast d2 w
  | d1, .quartic => pricesFast .quartic w || pricesFast d1 w
  | d1, d2 => pricesFast d1 w || pricesFast d2 w

private theorem pricesPairFast_eq (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ) :
    pricesPairFast k w = (pricesFast (listedDegree k) w || pricesFast (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.second k) w) := by
  unfold pricesPairFast
  cases listedDegree k <;> cases DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.second k <;> simp [Bool.or_comm]

@[no_expose] def automaticFast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) : Bool :=
  let k := sourceKey i
  let g := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i
  let trs := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples g
  let trsArr := trs.toArray
  let tbl : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Table := Vector.ofFn fun j => trsArr.getD j.val (0, 0, 0)
  let ck : Vector ℚ 124 := Vector.ofFn (coinsFast k)
  let m := massFast ck
  let wL := weightedFast i tbl ck
  match Gaussian.runFrom wL m with
  | none => false
  | some a =>
    let wArr : Vector (Vector (ℚ × ℚ) 17) 17 :=
      Vector.ofFn fun u : Fin 17 => Vector.ofFn fun v : Fin 17 => Gaussian.price a (u, v)
    let wFast : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ := fun p => wArr[p.1.val][p.2.val]
    let resFast := weight (1 / m) wL ++ (weight (-1) (boundaryForm wFast) ++ weight epsilon unitForm)
    numericCondCached i k g trs ck m wFast &&
      Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN 72 resFast &&
      pricesPairFast k wFast

private theorem numeric_of_fast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (k : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedRows.Key) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ)
    (h : numericFast i k w = true) : numeric i k w = true := by
  unfold numericFast at h
  unfold numeric
  rw [Bool.and_eq_true] at h ⊢
  exact ⟨numericCond_of_fast h.1, Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN_sound (residual i k w) h.2⟩

private theorem prices_of_forall (d : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ)
    (h : ∀ t, costThreshold ≤ coefficient d w t) : prices d w = true :=
  decide_eq_true h

private theorem prices_of_fast (d : Kind) (w : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair→ℚ×ℚ)
    (tri : ∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, ¬p.1<p.2 → w p=(0,0))
    (h : pricesFast d w = true) : prices d w = true := by
  unfold pricesFast at h
  cases d with
  | quartic => exact prices_of_forall .quartic w (quarticCheckFast_sound w tri costThreshold h)
  | cubic => exact h
  | gram => exact h

theorem automatic_of_fast (i : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.Id) (h : automaticFast i = true) : automatic i = true := by
  unfold automaticFast at h
  unfold automatic
  dsimp only at h ⊢
  have hck : ∀ e : Tag, (Vector.ofFn (coinsFast (sourceKey i)))[e.val] = coins (sourceKey i) e := fun e => by
    simp [coinsFast_eq]
  have hm : massFast (Vector.ofFn (coinsFast (sourceKey i))) = mass (sourceKey i) :=
    massFast_eq (sourceKey i) _ hck
  have htbl : (Vector.ofFn fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).toArray.getD j.val (0, 0, 0)) =
      DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.table (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i) := rfl
  have hwL : weightedFast i
      (Vector.ofFn fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).toArray.getD j.val (0, 0, 0))
      (Vector.ofFn (coinsFast (sourceKey i))) = weighted i (sourceKey i) :=
    weightedFast_eq i (sourceKey i) _ _ htbl hck
  have hrun : Gaussian.runFrom
      (weightedFast i
        (Vector.ofFn fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).toArray.getD j.val (0, 0, 0))
        (Vector.ofFn (coinsFast (sourceKey i))))
      (massFast (Vector.ofFn (coinsFast (sourceKey i)))) = Gaussian.run i (sourceKey i) := by
    rw [hwL, hm]; rfl
  rw [hrun] at h
  cases hg : Gaussian.run i (sourceKey i) with
  | none => simp [hg] at h
  | some a =>
    simp only [hg] at h ⊢
    set wArr : Vector (Vector (ℚ × ℚ) 17) 17 :=
      Vector.ofFn fun u : Fin 17 => Vector.ofFn fun v : Fin 17 => Gaussian.price a (u, v)
    set wFast : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair → ℚ × ℚ := fun p => wArr[p.1.val][p.2.val]
    have hw : wFast = Gaussian.price a := funext fun ⟨u, v⟩ => by
      simp [wFast, wArr]
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨⟨hcond, hpd⟩, hp⟩
    have hcond0 : numericCond i (sourceKey i) (Gaussian.price a) = true := by
      rw [← hw]
      exact numericCond_of_cached hck hm hcond
    have hres : (weight (1 / massFast (Vector.ofFn (coinsFast (sourceKey i))))
          (weightedFast i
            (Vector.ofFn fun j => (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.triples (DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank.wordAt i)).toArray.getD j.val (0, 0, 0))
            (Vector.ofFn (coinsFast (sourceKey i)))) ++
          (weight (-1) (boundaryForm wFast) ++ weight epsilon unitForm)) =
        residual i (sourceKey i) (Gaussian.price a) := by
      rw [hm, hwL, hw]; rfl
    rw [hres] at hpd
    have hnum : numeric i (sourceKey i) (Gaussian.price a) = true := by
      unfold numeric
      rw [Bool.and_eq_true]
      exact ⟨hcond0, Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price.pdFastN_sound (residual i (sourceKey i) (Gaussian.price a)) hpd⟩
    have htri : ∀ p : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.Pair, ¬p.1 < p.2 → Gaussian.price a p = (0, 0) := by
      unfold numericCond at hcond0
      exact (of_decide_eq_true hcond0).2.2.2.2.2
    rw [hw, pricesPairFast_eq] at hp
    rw [Bool.and_eq_true]
    refine ⟨hnum, ?_⟩
    rw [Bool.or_eq_true] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl (prices_of_fast _ _ htri hp)
    · exact Or.inr (prices_of_fast _ _ htri hp)

end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.SignedTerminal
