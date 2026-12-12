module

public import DiskCovering.N29.Lower.Residual.Twelve.OwnerPaths
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularCensusData
meta import DiskCovering.N29.Lower.Residual.Twelve.OwnerPaths
meta import DiskCovering.N29.Lower.Residual.Twelve.IrregularCensusData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (deep edges)
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification
open scoped BigOperators Fin.NatCast
noncomputable section

abbrev Id := Fin 700
abbrev PatchId := Fin 282
def interleavePairs (ks vs : Array ℤ) : Array ℤ := Id.run do
  let n := min ks.size vs.size
  let mut out := Array.emptyWithCapacity (2 * n)
  for i in [:n] do
    out := out.push (ks[i]!)
    out := out.push (vs[i]!)
  return out
def routes := interleavePairs ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode routesKeys).getD #[]) ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode routesVals).getD #[])
def words := interleavePairs ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordsKeys).getD #[]) ((DiskCovering.Exact.Certificate.CompactStream.Payload.decode wordsVals).getD #[])
def starts := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode startsRaw).getD #[]
def hops := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode stepsRaw).getD #[]
def patchRows := (DiskCovering.Exact.Certificate.CompactStream.Payload.decode patchRaw).getD #[]
def key (i : Id) := (words.getD (2*i.val) 0).toNat
def kind (i : Id) := (words.getD (2*i.val+1) 0).toNat
def word (i : Id) (j : Slot) := (key i/4^(16-j.val))%4
def parent (j : PatchId) := (patchRows.getD (3*j.val) (-1))
def isFan (j : PatchId) := decide (patchRows.getD (3*j.val+1) (-1)=1)
def mask (j : PatchId) : Finset S :=
  Finset.univ.filter (fun k => ((patchRows.getD (3*j.val+2) 0).toNat.testBit k.val))
def route (k : ℕ) : ℕ→ℕ→ℕ→ℤ
  | 0,_,_ => 0
  | n+1,lo,hi =>
    if lo<hi then
      let m := (lo+hi)/2
      let x := routes.getD (2*m) (-1)
      if x=(k:ℤ) then routes.getD (2*m+1) 0
      else if (k:ℤ)<x then route k n lo m else route k n (m+1) hi
    else 0

def offset (j : ℕ) := (starts.getD j 0).toNat
def width (j : ℕ) := offset (j+1)-offset j
def token (j : ℕ) (k : Fin (width j)) := (hops.getD (offset j+k.val) 0).toNat
def slot (j : ℕ) (k : Fin (width j)) : Slot := ((token j k%17:ℕ):Slot)
def guard (j : ℕ) (k : Fin (width j)) := token j k/17

def checkLoop (w : Slot→ℕ) (j : ℕ) := decide
  ((∀ k : Fin (width j),legal w (slot j k) (slot j (finRotate _ k)) (guard j k)) ∧
   (∑ k : Fin (width j),price (slot j k) (slot j (finRotate _ k)) (guard j k))<0)
private theorem impossible {w : Slot→ℕ} {j : ℕ} (yes : checkLoop w j=true) : ¬Feasible w := by
  unfold checkLoop at yes
  obtain ⟨edges,negative⟩ := of_decide_eq_true yes
  rintro ⟨u,valid⟩
  let t := fun k => u (slot j k)
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => valid _ _ _ (edges k))
  change (∑ k : Fin (width j), (t (finRotate _ k)-t k))≤_ at total
  rw [Finset.sum_sub_distrib,Equiv.sum_comp (finRotate _) t,sub_self] at total
  have neg : ((∑ k : Fin (width j),price (slot j k) (slot j (finRotate _ k)) (guard j k):ℚ):ℝ)<0 :=
    by exact_mod_cast negative
  push_cast at neg
  exact neg.not_ge total

def retained (w : Slot→ℕ) : Bool :=
  let j := route (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey w) 16 0 6470
  if j<0 then checkLoop w (-1-j).toNat
  else if h : 0<j ∧ j.toNat≤700 then
    let i : Id := ⟨j.toNat-1,by omega⟩
    decide (∀ k,w k=word i k)
  else false

private theorem actualId {w : Slot→ℕ} (radial : Feasible w) (src : retained w=true) : ∃ i : Id,w=word i := by
  unfold retained at src
  dsimp only at src
  split at src
  · exact (impossible src radial).elim
  · split at src
    · exact ⟨_,funext (of_decide_eq_true src)⟩
    · contradiction

/-- Enumerate just the remaining number of shell tokens. A zero token
owner carries word value 1, a single owner 2, a double owner 3. -/
def choices : ℕ→ℕ→List (List ℕ)
  | 0,m => if m=0 then [[]] else []
  | k+1,m => [1,2,3].flatMap (fun a =>
      if a≤m ∧ k≤m-a ∧ m-a≤3*k then (choices k (m-a)).map (a::·) else [])

private theorem sums (l : List ℕ) (dig : ∀ a∈l,1≤a ∧ a≤3) : l.length≤l.sum ∧ l.sum≤3*l.length := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    have head := dig a (by simp)
    have ts := ih (by intro b h;exact dig b (by simp [h]))
    simp only [List.length_cons,List.sum_cons];omega
private theorem enumerated (l : List ℕ) (dig : ∀ a∈l,1≤a ∧ a≤3) : l∈choices l.length l.sum := by
  induction l with
  | nil => simp [choices]
  | cons a xs ih =>
    have head := dig a (by simp)
    have tail := fun b (h : b∈xs) => dig b (by simp [h])
    have limits := sums xs tail
    have hit := ih tail
    simp only [List.length_cons,List.sum_cons,choices,List.mem_flatMap]
    refine ⟨a,by simp;omega,?_⟩
    rw [show a+xs.sum-a=xs.sum by omega,ite_eq_left ⟨by omega,limits⟩]
    exact List.mem_map.mpr ⟨xs,hit,rfl⟩

def canon (w : Slot→ℕ) := (8≤(Finset.univ.filter (fun i => 2≤w i)).card) ∧
  ∀ a : OwnerAction,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey w≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.wordKey (w∘own a)
instance (w : Slot→ℕ) : Decidable (canon w) := by unfold canon;infer_instance
def read (l : List ℕ) (i : Slot) := l[i.val]?.getD 0

def tranche (v : Fin 8) : Bool := (choices 17 26).all fun l =>
  let w := read l
  if cursor w 6%8=v.val ∧ canon w then retained w else true

private theorem finiteCensus : ∀ v : Fin 8,tranche v=true := by native_decide

theorem routed (w : Slot→ℕ) (digits : ∀ i,1≤w i ∧ w i≤3) (mass : ∑ i,w i=26) (first : canon w) :
    retained w=true := by
  let l := List.ofFn w
  have b := enumerated l (by intro a ha; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha;exact digits j)
  have len : l.length=17 := by simp [l]
  have total : l.sum=26 := by simpa only [l,List.sum_ofFn] using mass
  rw [len,total] at b
  have back : read l=w := by
    funext i
    have lt : i.val<l.length := by simpa only [len] using i.isLt
    rw [read,List.getElem?_eq_getElem lt,Option.getD_some]
    exact List.getElem_ofFn lt
  let v : Fin 8 := ⟨cursor w 6%8,Nat.mod_lt _ (by decide)⟩
  have all := finiteCensus v
  unfold tranche at all
  have yes := List.all_eq_true.mp all l b
  dsimp only at yes
  rw [back] at yes
  simpa only [v,true_and,first,ite_true] using yes

private theorem compose : ∀ a b : OwnerAction,∃ c : OwnerAction,∀ k,own a (own b k)=own c k := by
  rintro ⟨f,a⟩ ⟨g,b⟩
  cases f <;> cases g
  · refine ⟨(false,a+b),fun k => ?_⟩
    simp only [own,Bool.false_eq_true,ite_false]
    abel
  · refine ⟨(true,a+b),fun k => ?_⟩
    simp only [own,Bool.false_eq_true,ite_false,ite_true]
    abel
  · refine ⟨(true,a-b),fun k => ?_⟩
    simp only [own,Bool.false_eq_true,ite_false,ite_true]
    abel
  · refine ⟨(false,a-b),fun k => ?_⟩
    simp only [own,Bool.false_eq_true,ite_false,ite_true]
    abel
private theorem digit_relabel (a : OwnerAction) (T : Frame) (k : Slot) :
    multiplicity (relabel a T) k=multiplicity T (own a k) := by
  unfold multiplicity selected
  congr 1
  apply congrArg Finset.card
  ext j;simp [relabel,inverse_iff]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

/-- The original competitor selects a unique source word. Each of the 5,770
remaining canonical words has already met a strictly negative cycle of real
two-, four-, six- or eight-rod comparisons in these same 26 true faces. -/
theorem actual_word (K : CanonicalAnnulus Y) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : ∃ i : Id,K.w=word i := by
  refine actualId (physical K hc hu) (routed K.w K.digit K.read.sum ⟨K.nonempty_fans,fun b => ?_⟩)
  obtain ⟨c,eq⟩ := compose K.action b
  have id : K.w∘own b=multiplicity (relabel c Y.frame) := by
    funext k
    simp only [Function.comp_apply,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.CanonicalAnnulus.w,digit_relabel,eq k]
  rw [id];exact K.minimal c

private def checkPatch (i : Id) (fan : Bool) (t : Finset S) (j : PatchId) : Bool :=
  decide (parent j = (i.val : ℤ) ∧ isFan j = fan) &&
    (if fan then decide (mask j ⊆ t) else decide (mask j = t))

private def hasCheckedPatch (i : Id) (fan : Bool) (t : Finset S) : Bool :=
  (List.finRange 282).any (checkPatch i fan t)

private theorem originalKind : ∀ i : Id, kind i = 2 ∨ kind i = 3 ∨ kind i = 4 ∨ kind i = 5 := by
  native_decide

private theorem originalKey : ∀ i j : Id, key i = key j → i = j := by
  native_decide

private def checkFanPatches (i : Id) : Bool :=
  @decide (∀ t ∈ patterns, hasCheckedPatch i true t = true) (Finset.decidableDforallFinset)

private theorem originalPatches : ∀ i : Id, kind i = 5 →
    (∀ k : S, hasCheckedPatch i false {k,k+1,k+2} = true) ∧ checkFanPatches i = true := by
  native_decide

private theorem originalInventory :
    (∀ i : Id,kind i=2 ∨ kind i=3 ∨ kind i=4 ∨ kind i=5) ∧
    (∀ i : Id,kind i=5 →
      (∀ k : S,∃ j : PatchId,parent j=(i.val:ℤ) ∧ isFan j=false ∧ mask j={k,k+1,k+2}) ∧
      (∀ t∈patterns,∃ j : PatchId,parent j=(i.val:ℤ) ∧ isFan j=true ∧ mask j⊆t)) ∧
    (∀ i j : Id,key i=key j → i=j) := by
  refine ⟨originalKind, ?_, originalKey⟩
  intro i hi
  obtain ⟨ears, fans⟩ := originalPatches i hi
  have fanRows : ∀ t ∈ patterns, hasCheckedPatch i true t = true := by
    unfold checkFanPatches at fans
    exact @of_decide_eq_true _ Finset.decidableDforallFinset fans
  constructor
  · intro k
    obtain ⟨j, _, matchRow⟩ := List.any_eq_true.mp (ears k)
    obtain ⟨row, maskEq⟩ := Bool.and_eq_true_iff.mp matchRow
    exact ⟨j, (of_decide_eq_true row).1, (of_decide_eq_true row).2,
      of_decide_eq_true (by simpa only [Bool.false_eq_true, ite_false] using maskEq)⟩
  · intro t ht
    obtain ⟨j, _, matchRow⟩ := List.any_eq_true.mp (fanRows t ht)
    obtain ⟨row, subset⟩ := Bool.and_eq_true_iff.mp matchRow
    exact ⟨j, (of_decide_eq_true row).1, (of_decide_eq_true row).2,
      of_decide_eq_true (by simpa only [ite_true] using subset)⟩

def PaidPatch (K : CanonicalAnnulus Y) (j : PatchId) : Prop :=
  if isFan j then ∃ z∈Q \ Finset.univ.image P.vertices,
    (∀ k∈mask j,sqDist (d z) (d (K.s k))≤(2*r)^2) ∧
      ∀ k∈mask j,k+1∈mask j → ∃ w,CoreRods A Q {z,K.s k,K.s (k+1)} w
  else (∃ w,CoreRods A Q ((mask j).image K.s) w) ∧
    ∀ a∈mask j,∀ b∈mask j,sqDist (d (K.s a)) (d (K.s b))≤(2*r)^2

theorem paid_patch {K : CanonicalAnnulus Y} (p : K.HasPatch) (i : Id) (mode : kind i=5) :
    ∃ j : PatchId,parent j=(i.val:ℤ) ∧ PaidPatch K j := by
  obtain ⟨tri,fan⟩ := originalInventory.2.1 i mode
  rcases p with ⟨k,w,face,edges⟩|⟨z,deep,t,mark,actual⟩
  · obtain ⟨j,id,plain,marks⟩ := tri k
    exact ⟨j,id,by simpa [PaidPatch,plain,marks] using And.intro (Exists.intro w face) edges⟩
  · obtain ⟨j,id,hit,sub⟩ := fan t mark
    obtain ⟨edges,face⟩ := actual _ sub
    refine ⟨j,id,?_⟩
    simp only [PaidPatch,hit,ite_true]
    exact ⟨z,deep,edges,face⟩

theorem classified (K : CanonicalAnnulus Y) (p : K.HasPatch) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : Id,K.w=word i ∧ (kind i=2 ∨ kind i=3 ∨ kind i=4 ∨
      (kind i=5 ∧ ∃ j : PatchId,parent j=(i.val:ℤ) ∧ PaidPatch K j)) := by
  obtain ⟨i,id⟩ := actual_word K hc hu
  refine ⟨i,id,?_⟩
  rcases originalInventory.1 i with a|b|c|e
  · exact Or.inl a
  · exact Or.inr (Or.inl b)
  · exact Or.inr (Or.inr (Or.inl c))
  · exact Or.inr (Or.inr (Or.inr ⟨e,paid_patch p i e⟩))

def OriginalReceipt (Y : Worded A Q hb P hs) : Prop :=
  ∃ K : CanonicalAnnulus Y,∃ i : Id,K.w=word i ∧ (kind i=2 ∨ kind i=3 ∨ kind i=4 ∨
    (kind i=5 ∧ ∃ j : PatchId,parent j=(i.val:ℤ) ∧ PaidPatch K j))

theorem original_receipt (Y : Worded A Q hb P hs) (dis : Disjoint Q (positiveOwners d))
    (many : 8≤(Finset.univ.image P.supporter).card) (geo : PatchGeometry P hs)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : OriginalReceipt Y := by
  obtain ⟨K⟩ := canonical_annulus Y dis many
  exact ⟨K,classified K (K.patch geo) hc hu⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17
