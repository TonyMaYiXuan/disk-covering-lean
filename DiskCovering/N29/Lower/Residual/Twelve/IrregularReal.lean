module

public import DiskCovering.N29.Lower.Residual.Twelve.IrregularRods
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularRealData
public import DiskCovering.N29.Lower.Residual.Twelve.Analytic
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Energy.SparseNetwork
meta import DiskCovering.N29.Lower.Residual.Twelve.Analytic

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Receiver (ordered_phases table)
open Geometry.Basic (length)
open DiskCovering.Energy.Graph (edgeNetwork weightedEnergy)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00 DiskCovering.Energy DiskCovering.Energy.Graph
open scoped BigOperators Classical
noncomputable section

abbrev Id := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.Id
def identifiers := (Exact.Certificate.PackedData.decode realIds).getD #[]
def ref (i : Id) := identifiers.getD i.val (-1)
def prices (i : Id) : Vector ℕ 112 :=
  let n := (ref i).toNat
  let raw := ((blocks[n/32]?).bind Exact.Certificate.PackedData.decode).getD #[]
  Vector.ofFn (fun e => (raw.getD (112*(n%32)+e.val) 0).toNat)
def scaled (w : Vector ℕ 112) (e : Rod) : ℤ := (w.get e*graphScale:ℕ)
def network {α : Type*} [Fintype α] (e : α→Node×Node) (c : α→ℤ) (i j : Node) : ℤ :=
  ∑ t,if (e t).1≠(e t).2 then (if (e t).1=i ∧ (e t).2=j then c t else 0)+
    (if (e t).1=j ∧ (e t).2=i then c t else 0) else 0
def pivots := (List.range 52).reverse.map (·+17)
def input (t : Triangles) (w : Vector ℕ 112) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (network (edge t) (scaled w))
@[no_expose] def inputSparse (t : Triangles) (w : Vector ℕ 112) :=
  Lower.Energy.SparseNetwork.table (List.finRange 112) (edge t) (scaled w)
@[csimp] theorem input_eq_sparse : input = inputSparse := by
  funext t w
  exact (Lower.Energy.SparseNetwork.table_eq _ (List.nodup_finRange _) (by ext e; simp) _ _).symm

def terminal (t : Triangles) (w : Vector ℕ 112) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=69) pivots (input t w)).getD #[]
def budget (w : Vector ℕ 112) : ℚ := (∑ e : Rod,(scaled w e:ℚ))*Root.cap^2
def responseOutput (a : Array (Array ℤ)) :=
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (network charge (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a))
@[no_expose] def responseOutputSparse (a : Array (Array ℤ)) :=
  Lower.Energy.SparseNetwork.table ((List.finRange 17).product (List.finRange 17)) charge (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a)
@[csimp] theorem responseOutput_eq_sparse : responseOutput = responseOutputSparse := by
  funext a
  exact (Lower.Energy.SparseNetwork.table_eq _
    ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by ext p; rcases p with ⟨i,j⟩; simp) _ _).symm

def certificate (t : Triangles) (w : Vector ℕ 112) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 69 where
  boundary := 17
  pivots := pivots
  input := input t w
  output := responseOutput a

def shapeStatus (w : Slot→ℕ) (t : Triangles) (j : ℤ) : Bool :=
  decide ((sorted w).length=26 ∧ (∀ k,row (t.get k)∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.graph w) ∧ 0≤j ∧ j<556)

def positivityStatus (a : Array (Array ℤ)) : Bool := decide (∀ p,0≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p)

@[csimp] theorem positivityStatus_eq_native : positivityStatus = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.positivityNative17 := by
  funext a
  apply Bool.eq_iff_iff.mpr
  unfold positivityStatus
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.positivityNative17_eq]

def quadraticStatus (a : Array (Array ℤ)) (limit : ℚ) : Bool :=
  decide (∀ u v : Slot,limit+1≤∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,
    2*(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p:ℚ)*Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p u) (Bridge.Receiver.BridgeLeaf.Ring.mask p v))

@[csimp] theorem quadraticStatus_eq_native : quadraticStatus = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.quadraticOnlyNative17 := by
  funext a limit
  apply Bool.eq_iff_iff.mpr
  unfold quadraticStatus
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.quadraticOnlyNative17_eq]

def coefficientStatus (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ) : Bool :=
  decide (∀ s : _root_.Sym Slot (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k),limit+1≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.coefficientAt k (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a) s)

@[csimp] theorem coefficientStatus_eq_native : coefficientStatus = DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.coefficientOnlyNative := by
  funext k a limit
  apply Bool.eq_iff_iff.mpr
  unfold coefficientStatus
  rw [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.coefficientOnlyNative_eq]

private theorem shapeStatus_sound (w : Slot→ℕ) (t : Triangles) (j : ℤ)
    (pass : shapeStatus w t j=true) :
    (sorted w).length=26 ∧ (∀ k,row (t.get k)∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.graph w) ∧ 0≤j ∧ j<556 := by
  unfold shapeStatus at pass
  exact of_decide_eq_true pass

private theorem positivityStatus_sound (a : Array (Array ℤ)) (pass : positivityStatus a=true) :
    ∀ p,0≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p := by
  unfold positivityStatus at pass
  exact of_decide_eq_true pass

private theorem quadraticStatus_sound (a : Array (Array ℤ)) (limit : ℚ) (pass : quadraticStatus a limit=true) :
    ∀ u v : Slot,limit+1≤∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,
      2*(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p:ℚ)*Bridge.Receiver.BridgeLeaf.Ring.low (Bridge.Receiver.BridgeLeaf.Ring.mode p) (Bridge.Receiver.BridgeLeaf.Ring.mask p u) (Bridge.Receiver.BridgeLeaf.Ring.mask p v) := by
  unfold quadraticStatus at pass
  exact of_decide_eq_true pass

private theorem coefficientStatus_sound (k : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.Kind) (a : Array (Array ℤ)) (limit : ℚ)
    (pass : coefficientStatus k a limit=true) :
    ∀ s : _root_.Sym Slot (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.degree k),limit+1≤DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.coefficientAt k (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a) s := by
  unfold coefficientStatus at pass
  exact of_decide_eq_true pass

def checked (i : Id) : Bool :=
  let w := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i
  let t := table w
  let c := prices i
  let a := terminal t c
  shapeStatus w t (ref i) &&
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (certificate t c a) &&
    (positivityStatus a &&
    (if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=2 then quadraticStatus a (budget c)
     else if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=3 then coefficientStatus .cubic a (budget c)
     else false))

attribute [local irreducible] terminal table prices checked

private theorem cast {α : Type*} [Fintype α] (e : α→Node×Node) (w : α→ℤ) :
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix (network e w)=edgeNetwork e (fun a => (w a:ℝ)) := by
  funext i j
  unfold DiskCovering.N29.Lower.Energy.SignedRoundedSchur.realMatrix network edgeNetwork
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  split_ifs <;> simp

theorem expense (t : Triangles) (w : Vector ℕ 112) {z : Node→Point} {r : ℝ}
    (h : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (certificate t w (terminal t w))=true)
    (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (rods : ∀ e : Rod,sqDist (z (edge t e).1) (z (edge t e).2)≤r^2) :
    (∑ p : Bridge.Receiver.BridgeLeaf.Ring.Pair,(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep (terminal t w) p:ℝ)*sqDist (z (qNode p.1)) (z (qNode p.2)))≤(budget w:ℝ) := by
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at h
  have J := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (certificate t w (terminal t w)) h z z (fun _ _ => rfl)
  have cut : weightedEnergy charge (fun p => (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep (terminal t w) p:ℝ)) z ≤
      weightedEnergy (edge t) (fun e => (scaled w e:ℝ)) z := by
    simpa only [certificate,input,responseOutput,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,cast,networkEnergy_edgeNetwork] using J
  apply cut.trans
  unfold weightedEnergy budget
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e _
  apply mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2))
  unfold scaled;positivity

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

theorem exclude {i : Id} (source : checked i=true) (K : CanonicalAnnulus Y) (id : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  let t := table (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i)
  let c := prices i
  let a := terminal t c
  unfold checked at source
  change (shapeStatus (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i) t (ref i) &&
    DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 52 (certificate t c a) &&
    (positivityStatus a &&
    (if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=2 then quadraticStatus a (budget c)
     else if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=3 then coefficientStatus .cubic a (budget c)
     else false)))=true at source
  obtain ⟨pre,price⟩ := Bool.and_eq_true_iff.mp source
  obtain ⟨tableSrc,net⟩ := Bool.and_eq_true_iff.mp pre
  obtain ⟨non,tests⟩ := Bool.and_eq_true_iff.mp price
  have pos := positivityStatus_sound a non
  have src := shapeStatus_sound (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i) t (ref i) tableSrc
  obtain ⟨z,g,order,rods⟩ := placed K t (fun j => id.symm ▸ src.2.1 j) hc
  have paid := expense t c net hc.1 hu rods
  have up (p : Bridge.Receiver.BridgeLeaf.Ring.Pair) (hi : ¬p.1<p.2) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a p=0 := by simp [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep,hi]
  by_cases deg : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=2
  · rw [ite_eq_left deg] at tests
    obtain ⟨base,phase⟩ := ordered_phases order
    have low := Bridge.Receiver.BridgeLeaf.Ring.whole_circle (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a) (budget c) pos up (quadraticStatus_sound a (budget c) tests)
      order.degree_one (fun k => ⟨order.nonnegative k,order.capped k⟩) _ phase
    exact low.not_ge paid
  rw [ite_eq_right deg] at tests
  by_cases cubic : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=3
  · rw [ite_eq_left cubic] at tests
    have coeff := coefficientStatus_sound .cubic a (budget c) tests
    have low := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Angles.total .cubic (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.keep a) (budget c) (fun _ => 0) pos up (fun v => by
      simpa only [add_zero,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project_eq] using coeff (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Bank.project .cubic v))
      (fun y _ one => by simp [DiskCovering.Energy.Simplex.QuarticSimplex.average_const y one]) _ order
    exact low.not_ge paid
  · rw [ite_eq_right cubic] at tests
    cases tests

def allReal : Bool := (List.finRange 700).all (fun i =>
  if DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=2 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=3 then checked i else true)

theorem area_or_patch (all : allReal=true) (K : CanonicalAnnulus Y) (p : K.HasPatch)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : Id,K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word i ∧ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=4 ∨
      (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=5 ∧ ∃ j : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PatchId,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.parent j=(i.val:ℤ) ∧ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K j)) := by
  obtain ⟨i,id,cat⟩ := DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.classified K p hc hu
  have drop (h : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=2 ∨ DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.kind i=3) : False := by
    have yes := List.all_eq_true.mp all i (List.mem_finRange i)
    exact exclude (by simpa [h] using yes) K id hc hu
  refine ⟨i,id,?_⟩
  rcases cat with a|b|c|d
  · exact (drop (Or.inl a)).elim
  · exact (drop (Or.inr b)).elim
  · exact Or.inl c
  · exact Or.inr d

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows
