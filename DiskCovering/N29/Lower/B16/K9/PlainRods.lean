module

public import DiskCovering.N29.Lower.B16.Graph
public import DiskCovering.N29.Lower.B16.PriceFirst
public import DiskCovering.N29.Lower.Energy.SparseNetwork
meta import DiskCovering.N29.Lower.B16.Graph
meta import DiskCovering.N29.Lower.B16.PriceFirst
meta import DiskCovering.N29.Lower.Energy.SparseNetwork

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
open DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain (costStatus costStatus_sound graph graph_cast keep)
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.SourceWord (ends node lengthAt Physical)
open DiskCovering.Energy DiskCovering.Energy.Graph
open DiskCovering.N29.Lower.B16.Classification.SixteenJoint (Node Leg Face anchor)
open scoped BigOperators Classical
noncomputable section
abbrev LocalId := Fin 7
def fetch (p : Exact.Certificate.CompactData.Payload) (i : LocalId) (l : Leg) :=
  ((Exact.Certificate.PackedData.decode p).getD #[]).getD (107*i.val+l.val) (-1)
def decodedToOriginal : Array ℤ := (Exact.Certificate.PackedData.decode toOriginal).getD #[]
def decodedSourceWeight : Array ℤ := (Exact.Certificate.PackedData.decode sourceWeight).getD #[]
def leg (i : LocalId) (l : Leg) : Leg := ⟨(fetch toOriginal i l).toNat%107,by omega⟩
@[no_expose] def legFast (i : LocalId) (l : Leg) : Leg :=
  ⟨(decodedToOriginal.getD (107*i.val+l.val) (-1)).toNat%107,by omega⟩
@[csimp] theorem leg_eq_fast : leg = legFast := by
  funext i l
  unfold leg legFast decodedToOriginal fetch
  rfl
def weight (i : LocalId) (l : Leg) := (fetch sourceWeight i (leg i l)).toNat
@[no_expose] def weightFast (i : LocalId) (l : Leg) :=
  (decodedSourceWeight.getD (107*i.val+(leg i l).val) (-1)).toNat
@[csimp] theorem weight_eq_fast : weight = weightFast := by
  funext i l
  unfold weight weightFast decodedSourceWeight fetch
  rfl

/-- Source labels are shell 0 to 8, owner 9 to 24, the witnesses of the
lexicographically ordered triples 25 to 49, and the original anchors 50 to 65. -/
def siteId (s : Node) := if s.val<32 then 9+(s.val-16) else s.val-32
def faceKey (row : Fin 71) (f : Face) :=
  let v := (List.ofFn (fun j : Fin 3 => siteId (node row f j))).mergeSort
  10000*v[0]?.getD 0+100*v[1]?.getD 0+v[2]?.getD 0
def oldNode (row : Fin 71) (s : Node) :=
  if s.val<16 then 50+s.val else if s.val<41 then siteId s else
    25+(Finset.univ.filter (fun f : Face => faceKey row f<faceKey row ⟨s.val-41,by omega⟩)).card
def wire (a b : ℕ) := 100*min a b+max a b

def boundInput (i : LocalId) : Prop :=
  realRows.get i=DiskCovering.N29.Lower.B16.Classification.SixteenPrice.scalar.get i ∧ Function.Bijective (leg i) ∧ ∀ l : Leg,
    let row := realRows.get i
    let e := ends row l
    (fetch toOriginal i l:ℤ)=(leg i l).val ∧ 0<weight i l ∧
    fetch originalEnds i (leg i l)=(wire (oldNode row e.1) (oldNode row e.2):ℤ)
instance (i : LocalId) : Decidable (boundInput i) := by unfold boundInput;infer_instance

set_option maxHeartbeats 0 in
theorem bindings : ∀ i,boundInput i := by native_decide

def boundary (p : Pair) := (anchor p.1,anchor p.2)
def money (i : LocalId) (l : Leg) : ℤ := (weight i l*scale:ℕ)
def pivots := (List.range 50).reverse.map (·+16)
def input (i : LocalId) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (ends (realRows.get i)) (money i))
@[no_expose] def inputSparse (i : LocalId) :=
  Lower.Energy.SparseNetwork.table (List.finRange 107) (ends (realRows.get i)) (money i)
@[csimp] theorem input_eq_sparse : input = inputSparse := by
  funext i
  exact (Lower.Energy.SparseNetwork.table_eq _ (List.nodup_finRange _) (by ext e; simp) _ _).symm

def output (i : LocalId) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=66) pivots (input i)).getD #[]
def limit (i : LocalId) : ℚ := (∑ l : Leg,(money i l:ℚ))*Root.cap^2
def responseOutput (a : Array (Array ℤ)) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph boundary (keep a))
@[no_expose] def responseOutputSparse (a : Array (Array ℤ)) :=
  Lower.Energy.SparseNetwork.table ((List.finRange 16).product (List.finRange 16)) boundary (keep a)
@[csimp] theorem responseOutput_eq_sparse : responseOutput = responseOutputSparse := by
  funext a
  exact (Lower.Energy.SparseNetwork.table_eq _
    ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by ext p; rcases p with ⟨u,v⟩; simp) _ _).symm

def cert (i : LocalId) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate 66 where
  boundary := 16
  pivots := pivots
  input := input i
  output := responseOutput a

def checked (i : LocalId) : Bool :=
  let a := output i
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 50 (cert i a) && costStatus a (limit i)

attribute [local irreducible] output

theorem exclude (i : LocalId) {z : Node→Point} {r : ℝ} (Y : Physical (DiskCovering.N29.Lower.B16.Classification.SixteenPrice.scalar.get i) z r)
    {g : I→ℝ} (order : Ordered (fun j => z (anchor j)) g) (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (OK : checked i=true) : False := by
  let a := output i
  unfold checked at OK
  change (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal 50 (cert i a) && costStatus a (limit i))=true at OK
  obtain ⟨net,fee⟩ := Bool.and_eq_true_iff.mp OK
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at net
  obtain ⟨pos,coeff⟩ := costStatus_sound a (limit i) fee
  have cut := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert i a) net z z (fun _ _ => rfl)
  have bound : weightedEnergy boundary (fun p => (keep a p:ℝ)) z≤weightedEnergy (ends (realRows.get i)) (fun l => (money i l:ℝ)) z := by
    simpa only [cert,input,responseOutput,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using cut
  have top : weightedEnergy (ends (realRows.get i)) (fun l => (money i l:ℝ)) z≤(limit i:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l _
    rw [(bindings i).1]
    exact mul_le_mul_of_nonneg_left ((Y.rods l).trans (pow_le_pow_left₀ hr hu 2)) (by unfold money;positivity)
  obtain ⟨base,phase⟩ := ordered_phases order
  have lowPay := whole_circle (keep a) (limit i) pos (fun p hp => by simp [keep,hp]) coeff
    order.degree_one (fun j => ⟨order.nonnegative j,order.capped j⟩) (fun j => z (anchor j)) phase
  exact lowPay.not_ge (bound.trans top)
end
end DiskCovering.N29.Lower.B16.K9.Classification.SixteenNinePlain
