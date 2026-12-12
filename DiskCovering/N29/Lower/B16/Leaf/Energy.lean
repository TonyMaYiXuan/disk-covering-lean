module

public import DiskCovering.N29.Lower.B16.Leaf.First
public import DiskCovering.N29.Lower.B16.Graph
public import DiskCovering.N29.Lower.B16.Leaf.Fees
public import DiskCovering.N29.Lower.Energy.SparseNetwork

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
open DiskCovering.Energy.Graph (weightedEnergy)
open DiskCovering.Energy DiskCovering.Energy.Graph
open K9.Classification.SixteenNinePlain (Pair mode mask low Ordered ordered_phases whole_circle)
open DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain (graph graph_cast keep)
open DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut (Slot)
open scoped BigOperators Classical
noncomputable section

abbrev Triple (s : ℕ) := Fin s × Fin s × Fin s
def row {s : ℕ} (t : Triple s) : Finset (Fin s) := {t.1,t.2.1,t.2.2}
abbrev Node (s f : ℕ) := Fin (16+s+f)
abbrev Leg (f : ℕ) := Fin (3*f+32)

structure Network (s f : ℕ) where
  faces : Vector (Triple s) f
  owners : Slot→Fin s
  price : Leg f→ℕ

def anchor (s f : ℕ) (i : Slot) : Node s f := ⟨i.val,by omega⟩
def site (f : ℕ) {s : ℕ} (j : Fin s) : Node s f := ⟨16+j.val,by omega⟩
def witness (s : ℕ) {f : ℕ} (j : Fin f) : Node s f := ⟨16+s+j.val,by omega⟩
def boundary (s f : ℕ) (p : Pair) := (anchor s f p.1,anchor s f p.2)

variable {s f : ℕ}
def edge (N : Network s f) (e : Leg f) : Node s f × Node s f :=
  if h : e.val<3*f then
    let j : Fin f := ⟨e.val/3,by omega⟩
    let t := N.faces.get j
    (site f (if e.val%3=0 then t.1 else if e.val%3=1 then t.2.1 else t.2.2),witness s j)
  else
    let a : Slot := ⟨(e.val-3*f)/2,by omega⟩
    (site f (N.owners (if (e.val-3*f)%2=0 then a else a+1)),anchor s f a)

def money (N : Network s f) (e : Leg f) : ℤ := (N.price e*K9.Classification.SixteenNinePlain.scale:ℕ)
def pivots (s f : ℕ) := (List.range (s+f)).reverse.map (·+16)
def input (N : Network s f) := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (edge N) (money N))
@[no_expose] def inputSparse (N : Network s f) :=
  Lower.Energy.SparseNetwork.table (List.finRange (3*f+32)) (edge N) (money N)

@[csimp] theorem input_eq_sparse : @input = @inputSparse := by
  funext s f N
  exact (Lower.Energy.SparseNetwork.table_eq _ (List.nodup_finRange _)
    (by ext e; simp) _ _).symm

def output (N : Network s f) := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached (n:=16+s+f) (pivots s f) (input N)).getD #[]

@[no_expose] def outputLocal (N : Network s f) :=
  (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal (n:=16+s+f) (s+f) (pivots s f) (input N)).getD #[]

@[csimp] theorem output_eq_local : @output = @outputLocal := by
  funext s f N
  simp only [output, outputLocal, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal_eq]

def limit (N : Network s f) : ℚ := (∑ e : Leg f,(money N e:ℚ))*Root.cap^2

@[no_expose] def limitFast (N : Network s f) : ℚ :=
  (((List.finRange (3*f+32)).foldl (fun acc e => acc + money N e) 0 : ℤ) : ℚ) * Root.cap^2

@[csimp] theorem limit_eq_fast : @limit = @limitFast := by
  funext s f N
  unfold limit limitFast
  congr 1
  have hfold : ∀ (l : List (Leg f)) (init : ℤ),
      l.foldl (fun acc e => acc + money N e) init = init + (l.map (money N)).sum := by
    intro l init
    induction l generalizing init with
    | nil => simp
    | cons x xs ih => simp [List.foldl_cons, ih, add_assoc]
  rw [hfold, zero_add, ← List.sum_toFinset _ (List.nodup_finRange _)]
  have huniv : (List.finRange (3*f+32)).toFinset = Finset.univ := by ext x; simp
  rw [huniv, Int.cast_sum]

def responseTable (s f : ℕ) (a : Array (Array ℤ)) :=
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableOfMatrix (graph (boundary s f) (keep a))

@[no_expose] def responseSparse (s f : ℕ) (a : Array (Array ℤ)) :=
  Lower.Energy.SparseNetwork.table ((List.finRange 16).product (List.finRange 16))
    (boundary s f) (keep a)

@[csimp] theorem responseTable_eq_sparse : responseTable = responseSparse := by
  funext s f a
  exact (Lower.Energy.SparseNetwork.table_eq _ ((List.nodup_finRange _).product
    (List.nodup_finRange _)) (by ext p; rcases p with ⟨i,j⟩; simp) _ _).symm

def cert (N : Network s f) (a : Array (Array ℤ)) : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.Certificate (16+s+f) where
  boundary := 16
  pivots := pivots s f
  input := input N
  output := responseTable s f a

def checked (N : Network s f) : Bool :=
  let a := output N
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal (s+f) (cert N a) && DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain.costStatus a (limit N)

@[no_expose] def checkedFast (N : Network s f) : Bool :=
  let inp := input N
  let a := (DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal (n:=16+s+f) (s+f) (pivots s f) inp).getD #[]
  DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal (n:=16+s+f) (s+f)
      { boundary := 16, pivots := pivots s f, input := inp, output := responseTable s f a } &&
    DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain.costStatus a (limit N)

@[csimp] theorem checked_eq_fast : @checked = @checkedFast := by
  funext s f N
  unfold checked checkedFast output cert
  simp only [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runCached_eq, DiskCovering.N29.Lower.Energy.SignedRoundedSchur.runLocal_eq]

private def place (q : Slot→Point) (c : Fin s→Point) (w : Fin f→Point) (k : Node s f) :=
  if h : k.val<16 then q ⟨k.val,h⟩ else if h' : k.val<16+s then c ⟨k.val-16,by omega⟩
  else w ⟨k.val-(16+s),by omega⟩

/-- Eliminate the actual common face witnesses of the competitor and
use the very same sixteen anchors on the positive circle. -/
theorem physical_upper (N : Network s f)
    (networkOK : DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal (s+f) (cert N (output N))=true) {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (q : Slot→Point) (c : Fin s→Point)
    (face : ∀ j,∃ w,∀ k∈row (N.faces.get j),sqDist (c k) w≤r^2)
    (seams : ∀ i,sqDist (c (N.owners i)) (q i)≤r^2 ∧ sqDist (c (N.owners (i+1))) (q i)≤r^2) :
    (∑ p : Pair,(keep (output N) p:ℝ)*sqDist (q p.1) (q p.2))≤(limit N:ℝ) := by
  choose w cost using face
  let z := place q c w
  have qa (i : Slot) : z (anchor s f i)=q i := by simp [z,place,anchor,i.isLt]
  have cen (i : Fin s) : z (site f i)=c i := by
    simp [z,place,site,show ¬16+i.val<16 by omega,show 16+i.val<16+s by omega]
  have wit (i : Fin f) : z (witness s i)=w i := by
    simp [z,place,witness,show ¬16+s+i.val<16 by omega,show ¬16+s+i.val<16+s by omega]
  have rods (e : Leg f) : sqDist (z (edge N e).1) (z (edge N e).2)≤r^2 := by
    by_cases h : e.val<3*f
    · simp only [edge,dite_eq_left h,cen,wit]
      apply cost;split_ifs <;> simp [row]
    · simp only [edge,dite_eq_right h,cen,qa]
      split_ifs <;> first | exact (seams _).1 | exact (seams _).2
  let a := output N
  have net := networkOK
  rw [DiskCovering.N29.Lower.Energy.SignedRoundedSchur.checkLocal_eq] at net
  have lower := DiskCovering.N29.Lower.Energy.SignedRoundedSchur.check_sound (cert N a) net z z (fun _ _ => rfl)
  have bound : weightedEnergy (boundary s f) (fun p => (keep a p:ℝ)) z≤
      weightedEnergy (edge N) (fun l => (money N l:ℝ)) z := by
    simpa only [cert,input,responseTable,DiskCovering.N29.Lower.Energy.SignedRoundedSchur.tableView_ofMatrix,graph_cast,networkEnergy_edgeNetwork] using lower
  have pay : weightedEnergy (edge N) (fun l => (money N l:ℝ)) z≤(limit N:ℝ) := by
    unfold weightedEnergy limit
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro e _
    exact mul_le_mul_of_nonneg_left ((rods e).trans (pow_le_pow_left₀ hr hu 2)) (by unfold money;positivity)
  have cap := bound.trans pay
  change (∑ p : Pair,(keep a p:ℝ)*sqDist (z (anchor s f p.1)) (z (anchor s f p.2)))≤_ at cap
  simp only [qa] at cap
  exact cap

theorem exclude (N : Network s f) (ok : checked N=true) {r : ℝ} (hr : 0≤r) (hu : r≤(Root.cap:ℝ))
    (q : Slot→Point) (g : Slot→ℝ) (order : Ordered q g) (c : Fin s→Point)
    (face : ∀ j,∃ w,∀ k∈row (N.faces.get j),sqDist (c k) w≤r^2)
    (seams : ∀ i,sqDist (c (N.owners i)) (q i)≤r^2 ∧ sqDist (c (N.owners (i+1))) (q i)≤r^2) : False := by
  let a:=output N
  obtain ⟨net,fee⟩:=Bool.and_eq_true_iff.mp ok
  have cap:=physical_upper N net hr hu q c face seams
  obtain ⟨pos,coeff⟩ := DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain.costStatus_sound a (limit N) fee
  obtain ⟨base,phase⟩ := ordered_phases order
  exact (whole_circle (keep a) (limit N) pos (fun p hp => by simp [DiskCovering.N29.Lower.B16.Classification.SixteenNinePlain.keep,hp]) coeff
    order.degree_one (fun j => ⟨order.nonnegative j,order.capped j⟩) q phase).not_ge cap

def weights (bank : Array Exact.Certificate.CompactData.Payload) (id : ℕ) (n : ℕ) : Fin n → ℕ :=
  let a := ((bank[id/16]?).bind Exact.Certificate.PackedData.decode).getD #[]
  fun j => (a.getD (n*(id%16)+j.val) 0).toNat
end
end DiskCovering.N29.Lower.B16.Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee
