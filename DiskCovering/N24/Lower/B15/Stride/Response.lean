module

public import DiskCovering.N24.Lower.B15.Stride.Faces
public import DiskCovering.N24.Lower.B15.Stride.NetworkData
public import DiskCovering.N24.Lower.B15.Stride.CellData
public import DiskCovering.N24.Lower.B15.Circle.Network
import DiskCovering.N24.Lower.B15.SchurReplay
meta import DiskCovering.N24.Lower.B15.Stride.Faces
meta import DiskCovering.N24.Lower.B15.Stride.NetworkData
meta import DiskCovering.N24.Lower.B15.Stride.CellData
meta import DiskCovering.N24.Lower.B15.Circle.Network
meta import DiskCovering.N24.Lower.B15.SchurReplay

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Energy DiskCovering.Energy.Graph DiskCovering.Energy.Graph.RoundedSchur DiskCovering.N24.Lower.B15.Circle Circle.CoreCatalogue DiskCovering.N24.Lower.B15.Rings Rings.OriginalMesh
open scoped BigOperators

abbrev Model := Fin 887
abbrev Cell := Fin 2683
abbrev Node := Fin 41
abbrev Edge := Fin 72
abbrev Pair := Fin 28

def read (start words : Array Int) (index pos : ℕ) :=
  (words.getD ((start.getD index 0).toNat+pos) 0).toNat
def netWord (n : Model) (k : ℕ) := read Data.networkStart Data.networkWords n.val k
def cellWord (c : Cell) (k : ℕ) := read Data.cellStart Data.cellWords c.val k
def index8 (j : ℕ) : Fin 8 := ⟨j%8,by omega⟩
def node (j : ℕ) : Node := ⟨j%41,by omega⟩
def modelCore (n : Model) : Core := ⟨netWord n 0%39,by omega⟩
def retained (n : Model) := netWord n 1
def guard (n : Model) (k : Fin 8) := netWord n (2+k.val)
def extra (n : Model) := netWord n 10
def sole (n : Model) (k : ℕ) := index8 (netWord n (11+k))
def startMass (n : Model) := 12+extra n
def countMass (n : Model) := netWord n (startMass n-1)
def weight (n : Model) (e : Edge) := if e.val<countMass n then netWord n (startMass n+e.val) else 0
def startStiff (n : Model) := startMass n+countMass n+1
def stiffness (n : Model) (p : Pair) :=
  if p.val<netWord n (startStiff n-1) then netWord n (startStiff n+p.val) else 0

def ends (n : Model) (p : Pair) : Node × Node :=
  (((List.range (retained n)).flatMap fun i=>
    ((List.range (retained n)).filter (i<·)).map (fun j=>(node i,node j)))[p.val]?).getD (0,0)

def sourceNode (n : Model) (group : ℕ) (k : Fin 3) : ℕ :=
  let m:=retained n
  if group < 8 then m+(corner (modelCore n) (index8 group) k).val
  else if group < 16 then
    let j:=index8 (group-8)
    if k=0 then m+j.val else if k=1 then m+(finRotate 8 j).val else guard n j
  else
    let j:=sole n (group-16)
    if k=0 then guard n ((finRotate 8).symm j) else if k=1 then guard n j else m+j.val

def ck (e : Edge) : Fin 3 := ⟨e.val%3,by omega⟩
def rods (n : Model) (e : Edge) : Node × Node := (node (retained n+9+e.val/3), node (sourceNode n (e.val/3) (ck e)))

def order (n : Model) := ((List.range (25+extra n)).map (retained n+·)).reverse
def input (n : Model) := DiskCovering.N24.Lower.B15.Circle.net (rods n) (weight n)
def output (n : Model) := DiskCovering.N24.Lower.B15.Circle.net (ends n) (stiffness n)
def schurOK (n : Model) :=
  match runIndices (order n) (input n) with
  | none=>false
  | some W=>decide (∀ i j : Node,W i j=output n i j)

@[noinline] private def responseOK (n : Model) (A B : DiskCovering.N24.Lower.B15.SchurReplay.Rows 41) : Bool :=
  decide (WellFormed (DiskCovering.N24.Lower.B15.SchurReplay.view A)) &&
    match DiskCovering.N24.Lower.B15.SchurReplay.run (order n) A with
    | none => false
    | some W => decide (∀ i j : Node, DiskCovering.N24.Lower.B15.SchurReplay.view W i j = DiskCovering.N24.Lower.B15.SchurReplay.view B i j)

private theorem responseOK_eq (n : Model) (A B : DiskCovering.N24.Lower.B15.SchurReplay.Rows 41)
    (ha : DiskCovering.N24.Lower.B15.SchurReplay.view A = input n) (hb : DiskCovering.N24.Lower.B15.SchurReplay.view B = output n) :
    responseOK n A B = (decide (WellFormed (input n)) && schurOK n) := by
  unfold responseOK schurOK
  rw [← ha, ← DiskCovering.N24.Lower.B15.SchurReplay.run_view, ← hb]
  cases DiskCovering.N24.Lower.B15.SchurReplay.run (order n) A <;> rfl

private def responseCheck (n : Model) : Bool :=
  let w := Vector.ofFn (weight n)
  let A := DiskCovering.N24.Lower.B15.SchurReplay.network (rods n) (fun e : Edge => w[e.val])
  let B := DiskCovering.N24.Lower.B15.SchurReplay.network (ends n) (stiffness n)
  responseOK n A B && decide ((∑ e : Edge, w[e.val]) ≤ DiskCovering.N24.Lower.B15.Circle.massScale)

set_option maxRecDepth 16000 in
private theorem responseChecks : ∀ n : Model, responseCheck n = true := by native_decide

private theorem checked (n : Model) : WellFormed (input n) ∧ schurOK n = true ∧
    (∑ e,weight n e)≤DiskCovering.N24.Lower.B15.Circle.massScale := by
  have ok := responseChecks n
  simp only [responseCheck, Vector.getElem_ofFn] at ok
  have ha : DiskCovering.N24.Lower.B15.SchurReplay.view (DiskCovering.N24.Lower.B15.SchurReplay.network (rods n) (weight n)) = input n := by
    funext i j
    exact DiskCovering.N24.Lower.B15.SchurReplay.view_network _ _ i j
  have hb : DiskCovering.N24.Lower.B15.SchurReplay.view (DiskCovering.N24.Lower.B15.SchurReplay.network (ends n) (stiffness n)) = output n := by
    funext i j
    exact DiskCovering.N24.Lower.B15.SchurReplay.view_network _ _ i j
  rw [responseOK_eq n _ _ ha hb] at ok
  obtain ⟨test, budget⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨wf, result⟩ := Bool.and_eq_true_iff.mp test
  exact ⟨of_decide_eq_true wf, result, of_decide_eq_true budget⟩

def cellModel (c : Cell) : Model := ⟨cellWord c 2%887,by omega⟩
def word (c : Cell) (j : Fin 8) := cellWord c 1/5^j.val%5

def representative (n : Model) (t : ℕ) :=
  ((List.finRange 8).find? (fun j=>guard n j=t)).getD 0
def label (n : Model) (w : Fin 8→ℕ) (v : Node) : Fin 24 :=
  if v.val<retained n then
    let j:=finRotate 8 (representative n v.val)
    ow (wordPrefix w j)
  else sh ⟨(v.val-retained n)%9,by omega⟩

def cornerLabel (n : Model) (w : Fin 8→ℕ) (g : ℕ) (k : Fin 3) :=
  label n w (node (sourceNode n g k))
def groupFace (n : Model) (w : Fin 8→ℕ) (g : ℕ) : RingFace :=
  (cornerLabel n w g 0,cornerLabel n w g 1,cornerLabel n w g 2)

def originalOK (c : Cell) :=
  let n:=cellModel c
  let w:=word c
  let fs:=(needed (modelCore n) w).map codeTriple
  decide ((modelCore n).val=cellWord c 0 ∧ (retained n=7 ∨ retained n=8)) &&
    (List.finRange 72).all fun e=>if weight n e=0 then true else
      let k:=e.val/3
      decide ((rods n e).1.val=retained n+9+k ∧ (rods n e).2.val<retained n+9) &&
        fs.contains (codeTriple (groupFace n w k))
private theorem all_original : ∀ c : Cell,originalOK c=true := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {W : Fin 8→List ℕ}

def position (n : Model) (w : Fin 8→ℕ) (z : Fin 24→Fin D.m) (v : Node) :=
  Circle.SixGuardRadius.clip (if v.val<retained n+9 then D.center (z (label n w v))
      else witness (D:=D) z (groupFace n w (v.val-(retained n+9))))

theorem energy (c : Cell) (P : Placed D hb (codes (modelCore (cellModel c)) W))
    (hu : D.rho≤comparisonRadius) (width : ∀ i,(W i).sum=word c i)
    (positive : ∀ i k,k∈W i → 0<k) :
    let n:=cellModel c
    let z:=position (D:=D) n (word c) P.site
    (∑ p,(stiffness n p:ℝ)*sqDist (z (ends n p).1) (z (ends n p).2))≤(DiskCovering.N24.Lower.B15.Circle.massScale:ℝ) := by
  let n:=cellModel c
  let w:=word c
  let z:=position (D:=D) n w P.site
  change (∑ p,(stiffness n p:ℝ)*sqDist (z (ends n p).1) (z (ends n p).2))≤_
  obtain ⟨wf,ok,budget⟩:=checked n
  unfold schurOK at ok
  cases h : runIndices (order n) (input n) with
  | none=>simp [h] at ok
  | some U=>
    rw [h] at ok
    have entries : ∀ i j : Node, U i j = output n i j := of_decide_eq_true ok
    have same : U = output n := funext (fun i => funext (entries i))
    have out:=(runIndices_sound _ _ _ wf h).2 z
    rw [same,input,output,DiskCovering.N24.Lower.B15.Circle.cast_net,DiskCovering.N24.Lower.B15.Circle.cast_net,networkEnergy_edgeNetwork,networkEnergy_edgeNetwork] at out
    apply out.trans
    have prices (e : Edge) : (weight n e:ℝ)*sqDist (z (rods n e).1) (z (rods n e).2)≤(weight n e:ℝ) := by
      by_cases zero:weight n e=0
      · simp [zero]
      have valid:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (all_original c)).2 e (List.mem_finRange e)
      change (if weight n e=0 then true else _)=true at valid
      rw [ite_eq_right zero] at valid
      obtain ⟨nodes,code⟩:=Bool.and_eq_true_iff.mp valid
      let g := e.val / 3
      have addresses : (rods n e).1.val = retained n + 9 + g ∧
          (rods n e).2.val < retained n + 9 := of_decide_eq_true nodes
      obtain ⟨left, right⟩ := addresses
      let f:=groupFace n w g
      have member : codeTriple f∈(needed (modelCore n) w).map codeTriple := List.contains_iff_mem.mp code
      obtain ⟨t,inc,sameCode⟩:=List.mem_map.mp member
      have mem : codeTriple f∈codes (modelCore n) W :=
        List.mem_map.mpr ⟨t,necessary width positive t inc,sameCode⟩
      have real : AtFace (D:=D) P.site f:=P.faces f.1 f.2.1 f.2.2 mem
      have rod:=clipped_rods hu real (ck e)
      have v : cornerAt f (ck e)=label n w (rods n e).2 := by
        change cornerAt (groupFace n w g) (ck e)=cornerLabel n w g (ck e)
        generalize ck e=k
        fin_cases k <;> rfl
      rw [v] at rod
      have lower : ¬ (rods n e).1.val < retained n + 9 := by
        rw [left]
        exact Nat.not_lt.mpr (Nat.le_add_right _ _)
      have addr : (rods n e).1.val - (retained n + 9) = g :=
        (congrArg (fun k : ℕ => k - (retained n + 9)) left).trans (Nat.add_sub_cancel_left _ _)
      have atWitness : z (rods n e).1 = Circle.SixGuardRadius.clip (witness (D := D) P.site f) := by
        unfold z position
        rw [ite_eq_right lower, addr]
      have atCorner : z (rods n e).2 = Circle.SixGuardRadius.clip (D.center (P.site (label n w (rods n e).2))) := by
        unfold z position
        rw [ite_eq_left right]
      rw [atWitness, atCorner]
      exact (mul_le_mul_of_nonneg_left rod (Nat.cast_nonneg (weight n e))).trans_eq (mul_one _)
    exact (Finset.sum_le_sum (fun e _=>prices e)).trans (by exact_mod_cast budget)

end
end DiskCovering.N24.Lower.B15.Stride
