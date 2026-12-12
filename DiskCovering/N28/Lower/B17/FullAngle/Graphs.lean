module

public import DiskCovering.N28.Lower.B17.FullAngle.Cells
public import DiskCovering.N28.Lower.B17.FullAngle.Block000
public import DiskCovering.N28.Lower.B17.FullAngle.Block001
public import DiskCovering.N28.Lower.B17.FullAngle.Block002
public import DiskCovering.N28.Lower.B17.FullAngle.Block003
public import DiskCovering.N28.Lower.B17.FullAngle.Block004
public import DiskCovering.N28.Lower.Minimality.Flat27.Ordered
public import DiskCovering.N28.Lower.Energy.Network
meta import DiskCovering.N28.Lower.B17.FullAngle.Cells
meta import DiskCovering.N28.Lower.B17.FullAngle.Block000
meta import DiskCovering.N28.Lower.B17.FullAngle.Block001
meta import DiskCovering.N28.Lower.B17.FullAngle.Block002
meta import DiskCovering.N28.Lower.B17.FullAngle.Block003
meta import DiskCovering.N28.Lower.B17.FullAngle.Block004
meta import DiskCovering.N28.Lower.Minimality.Flat27.Ordered
meta import DiskCovering.N28.Lower.Energy.Network

@[expose] public section

namespace DiskCovering.N28.Lower.B17.FullAngle
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqNorm vsub)
open scoped BigOperators
open DiskCovering.Energy.Simplex.SignedCircleCertificate

structure Graph where
  key : Nat
  size : Nat
  edges : Array Nat
  weights : Array Nat
  conduct : Array Nat
  tree : Tree

def finRead (n : Nat) : Exact.Certificate.CompactData.Reader (Fin n) := fun c=>do
  let (i,c)←Exact.Certificate.CompactData.readNat c
  if h : i<n then return (⟨i,h⟩,c) else none

def readSupport : Exact.Certificate.CompactData.Reader Support := fun c=>do
  let (i,c)←Exact.Certificate.CompactData.readNat c
  let (p,c)←Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat c
  let (q,c)←Exact.Certificate.CompactData.readList Exact.Certificate.CompactData.readNat c
  return (⟨i,p,q⟩,c)

def readDual : Exact.Certificate.CompactData.Reader (Nat×Nat) := fun c=>do
  let (i,c)←Exact.Certificate.CompactData.readNat c
  let (p,c)←Exact.Certificate.CompactData.readNat c
  return ((i,p),c)

def readTree : Nat→Exact.Certificate.CompactData.Reader Tree
  | 0=>fun _=>none
  | fuel+1=>fun c=>do
    let (t,c)←Exact.Certificate.CompactData.readNat c
    if t=0 then
      let (s,c)←Exact.Certificate.CompactData.readMany readSupport 136 c
      let (ds,c)←Exact.Certificate.CompactData.readList readDual c
      return (.leaf ⟨s.toArray,ds⟩,c)
    if t=1 then
      let (i,c)←finRead 17 c
      let (j,c)←finRead 17 c
      let (n,c)←Exact.Certificate.CompactData.readInt c
      let (l,c)←readTree fuel c
      let (r,c)←readTree fuel c
      return (.split i j n l r,c)
    none

def graphReader : Exact.Certificate.CompactData.Reader Graph := fun c=>do
  let (key,c)←Exact.Certificate.CompactData.readNat c
  let (size,c)←Exact.Certificate.CompactData.readNat c
  let (edges,c)←Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (weights,c)←Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (conduct,c)←Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (fuel,c)←Exact.Certificate.CompactData.readNat c
  let (tree,c)←readTree fuel c
  return (⟨key,size,edges,weights,conduct,tree⟩,c)

def graphBlocks := [Block000.payload,Block001.payload,Block002.payload,Block003.payload,Block004.payload]
def graphs : List Graph := graphBlocks.filterMap (fun p=>Exact.Certificate.CompactData.parse p graphReader)
inductive Vertex
  | anchor (i : Fin 17)
  | center (i : Fin 28)
  | witness (i : Fin 37)
  deriving DecidableEq

def nextOwner (i : Fin 17) := Fin.ofNat 17 (i.val+1)
def onRim (i : Fin 17) : Fin 28 := ⟨i.val,by omega⟩
def member (r : Graph) (k : Fin 111) : Fin 28 := Fin.ofNat 28 ((r.edges.getD (2*(34+k.val)+1) 17 - 17))
def faceAt (k : Fin 111) : Fin 37 := Fin.ofNat 37 (k.val/3)

/-- The first 34 rods run between seventeen switches and their two actual
owners. Each of the remaining 111 connects one of the 37 witnesses to the
corresponding entry of its specified triple. -/
def rod (r : Graph) (e : Fin 145) : Vertex × Vertex :=
  if e.val < 34 then
    let i := Fin.ofNat 17 (e.val/2)
    (.anchor i,.center (onRim (if e.val%2=0 then i else nextOwner i)))
  else
    let k := Fin.ofNat 111 (e.val-34)
    (.witness (faceAt k),.center (member r k))

noncomputable def rodWeight (r : Graph) (e : Fin 145) : ℝ :=
  (r.weights.getD e.val 0 : ℝ) / 10^12

noncomputable def energy (r : Graph) (z : Vertex → Point) : ℝ :=
  ∑ e : Fin 145, rodWeight r e * sqDist (z (rod r e).1) (z (rod r e).2)

noncomputable def budget (r : Graph) (radius : ℝ) : ℝ :=
  (∑ e : Fin 145, rodWeight r e) * radius^2

def RodsWithin (r : Graph) (z : Vertex → Point) (radius : ℝ) : Prop :=
  ∀ e : Fin 145, sqDist (z (rod r e).1) (z (rod r e).2) ≤ radius^2

theorem energy_le {r : Graph} {z : Vertex → Point} {radius : ℝ} (h : RodsWithin r z radius) :
    energy r z ≤ budget r radius := by
  unfold energy budget
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (by dsimp [rodWeight]; positivity)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

def code : Vertex → Fin 82
  | .anchor i => Fin.ofNat 82 i.val
  | .center i => Fin.ofNat 82 (17+i.val)
  | .witness f => Fin.ofNat 82 (45+f.val)

def vertex (k : Fin 82) : Vertex :=
  if k.val<17 then .anchor (Fin.ofNat 17 k.val)
  else if k.val<45 then .center (Fin.ofNat 28 (k.val-17))
  else .witness (Fin.ofNat 37 (k.val-45))

@[simp] theorem vertex_code (v : Vertex) : vertex (code v)=v := by
  cases v with
  | anchor i => exact (by decide +kernel : ∀ i : Fin 17, vertex (code (.anchor i)) = .anchor i) i
  | center i => exact (by decide +kernel : ∀ i : Fin 28, vertex (code (.center i)) = .center i) i
  | witness i => exact (by decide +kernel : ∀ i : Fin 37, vertex (code (.witness i)) = .witness i) i

def datum (w : Graph) (e : E) : Int := (w.conduct.getD e.val 0 : Int)
def den : ℚ := 10^12
def cw (w : Graph) (e : E) : ℚ := (datum w e : ℚ) / den
abbrev Term := ℚ × DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom 82
def upperTerm (w : Graph) (i : Fin 145) : Term :=
  (w.weights.getD i.val 0,.rod (code (rod w i).1) (code (rod w i).2))
def lowerTerm (w : Graph) (e : E) : Term :=
  (-(datum w e : ℚ),.rod (code (.anchor (pair e).1)) (code (.anchor (pair e).2)))
def grounded (w : Graph) : DiskCovering.Energy.Schur.Exact.HermitianSchur.Terms 82 :=
  (den,.norm 0)::(List.ofFn (upperTerm w) ++ List.ofFn (lowerTerm w))

private theorem eval_list (l : List Term) (z : Fin 82→Point) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z l=(l.map (fun t=>(t.1:ℝ)*t.2.eval z)).sum := by
  induction l with
  | nil=>rfl
  | cons t rest ih=>simp only [DiskCovering.Energy.Schur.Exact.HermitianSchur.eval,ih,List.map_cons,List.sum_cons]

theorem boundary_le {w : Graph} (hg : DiskCovering.Energy.Schur.Exact.HermitianSchur.check (grounded w)=true) (z : Vertex→Point) :
    (∑ e,(cw w e:ℝ)*sqDist (z (.anchor (pair e).1)) (z (.anchor (pair e).2)))≤energy w z := by
  let v (i : Fin 82) := vsub (z (vertex i)) (z (vertex 0))
  have nonneg := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound (grounded w) hg v
  have zero : sqNorm (v 0)=0 := by simp [v,vsub,sqNorm]
  have dist (a b : Vertex) : sqDist (v (code a)) (v (code b))=sqDist (z a) (z b) := by
    simp only [v,vertex_code,sqDist,vsub]; ring
  rw [eval_list] at nonneg
  simp only [grounded,List.map_cons,List.sum_cons,List.map_append,List.sum_append,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply,upperTerm,lowerTerm,DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval,zero,mul_zero,zero_add,
    Rat.cast_neg,Rat.cast_intCast,Rat.cast_natCast,neg_mul,dist,Finset.sum_neg_distrib] at nonneg
  have le : (∑ e,(datum w e:ℝ)*sqDist (z (.anchor (pair e).1)) (z (.anchor (pair e).2))) ≤
      ∑ i:Fin 145,(w.weights.getD i.val 0:ℝ)*sqDist (z (rod w i).1) (z (rod w i).2) := by
    linarith only [nonneg]
  have paid:=div_le_div_of_nonneg_right le (by norm_num : 0≤(10:ℝ)^12)
  simpa [energy,rodWeight,cw,den,div_mul_eq_mul_div,←Finset.sum_div] using paid

def gapCap : ℚ := 724800 / T

def cost (w : Graph) : ℚ := (∑ e : Fin 145, (w.weights.getD e.val 0:ℚ)/ROD)*upperRadiusQ^2

def initial : List Cut :=
  (List.ofFn fun i : I => (⟨i,nextOwner i,724800-(if i.val=16 then 10^7 else 0)⟩ : Cut)) ++
  (List.ofFn fun i : I => (⟨nextOwner i,i,(if i.val=16 then 10^7 else 0)⟩ : Cut))

def actualEdge (r : Graph) (e : Fin 145) : Prop :=
  r.edges.getD (2*e.val) 82=(code (rod r e).1).val ∧
  r.edges.getD (2*e.val+1) 82=(code (rod r e).2).val

instance (r : Graph) (e : Fin 145) : Decidable (actualEdge r e) := by unfold actualEdge; infer_instance

def checked (r : Graph) : Bool :=
  decide (r.size=82 ∧ r.edges.size=290 ∧ r.weights.size=145 ∧ r.conduct.size=136 ∧
    ∀ e : Fin 145,actualEdge r e) &&
  DiskCovering.Energy.Schur.Exact.HermitianSchur.check (grounded r) && testTree r.conduct (cost r) initial r.tree

theorem all_checked : graphs.all checked = true := by native_decide
structure Ordered (z : Vertex → Point) (g u : Fin 17 → ℝ) (phase : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ g i
  cap : ∀ i, g i ≤ (gapCap : ℝ)
  total : ∑ i, g i=1
  angles : ∀ i, u i=∑ j ∈ prefixSet i, g j
  point : ∀ i, z (.anchor i)=DiskCovering.Energy.Graph.BoundaryResponse.circlePoint (phase+u i)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

theorem physical_cap : Real.arcsin upperRadius / Real.pi ≤ (FullAngle.gapCap : ℝ) :=
  Minimality.Flat27.physical_cap.trans (by norm_num [Minimality.Flat27.Physical.gapCap,gapCap,T])

theorem point_add {a b : ℝ} (he : boundaryPoint a=boundaryPoint b) (t : ℝ) :
    boundaryPoint (a+t)=boundaryPoint (b+t) := by
  have hc := congrArg Prod.fst he
  have hs := congrArg Prod.snd he
  change Real.cos (2*Real.pi*a)=Real.cos (2*Real.pi*b) at hc
  change Real.sin (2*Real.pi*a)=Real.sin (2*Real.pi*b) at hs
  simp only [boundaryPoint,mul_add,Real.cos_add,Real.sin_add,hc,hs]

theorem prefix_next (g : Fin 17 → ℝ) (i : Fin 16) :
    (∑ j ∈ prefixSet i.succ,g j) = (∑ j ∈ prefixSet i.castSucc,g j)+g i.castSucc := by
  have eq : prefixSet i.succ=insert i.castSucc (prefixSet i.castSucc) := by
    ext j
    simp only [prefixSet,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Fin.val_succ,Fin.val_castSucc,Fin.ext_iff]
    omega
  have hn : i.castSucc ∉ prefixSet i.castSucc := by simp [prefixSet]
  rw [eq,Finset.sum_insert hn,add_comm]

/-- The seam may start at any true switch. Its common phase and all capped
turns are reconstructed from the supplied boundary cycle and its actual order. -/
theorem coordinates {z : Vertex → Point} {g u : I → ℝ} {phase : ℝ}
    (ord : Ordered z g u phase) : Feasible initial u ∧ u 0=0 ∧ ∀ i,0≤u i ∧ u i≤1 := by
  have hz : u 0=0 := by rw [ord.angles]; simp [prefixSet]
  have lastPrefix : prefixSet (16:I)=Finset.univ.erase 16 := by decide +kernel
  have hlast : u 16+g 16=1 := by
    rw [ord.angles,lastPrefix,Finset.sum_erase_add _ _ (Finset.mem_univ _),ord.total]
  have step (i : I) : u (nextOwner i)-u i=g i-(if i.val=16 then 1 else 0) := by
    by_cases hi : i.val=16
    · obtain rfl : i=(16:I) := Fin.ext hi
      rw [show nextOwner (16:I)=0 by decide +kernel,hz]
      rw [ite_eq_left (show ((16 : I) : ℕ) = 16 by decide +kernel)]
      linarith only [hlast]
    · let j : Fin 16 := ⟨i.val,by omega⟩
      have h : j.castSucc=i := Fin.ext rfl
      have hnext : nextOwner j.castSucc=j.succ :=
        (by decide +kernel : ∀ k : Fin 16,nextOwner k.castSucc=k.succ) j
      rw [ite_eq_right hi,sub_zero,← h,hnext,ord.angles j.succ,ord.angles j.castSucc,prefix_next]
      ring
  refine ⟨?_,hz,?_⟩
  · intro c h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      have hh:=ord.cap i
      change u (nextOwner i)-u i ≤ ((724800-(if i.val=16 then 10^7 else 0):Int):ℝ)/(T:ℝ)
      rw [step]
      by_cases hi : i.val=16 <;> simp [hi,gapCap,T] at hh ⊢ <;> linarith only [hh]
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      have hh:=ord.nonneg i
      have hh':=step i
      change u i-u (nextOwner i) ≤ ((if i.val=16 then 10^7 else 0:Int):ℝ)/(T:ℝ)
      by_cases hi : i.val=16 <;> simp [hi,T] at hh' ⊢ <;> linarith only [hh,hh']
  · intro i
    rw [ord.angles]
    refine ⟨Finset.sum_nonneg (fun j _ => ord.nonneg j),?_⟩
    rw [← ord.total]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ord.nonneg j)

end
end DiskCovering.N28.Lower.B17.FullAngle
