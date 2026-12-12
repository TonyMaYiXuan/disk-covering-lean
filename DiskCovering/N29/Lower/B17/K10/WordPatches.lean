module

public import DiskCovering.N29.Lower.B17.K10.SectorRecipes
public import DiskCovering.N29.Lower.B17.K10.WordRadial
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (exterior seam sector)
open Geometry.Basic (length sqNorm vsub)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen Residual.Bridge.Receiver.BridgeLeaf Residual.Receiver.BridgeLeaf K11.Classification.SeventeenEleven.Ear
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.Sector B17Unit22.ChordWalk DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Fin.NatCast

inductive Kind where
  | anchor | owner | shell | exterior | seam | tip
  deriving Inhabited, DecidableEq
structure Descriptor where
  kind : Kind
  number : Nat
  deriving Inhabited
structure Spec where
  runs : List Nat
  marked : Nat
  nodes : List Descriptor
  path : List Nat
  cap : Nat
  recipe : B17Unit22.Sector.Tariff.Recipe
  deriving Inhabited

def readDescriptor : CompactStream.Reader Descriptor:=fun p=>do
  let (x,p)←CompactStream.readNat p
  let (j,p)←CompactStream.readNat p
  let k← #[Kind.anchor,.owner,.shell,.exterior,.seam,.tip][x]?
  return (⟨k,j⟩,p)

def readSlice (k : Nat) : CompactStream.Reader Slice:=fun p=>do
  let (a,p)←CompactStream.readNat p
  let (b,p)←CompactStream.readNat p
  let (c,p)←CompactStream.readNat p
  let (d,p)←CompactStream.readNat p
  let (pairs,p)←CompactStream.readList readPaidLine p
  if b=0 ∨ d=0 then none else
    return (⟨k,(a:ℚ)/b,(c:ℚ)/d,(pairs.map Prod.fst).toArray,(pairs.map Prod.snd).toArray⟩,p)

def readSpec : CompactStream.Reader Spec:=fun p=>do
  let (runs,p)←CompactStream.readList CompactStream.readNat p
  let (ear,p)←CompactStream.readNat p
  let (ns,p)←CompactStream.readList readDescriptor p
  let (path,p)←CompactStream.readList CompactStream.readNat p
  let (fee,p)←CompactStream.readNat p
  let (tag,p)←CompactStream.readNat p
  if tag<120 then
    let r←DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.recipes[tag]?
    return (⟨runs,ear,ns,path,fee,r⟩,p)
  else
    let (k,p)←CompactStream.readNat p
    let (legs,p)←CompactStream.readNat p
    let (s,p)←CompactStream.readList (readSlice k) p
    return (⟨runs,ear,ns,path,fee,⟨k,legs,s⟩⟩,p)

def Spec.valid (s : Spec) :=
  decide (0<s.runs.length ∧ s.runs.length<10 ∧ s.nodes.length<85 ∧ s.recipe.span<17 ∧
    s.recipe.span=s.runs.sum+1+(if s.marked=0 then 0 else 1) ∧ B17Unit22.Sector.Tariff.final s.recipe≤(s.cap:ℚ)/1000000) &&
  B17Unit22.Sector.Tariff.checked s.recipe

def raw (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Nat) := w.cuts[j]?.getD 0
def mod17 (i : Int) := (i%17).toNat
def counts (w : Central.Classification.SeventeenCentral.SourceRods.Word) (j : Nat) := raw w (j%10+1)-raw w (j%10)-(if w.single && j%10==0 then 1 else 0)
def shape (w : Central.Classification.SeventeenCentral.SourceRods.Word) (s : Spec) (first : Nat) (rev : Bool) :=
  let runs:=if rev then s.runs.reverse else s.runs
  let wEar:=w.single && (first==0 || decide (10<first+runs.length))
  let pos:=if rev then s.recipe.span-1-s.marked else s.marked
  decide ((wEar=true ↔ 0<s.marked) ∧ (wEar=true → mod17 (1-raw w first)=pos)) &&
    runs.zipIdx.all (fun p=>decide ((p.1:Int)=counts w (first+p.2)))

def label (w : Central.Classification.SeventeenCentral.SourceRods.Word) (s : Spec) (first : Nat) (rev : Bool) (d : Descriptor) : Nat :=
  let l:=raw w first
  let z:=l+(s.recipe.span:Int)-1
  let n:=d.number
  let lift (j : Nat):=j+(if 0<s.marked ∧ s.marked≤j then 1 else 0)
  let shell (t : Nat):=(w.ear.val+first+t)%10
  let atOwner (j : Nat):=mod17 (if rev then z-j else l+j)
  match d.kind with
  | .anchor=>mod17 (if rev then z-n else l-1+n)
  | .owner=>17+atOwner n
  | .shell=>34+shell (if rev then s.runs.length-1-n else n)
  | .exterior=>
    let i:=if rev then atOwner (lift (n+1)) else atOwner (lift n)
    46+(if w.single && i==0 then 1 else i)
  | .seam=>63+shell (if rev then s.runs.length-2-n else n)
  | .tip=>46

def install (w : Central.Classification.SeventeenCentral.SourceRods.Word) (s : Spec) (id first : Nat) (rev : Bool) : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Move:=
  let i:=mod17 (raw w first-1)
  let origin:=i+s.recipe.span
  let labels:=(s.nodes.map (fun d=>let j:=label w s first rev d;if rev then reverseLabel origin j else j)).toArray
  let path:=s.path.foldr (fun idx tail=>labels.getD idx 85+128*tail) 1
  ⟨(i:Nat),(s.recipe.span:Nat),1000*(s.cap:Int),.sector id rev ⟨id,labels,path⟩⟩

def rods (w : Central.Classification.SeventeenCentral.SourceRods.Word) : List (Nat×Nat) :=
  (List.range 17).flatMap (fun i=>[(i,17+i),(i,17+(i+1)%17)]) ++
    (List.finRange 39).flatMap (fun j=>((List.finRange 29).filter (fun u=>decide (u∈Central.Classification.SeventeenCentral.SourceRods.row w j))).map
      (fun u=>(46+j.val,17+u.val)))

@[simp] theorem mem_rods {w : Central.Classification.SeventeenCentral.SourceRods.Word} {e : Nat×Nat} : e∈rods w ↔ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w):=by
  simp [rods,Central.Classification.SeventeenCentral.SourceRods.rods,Central.Classification.SeventeenCentral.SourceRods.anchors,List.mem_flatMap,List.mem_map,Finset.mem_biUnion,Finset.mem_image,
    List.mem_filter,eq_comm]
def placements (w : Central.Classification.SeventeenCentral.SourceRods.Word) (bank : List Spec) :=
  let recipes:=(bank.map Spec.recipe).toArray
  let graph:=rods w
  bank.zipIdx.flatMap fun (s,id)=>(List.range 10).flatMap fun i=>
    [false,true].filterMap fun rev=>
      let m:=install w s id i rev
      if shape w s i rev && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.validOn recipes graph m then some m else none

def baseline (i : Fin 17) : Edge:=
  ⟨i.val,(i+1).val,71150*1000+21-(if i.val=16 then Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale else 0)⟩

def backwards (i : Fin 17) : Edge:=⟨(i+1).val,i.val,if i.val=16 then Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale else 0⟩
def rawEdges (w : Central.Classification.SeventeenCentral.SourceRods.Word) :=
  (SparseSource.WordCycles.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w))).map
    (fun v : Edge => (⟨v.source,v.target,1000*v.weight⟩ : Edge))
def network (w : Central.Classification.SeventeenCentral.SourceRods.Word) (bank : List Spec) :=
  (((List.finRange 17).map baseline ++ (List.finRange 17).map backwards) ++ (rawEdges w ++ SparseSource.WordCycles.Radial.edges (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)))) ++
    (placements w bank).map DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.edge

def closed (w : Central.Classification.SeventeenCentral.SourceRods.Word) (bank : List Spec) :=
  let m:=run (B:=17) (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (network w bank)
  (List.finRange 17).any fun i=>decide (matrixGet (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) m i i<0)


noncomputable section
theorem applies {w : Central.Classification.SeventeenCentral.SourceRods.Word} {bank : List Spec} {v : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.Move}
    (h : v∈placements w bank) : validOn ((bank.map Spec.recipe).toArray) (rods w) v=true:=by
  obtain ⟨⟨s,id⟩,_,hs⟩:=List.mem_flatMap.mp h
  obtain ⟨i,_,hit⟩:=List.mem_flatMap.mp hs
  obtain ⟨b,_,slot⟩:=List.mem_filterMap.mp hit
  dsimp only at slot
  split at slot
  · rename_i hv
    obtain rfl:=Option.some.inj slot
    exact (Bool.and_eq_true_iff.mp hv).2
  · contradiction

theorem wrap_lift {pp : Nat→Point} {u : Nat→ℝ} (L : Lift pp u) (i k : Slot) :
    u (i.val+k.val)=u (i+k).val+(if i.val+k.val<17 then 0 else 1):=by
  have num:(i+k).val=(i.val+k.val)%17:=by simp [Fin.val_add]
  rw [num]
  by_cases h:i.val+k.val<17
  · simp [h,Nat.mod_eq_of_lt h]
  · have eq:(i.val+k.val)%17+17=i.val+k.val:=by have bi:=i.isLt;have bj:=k.isLt;omega
    simpa [h,eq] using L.period ((i.val+k.val)%17)

theorem network_bound {pp : Nat→Point} {r : ℝ} (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (B : List Spec) (ok : B.all Spec.valid=true) {u : Nat→ℝ} (L : Lift pp u)
    (hr : 0≤r) (cap : r≤(upperBound:ℝ)) (disk : ∀ i,sqNorm (pp i)≤1)
    (actual : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w),length (vsub (pp e.1) (pp e.2))≤r) :
    ∀ e∈network w B,1000000000*u e.target-1000000000*u e.source≤(e.weight:ℝ):=by
  let angle:=fun i=>1000000000*u i
  have recipesOk : (B.map Spec.recipe).all B17Unit22.Sector.Tariff.checked=true:=by
    apply List.all_eq_true.mpr
    intro r h
    obtain ⟨s,mem,rfl⟩:=List.mem_map.mp h
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok s mem)).2
  have neighbor (i : Slot) : u (i.val+1)=u (i+1).val+(if i.val=16 then 1 else 0):=by
    have bound:=i.isLt
    have h:=wrap_lift L i (1:Slot)
    rw [show (1:Slot).val=1 from rfl] at h
    split_ifs at h ⊢ <;> first|exact h|omega
  intro e h
  rcases List.mem_append.mp h with prior|patch
  · rcases List.mem_append.mp prior with base|path
    · rcases List.mem_append.mp base with forward|back
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp forward
        have cost:=(L.gap i.val).2;rw [neighbor] at cost
        by_cases last:i.val=16 <;> norm_num [baseline,angle,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale,turnCap,last] at cost ⊢ <;> linarith only [cost]
      · obtain ⟨i,_,rfl⟩:=List.mem_map.mp back
        have cost:=(L.gap i.val).1;rw [neighbor] at cost
        by_cases last:i.val=16 <;> norm_num [backwards,angle,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale,last] at cost ⊢ <;> linarith only [cost]
    · rcases List.mem_append.mp path with unweighted|radial
      · obtain ⟨m,mem,rfl⟩:=List.mem_map.mp unweighted
        have bd:=SparseSource.WordCycles.edge_bound L hr cap actual m mem
        dsimp only [angle];push_cast;linarith only [bd]
      · exact SparseSource.WordCycles.Radial.paid L hr cap actual _ radial
  · obtain ⟨m,mem,rfl⟩:=List.mem_map.mp patch
    have rod (e) (used:e∈rods w) : length (vsub (pp e.1) (pp e.2))≤(upperBound:ℝ):=(actual e (mem_rods.mp used)).trans cap
    have bound:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.cap_on_graph L (rods w) rod disk (B.map Spec.recipe).toArray
      (by simpa using recipesOk) m (applies mem)
    rw [wrap_lift L m.start m.steps] at bound
    dsimp only [DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.edge,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.stop,DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.SectorWindow.wrapping,capBound,angle,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale,Zero.Classification.SeventeenTen.FanLength.ZeroSource.Window.den] at bound ⊢
    by_cases wrap:m.start.val+m.steps.val<17 <;> simp [wrap] at bound ⊢ <;> linarith only [bound]

/-- A common lifted phase and a bound on each actual directed edge pay every
closed path in the integer difference closure. -/
theorem closed_of_costs {pp : Nat→Point} {u : Nat→ℝ} (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (B : List Spec) (L : Lift pp u)
    (pay : ∀ e∈network w B,1000000000*u e.target-1000000000*u e.source≤(e.weight:ℝ)) :
    closed w B=false:=by
  let angle:=fun i=>1000000000*u i
  have top (i j : Slot) : angle j.val-angle i.val≤(2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale:ℤ):=by
    have lo:=(lift_span L 0 i.val).1
    have hi:=(lift_span L 0 j.val).2
    have n: (j.val:ℝ)≤17:=by exact_mod_cast j.isLt.le
    simp only [zero_add] at lo hi
    norm_num [angle,turnCap,Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale] at hi ⊢
    linarith only [lo,hi,n]
  have all:=DiskCovering.Exact.Root.IntegerDifferenceClosure.sound (B:=17) (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (network w B) angle top pay
  cases h:closed w B with
  | false=>rfl
  | true=>
    obtain ⟨i,_,bad⟩:=List.any_eq_true.mp h
    have non:=all i i
    rw [sub_self] at non
    have neg : (matrixGet (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (run (B:=17) (2*Zero.Classification.SeventeenTen.FanLength.ZeroSource.JointPaths.scale) (network w B)) i i:ℝ)<0:=by
      exact_mod_cast of_decide_eq_true bad
    exact (not_lt_of_ge non neg).elim

theorem graph_closed {pp : Nat→Point} {g : Slot→ℝ} {r : ℝ} (w : Central.Classification.SeventeenCentral.SourceRods.Word)
    (B : List Spec) (ok : B.all Spec.valid=true) (winds : B17Unit22.SwitchMatrix.PhysicalGaps pp g)
    (hr : 0≤r) (cap : r≤(upperBound:ℝ)) (disk : ∀ i,sqNorm (pp i)≤1)
    (actual : ∀ e∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w),length (vsub (pp e.1) (pp e.2))≤r) :
    closed w B=false:=by
  obtain ⟨u,L⟩:=lift_of_gaps winds
  exact closed_of_costs w B L (network_bound w B ok L hr cap disk actual)

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.ZeroSource.WordPatches
