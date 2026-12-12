module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns
open Geometry.Basic (length sqNorm)

open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur
abbrev Fan := ℕ×ℕ×ℕ
structure Pattern where
  family : ℕ
  fans : List Fan
  soft : Bool
  deriving Inhabited,DecidableEq

def four : List Pattern := (List.range 3).flatMap fun k=>
  let m:=(role k).sum
  (List.range 14).flatMap fun a=>(List.range 3).filterMap fun e=>
    if m≤a ∧ (k=1 ∨ a<17+m-a-4 ∨ (a=17+m-a-4 ∧ e≤2-e)) then some ⟨k,[(a,4,2^e)],k==0 && e==1⟩ else none

def long : List Pattern :=
  ((List.range 11).flatMap fun a=>(List.range 15).filterMap fun b=>
    if 2≤a ∧ a+4≤b then some ⟨0,[(a,4,0),(b,3,0)],false⟩ else none) ++
  (List.range 4).flatMap fun k=>
    let m:=(role k).sum
    (choose (if k=0 then 3 else 2) ((List.range (15-m)).map (m+·))).filterMap fun starts=>
      if (starts.zip starts.tail).all (fun (a,b)=>decide (a+3≤b)) &&
          decide (k=1 ∨ k=3 ∨ starts≤(starts.reverse.map (fun a=>17+m-a-3))) then
        some ⟨k,starts.map (fun a=>(a,3,0)),false⟩ else none

def ear : List Pattern :=
  ((List.range 13).flatMap fun a=>(List.range 15).filterMap fun b=>
    if 2≤a ∧ a+2≤b then some ⟨0,[(a,2,1),(b,3,0)],false⟩ else none) ++
  ([1,2,3]:List ℕ).flatMap (fun k=>(List.range 16).filterMap fun a=>
    if 3≤a ∧ (k≠2 ∨ a≤18-a) then some ⟨k,[(a,2,1)],false⟩ else none) ++
  (List.range 12).map (fun j=>(⟨3,[(3+j,3,0)],false⟩ : Pattern))

def taxed (s : Pattern) := tails.any (fun t=>t.family==s.family && t.fans==s.fans)
def leaf (s : Pattern) : List Triangle :=
  let w:=role s.family
  w.zipIdx.flatMap (fun (span,i)=>
    let start:=(w.take i).sum
    fan (if i=1 then 35 else 34) start span (if i=1 ∧ s.family=3 then 1 else 0) ++
      (if i=0 then [(34,own (start+span),35)] else if i=1 then [(35,own (start+span),34)] else []))

def portBase (s : Pattern) := if s.family=1 then 37 else 38

def wing (s : Pattern) : List Triangle :=
  let b:=(role s.family).sum
  if s.family=1 then [(own 0,own 1,34),(34,own b,36)]
  else [(36,own 0,34),(34,own b,37)]

def selected (s : Pattern) : List Triangle :=
  leaf s ++ (if s.family=1 then (wing s).drop 1 else wing s) ++
    s.fans.zipIdx.flatMap (fun ((j,n,m),i)=>fan (portBase s+i) j n m)

def exteriorSource (s : Pattern) : Source :=
  ⟨portBase s+s.fans.length,selected s,(List.range 17).map (17+·),true,41-(selected s).length⟩

def star (s : Pattern) := (leaf s).filter (fun (a,b,c)=>a==35 || b==35 || c==35)
def unionFaces (s : Pattern) := star s++wing s
def mass (q : ℚ) (F : List Triangle) := F.flatMap (faceCycle q)
def ownArea := cycle 1 ((List.range 17).map (17+·))
abbrev Block := Terms 88×ℚ

def softBlock (q v a b : ℕ) : Block :=
  let leg:=fun (w:ℚ) (s t:ℕ)=>(w,Atom.rod (node s) (node t))
  ([leg (-1) q v,leg (-1) a b,leg (33/10) q a,leg (33/10) q b,leg 1 v a,leg 1 v b],28/5)

def extras (s : Pattern) : List Block := if s.soft then
  (selected s).flatMap (fun (a,b,c)=>(List.range 17).filterMap fun q=>
    let i:=own q
    let j:=own (q+1)
    let v:=[a,b,c]
    if i∈v ∧ j∈v then some (softBlock q ((v.filter (fun t => t != i && t != j)).headD 0) i j) else none) else []

def blocks (s : Pattern) : List Block :=
  let d:=(star s).length
  let lim:=if d=4 then 631/100 else 7*maximum-1/3
  let deduction:ℚ:=if taxed s then 1/5 else 0
  [(ownArea,((39-d:ℕ):ℚ)*maximum+lim-deduction),
    (ownArea++mass (-1) (selected s),((41-(selected s).length:ℕ):ℚ)*maximum-deduction),
    (mass 1 (star s),if d=4 then 4 else 5*maximum-27/100),
    (ownArea++mass (-1) (star s),((41-d:ℕ):ℚ)*maximum-deduction),
    (mass 1 (unionFaces s),lim)]++extras s

structure Price where
  rods : List ℕ
  pins : List ℤ
  multipliers : List ℕ
  deriving Inhabited

def rows (s : Pattern) (p : Price) : List (Row 88) :=
  (((exteriorSource s).edges.zip p.rods).map (fun (e,w)=>rodRow (node e.1) (node e.2) ((w:ℚ)/1024) 1)) ++
  (p.pins.zipIdx.map (fun (d,i)=>pinRow (node i) ((d:ℚ)/2^44))) ++
  (((blocks s).zip p.multipliers).map (fun ((terms,budget),w)=>⟨terms,(w:ℚ)/1024,0,budget,false⟩))

def check (s : Pattern) (p : Price) : Bool :=
  decide (p.rods.length=(exteriorSource s).edges.length ∧ p.pins.length=17 ∧ p.multipliers.length=(blocks s).length) &&
    Classification.UnifiedKernels.HermitianBudget.check U DiskCovering.N30.Lower.B17.FourDeep.anchorFloor (rows s p) objective

def run : List Pattern→List Price→Bool
  | [],[]=>true
  | s::ss,p::ps=>check s p && run ss ps
  | _,_=>false

theorem owns {source : List Pattern} {prices : List Price} (ok : run source prices=true)
    {s : Pattern} (hit : s∈source) : ∃p,check s p=true := by
  induction source generalizing prices with
  | nil => simp at hit
  | cons a rest ih =>
    cases prices with
    | nil=>simp [run] at ok
    | cons p ps=>
      have success:=Bool.and_eq_true_iff.mp ok
      exact (List.mem_cons.mp hit).elim (fun e=>⟨p,e.symm ▸ success.1⟩) (fun h=>ih success.2 h)

noncomputable section
theorem eliminates (s : Pattern) (p : Price) (h : check s p=true) (z : Fin 88→Point)
    (pin : ∀i : ℕ,i<17→sqNorm (z (node i))=1)
    (legs : ∀e∈(exteriorSource s).edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (caps : ∀ b∈blocks s,eval z b.1≤(b.2:ℝ)*(U:ℝ)^2)
    (floor : (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor:ℝ)≤eval z objective) : False := by
  obtain ⟨lengths,pos⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨_,pins,_⟩:=of_decide_eq_true lengths
  apply Classification.UnifiedKernels.HermitianBudget.sound U DiskCovering.N30.Lower.B17.FourDeep.anchorFloor _ _ pos z _ floor
  intro row member
  simp only [rows,List.mem_append] at member
  rcases member with (leg|unit)|bound
  · obtain ⟨⟨e,w⟩,used,rfl⟩:=List.mem_map.mp leg
    have pay:=legs e (List.of_mem_zip used).1
    simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using pay
  · obtain ⟨⟨d,i⟩,used,rfl⟩:=List.mem_map.mp unit
    apply pin_at_unit;exact pin i (by simpa only [←pins] using (List.mem_zipIdx' used).1)
  · obtain ⟨⟨⟨term,limit⟩,w⟩,used,rfl⟩:=List.mem_map.mp bound
    have paid:=caps (term,limit) (List.of_mem_zip used).1
    simpa [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using paid

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns
