module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedTipMarket

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph
open DiskCovering.Geometry.Basic (cross length)
open Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart Rings.RingMesh Unmarked.ZeroLocal
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open Energy.Schur.Exact.HermitianSchur
open scoped Fin.NatCast
def raised (t : Triangle) : Triangle := (34+t.1,34+t.2.1,34+t.2.2)
def shape (k : Nat) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (ts : List Triangle) : Source :=
  ⟨47,(r.mesh k).faces++ts.map raised,[],false,0⟩
def atoms (a : Atom 88) : List (Fin 88):=match a with
  | .norm v=>[v]
  | .rod u v | .cross u v=>[u,v]
def legs (k : Nat) := (List.range (34+k)).map node
def contained (k : Nat) (bs : Terms 88) : Prop:=∀s∈bs,∀i∈atoms s.2,i∈legs k
instance (k : Nat) (bs : Terms 88) : Decidable (contained k bs):=by unfold contained;infer_instance

def valid (k : Nat) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (ts : List Triangle) : Bool :=
  decide ((shape k r ts).faces.length≤41 ∧ ∀b∈r.conditions k,contained k b.atoms) &&
  DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.checkOn k (shape k r ts) r

noncomputable section
open scoped Classical BigOperators
theorem eval_on (k : Nat) (a b : Fin 88→Point) (same : ∀i∈legs k,a i=b i)
    (terms : Terms 88) (on : contained k terms) : eval a terms=eval b terms:=by
  have compare (x : Atom 88) (hloc : ∀i∈atoms x,i∈legs k) : x.eval a=x.eval b:=by
    cases x with
    | norm u=>simp only [Energy.Schur.Exact.HermitianSchur.Atom.eval,same u (hloc u (by simp [atoms]))]
    | rod u v=>simp only [Energy.Schur.Exact.HermitianSchur.Atom.eval,same u (hloc u (by simp [atoms])),same v (hloc v (by simp [atoms]))]
    | cross u v=>simp only [Energy.Schur.Exact.HermitianSchur.Atom.eval,same u (hloc u (by simp [atoms])),same v (hloc v (by simp [atoms]))]
  induction terms with
  | nil=>rfl
  | cons t ts ih=>
    rw [eval,eval,ih (fun s h=>on s (List.mem_cons_of_mem _ h)),compare _ (on t (List.mem_cons_self ..))]

variable {k : Nat} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k) (hb : M.diagram.B=17)
variable (p : Motion k) (r : DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) (net : Mesh M P hk hb p r.word)
variable (base : genuine (k:=k) r) (tip : trueTip M P hk hb p r)
variable (inside : Fin 13→Fin M.diagram.m)
local notation "D" => M.diagram
local notation "short" => DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.chart M P hk hb p r net base tip

def fullName (v : Nat) := if v<34+k then Unmarked.ZeroLocal.addr M P hk hb p v else inside (v-34:ℕ)
def trueCore (ts : List Triangle) := ∀t∈ts,(∀v∈corners t,v<13) ∧
  ∃f : M.diagram.Face,f.val=(names t).image (fun v : Nat=>inside (v:Fin 13))

theorem innerName (shell : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk p j))
    (v : Nat) : fullName M P hk hb p inside (34+v)=inside (v:Fin 13):=by
  by_cases lt:v<k
  · have eq:=shell ⟨v,lt⟩
    have lift:=Unmarked.ZeroLocal.rimName M P hk hb p ⟨v,lt⟩
    simp only [fullName,ite_eq_left (by omega : 34+v<34+k)]
    exact lift.trans eq.symm
  · simp [fullName,show ¬34+v<34+k by omega]

include net base tip in
theorem physicalFaces (sz : k≤13) (shell : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk p j))
    (ts : List Triangle) (core : trueCore M inside ts) (t : Triangle) (mem:t∈(shape k r ts).faces):
    (∀v∈corners t,17≤v ∧ v<47) ∧ ∃f : M.diagram.Face,f.val=(names t).image (fullName M P hk hb p inside):=by
  rcases List.mem_append.mp mem with outer|more
  · obtain ⟨room,f,labels⟩:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.cells M P hk hb p r net base tip outer
    refine ⟨fun v h=>⟨(room v h).1,by have l:=(room v h).2;omega⟩,f,labels.trans ?_⟩
    apply Finset.image_congr
    intro v hv
    have occ : v∈corners t:=by simpa only [names,corners,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using hv
    exact (ite_eq_left (room v occ).2).symm
  · obtain ⟨a,am,rfl⟩:=List.mem_map.mp more
    obtain ⟨room,f,labels⟩:=core a am
    have bounds:a.1<13 ∧ a.2.1<13 ∧ a.2.2<13:=⟨room _ (by simp [corners]),room _ (by simp [corners]),room _ (by simp [corners])⟩
    refine ⟨?_,f,?_⟩
    · intro v vm;simp only [raised,corners,List.mem_cons,List.not_mem_nil,or_false] at vm
      rcases vm with rfl|rfl|rfl <;> constructor <;> omega
    · simpa only [raised,names,Finset.image_insert,Finset.image_singleton,innerName M P hk hb p inside shell] using labels

include net base tip in
def chart (sz : k≤13) (shell : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk p j))
    (ts : List Triangle) (core : trueCore M inside ts) (space : (shape k r ts).faces.length≤41) :
    Chart D hb (shape k r ts) where
  start:=entry M P hk hb p 0
  back:=p.back
  first:=by simp [shape]
  last:=by change 47+(shape k r ts).faces.length≤88;omega
  site:=fullName M P hk hb p inside
  owner j:=by
    simp only [fullName,ite_eq_left (show 17+j.val<34+k by have h:=j.isLt;omega),Unmarked.ZeroLocal.ownName]
    rfl
  face i:=if h:i<(shape k r ts).faces.length then
    ((physicalFaces M P hk hb p r net base tip inside sz shell ts core _ (List.getElem_mem h)).2).choose
    else P.outsideFace (receiver hk p 0)
  corners a i used v vm:=by
    obtain ⟨hi,eq⟩:=List.mem_zipIdx' used
    have actual:=physicalFaces M P hk hb p r net base tip inside sz shell ts core _ (List.getElem_mem hi)
    have same:(shape k r ts).faces[i]=a:=eq.symm
    subst a
    obtain ⟨lo,hi'⟩:=actual.1 v vm
    refine ⟨lo,hi',?_⟩
    simp only [dite_eq_left hi,actual.2.choose_spec]
    apply Finset.mem_image_of_mem
    simpa only [names,corners,Finset.mem_insert,Finset.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] using vm

theorem common (sz : k≤13) (shell : ∀j : Fin k,inside (j.val:Fin 13)=P.vertex (receiver hk p j))
    (ts : List Triangle) (core : trueCore M inside ts) (space : (shape k r ts).faces.length≤41) :
    let full:=chart M P hk hb p r net base tip inside sz shell ts core space
    ∀i∈legs k,point D hb full i=point D hb short i:=by
  dsimp only
  let full:=chart M P hk hb p r net base tip inside sz shell ts core space
  intro i hi
  obtain ⟨v,rv,rfl⟩:=List.mem_map.mp hi
  have high:=List.mem_range.mp rv
  by_cases pinSlot:v<17
  · let j:Fin 17:=⟨v,pinSlot⟩
    change point D hb full (node j.val)=point D hb short (node j.val)
    rw [pin D hb full j,pin D hb short j];rfl
  · rw [site D hb full _ (by omega) (by change v<47;omega),
      site D hb short _ (by omega) (by change v<34+k;omega)]
    change Leaves.K9.LeafNineMount.mirror p.back (M.diagram.center (fullName M P hk hb p inside v))=_
    rw [fullName,ite_eq_left high];rfl

end
end DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph
