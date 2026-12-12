module

public import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.LowPaths.Zero11LowPaths
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.Part00
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.Part01
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.Part02
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.Part03
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroMovedDisk
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup
meta import DiskCovering.N30.Lower.B17.Unmarked.Certificates.Eleven.LowPaths.Zero11LowPaths
meta import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroMovedDisk
meta import DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths
open DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod Model.ZeroBoxRows DiskCovering.N30.Lower.B17.Unmarked.ZeroBoxLookup DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket Rings.RingMesh
open Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def bank:=Certificates.Eleven.LowPaths.Zero11LowPaths.rows
def arr:=bank.toArray
def valid (b : Box) := DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.ZeroElevenPathsCore.valid b

private theorem checked : bank.all valid=true:=by
  have hconv : ∀ (xs : List Box), xs.all DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.ZeroElevenPathsCore.validFast = true → xs.all valid = true := fun xs h =>
    List.all_eq_true.mpr fun b hb => (DiskCovering.N30.Lower.B17.Unmarked.Eleven.PathsChecks.ZeroElevenPathsCore.validFast_eq b).symm.trans (List.all_eq_true.mp h b hb)
  unfold bank
  rw [Certificates.Eleven.LowPaths.Zero11LowPaths.rows]
  simp only [List.all_flatten, List.all_cons, List.all_nil, Bool.and_true,
    hconv _ PathsChecks.ZeroElevenPathsS0.ok0, hconv _ PathsChecks.ZeroElevenPathsS0.ok1, hconv _ PathsChecks.ZeroElevenPathsS0.ok2, hconv _ PathsChecks.ZeroElevenPathsS0.ok3,
    hconv _ PathsChecks.ZeroElevenPathsS1.ok4, hconv _ PathsChecks.ZeroElevenPathsS1.ok5, hconv _ PathsChecks.ZeroElevenPathsS1.ok6, hconv _ PathsChecks.ZeroElevenPathsS1.ok7,
    hconv _ PathsChecks.ZeroElevenPathsS2.ok8, hconv _ PathsChecks.ZeroElevenPathsS2.ok9, hconv _ PathsChecks.ZeroElevenPathsS2.ok10, hconv _ PathsChecks.ZeroElevenPathsS2.ok11,
    hconv _ PathsChecks.ZeroElevenPathsS3.ok12, hconv _ PathsChecks.ZeroElevenPathsS3.ok13, hconv _ PathsChecks.ZeroElevenPathsS3.ok14, hconv _ PathsChecks.ZeroElevenPathsS3.ok15,
    hconv _ PathsChecks.ZeroElevenPathsS3.ok16]

def index : Std.HashMap (Nat×List Nat) (List Nat) := bank.zipIdx.foldl (fun h (b,j)=>
  let interval (i : Nat) := let l:=b.lo.getD i 0
                      (List.range (b.hi.getD i 0+1-l)).map (l+·)
  let prefixes:=(interval 1).flatMap fun a=>(interval 2).flatMap fun c=>(interval 3).map fun d=>[a,c,d]
  prefixes.foldl (fun tab p=>let k:=(b.model,p);tab.insert k (j::tab.getD k [])) h) {}

def use (m : Fin 664) (w : Code 11) (s : Motion 11) (flip : Bool) :=
  let fs:=cellsOf m
  let moved:=copyWord w s
  let «prefix»:=(((List.ofFn (advance moved)).scanl (·+·) 0).drop 1).take 3
  fs.all (fun t=>decide (pulled s flip t∈eleven m)) &&
  (index.getD (m.val,«prefix») []).any (fun n=>arr[n]?.any (fun b=>
    decide (b.model=m.val) && admissible (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core m) moved b))

def attempted (m : Fin 664) (w : Code 11) :=
  (rotations 11).any (fun s=>[false,true].any (use m w s))

def symsOf (m : Fin 664) : List (Motion 11 × Bool) :=
  let fs := cellsOf m
  let el := eleven m
  ((rotations 11).flatMap fun s => [(s, false), (s, true)]).filter fun (s, flip) =>
    fs.all (fun t => decide (pulled s flip t ∈ el))

def symsTable : Array (List (Motion 11 × Bool)) := Array.ofFn symsOf
def coreTable : Array (List Triangle) :=
  Array.ofFn DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core

def useCore (m : Fin 664) (c : List Triangle) (w : Code 11) (s : Motion 11) : Bool :=
  let moved := copyWord w s
  let «prefix» := (((List.ofFn (advance moved)).scanl (· + ·) 0).drop 1).take 3
  (index.getD (m.val, «prefix») []).any (fun n => arr[n]?.any (fun b =>
    decide (b.model = m.val) && admissible c moved b))

def attemptedFast (m : Fin 664) (w : Code 11) : Bool :=
  let c := coreTable.getD m.val []
  (symsTable.getD m.val []).any (fun p => useCore m c w p.1)

@[csimp] theorem attempted_eq_fast : attempted = attemptedFast := by
  funext m w
  have hs : symsTable.getD m.val [] = symsOf m := by
    unfold symsTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  have hc : coreTable.getD m.val [] = DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core m := by
    unfold coreTable
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left m.isLt, Option.getD_some]
  apply Bool.eq_iff_iff.mpr
  unfold attempted attemptedFast
  rw [hs, hc]
  simp only [List.any_eq_true, symsOf, List.mem_filter, List.mem_flatMap, List.mem_cons,
    List.not_mem_nil, or_false, use, useCore, Bool.and_eq_true]
  constructor
  · rintro ⟨s, hs', b, hb, hsym, hhit⟩
    exact ⟨(s, b), ⟨⟨s, hs', by rcases hb with rfl | rfl <;> simp⟩, hsym⟩, hhit⟩
  · rintro ⟨⟨s, b⟩, ⟨⟨s', hs', hsb⟩, hsym⟩, hhit⟩
    rcases hsb with h | h
    · cases h; exact ⟨s, hs', false, by simp, hsym, hhit⟩
    · cases h; exact ⟨s, hs', true, by simp, hsym, hhit⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem physical {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside) (S : Synchronized M P hk p whole w)
    (no : ears D=0) : attempted m w=false:=by
  cases e:attempted m w with
  | false=>rfl
  | true=>
    obtain ⟨s,_,sa⟩:=List.any_eq_true.mp e
    obtain ⟨flip,_,yes⟩:=List.any_eq_true.mp sa
    obtain ⟨pr,hit⟩:=Bool.and_eq_true_iff.mp yes
    obtain ⟨n,_,mem⟩:=List.any_eq_true.mp hit
    cases addr:arr[n]? with
    | none=>simp [addr] at mem
    | some b=>
      have ok: (decide (b.model=m.val) && admissible (DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core m) (copyWord w s) b)=true:=by
        simpa [addr] using mem
      obtain ⟨sm,ad⟩:=Bool.and_eq_true_iff.mp ok
      have id:b.model=m.val:=of_decide_eq_true sm
      have bm:bank[n]?=some b:=by simpa [arr] using addr
      have price:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked b (List.mem_of_getElem? bm))).2
      have eq:(b.model:Fin 664)=m:=by apply Fin.ext;simp [id]
      rw [eq] at price
      let ts:=((cellsOf m).map MarkedEars.MarkedLayout.triangleSet).toFinset
      let names:=inside ∘ turn s flip
      have real (t : Finset (Fin 13)) (ht:t∈ts) : ∃f:M.diagram.Face,f.val=t.image names:=by
        obtain ⟨v,vm,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp ht)
        obtain ⟨f,_,fe⟩:=N.original _ (of_decide_eq_true (List.all_eq_true.mp pr v vm))
        refine ⟨f,fe.trans ?_⟩
        rw [pulled,Finset.image_image]
        exact Finset.image_congr (fun j _=>congrArg inside (Fin.ext (Nat.mod_eq_of_lt (turn s flip j).isLt)))
      have sh (j : Fin 11) : names (Rings.RingRows.shellLabel j)=P.vertex (receiver hk (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after p s) j):=by
        dsimp only [names,Function.comp_apply];rw [turn_shell,Rings.RingRows.shellLabel,N.shallow,receiver,receiver,DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after_site]
      have inTs (t : Triangle) (tm:t∈DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase.core m) :
          ({(t.1:Fin 13),(t.2.1:Fin 13),(t.2.2:Fin 13)}:Finset _)∈ts:=by
        apply List.mem_toFinset.mpr
        exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨t,tm,rfl⟩,rfl⟩
      have net:=Model.ZeroMovedDisk.mesh M P hk hb hm whole S no s
      exact False.elim (Model.ZeroBoxMesh.physical_by M P hk hb (DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after p s) names hm no ts real sh _
        (Rings.RingMesh.mesh M P hk hb _ whole net (by omega)) _ inTs b price (Bool.and_eq_true_iff.mp ad).2)

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenPaths
