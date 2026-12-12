module

public import DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedRod

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxMesh
open Root (upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows Leaves.K9.LeafNineTariff Rings.RingMesh Rings.RingRows Rings.RingArea
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators Fin.NatCast
variable {k : ℕ} [NeZero k]

def flat (w : Code k) (fs : List Triangle) : List (Row k):=
  (List.finRange k).map Row.rim ++ (List.finRange k).flatMap
    (fun j=>(List.range (widthAt w j)).map (Row.outer j))++
    fs.map (fun (a,b,c)=>Row.core (a:Fin 13) (b:Fin 13) (c:Fin 13))

def atRow (w : Code k) (fs : List Triangle) (i : Fin 41) := (flat w fs).getD i.val (.rim 0)
def packet (w : Code k) (fs : List Triangle) : Packet:=
  ⟨fun i=>(atRow w fs i).corners w,1,#[],1,#[]⟩
def original (p : Packet) : List Edge:=
  ((List.finRange 17).flatMap (fun i=>[(i.val,17+i.val),(i.val,17+(i+1).val)]))++
  (List.finRange 41).flatMap (fun i=>(List.finRange 3).map fun j=>(47+i.val,17+(p.cells i j).val))

def lifts (w : Code k) (fs : List Triangle) (b : Box) : Bool:=
  (wires k fs b).all (DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.fits (original (packet w fs)))

theorem valid (w : Code k) (fs : List Triangle) (ts : Finset (Finset (Fin 13)))
    (real : ∀t∈fs,({(t.1:Fin 13),(t.2.1:Fin 13),(t.2.2:Fin 13)}:Finset _)∈ts)
    (j : Fin 41) : (atRow w fs j).good w ts=true:=by
  have each (r : Row k) (rm : r∈flat w fs) : r.good w ts=true:=by
    simp only [flat,List.mem_append,List.mem_map,List.mem_flatMap] at rm
    rcases rm with (⟨_,_,rfl⟩|⟨i,_,t,tm,rfl⟩)|⟨t,cm,rfl⟩
    · rfl
    · exact decide_eq_true (List.mem_range.mp tm)
    · exact decide_eq_true (real t cm)
  by_cases h:j.val<(flat w fs).length
  · rw [atRow,List.getD_eq_getElem _ _ h];exact each _ (List.getElem_mem h)
  · simp [atRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none (Nat.le_of_not_gt h),Rings.RingRows.Row.good]

private theorem pinId : ∀j : Fin 17,node j.val=pinNode j:=by decide
private theorem centerId : ∀j : Fin 30,node (17+j.val)=centerNode j:=by decide
private theorem faceId : ∀j : Fin 41,node (47+j.val)=faceNode j:=by decide
private theorem ownerIdEq : ∀i : Fin 17,node (17+i.val)=centerNode (ownerId i):=by decide
private theorem targets : DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective=MarkedEars.MarkedRod.objective:=by
  unfold DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective MarkedEars.MarkedRod.objective; congr 1

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=k) (hb : M.diagram.B=17) (p : Motion k) (inside : Fin 13→Fin M.diagram.m)
local notation "D" => M.diagram

theorem physical_by (hm : M.diagram.m=30) (none : ears D=0) (ts : Finset (Finset (Fin 13)))
    (center : ∀t∈ts,∃f:M.diagram.Face,f.val=t.image inside)
    (sh : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (mesh : Mesh M P hk hb p w) (fs : List Triangle)
    (real : ∀t∈fs,({(t.1:Fin 13),(t.2.1:Fin 13),(t.2.2:Fin 13)}:Finset _)∈ts)
    (b : Box) (ok : DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows.check k fs b=true) (paths : lifts w fs b=true) : False:=by
  let q:=packet w fs
  obtain ⟨z,A,pins⟩:=MarkedEars.MarkedRod.measured_by M P hk hb p inside ts center sh w mesh q (atRow w fs) (valid w fs ts real) (fun _ _=>rfl)
  have rod (e : Edge) (em : e∈original q) : sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2:=by
    rcases List.mem_append.mp em with pin|witness
    · obtain ⟨i,_,both⟩:=List.mem_flatMap.mp pin
      simp only [List.mem_cons,List.not_mem_nil,or_false] at both
      rcases both with rfl|rfl
      · simpa only [pinId,ownerIdEq,show (upperRadiusQ:ℝ)=(U:ℝ) by norm_num [upperRadiusQ,U]] using A.before i
      · simpa only [pinId,ownerIdEq,show (upperRadiusQ:ℝ)=(U:ℝ) by norm_num [upperRadiusQ,U]] using A.after i
    · obtain ⟨i,_,leg⟩:=List.mem_flatMap.mp witness
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp leg
      simpa only [faceId,centerId,show (upperRadiusQ:ℝ)=(U:ℝ) by norm_num [upperRadiusQ,U]] using A.faces i j
  apply DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows.sound k fs b ok z
  · intro j hi
    let i:Fin 17:=⟨j,hi⟩
    rw [show node j=pinNode i from pinId i]
    exact A.unit i
  · intro s sm
    exact DiskCovering.N30.Lower.B17.Unmarked.ZeroPaths.square (original q) z rod s (List.all_eq_true.mp paths _ sm)
  · rw [targets,MarkedEars.MarkedRod.evaluation]
    simp_rw [pins]
    simpa only [none,Nat.zero_ne_one,ite_false] using Rings.RingTariff.physical M P hk hb p hm

theorem physical (hm : M.diagram.m=30) (none : ears D=0) (ts : Finset (Finset (Fin 13)))
    (center : ts.image (Finset.image inside)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D))
    (sh : ∀j : Fin k,inside (shellLabel j)=P.vertex (receiver hk p j))
    (w : Code k) (mesh : Mesh M P hk hb p w) (fs : List Triangle)
    (real : ∀t∈fs,({(t.1:Fin 13),(t.2.1:Fin 13),(t.2.2:Fin 13)}:Finset _)∈ts)
    (b : Box) (ok : DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxRows.check k fs b=true) (paths : lifts w fs b=true) : False:=by
  apply physical_by M P hk hb p inside hm none ts _ sh w mesh fs real b ok paths
  intro t ht
  have mem:=center ▸ Finset.mem_image_of_mem (Finset.image inside) ht
  exact ⟨⟨_,(Finset.mem_filter.mp mem).1⟩,rfl⟩

end
end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBoxMesh
