module

public import DiskCovering.N30.Lower.B18.Caps.Mother
public import DiskCovering.N30.Lower.B18.Caps.CutWords
public import DiskCovering.N30.Lower.B18.Caps.SharedExit
meta import DiskCovering.N30.Lower.B18.Caps.CutWords
meta import DiskCovering.N30.Lower.B18.Caps.Mother
meta import DiskCovering.N30.Lower.B18.Caps.SharedExit

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels K10.B18Actual.TenOuter DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def oldIndex (s : Fin 10) (rev : Bool) (i : Fin 10) := Single.B18Actual.OneCap.Frame.fromRaw s rev i
def realWord (s : Fin 10) (rev : Bool) (w : Cut) : Word where
  width i:=let k:=(oldIndex s rev i).val
           DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w k - (if k=w.ear then 1 else 0)
  skip i j:=decide ((oldIndex s rev i).val=w.ear ∧
    j.val=(if rev then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.step w w.ear-2-w.offset else w.offset))

def gauge (s : Fin 10) (rev : Bool) (w : Cut) : K10.B18Actual.TenFaceMap.Frame :=
  let output:=realWord s rev w
  let base:=Fin.ofNat 18 («prefix» output (s.val+(if rev then 1 else 0)))
  ⟨Single.B18Actual.OneCap.Frame.move base rev (Fin.ofNat 18 (start w)),s,false⟩

def rename (rev : Bool) (v : Nat) := if rev then DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.vertex v else v
def row (rev : Bool) (f : List Nat) := f.map (rename rev)
def annulus (a : Word) : Finset (Finset Site) :=
  Finset.univ.image (rimRow a) ∪ Finset.univ.biUnion (fun i=>Finset.univ.biUnion (entryRows a i))

def admissible (q : K10.B18Actual.TenFaceMap.Frame) (F : Finset (Finset Site)) (l : List Nat) :=
  l.all (fun v=>decide (18≤v ∧ v<48)) && decide ((l.map (K10.B18Actual.TenFaceMap.decode q)).toFinset∈F)

def outer (w : Cut) (s : Fin 10) (rev : Bool) :=
  let q:=gauge s rev w
  let F:=annulus (realWord s rev w)
  (outerRows w).all fun f=>admissible q F (row rev f)

/-- Only the 28 collar triangles and the transported skip are checked here.
Their transport is independent of the deep fan and every certificate price. -/
private theorem collars (wide rev : Bool) :
    (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide).all (fun w=>(List.finRange 10).all (fun s=>outer w s rev))=true := by
  cases wide <;> cases rev <;> native_decide

private theorem central_vertices : ∀(o : Fin 18) (s : Fin 10) (rev : Bool) (k : Fin 12),
    18≤rename rev (36+k.val) ∧ rename rev (36+k.val)<48 ∧
    K10.B18Actual.TenFaceMap.decode ⟨o,s,false⟩ (rename rev (36+k.val)) =
      Single.B18Actual.OneCap.Frame.name s rev (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩ (36+k.val)) := by native_decide

def centered (c : Center) := decide ((centerRows c).length=12) &&
  (centerRows c).all (fun f=>f.all (fun v=>decide (36≤v ∧ v<48)))

theorem mothers_centered (kind : Bool) :
    ∀ i : Fin (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind).size,centered (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.models kind)[i]=true := by
  cases kind <;> native_decide

private theorem central {c : Center} (base : centered c=true) (s : Fin 10) (rev : Bool) (o : Fin 18)
    (f : List Nat) (used : f∈centerRows c) :
    admissible ⟨o,s,false⟩ (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered c s rev) (row rev f)=true := by
  have all:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp base).2 f used
  have each (v : Nat) (hv : v∈f) : 18≤rename rev v ∧ rename rev v<48 ∧
      K10.B18Actual.TenFaceMap.decode ⟨o,s,false⟩ (rename rev v)=Single.B18Actual.OneCap.Frame.name s rev (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩ v):=by
    have limits : 36≤v ∧ v<48:=of_decide_eq_true (List.all_eq_true.mp all v hv)
    have h:=central_vertices o s rev ⟨v-36,by omega⟩
    simpa only [show 36+(v-36)=v by omega] using h
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    intro t ht
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ht
    exact decide_eq_true ⟨(each v hv).1,(each v hv).2.1⟩
  · apply decide_eq_true
    have h : (f.map (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩)).toFinset∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core c:=
      List.mem_toFinset.mpr (List.mem_map_of_mem used)
    have matchRows : ((row rev f).map (K10.B18Actual.TenFaceMap.decode ⟨o,s,false⟩)).toFinset=
        (f.map (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩)).toFinset.image (Single.B18Actual.OneCap.Frame.name s rev) := by
      have matchList : (row rev f).map (K10.B18Actual.TenFaceMap.decode ⟨o,s,false⟩)=
          (f.map (K10.B18Actual.TenFaceMap.decode ⟨0,0,false⟩)).map (Single.B18Actual.OneCap.Frame.name s rev):=by
        simp only [row,List.map_map]
        exact List.map_congr_left (fun v hv=>(each v hv).2.2)
      rw [matchList]
      ext v
      simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
    rw [matchRows]
    exact Finset.mem_image_of_mem _ h

private theorem weaken {q : K10.B18Actual.TenFaceMap.Frame} {S T : Finset (Finset Site)} (sub : S⊆T) {l : List Nat}
    (h : admissible q S l=true) : admissible q T l=true := by
  obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true (sub (of_decide_eq_true b))⟩

theorem mount (c : Center) (base : centered c=true) (wide : Bool) (w : Cut) (word : w∈DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords.words wide)
    (s : Fin 10) (rev : Bool) :
    K10.B18Actual.TenFaceMap.fits (gauge s rev w) (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows c w rev)
      (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered c s rev ∪ annulus (realWord s rev w))=true := by
  let F:=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMother.rendered c s rev
  let G:=annulus (realWord s rev w)
  have length : (centerRows c).length=12:=of_decide_eq_true (Bool.and_eq_true_iff.mp base).1
  have expand : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows c w rev=(DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.faces c w).map (row rev):=by
    cases rev
    · rw [show row false = id by funext f; exact List.map_id'' (fun _ => rfl) f]; simp [DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows]
    · simp [DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows,DiskCovering.N30.Lower.B18.Caps.B18Actual.CapMirror.faces,row,rename]
  have source:=List.all_eq_true.mp (List.all_eq_true.mp (collars wide rev) w word) s (by simp)
  rw [expand]
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    simp [DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels.faces,outerRows,length]
  · apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨f,whereFrom,rfl⟩:=List.mem_map.mp hl
    rcases List.mem_append.mp whereFrom with a|b
    · exact weaken (S:=G) (T:=F∪G) (fun _ h=>Finset.mem_union_right _ h) (List.all_eq_true.mp source f a)
    · exact weaken (S:=F) (T:=F∪G) (fun _ h=>Finset.mem_union_left _ h) (central base s rev (gauge s rev w).owner f b)

end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapAnnulus
