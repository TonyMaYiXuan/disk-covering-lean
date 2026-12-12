module

public import DiskCovering.N30.Lower.B17.Base16.Geometry036
public import DiskCovering.N30.Lower.B17.Base16.Geometry037
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry233
public import DiskCovering.N30.Lower.B17.Base16.Geometry236
public import DiskCovering.N30.Lower.B17.Base16.Geometry248
public import DiskCovering.N30.Lower.B17.Base16.Geometry249
meta import DiskCovering.N30.Lower.B17.Base16.Geometry249
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi

def edgesOf {k n:ℕ} (fs:Finset (Finset (Fin 14))) (shell:Fin k→Fin 14) (slot:Fin k→Fin n) :=
  (List.finRange k).flatMap fun i=>(List.finRange k).filterMap fun j=>
    if ∃f∈fs,shell i∈f ∧ shell j∈f then some (slot i,slot j) else none

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

theorem placed {k:ℕ} (fs:Finset (Finset (Fin 14))) (v:Fin 14→Fin M.diagram.m) (shell:Fin k→Fin 14)
    (slot:Fin k→Fin P.size) (agree:∀i,v (shell i)=P.vertex (slot i))
    (actual:fs.image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) :
    DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.Mounted M P (edgesOf fs shell slot) := by
  intro e he
  obtain ⟨i,_,inside⟩:=List.mem_flatMap.mp he
  obtain ⟨j,_,test⟩:=List.mem_filterMap.mp inside
  split at test
  · rename_i h
    obtain ⟨f,member,one,two⟩:=h
    obtain rfl:=Option.some.inj test
    have real:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual ▸ Finset.mem_image_of_mem _ member
    refine ⟨⟨f.image v,(Finset.mem_filter.mp real).1⟩,?_,?_⟩
    · rw [←agree];exact Finset.mem_image_of_mem _ one
    · rw [←agree];exact Finset.mem_image_of_mem _ two
  · cases test

def Eleven (hb:M.diagram.B=16) (hk:P.size=11) (m:Fin 2297) (s:Fin 11) (n:ℕ) : Prop :=
  letI : NeZero P.size:=⟨by omega⟩
  DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)
    (edgesOf (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.decode m) DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (fun i=>(DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.slot s n i).cast hk.symm))=true

theorem eleven (hm:M.diagram.m=30) (hb:M.diagram.B=16) (hk:P.size=11) (m:Fin 2297)
    (V:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk (.original m)) : Eleven M P T hb hk m V.start V.action := by
  let : NeZero P.size:=⟨by omega⟩
  apply DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
  exact placed M P _ V.point _ _ V.rim_order V.originalFaces

def Twelve (hb:M.diagram.B=16) (hk:P.size=12) (m:Fin 814) (s:Fin 12) (n:ℕ) : Prop :=
  letI : NeZero P.size:=⟨by omega⟩
  DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.consistent ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)
    (edgesOf (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m) DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.shell (fun i=>(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n i).cast hk.symm))=true

theorem twelve (hm:M.diagram.m=30) (hb:M.diagram.B=16) (hk:P.size=12) (S:Classification.TwoFanJunctions.Spine D Q)
    (m:Fin 814) (s:Fin 12) (n:ℕ)
    (actual:(DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.original m).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S
      (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move s n j)))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) : Twelve M P T hb hk m s n := by
  let : NeZero P.size:=⟨by omega⟩
  apply DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordRows.physical M P T hb hm.le (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
  refine placed M P _ _ _ _ ?_ actual
  intro i
  rw [DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.move_shell]
  exact dite_eq_left (DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue.slot s n i).isLt

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverChordAtlas
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I)
open DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit (ordered)
open scoped Classical

def rows:=DiskCovering.N30.Lower.B17.Base16.B16.TenRoleData.rows++DiskCovering.N30.Lower.B17.Base16.B16.TenOptData.rows

theorem accepted {p:Row} (h:p∈rows):DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.check p=true:=by
  rcases List.mem_append.mp h with l|r
  · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TenRoleData.complete.2 p l
  · exact List.all_eq_true.mp DiskCovering.N30.Lower.B17.Base16.B16.TenOptData.complete.2 p r

private theorem rows_k : rows.all (fun r => decide (r.k = 10)) = true := by native_decide
private theorem rows_checkAt : rows.all (DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.checkAt 10) = true := by native_decide

def Clear (m:Fin 3205) (w:I→ℕ) : Prop := ∀(p:Row),p∈rows →
    (DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.permitted m p.debit ∨ p.debit≤DiskCovering.N30.Lower.B17.Base16.B16.TenBareLedger.debit m) → ∀(g:I)(b:Bool),digits 10 p.code≠ordered w g b

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)

theorem clear (hm:M.diagram.m=30) (hb:M.diagram.B=16) (m:Fin 3205) (V:DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.Placement M P hk (DiskCovering.N30.Lower.B17.Base16.B16.TenReduced.lift m))
    {w:Leg (original M).val→ℝ} (S:DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A:Anchors M w) (empty:originalRuns M w=∅) :
    Clear m (DiskCovering.N30.Lower.B17.Base16.B16.TenReceivers.word M P T hk V.start V.action) := by
  intro p hp paid g b word
  have ok := List.all_eq_true.mp rows_checkAt p hp
  have size : p.k=10 := of_decide_eq_true (List.all_eq_true.mp rows_k p hp)
  obtain ⟨a,back,align⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenPatches.align V.start g V.action b
  have talked:=word.trans (DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.read M P T hk hm hb V.start g a V.action b back align)
  apply DiskCovering.N30.Lower.B17.Base16.B16.TenRoleBill.physical M (j:=10) (by decide) hm.le hb (Individual.CyclicPlacement.patch P (a.cast hk.symm)) T.full
    (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) S A empty p ok (size.trans hk.symm) back
  · simpa only [size] using talked
  · rcases paid with standard|extra
    · exact DiskCovering.N30.Lower.B17.Base16.B16.TenRingCredit.credit M P T hk m V p.debit standard
    · obtain ⟨F,a,pay,le⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenBareTransfer.credit M P T hk m V
      exact ⟨F,a,pay,extra.trans le⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenRolePlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B17.Base16.B16.TwelveCatalogue
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root)) (C : DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals.Chart M P hk S)

def shellFaces (k : Fin 814) (j : I) := (original k).filter fun f=>shell j∈f
def valence (k : Fin 814) (w : I→ℕ) (j : I) := (shellFaces k j).card+w j+2
def word (s : I) (p : ℕ) (j : I) := DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full ((slot s p j).cast hk.symm)

def fullValence (k:Fin 814) (w:I→ℕ) (z:Z):ℕ:=
  if h:z.val<12 then valence k w ⟨z.val,h⟩ else ((original k).filter fun f=>z∈f).card

def incidence (k:Fin 814) (z:Z):ℕ:=((original k).filter fun f=>z∈f).card
def incidenceTable:=Array.ofFn (fun k:Fin 814=>Array.ofFn (incidence k))
def cachedIncidence (k:Fin 814) (z:Z):ℕ:=
  let row:=incidenceTable[k.val]'(by simp [incidenceTable])
  row[z.val]'(by simp [row,incidenceTable])

theorem cachedIncidence_eq (k:Fin 814) (z:Z):cachedIncidence k z=incidence k z:=by
  simp [cachedIncidence,incidenceTable]

def cachedValence (k:Fin 814) (w:I→ℕ) (z:Z):ℕ:=
  if h:z.val<12 then cachedIncidence k z+w ⟨z.val,h⟩+2 else cachedIncidence k z

@[csimp] theorem fullValence_eq_cached : fullValence=cachedValence:=by
  funext k w z
  by_cases h:z.val<12
  · have id:shell (⟨z.val,h⟩:I)=z:=Fin.ext rfl
    simp only [fullValence,cachedValence,dite_eq_left h,cachedIncidence_eq,valence,shellFaces,id,incidence]
  · simp only [fullValence,cachedValence,dite_eq_right h,cachedIncidence_eq,incidence]

structure Admitted (k : Fin 814) (w : I→ℕ) : Prop where
  total : (∑j:I,w j)=16
  ceiling : ∀ j,w j≤3
  floor : ∀ j,4≤valence k w j
  separated : ∀ f∈original k,∀ i j:I,i≠j → shell i∈f → shell j∈f →
    valence k w i=4 → valence k w j≠4
  chord : ∀ f∈original k,∀ (i : I) (quad : Bool),shell i∈f → shell (i+widthOf quad)∈f →
    ((shellArc i quad).map w).sum≤5
  starBudget : ∀A:Finset I,
    (∀i∈A,∀j∈A,i≠j → ∀f∈original k,shell i∈f → shell j∉f) →
    (∑i∈A,Individual.MinimumPlacement.siteCredit (valence k w i))≤4387

  fullFloor : ∀j:Z,4≤fullValence k w j
  fullSeparated : ∀f∈original k,∀i j:Z,i≠j → i∈f → j∈f → fullValence k w i=4 → fullValence k w j≠4

private theorem shell_card (a : Fin P.size) :
    ((DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex a∈f)).card=
      (DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T a).length-1 := by
  let F:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T a
  let verts:=fun i:Fin (F.length-1)=>(F.face i).val
  have eq : Finset.univ.image verts=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex a∈f) := by
    ext f
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(F.face i).property,F.face_allowed i⟩,
        by change P.vertex a∈(F.face i).val;rw [F.face_vertices];simp⟩
    · intro h
      obtain ⟨c,inc⟩:=Finset.mem_filter.mp h
      let g : M.diagram.Face:=⟨f,(Finset.mem_filter.mp c).1⟩
      obtain ⟨i,eq⟩:=F.face_complete g (Finset.mem_filter.mp c).2 inc
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val eq⟩
  have inj : Function.Injective verts:=Subtype.val_injective.comp F.face.injective
  rw [←eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

include T in
private theorem paid (hm : M.diagram.m=30) (hb : M.diagram.B=16) {s i : I} {p : ℕ} (quad : Bool)
    (link : VoronoiAdjacent M.diagram.center (site M P hk (slot s p i)) (site M P hk (slot s p (i+widthOf quad)))) :
    ((shellArc i quad).map (word M P T hk s p)).sum≤5 := by
  let b:=decide ((p/2)%2=1)
  let g : I:=s+⟨(p/4)%12, Nat.mod_lt _ (by decide)⟩
  let d:=arcRoot g b i quad
  let k:=widthOf quad
  let w:=fun j:I=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (j.cast hk.symm)
  obtain ⟨u,v,t⟩:=moved_arc g b i quad
  change d=(if b then slot s p (i+k) else slot s p i) at u
  change d+k=(if b then slot s p i else slot s p (i+k)) at v
  have edge : VoronoiAdjacent M.diagram.center (site M P hk (d+0)) (site M P hk (d+k)) := by
    rw [add_zero,v,u]
    cases b
    · exact link
    · exact link.symm
  have width : k.val=2 ∨ k.val=3 := by cases quad <;> decide
  have cap:=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.inclusive M P T hk hm hb d k width edge
  have eq : ((shellArc d quad).map w).sum=DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk M P T hk d (k.val+1) := by
    let weight:=fun j:ℕ=>w (d+⟨j%12, Nat.mod_lt _ (by decide)⟩)
    have total (n:ℕ) : ((List.range n).map weight).sum=∑j∈Finset.range n,weight j := by
      induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]
    trans ∑ j ∈ Finset.range (k.val + 1), weight j
    · simpa only [shellArc,List.map_map,Function.comp_def,weight,w,k] using total (k.val+1)
    · simp only [DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk,weight,w,k]
      apply Finset.sum_congr rfl; intro j _
      exact congrArg (fun x => DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full ((d + x).cast hk.symm)) (Fin.ext (by simp))
  have turn:=congrArg (fun l : List I=>(l.map w).sum) t
  simp only [List.map_map] at turn
  change (((shellArc i quad).map (word M P T hk s p)).sum)=_ at turn
  rw [turn]
  have le_d : ((shellArc (arcRoot g b i quad) quad).map w).sum ≤ 5 := eq ▸ cap
  by_cases hb' : b = true
  · rw [hb'] at le_d; simpa only [hb', ite_true, List.map_reverse, List.sum_reverse] using le_d
  · have hb'' : b = false := Bool.eq_false_iff.mpr hb'
    rw [hb''] at le_d; simpa only [hb'', Bool.false_eq_true, ite_false] using le_d

include T C in
/-- The support-row receiver digits are read in the same cyclic labels as
all fourteen central faces. Their shell valences are the physical degrees. -/
theorem physical_owners (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    ∃ (k : Fin 814),k∈eightRows ∧ ∃ (s : I) (p : ℕ),
      (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s p j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q ∧
      Admitted k (word M P T hk s p) ∧
      DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.OwnerProfile M (original k) (fullValence k (word M P T hk s p)) := by
  obtain ⟨k,small,s,p,actual⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.catalogue_eight M P T hk S C hm hb H
  let ix:=fun j:I=>(slot s p j).cast hk.symm
  let v:=fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s p j)
  have inj : Function.Injective v:=(DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex_inj M P hk S).comp (DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.move_bij s p)
  have vs (j:I) : v (shell j)=P.vertex (ix j) := by
    change DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s p (shell j))=_
    rw [move_shell]
    exact dite_eq_left (slot s p j).isLt
  have shinj : Function.Injective shell := fun i j h=>Fin.ext (congrArg (@Fin.val 14) h)
  have ixi : Function.Injective ix := by
    intro i j e
    exact shinj (inj ((vs i).trans ((congrArg P.vertex e).trans (vs j).symm)))
  have prior:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm.le T.ears_le_one
  have exactDegree (j:I) : valence k (word M P T hk s p) j=
      (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center (P.vertex (ix j))).card := by
    have eq : (shellFaces k j).image (Finset.image v)=
        (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).filter (fun f=>P.vertex (ix j)∈f) := by
      ext f
      constructor
      · intro hit
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp hit
        obtain ⟨valid,inc⟩:=Finset.mem_filter.mp inG
        exact Finset.mem_filter.mpr ⟨actual ▸ Finset.mem_image_of_mem _ valid,
          vs j ▸ Finset.mem_image_of_mem _ inc⟩
      · intro hit
        obtain ⟨real,inc⟩:=Finset.mem_filter.mp hit
        rw [←actual] at real
        obtain ⟨g,inG,rfl⟩:=Finset.mem_image.mp real
        rw [←vs j] at inc
        obtain ⟨u,gu,ue⟩:=Finset.mem_image.mp inc
        exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨inG,inj ue ▸ gu⟩,rfl⟩
    have c:=congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ (Finset.image_injective inj),shell_card M P T] at c
    change (shellFaces k j).card+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (ix j)+2=_
    rw [c]
    exact DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (ix j)
  have interior (j:I) := originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem (ix j))).1
  have tags (j:Z):(∃i:I,j=shell i) ∨ j=12 ∨ j=13:=by revert j;decide
  have deep (j:Z) (tag:j=12 ∨ j=13):v j∈deepSites M.diagram.center:=by
    rw [S.deep]
    rcases tag with rfl|rfl <;> by_cases swap:p%2=1 <;> simp [v,move,DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex,swap]
  have inside (j:Z):v j∈Q:=by
    rcases tags j with ⟨i,rfl⟩|d
    · rw [vs];exact (Finset.mem_inter.mp (P.vertex_mem _)).1
    · rw [T.full];exact (Finset.mem_sdiff.mp (deep j d)).1
  have val (j:Z):fullValence k (word M P T hk s p) j=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j):=by
    rcases tags j with ⟨i,rfl⟩|d
    · rw [fullValence,dite_eq_left (show (shell i).val < 12 from i.isLt),show (⟨(shell i).val, i.isLt⟩ : I) = i from Fin.ext rfl,vs];exact exactDegree i
    · have no:¬j.val<12:=by rcases d with rfl|rfl <;> decide
      rw [fullValence,dite_eq_right no]
      exact DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced.star_degree M P T v inj (original k) actual j (deep j d)
  refine ⟨k,small,s,p,actual,?_,DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.owner_profile M hm hb v inj (original k) actual T.full inside _ val⟩
  refine ⟨?_,fun j=>prior.cap (ix j),?_,?_,?_,?_,?_,?_⟩
  · let e:=Equiv.ofBijective ix ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨ixi,by simp [hk]⟩)
    exact (e.sum_comp (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full)).trans prior.word
  · intro j
    rw [exactDegree]
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points
      (P.vertex (ix j)) (mem_interiorSites.mp (interior j))
  · intro f member i j ne fi fj d e
    have h : f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ member
    let g : M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne (shinj.ne ne))
      (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [vs,vs] at adjacent
    rw [exactDegree] at d e
    exact Classification.Quadrilateral.no_adjacent_four M (interior i) (interior j) d e adjacent
  · intro f member i quad fi fj
    let j:=i+widthOf quad
    have ne : i≠j := (show ∀ i:I,∀q:Bool,i≠i+widthOf q by decide) i quad
    have h : f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ member
    let g : M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have adjacent:=Classification.NineShellEars.face_adjacent D g (inj.ne (shinj.ne ne))
      (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [vs,vs] at adjacent
    exact paid M P T hk hm hb quad adjacent
  · intro A independent
    have no (i:I) (hi:i∈A) (j:I) (hj:j∈A) (ne:i≠j) (f:Finset (Fin M.diagram.m))
        (hf:f∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (fi:P.vertex (ix i)∈f) (fj:P.vertex (ix j)∈f) : False := by
      rw [←actual] at hf
      obtain ⟨g,real,rfl⟩:=Finset.mem_image.mp hf
      rw [←vs] at fi fj
      obtain ⟨x,gx,ex⟩:=Finset.mem_image.mp fi
      obtain ⟨y,gy,ey⟩:=Finset.mem_image.mp fj
      exact independent i hi j hj ne g real (inj ex ▸ gx) (inj ey ▸ gy)
    have paid:=DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.budget M hm hb T.full A (fun j=>P.vertex (ix j))
      (P.vertex.injective.comp ixi) (fun i _=>(Finset.mem_inter.mp (P.vertex_mem (ix i))).1) no
    have same (j:I) : DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (P.vertex (ix j))=valence k (word M P T hk s p) j := (exactDegree j).symm
    simpa only [same] using paid
  · intro j
    rw [val]
    exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _
      (mem_interiorSites.mp (originalBlock_subset M.root (inside j)))
  · intro f member i j neq fi fj one two
    have h:f.image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q:=actual ▸ Finset.mem_image_of_mem _ member
    let g:M.diagram.Face:=⟨f.image v,(Finset.mem_filter.mp h).1⟩
    have link:=Classification.NineShellEars.face_adjacent D g (inj.ne neq) (Finset.mem_image_of_mem _ fi) (Finset.mem_image_of_mem _ fj)
    rw [val] at one two
    exact Classification.Quadrilateral.no_adjacent_four M (originalBlock_subset M.root (inside i)) (originalBlock_subset M.root (inside j)) one two link

include T C in
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    ∃ (k : Fin 814),k∈eightRows ∧ ∃ (s : I) (p : ℕ),
      (original k).image (Finset.image (fun j=>DiskCovering.N30.Lower.B17.Base16.B16.TwelveModelPlacement.vertex M P hk S (move s p j)))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q ∧
      Admitted k (word M P T hk s p) := by
  obtain ⟨k,small,s,p,actual,H,_⟩:=physical_owners M P T hk S C hm hb H
  exact ⟨k,small,s,p,actual,H⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveReceivers
end
