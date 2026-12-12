module

public import DiskCovering.N29.Lower.B17.K10.Zero.FinalNamed
public import DiskCovering.Exact.Certificate.FiniteBitset
public import DiskCovering.N29.Lower.B17.OrbitBridge
meta import DiskCovering.N29.Lower.B17.K10.Zero.FinalNamed
meta import DiskCovering.Exact.Certificate.FiniteBitset
meta import DiskCovering.N29.Lower.B17.OrbitBridge

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk
open Geometry.Basic (length)
open Central.Classification.SeventeenCentral DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.ChordWalk

/-- A bit represents one of the 29 real centers. Every stored row has one actual common contact. -/
def bit (i:Nat):Nat:=(1:Nat)<<<i
private theorem bit_eq (i:Nat):bit i=2^i:=by simp [bit,Nat.shiftLeft_eq]

def faceBits (f:Finset (Fin 29)):=Exact.Certificate.FiniteBitset.foldUnion f (fun i=>bit i.val)
def pair (i:Nat):Nat:=bit (i%17) ||| bit ((i%17+1)%17)
def anchors:= (List.finRange 17).map (fun i=>pair i.val)
def outer (j:Fin 27):Fin 39:=⟨j.val,by have h:=j.isLt;omega⟩
def inner (j:Fin 12):Fin 39:=⟨27+j.val,by have h:=j.isLt;omega⟩
def coreWord (k:Fin 471):Central.Classification.SeventeenCentral.SourceRods.Word:=⟨k,false,0,#[]⟩
def central (k:Fin 471):=(List.finRange 12).map (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row (coreWord k) (inner j)))
/-- Look up the twelve fixed central face masks once per central disk. -/
def coreMasks:Array (List Nat):=Array.ofFn central
attribute [irreducible] coreMasks
/-- Flat array mirror of `coreMasks` passed to `NativeKernel.Orbit`. -/
def coreMasksArr:Array (Array Nat):=Array.ofFn (fun k:Fin 471=>(central k).toArray)
attribute [irreducible] coreMasksArr
private theorem loaded (k:Fin 471):coreMasks.getD k.val []=central k:=by simp [coreMasks,Array.getD_eq_getD_getElem?,k.isLt]
private theorem loadedArr (k:Fin 471):coreMasksArr.getD k.val #[]=(central k).toArray:=by
  simp [coreMasksArr,Array.getD_eq_getD_getElem?,k.isLt]
private theorem same_core (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Fin 12):Central.Classification.SeventeenCentral.SourceRods.row (coreWord w.shape) (inner j)=Central.Classification.SeventeenCentral.SourceRods.row w (inner j):=by
  have a:¬(inner j).val<17:=by dsimp [inner];omega
  have b:¬(inner j).val<27:=by dsimp [inner];omega
  simp only [Central.Classification.SeventeenCentral.SourceRods.row,ite_eq_right a,ite_eq_right b,coreWord]

private theorem bit29_site (k:Nat):
    Lower.NativeKernel.Orbit.bit29 (Central.Classification.SeventeenCentral.SourceRods.site k).val=Lower.NativeKernel.Orbit.bit29 k:=by
  simp [Central.Classification.SeventeenCentral.SourceRods.site,Lower.NativeKernel.Orbit.bit29]

private theorem bit29_shellAt (s:Nat):
    Lower.NativeKernel.Orbit.bit29 (Central.Classification.SeventeenCentral.SourceRods.shellAt s).val=Lower.NativeKernel.Orbit.bit29 (17+s%10):=
  bit29_site _

private theorem bit29_ownerAtCut (c:Int):
    Lower.NativeKernel.Orbit.bit29 (Central.Classification.SeventeenCentral.SourceRods.ownerAtCut c).val=Lower.NativeKernel.Orbit.bit29 (c%17).toNat:=
  bit29_site _

private theorem turnAt_eq_aux (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Nat):
    (Central.Classification.SeventeenCentral.SourceRods.turnAt w j).getD 0=Lower.NativeKernel.Orbit.turnAtAux w.cuts j 0:=
  (Lower.B17.OrbitBridge.turnAt_eq w.cuts j).symm

private theorem outer_faceBits_eq (w:Central.Classification.SeventeenCentral.SourceRods.Word) (j:Fin 27):
    faceBits (Central.Classification.SeventeenCentral.SourceRods.row w (outer j))=Lower.NativeKernel.Orbit.outerMask w.single w.ear.val w.cuts j.val:=by
  unfold faceBits Central.Classification.SeventeenCentral.SourceRods.row Lower.NativeKernel.Orbit.outerMask
  have hj27:j.val<27:=j.isLt
  simp only [outer,hj27,↓reduceIte]
  by_cases hj17:j.val<17
  · simp only [hj17,↓reduceIte]
    by_cases hs:w.single=true <;> by_cases h0:j.val=0 <;> by_cases h1:j.val=1 <;>
      simp [hs,h0,h1,Lower.B17.OrbitBridge.faceBits_triple,bit,bit29_site,bit29_shellAt,turnAt_eq_aux]
  · simp only [hj17,↓reduceIte]
    change Exact.Certificate.FiniteBitset.foldUnion _ (fun i:Fin 29=>(1:Nat)<<<i.val)=_
    rw [Lower.B17.OrbitBridge.faceBits_triple,bit29_shellAt,bit29_shellAt,bit29_ownerAtCut]
    by_cases hs:w.single=true <;> simp [hs,Central.Classification.SeventeenCentral.SourceRods.read,Array.getD_eq_getD_getElem?]

/-- Native-backed 39-element face mask array for `w`. -/
def faceRowsArr (w:Central.Classification.SeventeenCentral.SourceRods.Word):Array Nat:=
  Lower.NativeKernel.Orbit.faceRowsArr w.single w.ear.val w.cuts (coreMasksArr.getD w.shape.val #[])

theorem faceRowsArr_toList (w:Central.Classification.SeventeenCentral.SourceRods.Word):
    (faceRowsArr w).toList=(List.finRange 39).map (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w j)):=by
  have split:(List.finRange 39)=(List.finRange 27).map outer++(List.finRange 12).map inner:=by decide
  rw [split,List.map_append,List.map_map,List.map_map]
  have h12:(List.finRange 12).map (Function.comp (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w j)) inner)=central w.shape:=by
    simp only [central,Function.comp_def,same_core w]
  have h27:(List.finRange 27).map (Function.comp (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w j)) outer)=
      (List.finRange 27).map (fun j=>Lower.NativeKernel.Orbit.outerMask w.single w.ear.val w.cuts j.val):=by
    apply List.map_congr_left;intro j _;exact outer_faceBits_eq w j
  rw [h12,h27]
  unfold faceRowsArr Lower.NativeKernel.Orbit.faceRowsArr
  rw [Array.toList_ofFn,loadedArr]
  apply List.ext_getElem
  · simp [central]
  · intro k hk1 _
    rw [List.getElem_ofFn,List.getElem_append]
    by_cases hk27:k<27
    · simp [hk27]
    · have hk39:k<39:=by simpa using hk1
      have hksub:k-27<12:=by omega
      have hkmem:(central w.shape).toArray.size=12:=by simp [central]
      simp [hk27,Array.getD,hksub,hkmem]

/-- The 27 annular contacts and the twelve previously computed disk contacts in the original row order. -/
@[noinline] def faceRows (w:Central.Classification.SeventeenCentral.SourceRods.Word):List Nat:=(faceRowsArr w).toList

theorem faceRows_eq (w:Central.Classification.SeventeenCentral.SourceRods.Word):
    faceRows w=(List.finRange 39).map (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w j)):=
  faceRowsArr_toList w

/-- Native-backed 56-element anchor+face mask array matching `lines w`. -/
def linesArr (w:Central.Classification.SeventeenCentral.SourceRods.Word):Array Nat:=
  Lower.NativeKernel.Orbit.linesArr w.single w.ear.val w.cuts (coreMasksArr.getD w.shape.val #[])

def lines (w:Central.Classification.SeventeenCentral.SourceRods.Word):=anchors++((List.finRange 27).map (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w (outer j))))++coreMasks.getD w.shape.val []

def grow (rows:List Nat) (front:Nat):Nat:=
  rows.foldr (fun r out=>if r&&&front=0 then out else r|||out) front

/-- All elementary span limits used in a named recipe remain small machine integers. -/
def caps:Array Bool:=Array.ofFn (fun i:Fin (17*9)=>admissible (i.val/9) (i.val%9))
attribute [irreducible] caps
def allowed (h k:Nat):=if h<17 ∧ k<9 then caps.getD (9*h+k) false else admissible h k
private theorem cache_ok:∀ h:Fin 17,∀ k:Fin 9,caps.getD (9*h.val+k.val) false=admissible h.val k.val:=by native_decide
private theorem allowed_eq (h k:Nat):allowed h k=admissible h k:=by
  unfold allowed;split
  next small=>exact cache_ok ⟨h,small.1⟩ ⟨k,small.2⟩
  next=>rfl

def step (rows:List Nat) (u h k:Nat):Bool:=
  if k=2 then decide (h=1) else
    let one:=grow rows (pair u)
    let visited:=if k=4 then one else if k=6 then grow rows one else if k=8 then grow rows (grow rows one) else 0
    allowed h k && decide (visited &&& pair (u+h)≠0)

def walk (rows:List Nat):List (Nat×Nat)→Nat→Bool
  | [],_=>true
  | (h,k)::xs,u=>step rows u h k && walk rows xs (u+h)

def plans:=B17Unit22.ChordData.seeds.map (fun v=>((v,auditSeed v),(v.reverse,auditSeed v.reverse)))
attribute [irreducible] plans

private theorem pair_eq_pairMask (i:Nat):pair i=Lower.NativeKernel.Orbit.pairMask i:=rfl

private theorem linesArr_toList (w:Central.Classification.SeventeenCentral.SourceRods.Word):(linesArr w).toList=lines w:=by
  unfold linesArr Lower.NativeKernel.Orbit.linesArr lines
  rw [Array.toList_ofFn,loadedArr]
  have houter:(List.finRange 27).map (fun j=>faceBits (Central.Classification.SeventeenCentral.SourceRods.row w (outer j)))=
      (List.finRange 27).map (fun j=>Lower.NativeKernel.Orbit.outerMask w.single w.ear.val w.cuts j.val):=by
    apply List.map_congr_left;intro j _;exact outer_faceBits_eq w j
  rw [houter,loaded]
  apply List.ext_getElem
  · simp [anchors,central]
  · intro k hk1 _
    rw [List.getElem_ofFn,List.getElem_append]
    by_cases hk44:k<44
    · have hlen44:k<(anchors++(List.finRange 27).map (fun j=>Lower.NativeKernel.Orbit.outerMask w.single w.ear.val w.cuts j.val)).length:=by
        simp [anchors,hk44]
      rw [dite_eq_left hlen44,List.getElem_append]
      by_cases hk17:k<17
      · unfold anchors Lower.NativeKernel.Orbit.anchorMasks
        simp [hk17,Array.getD,pair_eq_pairMask]
      · simp [hk17,hk44,anchors]
    · have hk56:k<56:=by simpa using hk1
      have hk17:¬k<17:=by omega
      have hksub:k-44<12:=by omega
      have hkmem:(central w.shape).toArray.size=12:=by simp [central]
      simp [hk17,hk44,anchors,Array.getD,hksub,hkmem]

private theorem walkSpec_eq_walk (rows:List Nat) (xs:List (Nat×Nat)) (u:Nat):
    Lower.B17.OrbitBridge.walkSpec admissible rows xs u=walk rows xs u:=by
  induction xs generalizing u with
  | nil=>rfl
  | cons hd tl ih=>
    rcases hd with ⟨h,k⟩
    unfold Lower.B17.OrbitBridge.walkSpec walk
    rw [ih (u+h)]
    congr 1
    unfold Lower.B17.OrbitBridge.stepSpec step
    simp only [allowed_eq]
    rfl

def test (w:Central.Classification.SeventeenCentral.SourceRods.Word) (tag:Nat):Bool:=
  Lower.NativeKernel.Orbit.shortWalkTest coreMasksArr caps plans w.shape.val w.single w.ear.val w.cuts tag

private theorem sound_core (w:Central.Classification.SeventeenCentral.SourceRods.Word) (tag:Nat) (s:test w tag=true):
    ∃ v,B17Unit22.ChordData.seeds[tag/34]?=some v ∧
      let seq:=if tag%2=0 then v else v.reverse
      auditSeed seq=true ∧ walk (lines w) seq ((tag/2)%17)=true:=by
  unfold test Lower.NativeKernel.Orbit.shortWalkTest plans at s
  rw [Array.getElem?_map] at s
  cases h:B17Unit22.ChordData.seeds[tag/34]? with
  | none=>simp [h] at s
  | some v=>
    rw [h,Option.map_some] at s
    dsimp only at s
    refine ⟨v,rfl,?_⟩
    by_cases parity:tag%2=0
    · simp only [parity,↓reduceIte] at s ⊢
      by_cases haud:auditSeed v=true
      · simp only [haud] at s
        have hwalk:=Lower.B17.OrbitBridge.walkArr_sound caps admissible
          (fun a b ha hb=>cache_ok ⟨a,ha⟩ ⟨b,hb⟩) (linesArr w) v ((tag/2)%17) s
        rw [linesArr_toList,walkSpec_eq_walk] at hwalk
        exact ⟨haud,hwalk⟩
      · simp [haud] at s
    · have hbeq:(tag%2==0)=false:=beq_false_of_ne parity
      simp only [parity,hbeq,↓reduceIte] at s ⊢
      by_cases haud:auditSeed v.reverse=true
      · simp only [haud] at s
        have hwalk:=Lower.B17.OrbitBridge.walkArr_sound caps admissible
          (fun a b ha hb=>cache_ok ⟨a,ha⟩ ⟨b,hb⟩) (linesArr w) v.reverse ((tag/2)%17) s
        rw [linesArr_toList,walkSpec_eq_walk] at hwalk
        exact ⟨haud,hwalk⟩
      · simp [haud] at s

private theorem bit_some (a b:Nat) (non:a&&&b≠0):∃i,a.testBit i=true ∧ b.testBit i=true:=by
  obtain ⟨i,hit⟩:=Nat.exists_testBit_of_ne_zero non
  exact ⟨i,Bool.and_eq_true_iff.mp (by simpa only [Nat.testBit_and] using hit)⟩

private theorem listed (f:Finset (Fin 29)) (i:Nat) (hit:(faceBits f).testBit i=true):∃v∈f,v.val=i:=by
  obtain ⟨v,member,flag⟩:= (Exact.Certificate.FiniteBitset.mem_foldUnion f (fun x=>bit x.val) i).mp hit
  refine ⟨v,member,?_⟩
  exact of_decide_eq_true (by simpa only [Exact.Certificate.FiniteBitset.mem,bit_eq,Nat.testBit_two_pow] using flag)

theorem face_bit (f:Finset (Fin 29)) (u:Fin 29):(faceBits f).testBit u.val=decide (u∈f):=by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨v,mem,id⟩:=listed f u.val h
    exact (show v=u from Fin.ext id) ▸ mem
  · intro h
    change Exact.Certificate.FiniteBitset.mem (Exact.Certificate.FiniteBitset.foldUnion f (fun i=>bit i.val)) u.val=true
    apply (Exact.Certificate.FiniteBitset.mem_foldUnion f (fun i=>bit i.val) u.val).mpr
    exact ⟨u,h,by simp [Exact.Certificate.FiniteBitset.mem,bit_eq]⟩

private theorem bit_pair (j i:Nat) (hit:(pair j).testBit i=true):i=j%17 ∨ i=(j%17+1)%17:=by
  simp only [pair,bit_eq,Nat.testBit_or,Nat.testBit_two_pow] at hit
  rcases Bool.or_eq_true_iff.mp hit with l|r
  · exact Or.inl (of_decide_eq_true l).symm
  · exact Or.inr (of_decide_eq_true r).symm

private theorem anchor {j i:Nat} (hit:(pair j).testBit i=true):
    (j%17,17+i)∈Central.Classification.SeventeenCentral.SourceRods.anchors:=by
  apply Finset.mem_biUnion.mpr
  refine ⟨j%17,Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),?_⟩
  rcases bit_pair _ _ hit with rfl|rfl <;> simp

private theorem shared (w:Central.Classification.SeventeenCentral.SourceRods.Word) (r:Nat) (included:r∈lines w):
    ∃ v,∀ i,r.testBit i=true → (v,17+i)∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w):=by
  have face (j:Fin 39):∃v,∀i,(faceBits (Central.Classification.SeventeenCentral.SourceRods.row w j)).testBit i=true → (v,17+i)∈Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w):=by
    refine ⟨46+j.val,?_⟩;intro i found
    obtain ⟨u,mem,rfl⟩:=listed _ i found
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨u,mem,rfl⟩⟩)
  unfold lines at included
  rcases List.mem_append.mp included with ends|deep
  · rcases List.mem_append.mp ends with top|rim
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp top
      exact ⟨j.val%17,fun _ h=>Finset.mem_union_left _ (anchor h)⟩
    · obtain ⟨j,_,rfl⟩:=List.mem_map.mp rim;exact face (outer j)
  · rw [loaded] at deep;obtain ⟨j,_,rfl⟩:=List.mem_map.mp deep
    rw [same_core];exact face (inner j)

private theorem grown (rs:List Nat) (front:Nat) (i:Nat) (h:(grow rs front).testBit i=true):
    front.testBit i=true ∨ ∃ r∈rs,r.testBit i=true ∧ ∃ v,r.testBit v=true ∧ front.testBit v=true:=by
  induction rs with
  | nil=>exact Or.inl h
  | cons r rs ih=>
    change (if r&&&front=0 then grow rs front else r|||grow rs front).testBit i=true at h
    have old (h:(grow rs front).testBit i=true): front.testBit i=true ∨ ∃ q∈r::rs,q.testBit i=true ∧ ∃ v,q.testBit v=true ∧ front.testBit v=true:=by
      rcases ih h with b|⟨q,mem,rest⟩
      · exact Or.inl b
      · exact Or.inr ⟨q,List.mem_cons_of_mem _ mem,rest⟩
    split at h
    next=>exact old h
    next non=>
      rw [Nat.testBit_or] at h
      rcases Bool.or_eq_true_iff.mp h with new|prior
      · exact Or.inr ⟨r,List.mem_cons_self,new,bit_some _ _ non⟩
      · exact old prior

private theorem stays {g:Rods} {u t v:Nat} (old:v∈reach g u t):v∈reach g u (t+1):=
  Finset.mem_union_left _ (Finset.mem_union_left _ old)
private theorem forward {g:Rods} {u t x y:Nat} (edge:(x,y)∈g) (seen:x∈reach g u t):y∈reach g u (t+1):=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨edge,seen⟩,rfl⟩))
private theorem backward {g:Rods} {u t x y:Nat} (edge:(x,y)∈g) (seen:y∈reach g u t):x∈reach g u (t+1):=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨edge,seen⟩,rfl⟩)

private def reached (w:Central.Classification.SeventeenCentral.SourceRods.Word) (u t m:Nat):Prop:=
  ∀ i,m.testBit i=true → 17+i∈reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) (u%17) t
private theorem start (w:Central.Classification.SeventeenCentral.SourceRods.Word) (u:Nat):reached w u 1 (pair u):=by
  intro i h
  exact forward (t:=0) (Finset.mem_union_left _ (anchor h)) (Finset.mem_singleton_self _)
private theorem advance {w:Central.Classification.SeventeenCentral.SourceRods.Word} {u t m:Nat} (prev:reached w u t m):
    reached w u (t+2) (grow (lines w) m):=by
  intro i h
  rcases grown _ _ _ h with old|⟨r,mem,out,j,left,right⟩
  · exact stays (stays (prev i old))
  · obtain ⟨a,connected⟩:=shared w r mem
    exact forward (connected i out) (backward (connected j left) (prev j right))
private theorem finish {w:Central.Classification.SeventeenCentral.SourceRods.Word} {u t m:Nat} (prev:reached w u t m) (v:Nat)
    (meet:m&&&pair v≠0):(v%17)∈reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) (u%17) (t+1):=by
  obtain ⟨i,a,b⟩:=bit_some _ _ meet
  exact backward (Finset.mem_union_left _ (anchor b)) (prev i a)

private theorem step_old (w:Central.Classification.SeventeenCentral.SourceRods.Word) {u h k:Nat} (s:step (lines w) u h k=true):
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.legal (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) u h k=true:=by
  by_cases two:k=2
  · simpa [step,Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.legal,two] using s
  let rs:=lines w
  let a:=grow rs (pair u)
  have first:=advance (start w u)
  by_cases four:k=4
  · subst k
    have ck:admissible h 4=true ∧ a&&&pair (u+h)≠0:=by simpa [step,rs,a,allowed_eq] using s
    have pay:(u+h)%17∈reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) (u%17) 4:=finish first (u+h) ck.2
    simp [Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.legal,ck.1,pay]
  by_cases six:k=6
  · subst k
    have ck:admissible h 6=true ∧ grow rs a&&&pair (u+h)≠0:=by simpa [step,rs,a,allowed_eq] using s
    have pay:=finish (advance first) (u+h) ck.2
    simpa [Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.legal,ck.1] using (show (u+h)%17∈reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) (u%17) 6 from pay)
  by_cases eight:k=8
  · subst k
    have ck:admissible h 8=true ∧ grow rs (grow rs a)&&&pair (u+h)≠0:=by simpa [step,rs,a,allowed_eq] using s
    have pay:=finish (advance (advance first)) (u+h) ck.2
    simpa [Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.legal,ck.1] using (show (u+h)%17∈reach (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) (u%17) 8 from pay)
  simp [step,two,four,six,eight] at s

private theorem walk_old (w:Central.Classification.SeventeenCentral.SourceRods.Word) (xs:List (Nat×Nat)) (u:Nat) (s:walk (lines w) xs u=true):
    Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.walk (Central.Classification.SeventeenCentral.SourceRods.rods (Central.Classification.SeventeenCentral.SourceRods.row w)) xs u=true:=by
  induction xs generalizing u with
  | nil=>rfl
  | cons hd tl ih=>obtain ⟨h,k⟩:=hd;obtain ⟨now,rest⟩:=Bool.and_eq_true_iff.mp s;exact Bool.and_eq_true_iff.mpr ⟨step_old w now,ih _ rest⟩

theorem sound {w:Central.Classification.SeventeenCentral.SourceRods.Word} (tag:Nat) (s:test w tag=true):DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.named w=true:=by
  apply Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.sound tag
  obtain ⟨v,row,haud,hwalk⟩:=sound_core w tag s
  let seq:=if tag%2=0 then v else v.reverse
  simpa only [Zero.Classification.SeventeenTen.FanLength.ZeroSource.FinalGates.FastNamed.test,row,seq] using Bool.and_eq_true_iff.mpr ⟨haud,walk_old w seq _ hwalk⟩
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.FanLength.SingleOrbits.ShortWalk
