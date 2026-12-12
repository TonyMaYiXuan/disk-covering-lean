module

public import DiskCovering.N30.Lower.B17.Base16.Geometry171
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators

def slotCode (v : ℕ) := if v<32 then v-16 else
  16+(if v=32 then 4 else if v=35 then 3 else if v=36 then 5 else v-40)
def memberSite (k v : ℕ) := (decide (16≤v ∧ v<32)) || (List.range k).any (fun i=>decide (v=shellNode i))
def triangles (w : List ℕ) := baseFaces++(List.range w.length).flatMap (fun i=>
    ((List.range (if i=4 then 0 else w[i]!)).map (soo w i))++(if i=3 ∨ i=4 then [] else [sso w i]))
def labelsOf (t : Tri) := (corners t).toFinset.image slotCode
def isPatch (w : List ℕ) (ts : List Tri) : Bool:=
    decide ((ts.map labelsOf).Nodup) && ts.all (fun t=>
      decide (t∈triangles w) && (corners t).all (memberSite w.length))

open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "Z" => points M R K hb
local notation "word₀" => digits R rev

def label (j : ℕ) := if j<16 then SixRing.Bank.outerSite M C hb rev (j:Fin 16) else R.shell (index R rev (j-16))
def vertex (v : ℕ) :=label M R (rev:=rev) hb (slotCode v)
local notation "V" => vertex M R (rev:=rev) hb

theorem owner_name (j : ℕ) : V (16+j%16)=SixRing.Bank.outerSite M C hb rev (j:Fin 16):=by
  have lt:=Nat.mod_lt j (by decide : 0<16)
  simp only [vertex,slotCode,label,ite_eq_left (by omega : 16+j%16<32),Nat.add_sub_cancel_left,ite_eq_left lt,cast_mod]

theorem shell_code (j : ℕ) : slotCode (shellNode j)=16+j:=by dsimp [slotCode,shellNode];split_ifs <;> omega

theorem shell_name (j : ℕ) : V (shellNode j)=R.shell (index R rev j):=by
  simp only [vertex,shell_code,label,ite_eq_right (by omega : ¬16+j<16),Nat.add_sub_cancel_left]

theorem label_inj : Set.InjOn (label M R (rev:=rev) hb) (Finset.range (16+R.K):Set ℕ):=by
  intro l hl r hr eq
  have bl:=Finset.mem_range.mp hl;have br:=Finset.mem_range.mp hr
  by_cases ol : l<16 <;> by_cases or' : r<16
  · simp only [label,ite_eq_left ol,ite_eq_left or',SixRing.Bank.outerSite] at eq
    have e:=(SixRing.Bank.owner_injective (a:=(((Classification.MinimumStress.original M).val).boundary.next) C.first) rev hb) ((((Classification.MinimumStress.original M).val).boundary.owner_injective) eq)
    have same:=congrArg Fin.val e
    simpa only [Fin.coe_natCast_eq_mod,Nat.mod_eq_of_lt ol,Nat.mod_eq_of_lt or'] using same
  · simp only [label,ite_eq_left ol,ite_eq_right or',SixRing.Bank.outerSite] at eq
    exact ((off_owner R _ _).symm eq).elim
  · simp only [label,ite_eq_right ol,ite_eq_left or',SixRing.Bank.outerSite] at eq
    exact (off_owner R _ _ eq).elim
  · simp only [label,ite_eq_right ol,ite_eq_right or'] at eq
    have e:=(tour R rev).injective (R.shell.injective eq)
    have same:=congrArg Fin.val e
    change (l-16)%R.K=(r-16)%R.K at same
    rw [Nat.mod_eq_of_lt (by omega : l-16<R.K),Nat.mod_eq_of_lt (by omega : r-16<R.K)] at same
    omega

theorem source_site {v : ℕ} (yes : memberSite R.K v=true) :
    slotCode v<16+R.K ∧ Z (node v)=placed M rev (V v):=by
  rcases Bool.or_eq_true_iff.mp yes with o|s
  · obtain ⟨lo,hi⟩:=of_decide_eq_true o
    let j:=v-16
    have sm : j<16:=by dsimp [j];omega
    have eq : v=16+j%16:=by rw [Nat.mod_eq_of_lt sm];dsimp [j];omega
    rw [eq,owner_name]
    refine ⟨?_,owners M R K hb j⟩
    simp only [slotCode,ite_eq_left (by omega : 16+j%16<32),Nat.add_sub_cancel_left];omega
  · obtain ⟨j,hj,eq⟩:=List.any_eq_true.mp s
    have lt:=List.mem_range.mp hj
    rw [of_decide_eq_true eq,shell_code,shell_name]
    exact ⟨by omega,shells M R K hb j lt⟩

theorem first_owner (j : Fin 4) : V (16+j.val)=sixSite (Classification.MinimumStress.original M).val P rev ⟨j.val,by omega⟩:=by
  have small : j.val<16:=by have :=j.isLt;omega
  rw [show 16+j.val=16+j.val%16 by rw [Nat.mod_eq_of_lt small],owner_name,six_site]
  apply congrArg (((Classification.MinimumStress.original M).val).boundary.owner)
  apply (finCongr hb).injective
  have start : Fin.cast hb ((((Classification.MinimumStress.original M).val).boundary.next) C.first)=Fin.cast hb C.first+1:=by
    rw [←show afterPin M C.first 1=(((Classification.MinimumStress.original M).val).boundary.next) C.first from after_step M C.first 0];simpa using pin_phase M hb C.first 1
  change Fin.cast hb (SixRing.Bank.ownerIndex (a:=(((Classification.MinimumStress.original M).val).boundary.next) C.first) rev hb (j.val:Fin 16))=
    Fin.cast hb (afterPin M C.first ((if rev then 4-1-j.val else j.val)+1))
  rw [pin_phase,SixRing.Bank.ownerIndex,Fin.cast_cast,Fin.cast_eq_self,start]
  cases rev
  · simp;abel
  · have uj : j.val≤3:=by have :=j.isLt;omega
    simp only [ite_true,show 4-1=3 by decide,Nat.cast_add,Nat.cast_one,Nat.cast_sub uj]
    ring

theorem names_at_roots : V 32=sixSite (Classification.MinimumStress.original M).val P rev 4 ∧ V 35=K.left.extra ∧ V 36=K.right.extra:=by
  have mid : V 32=P.middle:=by
    rw [show 32=shellNode 4 from rfl,shell_name,mark_index,R.at_mark]
  have p:=link_roots M R K
  have prev:=iterates R rev 3
  have next:=iterates R rev 4
  change (if rev then following R (index R rev 4)=index R rev 3 else index R rev 4=following R (index R rev 3)) at prev
  rw [mark_index] at prev next
  refine ⟨by simpa [sixSite,reversedSite,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.name] using mid,?_,?_⟩
  · rw [show 35=shellNode 3 from rfl,shell_name,p.leftSite]
    apply congrArg R.shell
    cases rev
    · apply (finRotate R.K).injective
      exact prev.symm.trans ((finRotate R.K).apply_symm_apply R.mark).symm
    · exact prev.symm
  · rw [show 36=shellNode 5 from rfl,shell_name,p.rightSite]
    apply congrArg R.shell
    cases rev
    · exact next
    · apply (finRotate R.K).injective
      exact next.trans ((finRotate R.K).apply_symm_apply R.mark).symm

def Signed (t : Tri) (face : (((Classification.MinimumStress.original M).val).Face)) := Mark (Classification.MinimumStress.original M).val rev face (V t.1) (V t.2.1) (V t.2.2)

theorem registered_fan (u : RunPort R) : fanFace R u.1 u.2∈collarSet R:=
  Finset.mem_image.mpr ⟨Sum.inl u,Finset.mem_univ _,rfl⟩
theorem registered_tip (s : Fin R.K) : tipFace R s∈collarSet R:=
  Finset.mem_image.mpr ⟨Sum.inr s,Finset.mem_univ _,rfl⟩

theorem owner_edge_registered (i : ℕ) {f : (((Classification.MinimumStress.original M).val).Face)} {y : Fin (((Classification.MinimumStress.original M).val).m)}
    (p : Mark (Classification.MinimumStress.original M).val rev f (V (16+i%16)) (V (16+(i+1)%16)) y) : f∈collarSet R:=by
  let head (j : Fin 16):=SixRing.Bank.ownerIndex (a:=(((Classification.MinimumStress.original M).val).boundary.next) C.first) rev hb j
  have congruent (j : Fin (((Classification.MinimumStress.original M).val).B)) : Fin.cast hb ((((Classification.MinimumStress.original M).val).boundary.next) j)=Fin.cast hb j+1:=by
    rw [←show path (Classification.MinimumStress.original M).val j 1=(((Classification.MinimumStress.original M).val).boundary.next) j from path_step _ j 0]
    simpa only [Nat.cast_one] using SixRing.Bank.owner_phase hb j 1
  have advance (j : Fin 16) : if rev then (((Classification.MinimumStress.original M).val).boundary.next) (head (j+1))=head j else head (j+1)=(((Classification.MinimumStress.original M).val).boundary.next) (head j):=by
    cases rev <;> apply (finCongr hb).injective <;> dsimp only [head,SixRing.Bank.ownerIndex] <;>
      change Fin.cast hb _=Fin.cast hb _ <;>
      simp only [congruent,Bool.false_eq_true,↓reduceIte,Fin.cast_cast,Fin.cast_eq_self] <;> ring
  have forward (j : Fin (((Classification.MinimumStress.original M).val).B)) (edge : ((((Classification.MinimumStress.original M).val).boundary.owner) j,(((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) j))∈directedEdges (positiveTriangle f)) :
      f∈collarSet R:=by
    obtain ⟨u,whereAt⟩:=(port_bijection R hb).surjective j
    have e:=(fan_oriented R u.1 u.2).side
    change ((((Classification.MinimumStress.original M).val).boundary.owner) (path (Classification.MinimumStress.original M).val (R.base u.1) u.2.val),(((Classification.MinimumStress.original M).val).boundary.owner) (path (Classification.MinimumStress.original M).val (R.base u.1) (u.2.val+1)))∈_ at e
    have h1 : path (Classification.MinimumStress.original M).val (R.base u.1) u.2.val=j:=whereAt
    have h2 : path (Classification.MinimumStress.original M).val (R.base u.1) (u.2.val+1)=(((Classification.MinimumStress.original M).val).boundary.next) j:=by
      rw [path_step _ (R.base u.1) u.2.val,h1]
    rw [h1,h2] at e
    exact (directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) f _ _ edge e).symm ▸ registered_fan M R u
  have dir:=p.side
  rw [owner_name,owner_name,Nat.cast_add,Nat.cast_one] at dir
  have eq:=advance (i:Fin 16)
  change (if rev then ((((Classification.MinimumStress.original M).val).boundary.owner) (head ((i:Fin 16)+1)),(((Classification.MinimumStress.original M).val).boundary.owner) (head i))
    else ((((Classification.MinimumStress.original M).val).boundary.owner) (head i),(((Classification.MinimumStress.original M).val).boundary.owner) (head ((i:Fin 16)+1))))∈_ at dir
  cases rev
  · simp only [Bool.false_eq_true,ite_false] at dir eq;rw [eq] at dir;exact forward _ dir
  · simp only [ite_true] at dir eq;rw [←eq] at dir;exact forward _ dir

include K in
theorem registered_face {t : Tri} (mem : t∈triangles word₀) : ∃e,e∈collarSet R ∧ Signed M R (rev:=rev) hb t e:=by
  rcases List.mem_append.mp mem with cap|rest
  · have o0 : V 16=sixSite (Classification.MinimumStress.original M).val P rev 0:=first_owner M R (rev:=rev) hb 0
    have o1 : V 17=sixSite (Classification.MinimumStress.original M).val P rev 1:=first_owner M R (rev:=rev) hb 1
    have o2 : V 18=sixSite (Classification.MinimumStress.original M).val P rev 2:=first_owner M R (rev:=rev) hb 2
    have o3 : V 19=sixSite (Classification.MinimumStress.original M).val P rev 3:=first_owner M R (rev:=rev) hb ⟨3,by decide⟩
    obtain ⟨m,l,r⟩:=names_at_roots M R K hb
    change t∈[(16,17,32),(17,18,32),(18,19,32),(16,32,35),(32,19,36)] at cap
    simp only [List.mem_cons,List.not_mem_nil,or_false] at cap
    rcases cap with rfl|rfl|rfl|rfl|rfl
    · have p : Signed M R (rev:=rev) hb (16,17,32) (K.faces 0):=by
        unfold Signed;dsimp only;rw [o0,o1,m];exact K.oriented 0
      exact ⟨K.faces 0,owner_edge_registered M R hb 0 p,p⟩
    · have p : Signed M R (rev:=rev) hb (17,18,32) (K.faces 1):=by
        unfold Signed;dsimp only;rw [o1,o2,m];exact K.oriented 1
      exact ⟨K.faces 1,owner_edge_registered M R hb 1 p,p⟩
    · have p : Signed M R (rev:=rev) hb (18,19,32) (K.faces 2):=by
        unfold Signed;dsimp only;rw [o2,o3,m];exact K.oriented 2
      exact ⟨K.faces 2,owner_edge_registered M R hb 2 p,p⟩
    · exact ⟨K.left.face,((link_roots M R K).leftFace).symm ▸ registered_tip M R _,by unfold Signed;dsimp only;rw [o0,m,l];exact K.left.mark⟩
    · exact ⟨K.right.face,((link_roots M R K).rightFace).symm ▸ registered_tip M R _,by unfold Signed;dsimp only;rw [m,o3,r];exact K.right.mark⟩
  obtain ⟨j,hj,row⟩:=List.mem_flatMap.mp rest
  have lt : j<R.K:=by simpa [digits] using List.mem_range.mp hj
  rcases List.mem_append.mp row with cap|sso'
  · obtain ⟨b,hb',rfl⟩:=List.mem_map.mp cap
    have lim:=List.mem_range.mp hb'
    have off : j≠4:=by intro e;simp [e] at lim
    rw [ite_eq_right off] at lim
    obtain ⟨room,l,r,_⟩:=part R rev hb j b lt lim
    let s:=index R rev j
    let u : Fin (R.count s):=⟨SixRing.Bank.walkIndex rev (R.count s) b,room⟩
    have e:=fan_oriented R s u
    refine ⟨fanFace R s u,registered_fan M R ⟨s,u⟩,?_⟩
    change Mark (Classification.MinimumStress.original M).val rev _ (V (16+(startAt word₀ j+b)%16)) (V (16+(startAt word₀ j+b+1)%16)) (V (shellNode j))
    rw [owner_name,owner_name,shell_name,Nat.cast_add (startAt word₀ j+b) 1,Nat.cast_one]
    simp only [SixRing.Bank.outerSite,l,r]
    cases rev
    · simpa only [Bool.false_eq_true,↓reduceIte,path_step,ownAt,s,u] using e
    · have flip : Mark (Classification.MinimumStress.original M).val true _ (ownAt (Classification.MinimumStress.original M).val (R.base s) (u.val+1)) (ownAt (Classification.MinimumStress.original M).val (R.base s) u.val) (R.shell s):=⟨e.side,e.third,e.cb,e.ca⟩
      simpa only [↓reduceIte,path_step,ownAt,s,u] using flip
  · by_cases imm : j=3 ∨ j=4
    · simp [imm] at sso'
    rw [ite_eq_right imm,List.mem_singleton] at sso'
    subst t
    have eq : (digits R rev).length=R.K:=by dsimp only [digits];rw [List.length_ofFn]
    have small : finishAt word₀ j<16:=Nat.mod_lt _ (by decide)
    refine ⟨witnessFace R rev j,registered_tip M R _,?_⟩
    change Mark (Classification.MinimumStress.original M).val rev _ (V (shellNode j)) (V (16+finishAt word₀ j)) (V (shellNode ((j+1)%(digits R rev).length)))
    rw [show 16+finishAt word₀ j=16+(finishAt word₀ j)%16 by rw [Nat.mod_eq_of_lt small],owner_name,shell_name,shell_name,eq,cycleIndex]
    exact sso_mark R rev hb lt

include K in
theorem signed_face {t : Tri} (mem : t∈triangles word₀) : ∃e,Signed M R (rev:=rev) hb t e:=by
  obtain ⟨e,_,p⟩:=registered_face M R K hb mem
  exact ⟨e,p⟩

theorem panel_records (ts : List Tri) (yes : isPatch word₀ ts=true) :
    ∃ls : List (((Classification.MinimumStress.original M).val).Face),ls.toFinset⊆collarSet R ∧ ls.toFinset.card=ts.length ∧ ls.length=ts.length ∧
    (ts.map (fun t=>valuation Z (triangle t))).sum=(ls.map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum:=by
  let F₀:=label M R (rev:=rev) hb
  obtain ⟨no,valid⟩:=Bool.and_eq_true_iff.mp yes
  have nodup:=(of_decide_eq_true no : (ts.map labelsOf).Nodup)
  have members {t : Tri} (hit : t∈ts) :=Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid t hit)
  have known {t : Tri} (hit : t∈ts) (v : ℕ) (mem : v∈corners t) : memberSite R.K v=true:=
    by simpa only [digits,List.length_ofFn] using List.all_eq_true.mp (members hit).2 v mem
  have within {t : Tri} (hit : t∈ts) {i : ℕ} (mem : i∈labelsOf t) : i∈Finset.range (16+R.K):=by
    obtain ⟨v,seen,rfl⟩:=Finset.mem_image.mp mem
    exact Finset.mem_range.mpr (source_site M R K hb (known hit v (List.mem_toFinset.mp seen))).1
  have source (t : Tri) (hit : t∈ts) : ∃e : (((Classification.MinimumStress.original M).val).Face),e∈collarSet R ∧ e.val=(labelsOf t).image F₀ ∧
      valuation Z (triangle t)=8*B15.PositiveCells.OriginalRows.originalArea M e:=by
    obtain ⟨e,inside,H⟩:=registered_face M R K hb (of_decide_eq_true (members hit).1)
    refine ⟨e,inside,?_,?_⟩
    · rw [named M H]
      simp only [labelsOf,corners,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,vertex,F₀]
      ext;simp
    · have pos:=source_area M H
      rw [show valuation Z (triangle t)=4*orient (Z (node t.1)) (Z (node t.2.1)) (Z (node t.2.2)) from triangle_value Z _ _ _,
        (source_site M R K hb (known hit _ (by simp [corners] : t.1∈corners t))).2,
        (source_site M R K hb (known hit _ (by simp [corners] : t.2.1∈corners t))).2,
        (source_site M R K hb (known hit _ (by simp [corners] : t.2.2∈corners t))).2]
      linarith only [pos]
  have provide (j : Fin ts.length):=source (ts.get j) (ts.get_mem j)
  choose actual inside tags amount using provide
  have inj : Function.Injective actual:=by
    intro j k eq
    have pic:=congrArg Subtype.val eq
    rw [tags j,tags k] at pic
    have one (j k : Fin ts.length) (sub : (labelsOf (ts.get j)).image F₀⊆(labelsOf (ts.get k)).image F₀) :
        labelsOf (ts.get j)⊆labelsOf (ts.get k):=by
      intro i hi
      obtain ⟨v,hv,match'⟩:=Finset.mem_image.mp (sub (Finset.mem_image_of_mem _ hi))
      have same:=label_inj M R (rev:=rev) hb (within (ts.get_mem k) hv) (within (ts.get_mem j) hi) match'
      exact same ▸ hv
    have same:=Finset.Subset.antisymm (one j k pic.le) (one k j pic.ge)
    let j' : Fin (ts.map labelsOf).length:=j.cast (List.length_map _).symm
    let k' : Fin (ts.map labelsOf).length:=k.cast (List.length_map _).symm
    have read : (ts.map labelsOf).get j'=(ts.map labelsOf).get k':=by
      simpa [j',k',List.get_eq_getElem] using same
    exact Fin.ext (congrArg Fin.val (nodup.injective_get read) : j'.val=k'.val)
  let faces:=List.ofFn actual
  have card : faces.toFinset.card=ts.length:=by
    have eq : faces.toFinset=Finset.univ.image actual:=by ext f;simp [faces,List.mem_ofFn]
    rw [eq,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have tally : (ts.map (fun q=>valuation Z (triangle q))).sum=(faces.map (fun e=>8*B15.PositiveCells.OriginalRows.originalArea M e)).sum:=by
    rw [←List.ofFn_getElem_eq_map ts (fun q=>valuation Z (triangle q)),List.sum_ofFn]
    change (∑j : Fin ts.length,valuation Z (triangle (ts.get j)))=_
    simp only [amount,faces,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  refine ⟨faces,?_,card,List.length_ofFn,tally⟩
  intro e he
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp (List.mem_toFinset.mp he)
  exact inside j

theorem priced_patch (hn : M.diagram.m=30) (ts : List Tri) (yes : isPatch word₀ ts=true) :
    Fits Z (optimalRadius M.count) (cut ts):=by
  obtain ⟨faces,_,card,sz,tally⟩:=panel_records M R K hb ts yes
  exact (residual_on M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (interiorPoints M R K) hn
    ts faces card (card.trans sz.symm) tally).1

def OriginalPanels (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃H : FullReadings M C h,(∀(dir : Bool) (i : Fin 1322),digits H.rim dir≠key i) ∧
    ∀dir : Bool,∃(K : SixPacket M H.packet false dir) (hb : (((Classification.MinimumStress.original M).val).B)=16),RootLinks M H.rim K ∧
      MirrorEdges M K.left ∧ MirrorEdges M K.right ∧ ∀ts : List Tri,isPatch (digits H.rim dir) ts=true →
        Fits (points M H.rim K hb) (optimalRadius M.count) (cut ts)

theorem original_panels (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    OriginalPanels M w:=by
  intro C h two
  obtain ⟨H,words,source⟩:=mirrored_words M hn hB S A C h two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  refine ⟨H,words,?_⟩
  intro dir
  obtain ⟨K,links,l,r⟩:=source dir
  exact ⟨K,hb,links,l,r,priced_patch M H.rim K hb hn⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.BoundaryFacePrices Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open Energy.Graph.IntegerGram
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

theorem startPayment (hg : (((original M).val).B)=16) (rev : Bool)
    (core : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.RootRows M P T.full Z (originalChart M P T Z hg rev)) :
    Payment M (originalChart M P T Z hg rev) start := by
  constructor
  · intro v h
    simp only [start,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at h
    rcases h with pins|rfl|rfl|witness
    · obtain ⟨p,h,rfl⟩:=List.mem_map.mp pins
      exact weakPins M hg _ _ _ p h
    · rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.firstValue]
      exact mul_le_mul_of_nonneg_left core.first (by norm_num)
    · rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.secondValue]
      exact mul_le_mul_of_nonneg_left core.second (by norm_num)
    · exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rod_le core.root witness
  · intro f h
    simp only [start,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · linarith only [core.amounts.cap,LongCells.SixPlain.nonneg M (originalFace M (face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z)))]
    · linarith only [core.amounts.root,LongCells.SixPlain.nonneg M (originalFace M (atom M P T.full Z.root Z.seam))]
  · intro f h
    simp only [start,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨_,core.amounts.cap⟩
    · exact ⟨_,core.amounts.root⟩

theorem growPayment (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) (base : Terms)
    (paid : Payment M (originalChart M P T Z hg gauge.reflected) base) :
    Payment M (originalChart M P T Z hg gauge.reflected) (prefixFrom base (width M P T.full Z.root-1)) := by
  let rev:=gauge.reflected
  let d:=width M P T.full Z.root-1
  let z:=originalChart M P T Z hg rev
  let last : Fin P.size:=⟨P.size-1,by have:=P.size_ge_three;omega⟩
  let first : Fin P.size:=0
  have size:=T.sizes
  have lastVal : last.val=P.size-1:=rfl
  have firstVal : first.val=0:=Fin.val_zero P.size
  have lastTurn : last.val+1=P.size:=by omega
  have wrap : (nextSlot P last).val=0 := by
    change (last.val+1%P.size)%P.size=0
    rw [show 1%P.size=1 from Nat.mod_eq_of_lt (by have:=P.size_ge_three;omega),lastTurn,Nat.mod_self]
  have step : (nextSlot P first).val=1 := by
    change (first.val+1%P.size)%P.size=1
    rw [show 1%P.size=1 from Nat.mod_eq_of_lt (by have:=P.size_ge_three;omega),firstVal,Nat.zero_add,Nat.mod_eq_of_lt (by omega)]
  have rootAddress : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (last.val+1)=Z.root := by
    rw [lastTurn];cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver]
  have before:=rimAt M P T Z hb hg R rev last 0 (by rw [rootAddress,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.rootOwner M P T.full Z hb few rev gauge.leftEmpty];rfl)
  have after:=rimAt M P T Z hb hg R rev first (2+d) (by
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.sourceOwner M P T.full Z hb few rev gauge.leftEmpty 0 (Nat.zero_le _)
    simpa only [firstVal,List.take_zero,List.sum_nil,add_zero] using h.symm)
  apply append M
  · apply append M
    · apply append M paid
      by_cases extra : d=1
      · dsimp only [d] at extra
        obtain ⟨j,_,bill⟩:=rootExtra M P T Z hb hg few R gauge extra
        simpa only [ite_eq_left extra] using sooPayment M bill
      · dsimp only [d] at extra
        simpa only [ite_eq_right extra] using empty M z
    · have subs : shell P.size last.val=35 := by
        simp [shell,show last.val≠0 by omega,show last.val≠1 by omega,lastTurn]
      have wit : witnessSlot P.size last.val=37:=by simp [witnessSlot,show last.val≠0 by omega,lastTurn]
      have round : shell P.size (nextSlot P last).val=33:=by simp [shell,wrap]
      simpa only [wit,subs,round,show DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.wrapOwner 0=16 by decide] using ssoPayment M before
  · have addr : shell P.size first.val=33 := by simp [shell,firstVal]
    have next : shell P.size (nextSlot P first).val=36:=by simp [shell,step]
    have wit : witnessSlot P.size first.val=38:=by simp [witnessSlot,firstVal]
    simpa only [wit,addr,next] using ssoPayment M after

theorem prefixPayment {w : Leg ((original M).val)→ℝ} (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (fixed : originalRuns M w=∅) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) :
    Payment M (originalChart M P T Z hg gauge.reflected) («prefix» (width M P T.full Z.root-1)) := by
  exact growPayment M P T Z hb hg few R gauge start (startPayment M P T Z hg gauge.reflected
    (rootRows M P T Z hg S A fixed few gauge.reflected))

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
