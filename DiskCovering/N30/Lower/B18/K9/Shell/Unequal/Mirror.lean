module

public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Exit
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Exit
meta import DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusMotion

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal.Reverse
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length sqNorm)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B17.Whole.Nine.NineAnnulus.Prices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile
open scoped BigOperators Fin.NatCast

def turn (i : Fin 9) : Fin 9 := 2-i
def ring (k : Input) : Input :=
  let i:=Fin.ofNat 9 (k.mark-1)
  ⟨List.ofFn (width k ∘ turn),if k.mark=0 then 0 else (turn i).val+1,
    if k.mark=0 then 0 else width k i-2-k.offset⟩
def resultRows (k : Input) := sourceFor 2 4 (cut k) (width k)
def firstOwner (k : Input) : Fin 18 := («prefix» (width (ring k)) 3 : Nat)
def firstPin (k : Input) := firstOwner k-1
def moved (s : Fin 18) (v : Nat) :=
  if v<18 then (shift (s-1) true (Fin.ofNat 18 v)).val
  else if v<36 then own (s-Fin.ofNat 18 (v-18)).val
  else if v<45 then rim (turn (Fin.ofNat 9 (v-36)))
  else if v=46 then 47 else if v=47 then 46 else v

def vertex (k : Input) := moved (firstOwner k)

def placement (k : Input) :=
  let old:=(resultRows (ring k)).map List.toFinset
  ((physicalRows k).map fun f=>old.idxOf ((f.map (vertex k)).toFinset)).toArray
def image (k : Input) (v : Nat) := if v<48 then vertex k v else 48+(placement k).getD (v-48) 40

def fits (k : Input) :=
  let rows:=physicalRows k
  let target:=(resultRows (ring k)).toArray
  let placed:=placement k
  decide (rows.length=40) && (List.range rows.length).all (fun i=>
    let j:=placed.getD i 40
    decide (j<target.size) && ((rows[i]?).getD []).all (fun v=>
      decide (18≤v ∧ v<48 ∧ vertex k v∈target.getD j [])))

private theorem fits_all : ∀a b : Fin 5,(members a b).all fits=true := by native_decide

private theorem turns (i : Fin 9) : turn (turn i)=i := by unfold turn;abel
private theorem atDigit (k : Input) (i : Fin 9) : width (ring k) i=width k (turn i) := by
  simp only [width,ring,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
    dite_eq_left i.isLt,Option.getD_some,Function.comp_apply,Fin.eta]

private theorem name (i : Fin 9) : Fin.ofNat 9 ((i.val+1)-1)=i := by
  apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

private theorem ring_twice (k : Input) (size : k.digits.length=9) (large : k.mark≤9)
    (empty : k.mark=0 → k.offset=0) (fit : k.mark≠0 → k.offset+2≤k.digits.getD (k.mark-1) 0) :
    ring (ring k)=k := by
  have ds : (ring (ring k)).digits=k.digits:=by
    apply List.ext_getElem
    · simp [ring,size]
    · intro j left right
      have lim : j<9:=by simpa [size] using right
      have h:=(atDigit (ring k) ⟨j,lim⟩).trans ((atDigit k _).trans (congrArg (width k) (turns _)))
      simpa [width,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem left,List.getElem?_eq_getElem right] using h
  have sameFields {u v : Input} (a : u.digits=v.digits) (b : u.mark=v.mark) (c : u.offset=v.offset) :
      u=v:=by cases u;cases v;simp_all
  apply sameFields ds
  · by_cases hm : k.mark=0
    · simp [ring,hm]
    · let i:=Fin.ofNat 9 (k.mark-1)
      have iv : i.val=k.mark-1:=Nat.mod_eq_of_lt (by omega)
      have marked : (ring k).mark=(turn i).val+1:=by simp [ring,i,hm]
      have live : (ring k).mark≠0:=by rw [marked];omega
      change (if (ring k).mark=0 then 0 else (turn (Fin.ofNat 9 ((ring k).mark-1))).val+1)=k.mark
      rw [ite_eq_right live,marked,name,turns,iv];omega
  · by_cases hm : k.mark=0
    · simp [ring,hm,empty hm]
    · let i:=Fin.ofNat 9 (k.mark-1)
      have iv : i.val=k.mark-1:=Nat.mod_eq_of_lt (by omega)
      have marked : (ring k).mark=(turn i).val+1:=by simp [ring,i,hm]
      have pos : (ring k).mark≠0:=by rw [marked];omega
      have off : (ring k).offset=width k i-2-k.offset:=by simp [ring,i,hm]
      change (if (ring k).mark=0 then 0 else width (ring k) (Fin.ofNat 9 ((ring k).mark-1))-2-(ring k).offset)=k.offset
      rw [ite_eq_right pos,marked,name,atDigit,turns,off]
      have enough:=fit hm
      simp only [width,iv];omega

private def pins := (List.range 18).flatMap (fun i=>[(i,own i),(i,own (i+1))])
private def pinsOK (s : Fin 18) := pins.all (fun e=>
  decide (e.1<48 ∧ e.2<48 ∧ (moved s e.1,moved s e.2)∈pins))
private theorem pin_edges : ∀s,pinsOK s=true:=by native_decide

private theorem get18 (i : Fin 18) (k : Input) : image k i.val=(shift (firstPin k) true i).val := by
  simp [image,vertex,moved,firstPin,i.isLt,show i.val<48 by omega,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

private theorem wire (k : Input) (ok : fits k=true) (e : Nat×Nat) (member : e∈wireRows (physicalRows k)) :
    (image k e.1,image k e.2)∈wireRows (resultRows (ring k)) := by
  rcases List.mem_append.mp member with pin|face
  · obtain ⟨a,b,leg⟩:=of_decide_eq_true (List.all_eq_true.mp (pin_edges (firstOwner k)) e pin)
    apply List.mem_append_left
    simpa only [pins,image,ite_eq_left a,ite_eq_left b,vertex] using leg
  · obtain ⟨j,hj,leg⟩:=List.mem_flatMap.mp face
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp leg
    let r:=(placement k).getD j 40
    have row:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 j hj
    obtain ⟨within,all⟩:=Bool.and_eq_true_iff.mp row
    have target : r<(resultRows (ring k)).length:=by simpa [r] using of_decide_eq_true within
    obtain ⟨_,small,old⟩:=of_decide_eq_true (List.all_eq_true.mp all v hv)
    apply List.mem_append_right
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_range.mpr target,List.mem_map.mpr ⟨vertex k v,?_,?_⟩⟩
    · simpa [r,List.getElem?_eq_getElem target,Array.getD_eq_getD_getElem?,List.getElem?_toArray] using old
    · simp [image,r,small,show ¬48+j<48 by omega]

noncomputable section

def measurements {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (k : Input) (ok : fits k=true) (T : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (resultRows (ring k))) :
    Caps.B18Actual.CapRodPrice.Measurements V.rho (physicalRows k) where
  point j:=B17.Whole.Nine.NineAnnulus.Prices.mirror true (T.point (image k j))
  wires e mem:=by rw [mirror_dist];exact T.wire_bound (image k e.1,image k e.2) (wire k ok e mem)
  unit i:=by
    rw [get18,T.pin_point]
    have h:=V.boundary.switch_unit (T.pinIndex (shift (firstPin k) true i))
    dsimp [B17.Whole.Nine.NineAnnulus.Prices.mirror,sqNorm] at h ⊢
    nlinarith only [h]
  area:=by
    simp_rw [get18]
    have c:=(circulation (firstPin k) true (fun i : Fin 18=>T.point i.val)).symm
    exact (K10.B18Actual.TenFaceMap.floor T).trans_eq (congrArg (fun x : ℝ=>(1/2)*x) c)

theorem at_original {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (raw : Input) (T : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (resultRows raw)) (size : raw.digits.length=9)
    (large : raw.mark≤9) (empty : raw.mark=0 → raw.offset=0)
    (fit : raw.mark≠0 → raw.offset+2≤raw.digits.getD (raw.mark-1) 0)
    (a b : Fin 5) (on : ring raw∈members a b) : False := by
  let k:=ring raw
  have same : ring k=raw:=ring_twice raw size large empty fit
  have mapped : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (resultRows (ring k)):=same.symm ▸ T
  have real:=measurements k (List.all_eq_true.mp (fits_all a b) k on) mapped
  obtain ⟨ids,ok⟩:=chooseBlock a b
  obtain ⟨p,valid⟩:=lookup book _ ids ok k on
  exact measured_price k real V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le p valid

structure WellCut (k : Input) : Prop where
  size : k.digits.length=9
  sum : k.digits.sum=18
  max : ∀j∈k.digits,j≤4
  mark : k.mark≤9
  empty : k.mark=0 → k.offset=0
  slot : k.mark≠0 → k.offset+2≤k.digits.getD (k.mark-1) 0

private theorem reversed (k : Input) (w : WellCut k) : WellCut (ring k) := by
  let circle : Fin 9 ≃ Fin 9:=⟨turn,turn,turns,turns⟩
  have orig : List.ofFn (width k)=k.digits:=by
    apply List.ext_getElem
    · simp [w.size]
    · intro j li ri
      simp only [List.getElem_ofFn,width,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ri,Option.getD_some]
  have maxAt (i : Fin 9) : width k i≤4:=by
    have valid : i.val<k.digits.length:=by rw [w.size];exact i.isLt
    exact w.max _ (by dsimp [width]; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem valid]; exact List.getElem_mem valid)
  refine ⟨by simp [ring],?_,?_,?_,?_,?_⟩
  · change (List.ofFn (width k ∘ turn)).sum=18
    rw [List.sum_ofFn]
    exact (circle.sum_comp (width k)).trans (by rw [←List.sum_ofFn,orig,w.sum])
  · intro j hit;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hit;exact maxAt _
  · change (if k.mark=0 then 0 else (turn _).val+1)≤9
    split <;> omega
  · intro non
    by_cases h : k.mark=0
    · simp [ring,h]
    · simp [ring,h] at non
  · intro on
    have old : k.mark≠0:=by intro e;simp [ring,e] at on
    let i:=Fin.ofNat 9 (k.mark-1)
    have iv : i.val=k.mark-1:=Nat.mod_eq_of_lt (by have :=w.mark;omega)
    have mark : (ring k).mark=(turn i).val+1:=by simp [ring,i,old]
    have off : (ring k).offset=width k i-2-k.offset:=by simp [ring,i,old]
    have point : (ring k).digits.getD ((ring k).mark-1) 0=width k i:=by
      rw [mark,Nat.add_sub_cancel];exact (atDigit k (turn i)).trans (congrArg (width k) (turns i))
    rw [off,point];have valid:=w.slot old
    simp only [width,iv];omega

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)
    (T : Marking M P hk 2 4)

def measured (b : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) : Input :=
  ⟨List.ofFn (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole),b.mark,if b.mark=0 then 0 else b.offset⟩

include hb in
/-- The second possible unequal orientation pays the same price bank. Its
single ear moves with the receiver and is read from its opposite end. -/
theorem excluded_admitted (hm : M.diagram.m=30) (few : ears M.diagram≤1)
    (b : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (large : b.mark≤9) (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole b)
    (actual : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole))
    (allowed : admissible (ring (measured M P hk whole T b))=true) : False := by
  let q:=measured M P hk whole T b
  have read (i : Fin 9) : width q i=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i:=by
    simp only [width,q,measured,List.getD_eq_getElem?_getD,List.getElem?_ofFn,
      dite_eq_left i.isLt,Option.getD_some,Fin.eta]
  have switch : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (cut q):=by
    intro i j;rw [jumps]
    by_cases no : b.mark=0 <;> simp [cut,q,measured,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral,no]
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few (cut q) rfl rfl switch
  have table : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table M.diagram hb (resultRows q):=by
    simpa only [resultRows,funext read] using A
  have w : WellCut q:=by
    refine ⟨by simp [q,measured],?_,?_,large,?_,?_⟩
    · dsimp [q,measured]; rw [List.sum_ofFn]; exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.total T whole hb few
    · intro v mem;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem;exact DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cap T whole hm hb few i
    · intro e;change b.mark=0 at e;simp [q,measured,e]
    · intro yes
      have positive : b.mark≠0:=yes
      let i : Fin 9:=⟨b.mark-1,by omega⟩
      have eq : b.mark=i.val+1:=by dsimp [i];omega
      have within:=actual i b.offset (by unfold cutAt; exact ite_eq_left eq)
      change (if b.mark=0 then 0 else b.offset)+2≤q.digits.getD (b.mark-1) 0
      rw [ite_eq_right positive]
      exact within.trans_eq (read i).symm
  have rev:=reversed q w
  obtain ⟨a,c,on⟩:=original_member (ring q) rev.size rev.sum rev.max rev.mark rev.empty rev.slot allowed
  exact at_original q table w.size w.mark w.empty w.slot a c on

include hb in
theorem necessary (hm : M.diagram.m=30) (few : ears M.diagram≤1) :
    ∃b,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole b ∧ DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut b (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) ∧
      admissible (ring (measured M P hk whole T b))=false := by
  obtain ⟨b,_,_,lim,real,good⟩:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.physical_cut_valid T whole few
  refine ⟨b,real,good,?_⟩
  cases h : admissible (ring (measured M P hk whole T b)) with
  | false=>rfl
  | true=>exact False.elim (excluded_admitted M P hk whole hb T hm few b lim real good h)

end
end DiskCovering.N30.Lower.B18.K9.Shell.Unequal.B18Actual.NineUnequal.Reverse
