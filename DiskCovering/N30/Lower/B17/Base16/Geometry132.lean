module

public import DiskCovering.N30.Lower.B17.Base16.Geometry131
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open scoped BigOperators Fin.NatCast

def reverseSlot (k : ℕ) (i : Vertex) : Vertex:=
  if i.val<6 then ((k-i.val:ℕ):Vertex) else if i=6 then 8 else if i=8 then 6 else 7

def supportTags (t : Triple) := ({t.1,t.2.1,t.2.2}:Finset Vertex)

def reversedNode (k : ℕ) (p : Shape) (v : Site) : Site:=
  let h:=v.val
  if h<16 then node ((k+17-h)%16)
  else if h<32 then node (16+(k+32-h)%16)
  else if h=32 then node 33 else if h=33 then node 32
  else if h≤36 then node (70-h) else if h≤39 then node (76-h)
  else if h=40 then v else
    let t:=((packet k (flip k p))[h-41]?).getD (0,0,0)
    let mark:=(supportTags t).image (reverseSlot k)
    node (41+(packet k p).findIdx (fun e=>supportTags e==mark))

def axis (u : Fin 192) : Site:=node (u.val%96)
def moved (f : Site→Site) (u : Fin 192) : Fin 192:=
  if u.val<96 then Fin.castAdd 96 (f (axis u)) else Fin.natAdd 96 (f (axis u))
def sign (u : Fin 192) : ℤ:=if u.val<96 then 1 else -1
def pull (f : Site→Site) (s : QForm) : QForm:=
  s.map (fun t=>((moved f t.1.1,moved f t.1.2),t.2*sign t.1.1*sign t.1.2))

def zeroForm (d : QForm) : Bool:=d.all (fun t=>decide (coefficient d t.1.1 t.1.2=0))

theorem zero_sound (d : QForm) (yes : zeroForm d=true) (z : Site→Point) : valuation z d=0:=by
  have every (i j : Fin 192) : coefficient d i j=0:=by
    by_cases found : ∃t∈d,t.1=(i,j)
    · obtain ⟨⟨⟨u,v⟩,w⟩,h,eq⟩:=found
      cases eq
      exact of_decide_eq_true (List.all_eq_true.mp yes _ h)
    · unfold coefficient
      have empty : (d.map (fun t=>if t.1=(i,j) then t.2 else (0:ℤ)))=d.map (fun _=>0):=by
        apply List.map_congr_left
        intro t ht
        exact ite_eq_right (fun eq=>found ⟨t,ht,eq⟩)
      rw [empty]
      simp
  dsimp only [valuation];rw [←Energy.Graph.IntegerGram.value_eq_quad]
  simp [Energy.Graph.RationalGramRemainder.realQuad,every]

noncomputable section
def reverseChart (f : Site→Site) (z : Site→Point) (i : Site) := reflect true (z (f i))

theorem axis_x (i : Site) : axis (Fin.castAdd 96 i)=i:=by
  apply Fin.ext
  change (i.val%96)%96=i.val
  simp [Nat.mod_eq_of_lt i.isLt]

theorem axis_y (i : Site) : axis (Fin.natAdd 96 i)=i:=by
  apply Fin.ext
  change ((96+i.val)%96)%96=i.val
  simp [Nat.mod_eq_of_lt i.isLt]

theorem pulled (f : Site→Site) (z : Site→Point) (s : QForm) :
    valuation (reverseChart f z) s=valuation z (pull f s):=by
  have coord (i : Fin 192) : Energy.Graph.Physical.coords (reverseChart f z) i=(sign i:ℝ)*Energy.Graph.Physical.coords z (moved f i):=by
    refine Fin.addCases (m:=96) (n:=96) (fun j=>?_) (fun j=>?_) i
    · simp only [sign,moved,Fin.val_castAdd,j.isLt,ite_true,axis_x,Energy.Graph.Physical.coords,reverseChart,reflect,
        Fin.addCases_left,Int.cast_one,one_mul]
    · have hi : ¬(Fin.natAdd 96 j).val<96:=by change ¬96+j.val<96;omega
      simp only [sign,moved,hi,ite_false,axis_y,Energy.Graph.Physical.coords,reverseChart,reflect,
        Fin.addCases_right,Int.cast_neg,Int.cast_one,neg_mul,one_mul]
  unfold valuation Energy.Graph.IntegerGram.value pull
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  dsimp only [Function.comp_apply]
  rw [coord,coord,Int.cast_mul,Int.cast_mul]
  ring

theorem agree_below (u v : Site→Point) (s : QForm) (h : ∀ i : Site,i.val<40 → u i=v i)
    (bound : s.all (fun t=>decide ((axis t.1.1).val<40 ∧ (axis t.1.2).val<40))=true) :
    valuation u s=valuation v s:=by
  have coord {j : Fin 192} (hj : (axis j).val<40) : Energy.Graph.Physical.coords u j=Energy.Graph.Physical.coords v j:=by
    revert hj
    refine Fin.addCases (m:=96) (n:=96) (fun a=>?_) (fun a=>?_) j
    · simp only [axis_x,Energy.Graph.Physical.coords,Fin.addCases_left]
      exact fun ha=>congrArg Prod.fst (h a ha)
    · simp only [axis_y,Energy.Graph.Physical.coords,Fin.addCases_right]
      exact fun ha=>congrArg Prod.snd (h a ha)
  unfold valuation Energy.Graph.IntegerGram.value
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨a,b⟩:=of_decide_eq_true (List.all_eq_true.mp bound t ht)
  rw [coord a,coord b]

end

def correct (f : Site→Site) (b : Charge) : QForm:=
  if b.rate<0 then diag (f (pin 0))++neg (diag (pin 0)) else []

def aligned (f : Site→Site) (b : Charge) := pull f b.form++correct f b

def signature (f : QForm) : ℤ:=(f.map (fun t=>
  let h:=address t.1+1
  (((h*h*h+5*h*h+7)%2147483647:ℕ):ℤ)*t.2)).sum

def matchFee (form : QForm) (b c : Charge) : Bool:=decide (b.equality=c.equality ∧ b.bias=c.bias ∧ b.rate=c.rate) &&
  decide (signature form=signature c.form) && zeroForm (form++neg c.form)

theorem equal_value (u v : QForm) (h : zeroForm (u++neg v)=true) (z : Site→Point) : valuation z u=valuation z v:=by
  have eq:=zero_sound _ h z
  dsimp only [valuation] at eq
  rw [value_append,neg,value_scale,Int.cast_neg,Int.cast_one,neg_one_mul] at eq
  linarith only [eq]

theorem align_value (f : Site→Site) (z : Site→Point) (h : sqNorm (z (f (pin 0)))=sqNorm (z (pin 0))) (b : Charge) :
    valuation (reverseChart f z) b.form=valuation z (aligned f b):=by
  rw [pulled,aligned];dsimp only [valuation];rw [value_append]
  suffices valuation z (correct f b)=0 by dsimp only [valuation] at this;rw [this,add_zero]
  unfold correct
  split
  · dsimp only [valuation];rw [value_append,neg,value_scale]
    change valuation z (diag (f (pin 0)))+(-1:ℤ)*valuation z (diag (pin 0))=0
    rw [diagonal,diagonal,h,Int.cast_neg,Int.cast_one];ring
  · rfl

def moveOK (k : ℕ) (p : Shape) : Bool:=
  let f:=reversedNode k p
  let dst:=flip k p
  let mode:=priceMode k dst
  let src:=prices k p mode
  let keyed:=src.map (fun b=>(signature b.form,b))
  zeroForm (pull f objective++neg objective) &&
    (prices k dst mode).all (fun b=>
      let u:=aligned f b
      let sig:=signature u
      keyed.any (fun v=>decide (v.1=sig) && matchFee u b v.2))

theorem transport (k : ℕ) (p : Shape) (ok : moveOK k p=true) (z : Site→Point) (r : ℝ)
    (units : sqNorm (z (reversedNode k p (pin 0)))=sqNorm (z (pin 0)))
    (fund : 8*(floorCap:ℝ)≤valuation z objective)
    (src : ∀c∈prices k p (priceMode k (flip k p)),Fits z r c) :
    let f:=reversedNode k p
    (8*(floorCap:ℝ)≤valuation (reverseChart f z) objective) ∧
      ∀ b∈prices k (flip k p) (priceMode k (flip k p)),Fits (reverseChart f z) r b:=by
  obtain ⟨target,movedOK⟩:=Bool.and_eq_true_iff.mp ok
  refine ⟨by rw [pulled,equal_value _ _ target];exact fund,?_⟩
  intro b hb
  obtain ⟨v,mem,good⟩:=List.any_eq_true.mp (List.all_eq_true.mp movedOK b hb)
  obtain ⟨c,mc,rfl⟩:=List.mem_map.mp mem
  obtain ⟨_,pay⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨v,form⟩:=Bool.and_eq_true_iff.mp pay
  obtain ⟨eq,bias,rate⟩:=of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
  have receipt:=src c mc
  unfold Fits DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost at receipt ⊢
  rw [eq,bias,rate,align_value _ _ units,equal_value _ _ form]
  exact receipt

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell minimum_anchors)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m) (rev : Bool) (hb : D.B=16) {s : Strip} (U : Window R rev s)

def afterShell (j : ℕ):=shellNumber R rev U ((j+1)%s.word.length)

theorem advance_shell {j : ℕ} (small : j<s.word.length) (used : usesSSO s j=true) :
    if rev then finRotate R.K (afterShell R rev U j)=shellNumber R rev U j
    else afterShell R rev U j=finRotate R.K (shellNumber R rev U j):=by
  have step:=along_next R rev (U.pre.length+j)
  have eq : afterShell R rev U j=along R rev (U.pre.length+j+1):=by
    by_cases lt : j+1<s.word.length
    · simp [afterShell,shellNumber,Nat.mod_eq_of_lt lt,Nat.add_assoc]
    · have top : j+1=s.word.length:=by omega
      have yes : s.full=true:=by
        have h:=(Bool.and_eq_true_iff.mp used).1
        simpa only [decide_eq_false lt,Bool.or_false] using h
      obtain ⟨pl,pt⟩:=U.complete yes
      have len : s.word.length=U.core.length:=(of_decide_eq_true (Bool.and_eq_true_iff.mp U.map_index).1).1
      have extent : R.K=U.core.length:=by simpa [runWord,pl,pt] using congrArg List.length U.split
      dsimp only [afterShell,shellNumber,along]
      rw [pl,List.length_nil,zero_add,zero_add,top,len,←extent]
      exact congrArg (order R rev) (Fin.ext (by simp [Nat.mod_self]))
  simpa only [eq,shellNumber] using step

theorem end_site (side : m=1 ∨ m=2) {j : ℕ} (small : j<s.word.length) (used : usesSSO s j=true) :
    let v:=shellNumber R rev U j
    ownerIndex (a:=a) rev hb (endOwner s j:Fin 16)=
      (if rev then R.base v else R.base (finRotate R.K v)):=by
  let v:=shellNumber R rev U j
  have off : j≠marker s:=(of_decide_eq_true (Bool.and_eq_true_iff.mp used).2).2
  have eq:= (window_port R rev hb U side j small).2.2 used
  change (endOwner s j:Fin 16)=signedBase R rev hb v+(R.count v:Fin 16) at eq
  have next:=base_phase R hb v
  rw [step_count R side,ite_eq_right (not_marked R rev U small off),add_zero] at next
  apply (finCongr hb).injective
  change Fin.cast hb (ownerIndex (a:=a) rev hb (endOwner s j:Fin 16))=Fin.cast hb (if rev then R.base v else _)
  rw [ownerIndex,Fin.cast_cast,Fin.cast_eq_self,eq]
  cases rev <;> simp only [signedBase,Bool.false_eq_true,ite_false,ite_true,v,next] <;> abel

def faceFor (j : ℕ) := outer R (if rev then afterShell R rev U j else shellNumber R rev U j)

theorem current_face (side : m=1 ∨ m=2) {j : ℕ} (small : j<s.word.length) (used : usesSSO s j=true) :
    Mark D rev (faceFor R rev U j) (R.shell (shellNumber R rev U j))
      (D.boundary.owner (ownerIndex (a:=a) rev hb (endOwner s j:Fin 16))) (R.shell (afterShell R rev U j)):=by
  let v:=shellNumber R rev U j
  let u:=afterShell R rev U j
  have eq:=end_site R rev hb U side small used
  rw [eq]
  have adj:=advance_shell R rev U small used
  cases rev
  · change u=finRotate R.K v at adj
    have edge:=(outer_edges R v).1
    have labels:=outer_tags R v
    obtain ⟨_,_,_,_,nontrivial,_⟩:=directed_edge_owners D.normalizedCover (outer R v) (Classical.choose_spec (R.sso v)).2
    change Mark D false (outer R v) (R.shell v) _ (R.shell u)
    rw [adj]
    exact ⟨edge,by rw [labels];simp,nontrivial,shell_ne R _ _⟩
  · change finRotate R.K u=v at adj
    have edge:=(outer_edges R u).2
    have labels:=outer_tags R u
    obtain ⟨_,_,_,_,nontrivial,_⟩:=directed_edge_owners D.normalizedCover (outer R u) (Classical.choose_spec (R.sso u)).2
    change Mark D true (outer R u) (R.shell v) (D.boundary.owner (R.base v)) (R.shell u)
    rw [←adj]
    exact ⟨edge,by rw [labels];simp,nontrivial.symm,shell_ne R _ _⟩

end

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (hb : (original M).val.B=16) (rev : Bool)
variable {x : Fin (((original M).val).m)} {d : ℕ} (R : Ring ((original M).val) ((((original M).val).boundary.next) C.first) x d) {s : Strip} (U : Window R rev s)

def Coordinates (rev : Bool) (R : Ring (original M).val ((original M).val.boundary.next C.first) x d) {s : Strip} (U : Window R rev s) (j : ℕ) :=
  witness M rev (faceFor R rev U j)

theorem originalSSO (side : d=1 ∨ d=2) (j : ℕ) (small : j<s.word.length) (used : usesSSO s j=true) :
    let v:=R.shell (shellNumber R rev U j)
    let u:=outerSite M C hb rev (endOwner s j:Fin 16)
    let h:=R.shell (afterShell R rev U j)
    let p:=Coordinates M C rev R U j
    sqDist p (placed M rev v)≤(optimalRadius M.count)^2 ∧ sqDist p (placed M rev u)≤(optimalRadius M.count)^2 ∧
      sqDist p (placed M rev h)≤(optimalRadius M.count)^2 ∧
      orient (placed M rev v) (placed M rev u) (placed M rev h)/2=B15.PositiveCells.OriginalRows.originalArea M (faceFor R rev U j):=by
  have A:=current_face R rev hb U side small used
  have tags:=named M A
  exact ⟨cap_leg M rev _ (by rw [tags];simp),cap_leg M rev _ (by rw [tags];simp [outerSite]),
    cap_leg M rev _ A.third,source_area M A⟩

structure RingFaces (src : Strip) (U : Window R rev src) : Prop where
  soo : ∀ i j : ℕ,i<src.word.length → j<countSOO src i → Nonempty (OriginalSOO M C hb rev R U i j)
  sso : ∀ j : ℕ,j<src.word.length → usesSSO src j=true →
    let v:=R.shell (shellNumber R rev U j)
    let u:=outerSite M C hb rev (endOwner src j:Fin 16)
    let h:=R.shell (afterShell R rev U j)
    let p:=Coordinates M C rev R U j
    sqDist p (placed M rev v)≤(optimalRadius M.count)^2 ∧ sqDist p (placed M rev u)≤(optimalRadius M.count)^2 ∧
      sqDist p (placed M rev h)≤(optimalRadius M.count)^2 ∧
      orient (placed M rev v) (placed M rev u) (placed M rev h)/2=B15.PositiveCells.OriginalRows.originalArea M (faceFor R rev U j)

def AllFaces (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w),C.inside=2 →
  ∀ (hb : (((original M).val).B)=16) (rev : Bool) (x : Fin (((original M).val).m)) (d : ℕ) (R : Ring (original M).val ((((original M).val).boundary.next) C.first) x d),
    d=1 ∨ d=2 → ∀ (s : Strip) (U : Window R rev s),RingFaces M C hb rev R s U

theorem all_faces (hB : M.diagram.B=16) (hm : M.diagram.m=30) (hn : M.count≤30) :
    ∃w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ PricedCap M w ∧ AllFaces M w:=by
  obtain ⟨w,H,A⟩:=minimum_anchors M hB hn
  refine ⟨w,H,linked M hm hB H,?_⟩
  intro c two size rev x d r side s u
  exact ⟨originalSOO M H A c size rev r u hB hm two side,originalSSO M c size rev r u side⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
