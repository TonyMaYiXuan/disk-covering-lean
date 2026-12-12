module

public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N30.Lower.B17.Base16.Geometry128
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Energy.Graph.IntegerGram
open scoped Fin.NatCast

def key (p : Shape) := p.ear.val*36+p.a.val*6+p.b.val
def shape (n : ℕ) : Shape:=⟨⟨n/36%5,Nat.mod_lt _ (by decide)⟩,⟨n/6%6,Nat.mod_lt _ (by decide)⟩,⟨n%6,Nat.mod_lt _ (by decide)⟩⟩
def flip (k : ℕ) (p : Shape) : Shape:=
  ⟨if p.ear=4 then 4 else ((k-p.ear.val-2:ℕ):Ear),((k-p.b.val:ℕ):Fin 6),((k-p.a.val:ℕ):Fin 6)⟩
def port (j : Vertex) : ℕ:=if j.val<6 then 16+j.val else if j=6 then 32 else if j=7 then 40 else 33
def sites (t : Triple) : Tri:=(port t.1,port t.2.1,port t.2.2)
def priceMode (k : ℕ) (p : Shape) : ℕ:=
  if p.ear≠4 then 0 else
    if k=4 ∧ ((p.a.val,p.b.val)=(0,3) ∨ (p.a.val,p.b.val)=(1,3)) then 9
    else if k=5 ∧ (p.a.val,p.b.val)=(1,3) then 7
    else if k=5 ∧ (p.a.val,p.b.val)=(2,3) then 9 else 0

def lowerPower (p : ℕ×ℕ) : Charge:=⟨diag (node p.1)++neg (diag (pin 0)),0,-(p.2:ℚ),false⟩
def extra (s : ℕ) : List Charge:=
  let p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.orderSites s
  [(32,15),(33,15),(34,12),(35,16),(36,12)].map lowerPower++
    (List.ofFn fun i : Fin 5=>DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (p ((i.val+1:ℕ):Fin 9),p ((i.val+2:ℕ):Fin 9),p ((i.val+3:ℕ):Fin 9)))++
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chainRoots s).flatMap fun f=>(Double.Layout.support ⟨f.1,f.2,0⟩).map (fun t=>(⟨neg (triangle t),0,0,false⟩:Charge))

def reflectedRods (s : ℕ) : List Charge:=
  ((DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chainRoots s).zip [17,40,16+s]).map fun t=>chargeRod (Double.Layout.mirror ⟨t.1.1,t.1.2,t.2⟩)

def basePrices (k mode : ℕ) : List Charge:=
  let s:=k-1
  let roots:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chainRoots s
  let outline:=[DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.residualCharge s (35-s),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.wall 16,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.wall (16+k),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (0,16,34),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.turn (36,16+k,k+1)]
  (List.range 16).map chargePin++pinRods.map (fun x=>chargeRod x.2)++
    (roots.flatMap (fun t=>faceRods t.1 t.2)).map chargeRod++outline++
    (if mode=0 then [] else extra s)++(if k=4 then [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.chord] else [])

def capRods (k : ℕ) (p : Shape) :=
  (packet k p).zipIdx.flatMap fun q=>(faceRods (41+q.2) (sites q.1)).map chargeRod

def prices (k : ℕ) (p : Shape) (mode : ℕ) : List Charge:=
  basePrices k mode++capRods k p++(if mode=7 then reflectedRods (k-1) else [])

def checkRow (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) : Bool:=
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.checkFor (prices r.shape (shape r.shift) (priceMode r.shape (shape r.shift))) r

def accepts (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (keys : List (List ℕ)) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>false
  | some rows=>decide (rows.map Double.Row.word=keys) && rows.all checkRow

abbrev Checked:={rows : List DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row//rows.all checkRow=true}

def checked (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (keys : List (List ℕ)) (h : accepts p keys=true) : Checked:=by
  refine ⟨(DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p).getD [],?_⟩
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>rw [accepts,hr] at h;exact (Bool.and_eq_true_iff.mp h).2

theorem checked_keys (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) (keys : List (List ℕ)) (h : accepts p keys=true) :
    (checked p keys h).val.map Double.Row.word=keys:=by
  cases hr : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with
  | none=>simp [accepts,hr] at h
  | some rows=>
    have H:=h
    rw [accepts,hr] at H
    simpa [checked,hr] using (of_decide_eq_true (Bool.and_eq_true_iff.mp H).1 : rows.map Double.Row.word=keys)

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell physical)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumWeights
open Classification.MinimumStress Classification.B17Profile.Outer.SeventeenProfile Classification.FaceStressModel
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} {m : ℕ}
variable (R : Ring D a x m)

def outer (s : Fin R.K) : D.Face:=Classical.choose (R.sso s)
def prev := (finRotate R.K).symm R.mark
def next := finRotate R.K R.mark

theorem outer_tags (s : Fin R.K) : (outer R s).val=
    {R.shell s,R.shell (finRotate R.K s),D.boundary.owner (R.base (finRotate R.K s))}:=
  (Classical.choose_spec (R.sso s)).1

theorem shell_ne (s : Fin R.K) (o : Fin D.B) : R.shell s≠D.boundary.owner o:=by
  intro eq
  have h:=R.interior s
  rw [eq] at h
  exact out D o h

theorem outer_edges (s : Fin R.K) :
    let t:=finRotate R.K s
    let o:=D.boundary.owner (R.base t)
    (R.shell s,o)∈directedEdges (positiveTriangle (outer R s)) ∧
      (o,R.shell t)∈directedEdges (positiveTriangle (outer R s)):=by
  let t:=finRotate R.K s
  let o:=D.boundary.owner (R.base t)
  have inside : o∈(positiveTriangle (outer R s)).vertices:=by
    rw [positiveTriangle_vertices,outer_tags];simp [o,t]
  exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _)
    (Classical.choose_spec (R.sso s)).2 inside (shell_ne R t _).symm (shell_ne R s _).symm

theorem prev_turn : (D.boundary.owner a,x)∈directedEdges (positiveTriangle (outer R (prev R))):=by
  have fee:=(outer_edges R (prev R)).2
  simpa only [prev,Equiv.apply_symm_apply,R.at_mark,R.start] using fee

theorem next_base (side : m=1 ∨ m=2) : R.base (next R)=path D a 3:=by
  have run:=R.next R.mark
  have three : offset R.mark R.mark m (R.count R.mark)=3:=by
    rcases side with h|h <;> simp [R.value,offset,advance,h,Finset.sum_range_succ]
  exact (show R.base (next R)=_ from run).trans (by rw [three,R.start])

theorem next_turn (side : m=1 ∨ m=2) :
    (x,D.boundary.owner (path D a 3))∈directedEdges (positiveTriangle (outer R R.mark)):=by
  have fee:=(outer_edges R R.mark).1
  change (R.shell R.mark,D.boundary.owner (R.base (next R)))∈_ at fee
  simpa only [R.at_mark,next_base R side] using fee

theorem prev_names : (outer R (prev R)).val={R.shell (prev R),x,D.boundary.owner a}:=by
  simpa only [prev,Equiv.apply_symm_apply,R.at_mark,R.start] using outer_tags R (prev R)

theorem next_names (side : m=1 ∨ m=2) : (outer R R.mark).val={x,R.shell (next R),D.boundary.owner (path D a 3)}:=by
  have h:=outer_tags R R.mark
  change _={_,R.shell (next R),D.boundary.owner (R.base (next R))} at h
  simpa only [R.at_mark,next_base R side] using h

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six}
variable {B : Bridge (original M).val ((original M).val.boundary.next C.first)
  (path (original M).val ((original M).val.boundary.next C.first) 3)}
variable {f g : (original M).val.Face} {F : Double.PairedTen.Six M C six B f g} {rev : Bool}
variable (K : SixPacket M F true rev)
variable (W : Ring (original M).val ((original M).val.boundary.next C.first) B.middle (if rev then 1 else 2))

/-- The third point of each saturated root is its immediately adjacent
original shell on this same annulus, including a globally reflected right ear. -/
theorem root_slots :
    K.left.face=(if rev then outer W W.mark else outer W (prev W)) ∧
    K.right.face=(if rev then outer W (prev W) else outer W W.mark) ∧
    K.left.extra=W.shell (if rev then next W else prev W) ∧
    K.right.extra=W.shell (if rev then prev W else next W):=by
  let D:=(original M).val
  let a:=D.boundary.next C.first
  have before:=prev_turn W
  have side : (if rev then 1 else 2)=1 ∨ (if rev then 1 else 2)=2:=by cases rev <;> simp
  have after:=next_turn W side
  have names:=prev_names W
  have others:=next_names W side
  have xEdge:=K.left.mark.side
  have yEdge:=K.right.mark.side
  have xm:=K.left.mark.third
  have ym:=K.right.mark.third
  have xl:=K.left.mark.ca
  have xr:=K.left.mark.cb
  have yl:=K.right.mark.ca
  have yr:=K.right.mark.cb
  cases rev
  · change (D.boundary.owner a,B.middle)∈_ at xEdge
    change (B.middle,D.boundary.owner (path D a 3))∈_ at yEdge
    have xEq:=directed_edge_unique D.normalizedCover _ _ _ xEdge before
    have yEq:=directed_edge_unique D.normalizedCover _ _ _ yEdge after
    rw [xEq,names] at xm
    rw [yEq,others] at ym
    simp only [Finset.mem_insert,Finset.mem_singleton] at xm ym
    exact ⟨xEq,yEq,xm.resolve_right (fun h=>h.elim xr xl),((ym.resolve_left yl).resolve_right yr)⟩
  · change (B.middle,D.boundary.owner (path D a 3))∈_ at xEdge
    change (D.boundary.owner a,B.middle)∈_ at yEdge
    have xEq:=directed_edge_unique D.normalizedCover _ _ _ xEdge after
    have yEq:=directed_edge_unique D.normalizedCover _ _ _ yEdge before
    rw [xEq,others] at xm
    rw [yEq,names] at ym
    simp only [Finset.mem_insert,Finset.mem_singleton] at xm ym
    exact ⟨xEq,yEq,(xm.resolve_left xr).resolve_right xl,ym.resolve_right (fun h=>h.elim yl yr)⟩

/-- One six-rod original competitor is either plain, or it carries its marked
ring, its two root adjacencies and its exact same-circle certificate index. -/
def PricedCap (w : Leg (original M).val→ℝ) : Prop:=
  ∀ (C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (F : Double.PairedTen.Six M C six B f g),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∨ ∃ (rev : Bool)
      (W : Ring (original M).val ((original M).val.boundary.next C.first) B.middle (if rev then 1 else 2))
      (K : SixPacket M F true rev) (i : Fin 73),
      Fits (runWord W rev) (key i) ∧ Impossible i ∧
      K.left.face=(if rev then outer W W.mark else outer W (prev W)) ∧
      K.right.face=(if rev then outer W (prev W) else outer W W.mark) ∧
      K.left.extra=W.shell (if rev then next W else prev W) ∧
      K.right.extra=W.shell (if rev then prev W else next W) ∧
      ∃ (size : (original M).val.B=16) (N : Numbering W rev size),N.index=i ∧ N.word=runWord W rev ∧
      ∃U : Window W rev (key i),OriginalPlacement W rev size U

theorem linked (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) : PricedCap M w:=by
  intro C six two
  let D:=(original M).val
  have card : D.B=16:=by rw [show D=M.diagram from M.trace_initial,hb]
  obtain ⟨B,f,g,F⟩:=Double.PairedTen.originals M hb hn.le S C six two
  obtain ⟨r,fill⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.exact_filling D B card (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.original M hb hn.le)
  refine ⟨B,f,g,F,?_⟩
  by_cases zero : r=0
  · exact Or.inl (zero ▸ fill)
  · let rev:=decide (r=2)
    have index : reading true rev=r:=by fin_cases r <;> simp_all [rev,reading]
    have shape : (if r=1 then 2 else 1)=(if rev then 1 else 2):=by fin_cases r <;> simp_all [rev]
    obtain ⟨W⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.physical M hn hb _ B r fill zero
    rw [shape] at W
    obtain ⟨K⟩:=six_packet M card F two true rev (index.symm ▸ fill)
    obtain ⟨N,word⟩:=numbering W rev card (by cases rev <;> simp)
    obtain ⟨l,r,lx,rx⟩:=root_slots M K W
    have fits : Fits (runWord W rev) (key N.index):=word ▸ N.selected
    exact Or.inr ⟨rev,W,K,N.index,fits,N.blocked,l,r,lx,rx,card,N,rfl,word,
      matched_window W rev card (by cases rev <;> simp) fits⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
