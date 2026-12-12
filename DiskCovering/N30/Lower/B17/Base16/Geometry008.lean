module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.N30.Lower.B15.PositiveCells.OriginalCaps
public import DiskCovering.N30.Lower.B17.Base16.Geometry006
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N30.Lower.Energy.IntegerGramSchur
meta import DiskCovering.N30.Lower.Energy.IntegerGramSchur

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (physical)
open DiskCovering.Geometry.Basic (cross sqDist_pos vsmul vsub)
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights Classification.MinimumStress
open Classification.LocalBalance B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators Classical
noncomputable section

private theorem weighted_turn (a b p : Point) (x : Fin 3→Point) (v : Fin 3→ℝ)
    (mass : (∑ i,v i)=1) (hx : (∑ i,v i*(x i).1)=p.1) (hy : (∑ i,v i*(x i).2)=p.2) :
    (∑ i,v i*orient a b (x i))=orient a b p := by
  simp only [Fin.sum_univ_three] at mass hx hy ⊢
  dsimp only [orient,cross,vsub]
  rw [←hx,←hy]
  linear_combination (a.1*b.2-a.2*b.1)*mass

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
    (H : Balanced (scaled M) w)
variable (f : (original M).val.Face)
variable (loaded : ∃ j : Vertex f,0<faceWeight w f j)

include H loaded in
theorem all_unit (v : Vertex f) : sqDist ((scaled M).w f) ((scaled M).c v.val)=1 := by
  obtain ⟨j,hj⟩:=loaded
  have tie:=le_antisymm (tip_nearest M (.inl ⟨f,v⟩) j.val) (tip_nearest M (.inl ⟨f,j⟩) v.val)
  exact tie.trans (unit_of_positive H (.inl ⟨f,j⟩) hj)

include H loaded in
theorem witness_side {a b : Fin (original M).val.m} (edge : (a,b)∈directedEdges (positiveTriangle f)) :
    0≤orient ((scaled M).c a) ((scaled M).c b) ((scaled M).w f) := by
  let s:=scaled M
  obtain ⟨v,hv,mass,hx,hy⟩:=face_coordinates s H f loaded
  have side (i : Fin 3) : 0≤orient (s.c a) (s.c b) (s.c (f.labels i)):=by
    by_cases e : f.labels i=a
    · rw [e];simp [orient,cross,vsub]
    by_cases e' : f.labels i=b
    · rw [e'];simp [orient,cross,vsub]; linarith
    exact (original_face_left M f edge (f.labels_mem i) e e').le
  have eq:=weighted_turn (s.c a) (s.c b) (s.w f) (fun i=>s.c (f.labels i)) v mass hx hy
  exact eq ▸ Finset.sum_nonneg (fun i _=>mul_nonneg (hv i).1 (side i))

/-- The third site of the opposite original face is covered by the reflection
of the same saturated root witness. Zero weight at one vertex is permitted,
including diametral roots whose two face witnesses coincide. -/
theorem reflected_unit
    (unitWitness : ∀ j : Vertex f,sqDist ((scaled M).w f) ((scaled M).c j.val)=1)
    (g : (original M).val.Face) {a b x : Fin (original M).val.m}
    (ab : a≠b) (xa : x≠a) (xb : x≠b)
    (fa : a∈f.val) (fb : b∈f.val) (ga : a∈g.val) (gb : b∈g.val) (gx : x∈g.val)
    (support : 0≤orient ((scaled M).c a) ((scaled M).c b) ((scaled M).w f))
    (capEdge : (b,a)∈directedEdges (positiveTriangle g)) :
    let u:=originalCenter M a
    let v:=originalCenter M b
    let q:=originalWitness M f
    sqDist (originalCenter M x) (u.1+v.1-q.1,u.2+v.2-q.2)≤(optimalRadius M.count)^2 := by
  let s:=scaled M
  have dist (p q : Point) : sqDist p q=sqDist q p:=by dsimp [sqDist];ring
  have tie {j k : Fin (original M).val.m} (hj : j∈g.val) (hk : k∈g.val) :
      sqDist (s.c j) (s.w g)=sqDist (s.c k) (s.w g):=by
    rw [dist (s.c j),dist (s.c k)]
    exact le_antisymm (tip_nearest M (.inl ⟨g,⟨j,hj⟩⟩) k) (tip_nearest M (.inl ⟨g,⟨k,hk⟩⟩) j)
  have unit (j : Vertex f) : sqDist (s.c j.val) (s.w f)=(1:ℝ)^2:=by
    rw [dist];simpa only [one_pow] using unitWitness j
  have right : orient (s.c a) (s.w f) (s.c b)≤0:=by
    have eq (a b c : Point) : orient a c b= -orient a b c:=by dsimp [orient,cross,vsub];ring
    rw [eq];exact neg_nonpos.mpr support
  have left : 0≤orient (s.c a) (s.c x) (s.c b):=by
    rw [←orient_cyclic]
    exact (original_face_left M g capEdge gx xb xa).le
  have cost : sqDist (s.c a) (s.w g)≤(1:ℝ)^2:=by
    rw [dist,one_pow]
    exact sub_nonpos.mp (rods M (.inl ⟨g,⟨a,ga⟩⟩))
  have bound:=DiskCovering.N30.Lower.B15.four_point_cap (sqDist_pos ((distinct_sites M).ne ab.symm))
    (unit ⟨a,fa⟩) (unit ⟨b,fb⟩) (tie ga gb) (tie ga gx) cost left right
  let A:=originalCenter M a
  let B:=originalCenter M b
  let W:=originalWitness M f
  let Y:Point:=(A.1+B.1-W.1,A.2+B.2-W.2)
  have scaledRef : ((s.c a).1+(s.c b).1-(s.w f).1,(s.c a).2+(s.c b).2-(s.w f).2)=vsmul (Q M) Y:=by
    apply Prod.ext <;> dsimp [s,scaled,A,B,W,Y,originalCenter,originalWitness,vsmul] <;> ring
  rw [scaledRef] at bound
  change sqDist (vsmul (Q M) (originalCenter M x)) (vsmul (Q M) Y)≤1^2 at bound
  rw [sqDist_scale,one_pow] at bound
  have hr : 0<optimalRadius M.count:=by linarith only [M.above_fifth]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (zero_lt_one.trans (admissible M).1))).mp
  change (Q M)^2*sqDist (originalCenter M x) Y≤(Q M)^2*(optimalRadius M.count)^2
  rw [show (Q M)^2*(optimalRadius M.count)^2=1 by rw [Q,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]]
  exact bound

include H loaded in
theorem reflected (g : (original M).val.Face) {a b x : Fin (original M).val.m}
    (ab : a≠b) (xa : x≠a) (xb : x≠b)
    (fa : a∈f.val) (fb : b∈f.val) (ga : a∈g.val) (gb : b∈g.val) (gx : x∈g.val)
    (rootEdge : (a,b)∈directedEdges (positiveTriangle f))
    (capEdge : (b,a)∈directedEdges (positiveTriangle g)) :
    let u:=originalCenter M a
    let v:=originalCenter M b
    let q:=originalWitness M f
    sqDist (originalCenter M x) (u.1+v.1-q.1,u.2+v.2-q.2)≤(optimalRadius M.count)^2 :=
  reflected_unit M f (all_unit M H f loaded) g ab xa xb fa fb ga gb gx
    (witness_side M H f loaded rootEdge) capEdge

structure OriginalRoots (w : Leg (original M).val→ℝ) : Prop where
  radii : ∀ f : (original M).val.Face,(∃ j : Vertex f,0<faceWeight w f j) →
    ∀ j : Vertex f,sqDist ((scaled M).w f) ((scaled M).c j.val)=1
  support : ∀ f : (original M).val.Face,(∃ j : Vertex f,0<faceWeight w f j) →
    ∀ a b : Fin (original M).val.m, (a,b)∈directedEdges (positiveTriangle f) →
    0≤orient ((scaled M).c a) ((scaled M).c b) ((scaled M).w f)
  caps : ∀ f : (original M).val.Face,(∃ j : Vertex f,0<faceWeight w f j) →
    ∀ (g : (original M).val.Face) (a b x : Fin (original M).val.m),
    a≠b → x≠a → x≠b → a∈f.val → b∈f.val → a∈g.val → b∈g.val → x∈g.val →
    (a,b)∈directedEdges (positiveTriangle f) → (b,a)∈directedEdges (positiveTriangle g) →
    let u:=originalCenter M a
    let v:=originalCenter M b
    let q:=originalWitness M f
    sqDist (originalCenter M x) (u.1+v.1-q.1,u.2+v.2-q.2)≤(optimalRadius M.count)^2

theorem original_roots (hb : M.diagram.B=16) : ∃ w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ OriginalRoots M w := by
  obtain ⟨w,S⟩:=DiskCovering.N30.Lower.B16.LongCells.ReactionSum.physical M hb
  exact ⟨w,S,all_unit M S.pins.balanced,fun f h _ _=>witness_side M S.pins.balanced f h,
    fun f h g _ _ _=>reflected M S.pins.balanced f h g⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
open DiskCovering.Geometry.Basic (length)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.N30.Lower.B18.Terminal
open Energy.Graph.IntegerGram

def chainRoots (s : ℕ) : List (ℕ×Tri):=[(34,16,32,37),(35,32,33,38),(36,33,17+s,39)]
abbrev roots:=chainRoots 3
def outerFan (s : ℕ) : List Tri:=((List.range s).map (fun j=>(16,17+j,18+j)))++[(16,17+s,33),(16,33,32)]
abbrev capFan:=outerFan 3
def kernelRods:=roots.flatMap fun a=>faceRods a.1 a.2
def residualCharge (s faces : ℕ) : Charge:=⟨cycle own++neg ((outerFan s++(chainRoots s).map Prod.snd).flatMap triangle),0,(faces:ℚ)*triCap,false⟩
def areaCharge (s : ℕ) : Charge:=residualCharge s (33-s)
abbrev residual:=areaCharge 3
def wall (v : ℕ) : Charge:=⟨diag (node v)++neg (diag (pin 0)),0,-7,false⟩
def turn (f : Tri) : Charge:=⟨triangle f,0,0,false⟩
def chord : Charge:=⟨formRod (distVec 0 5),93/50,0,false⟩
def localBills : List Charge:=kernelRods.map chargeRod ++ [residual,wall 16,wall 20,turn (0,16,34),turn (36,20,5),chord]
def bills : List Charge:=((List.range 16).map chargePin++pinRods.map (fun p=>chargeRod p.2))++localBills

def checkObjective (obj : QForm) (threshold : ℚ) (bills : List Charge) (r : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row) : Bool:=
  let xs:=bills.zip r.weights
  decide (r.weights.length=bills.length ∧ (xs.all fun e=>e.1.equality || decide (0≤e.2))=true ∧
    constant xs+max 0 (tariff xs)*unitCap^2<(den:ℚ)*threshold) &&
    DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm 1 (composite xs++scale (-den) obj)

abbrev checkFor := checkObjective objective floorCap

def check := checkFor bills

def proof (p : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload) : Bool:=
  match DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.decode p with | some [r]=>check r | _=>false

theorem rejectObjective (obj : QForm) (threshold : ℚ) (bills : List Charge) (z : Site→Point) (r : ℝ) (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (row : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Row)
    (yes : checkObjective obj threshold bills row=true) (paid : ∀ a∈bills,Fits z r a) (floor : 8*(threshold:ℝ)≤valuation z obj) : False:=by
  obtain ⟨tests,gram⟩:=Bool.and_eq_true_iff.mp yes
  obtain ⟨_,legal,strict⟩:=of_decide_eq_true tests
  let xs:=bills.zip row.weights
  have h:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.account xs z r (by
    intro e mem
    have p:=paid e.1 (List.of_mem_zip mem).1
    unfold Fits at p
    by_cases eq : e.1.equality=true
    · rw [ite_eq_left eq] at p;rw [p]
    · rw [ite_eq_right eq] at p
      have nn:=List.all_eq_true.mp legal e mem
      exact mul_le_mul_of_nonneg_left p (by exact_mod_cast (of_decide_eq_true
        (by simpa only [Bool.eq_false_iff.mpr eq,Bool.false_or] using nn) : 0≤e.2)))
  have g:=DiskCovering.N30.Lower.Energy.IntegerGramSchur.checkForm_sound 1 _ gram (Energy.Graph.Physical.coords z)
  rw [value_append,value_scale,Int.cast_neg] at g
  have pay : r^2*(tariff xs:ℝ)≤(unitCap:ℝ)^2*max 0 (tariff xs:ℝ):=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ r0 rU 2) (le_max_left _ _))
  have cap : (constant xs:ℝ)+max 0 (tariff xs:ℝ)*(unitCap:ℝ)^2<(den:ℝ)*(threshold:ℝ):=by exact_mod_cast strict
  have lim:=mul_le_mul_of_nonneg_left floor (show 0≤(den:ℝ) by norm_num [den])
  linarith only [g,h,pay,cap,lim]

abbrev rejectFor := rejectObjective objective floorCap
abbrev rejected := rejectFor bills

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram LongCells.Double
open Energy.Graph.RationalGramRemainder
open scoped BigOperators

def wrapOwner (i : ℕ) := 16+i%16

/-- Source order in the four-rod model. Sites 35--37 are the actual
receiving shell and its neighbors, 38--39 are the original SSO witnesses. -/
def front (k : ℕ) : List Tri := (List.range 3).map (fun j=>(wrapOwner (k+j),wrapOwner (k+j+1),35))
def left (k : ℕ) : Tri := (wrapOwner k,35,36)
def right (k : ℕ) : Tri := (35,wrapOwner (k+3),37)
def selected (k : ℕ) : List Tri := [(16,17,18),(16,18,33)]++front k++[left k,right k]

def mirrorLeg (k : ℕ) : Vec :=
  [(pin (k+1),1),(node 35,1),(own k,-1),(own (k+1),-1)]

def roots := faceRods 32 (16,18,33)
def base : List Vec := (pinRods.map Prod.snd)++roots++faceRods 34 (16,17,18)++
  [LongCells.Double.Layout.mirror ⟨32,(16,18,33),17⟩]

def legs (k : ℕ) := base++(List.range 3).map (fun j=>mirrorLeg (k+j))++
  faceRods 38 (left k)++faceRods 39 (right k)

def power : List (ℕ×ℕ) := (List.range 16).map (fun j=>(16+j,if j=0 ∨ j=2 then 3 else 1))++[(32,4)]
def fixed : List Vec := ((pinRods.drop 1).filter (fun e=>decide (e.1≠1 ∧ e.1≠2))).map Prod.snd++roots
def tie (j : ℕ) : QForm := formRod (leg (pin j) (own (j+15)))++neg (formRod (leg (pin j) (own j)))

def chargeList (k : ℕ) : List Charge :=
  (legs k).map chargeRod++(List.range 16).map chargePin++
  power.map (fun p=>⟨diag (node p.1)++neg (diag (pin 0)),0,-(p.2:ℚ),false⟩)++
  fixed.map (fun v=>⟨formRod v++neg (formRod (distVec 0 16)),0,0,true⟩)++
  (cornersOfChain (four 0 32).chain).map (fun f=>⟨triangle f,0,0,false⟩)++
  ((16,17,18)::LongCells.Double.Layout.support ⟨32,(16,18,33),17⟩).map (fun f=>⟨neg (triangle f),0,0,false⟩)++
  [⟨tie 1,0,0,true⟩,⟨tie 2,0,0,true⟩,⟨cycle own,0,42*triCap,false⟩,
   ⟨cycle own++neg ((selected k).flatMap triangle),0,35*triCap,false⟩]

def matrixCheck (f : QForm) : Bool :=
  let a:=Energy.Graph.IntegerGram.table f
  Energy.Schur.Exact.HermitianSchur.checkSymmetricInt (fun i j : Fin 192=>a.getD (address (i,j)) 0)

theorem matrix_nonneg (f : QForm) (h : matrixCheck f=true) (x : Fin 192→ℝ) : 0≤Energy.Graph.IntegerGram.value f x := by
  have psd:=Energy.Schur.Exact.HermitianSchur.checkSymmetricInt_sound _ h x
  change 0≤∑ i,∑ j,(((Energy.Graph.IntegerGram.table f).getD (address (i,j)) 0:ℤ):ℝ)*x i*x j at psd
  simp only [Energy.Graph.IntegerGram.table_read] at psd
  rw [←Energy.Graph.IntegerGram.value_eq_quad f x]
  exact psd

def rowCheck (charges : List Charge) (weights : List ℤ) : Bool :=
  let qs:=charges.zip weights
  decide (weights.length=charges.length ∧ (qs.all (fun e=>e.1.equality || decide (0≤e.2)))=true ∧
    constant qs+max 0 (tariff qs)*unitCap^2<(den:ℚ)*floorCap) &&
    matrixCheck (composite qs++scale (-den) objective)

def paidCheck (k : ℕ) (weights : List ℤ) := rowCheck (chargeList k) weights

noncomputable section

theorem rows_impossible (charges : List Charge) (w : List ℤ) (h : rowCheck charges w=true) (z : Site→Point) (r : ℝ)
    (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (receipt : ∀ a∈charges,Fits z r a)
    (floor : 8*(floorCap:ℝ)≤valuation z objective) : False := by
  obtain ⟨tests,gram⟩:=Bool.and_eq_true_iff.mp h
  let items:=charges.zip w
  obtain ⟨_,legal,strict⟩:=of_decide_eq_true tests
  have each (e : Charge×ℤ) (mem : e∈items) : (e.2:ℝ)*valuation z e.1.form≤(e.2:ℝ)*cost e.1 r := by
    have hit:=receipt e.1 (List.of_mem_zip mem).1
    unfold Fits at hit
    by_cases eq : e.1.equality=true
    · rw [ite_eq_left eq] at hit
      rw [hit]
    · rw [ite_eq_right eq] at hit
      have q:=List.all_eq_true.mp legal e mem
      have nn : 0≤e.2:=of_decide_eq_true (by simpa [Bool.eq_false_iff.mpr eq] using q)
      exact mul_le_mul_of_nonneg_left hit (by exact_mod_cast nn)
  have s:=account items z r each
  have g:=matrix_nonneg _ gram (Energy.Graph.Physical.coords z)
  change 0≤Energy.Graph.IntegerGram.value (composite items++scale (-den) objective) (Energy.Graph.Physical.coords z) at g
  rw [value_append,value_scale,Int.cast_neg] at g
  let t:=(tariff items:ℝ)
  have er:=pow_le_pow_left₀ r0 rU 2
  have pay : r^2*t≤(unitCap:ℝ)^2*max 0 t:=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg r)).trans
      (mul_le_mul_of_nonneg_right er (le_max_left _ _))
  have cap : (constant items:ℝ)+max 0 t*(unitCap:ℝ)^2<(den:ℝ)*(floorCap:ℝ):=by
    dsimp only [t];exact_mod_cast strict
  have limit:=mul_le_mul_of_nonneg_left floor (show 0≤(den:ℝ) by norm_num [den])
  dsimp only [t] at pay cap
  linarith only [g,s,pay,cap,limit]

theorem contradiction (k : ℕ) (w : List ℤ) (h : paidCheck k w=true) (z : Site→Point) (r : ℝ)
    (r0 : 0≤r) (rU : r≤(unitCap:ℝ)) (receipt : ∀ a∈chargeList k,Fits z r a)
    (floor : 8*(floorCap:ℝ)≤valuation z objective) : False :=
  rows_impossible (chargeList k) w h z r r0 rU receipt floor

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice
end

section
namespace DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable {n : ℕ} [NeZero n] (hk : P.size=n) (i : Fin n)
abbrev site (j : Fin n) := P.vertex (j.cast hk.symm)
omit [NeZero n] in
theorem site_mem (j : Fin n) : site M P hk j∈shellSites M.diagram.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2
abbrev vertex (j : Fin n) := site M P hk (i+j)

omit [NeZero n] in
theorem vertex_inj : Function.Injective (vertex M P hk i):=fun _ _ h=>add_left_cancel (Fin.cast_injective hk.symm (P.vertex.injective h))
theorem vertex_step (sz : n=10 ∨ n=11) (j : Fin n) : P.vertex (finRotate P.size ((i+j).cast hk.symm))=vertex M P hk i (j+1):=by
  apply congrArg P.vertex
  change finRotate P.size ((i+j).cast hk.symm)=((i+(j+1)).cast hk.symm)
  rw [←add_assoc]
  apply Fin.ext
  rcases sz with rfl|rfl <;> simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,hk]

theorem chord_not_rim (sz : n=10 ∨ n=11) (k : Fin n) (len : k=2 ∨ k=3)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) (t : Fin P.size) :
    (edgeOfAdjacent edge).val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let v:=vertex M P hk i
  have ne:=vertex_inj M P hk i
  let j:=t.cast hk-i
  have h : (i+j).cast hk.symm=t:=by
    have cancel : i+j=t.cast hk:=by dsimp only [j];abel
    exact Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val cancel)
  have v0 : P.vertex t=v j:=congrArg P.vertex h.symm
  have v1 : P.vertex (finRotate P.size t)=v (j+1):=by rw [←h];exact vertex_step M P hk i sz j
  intro eq
  apply nonconsecutive sz k len j
  apply Finset.image_injective ne
  change ({v 0,v k}:Finset _)=_ at eq
  dsimp only [v] at eq v0 v1
  simpa only [Finset.image_insert,Finset.image_singleton,←v0,←v1] using eq

/-- Extract the actual short side of a specified two- or three-step chord.
Every possible exterior face at its base would make it an original rim edge. -/
theorem cut (sz : n=10 ∨ n=11) (whole : originalBlock M.root=Q M.diagram) (upper : M.diagram.B≤18) (cap : ShortCapacity M.diagram)
    (k : Fin n) (len : k=2 ∨ k=3) (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k)) :
    ∃ W : ShellSide M.diagram,W.base=edgeOfAdjacent edge ∧
      ∀t : Fin P.size, W.base.val≠{P.vertex t,P.vertex (finRotate P.size t)}:=by
  let D:=M.diagram;let v:=vertex M P hk i
  let e:=edgeOfAdjacent edge
  have ne:=vertex_inj M P hk i
  have core (t : Fin n) : v t∈Q D:=(Finset.mem_filter.mp (site_mem M P hk (i+t))).1
  have notRim:=chord_not_rim M P hk i sz k len edge
  let F:=Finset.univ.filter fun f : D.Face=>v 0∈f.val ∧ v k∈f.val
  have cnt : F.card=2:=interior_pair_faces_card D.normalizedCover (mem_interiorSites.mp (core 0)) edge
  obtain ⟨f,g,fg,fs⟩:=Finset.card_eq_two.mp cnt
  have touches {f : D.Face} (hf : f∈F) : touch f e:=by
    obtain ⟨l,r⟩:=(Finset.mem_filter.mp hf).2
    exact Finset.insert_subset_iff.mpr ⟨l,Finset.singleton_subset_iff.mpr r⟩
  have tf : touch f e:=touches (by rw [fs];simp)
  have tg : touch g e:=touches (by rw [fs];simp)
  have inQ {a : D.Face} (t : touch a e) : a.val⊆Q D:=by
    by_contra no
    obtain ⟨j,eq⟩:=exposed M P whole e (Finset.insert_subset_iff.mpr ⟨core 0,Finset.singleton_subset_iff.mpr (core k)⟩) a t no
    exact notRim j eq
  obtain ⟨W,b⟩:=DiskCovering.N30.Lower.B17.Base16.Separator.shell_side D upper cap (D.rho_lt.trans radius_lt_upperRadius)
    (site_mem M P hk _) (site_mem M P hk _) edge fg (inQ tf) (inQ tg) tf tg
  exact ⟨W,b,fun t=>b.symm ▸ notRim t⟩

end
end DiskCovering.N30.Lower.B17.Base16.Separator.SmallSide
end
