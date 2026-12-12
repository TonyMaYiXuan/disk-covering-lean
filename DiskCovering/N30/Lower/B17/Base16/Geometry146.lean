module

public import DiskCovering.N30.Lower.B17.Base16.Geometry023
public import DiskCovering.N30.Lower.B17.Base16.Geometry126
public import DiskCovering.N30.Lower.B17.Base16.Geometry145
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.Basic (cross sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source Energy.Graph.IntegerGram
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (original M).val.B=16)
local notation "array" => z M K hb
local notation "r" => optimalRadius M.count

theorem nearest {a b c : Fin (((original M).val).m)} (R : Root M rev a b c) (j : Fin (((original M).val).m)) :
    r^2≤sqDist (witness M rev R.face) (placed M rev j):=by
  let v : {i : Fin (((original M).val).m) // i∈R.face.val}:=⟨R.extra,R.mark.third⟩
  have eq:=R.exactLeg v
  rw [←eq]
  simp only [witness,placed,reflect_dist]
  rw [←world_tip M R.face,←world_site M v.val,←world_site M j]
  simp only [world,sqDist_scale]
  exact mul_le_mul_of_nonneg_left (tip_nearest M (.inl ⟨R.face,v⟩) j) (sq_nonneg _)

theorem empty_circle (q : RootFace) (hq : q∈cap.roots) :
    r^2≤sqDist (array (node q.w)) (array (node q.opposite)):=by
  let a:=SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb
  let ch:=sixChunk M K
  let emp:Chunk M:=⟨[],[]⟩
  have slots:=first_slots M hb a rev ch emp (by change 32+8≤96;decide)
  change q∈[⟨33,(16,32,35),17⟩,⟨34,(32,19,36),18⟩] at hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · change r^2≤sqDist (array (node 33)) (array (own 1))
    rw [show array (node 33)=witness M rev K.left.face from slots 1 _ rfl,owner_coord]
    exact nearest M K.left _
  · change r^2≤sqDist (array (node 34)) (array (own 2))
    rw [show array (node 34)=witness M rev K.right.face from slots 2 _ rfl,owner_coord]
    exact nearest M K.right _

variable (B : Wired M (z M K hb) cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face])

include B in
theorem roots_fixed {v : Vec} (hv : v∈rootRods) : valuation array (formRod v)=8*r^2:=by
  obtain ⟨q,hq,hv⟩:=List.mem_flatMap.mp hv
  obtain ⟨n,mem,rfl⟩:=List.mem_map.mp hv
  obtain ⟨_,_,E⟩:=partner B.rootRows hq
  rw [distVec,distance,E.rods n mem];norm_num

include B in
theorem seed_paid {v : Vec} (hv : v∈seedRods) : valuation array (formRod v)≤8*r^2:=by
  rcases List.mem_append.mp hv with heads|mir
  · rcases List.mem_append.mp heads with root|capRow
    · exact (roots_fixed M K hb B root).le
    · obtain ⟨⟨q,j⟩,listed,leg⟩:=List.mem_flatMap.mp capRow
      obtain ⟨_,_,E⟩:=partner B.capRows (List.mk_add_mem_zipIdx_iff_getElem?.mpr (List.mem_zipIdx_iff_getElem?.mp listed))
      obtain ⟨n,mem,rfl⟩:=List.mem_map.mp leg
      rw [distVec,distance];push_cast;linarith only [E.rods n mem]
  · obtain ⟨q,mem,rfl⟩:=List.mem_map.mp mir
    obtain ⟨_,_,E⟩:=partner B.rootRows mem
    rw [Double.LocalLedger.image_mirror];linarith only [E.mirrored]

include B in
theorem signs {t : Tri} (mem : t∈baseFaces ∨ t∈cap.roots.flatMap Double.Layout.support) :
    0≤Double.LocalLedger.turn array t:=by
  have root (q : RootFace) (h : q∈cap.roots) : 0≤Double.LocalLedger.turn array q.tri:=by
    obtain ⟨u,_,E⟩:=partner B.rootRows h
    let a:=q.tri.1
    let b:=q.tri.2.1
    let c:=q.tri.2.2
    have one:=E.positive (a,b,q.w) (by simp [Double.Layout.support,a,b])
    have two:=E.positive (b,c,q.w) (by simp [Double.Layout.support,b,c])
    have three:=E.positive (c,a,q.w) (by simp [Double.Layout.support,c,a])
    have sum : Double.LocalLedger.turn array q.tri=Double.LocalLedger.turn array (a,b,q.w)+
        Double.LocalLedger.turn array (b,c,q.w)+Double.LocalLedger.turn array (c,a,q.w):=by
      dsimp [Double.LocalLedger.turn,orient,cross,vsub,a,b,c];ring
    rw [sum];linarith only [one,two,three]
  rcases mem with seed|supp
  · rcases List.mem_append.mp seed with head|tail
    · obtain ⟨i,hi⟩:=List.mem_iff_get.mp head
      have get : cap.faces[i.val]?=some t:=List.getElem?_eq_some_iff.mpr ⟨i.isLt,hi⟩
      exact (partner B.capRows (List.mk_add_mem_zipIdx_iff_getElem?.mpr get)).choose_spec.2.positive
    · obtain ⟨q,mem,rfl⟩:=List.mem_map.mp tail
      exact root q mem
  · obtain ⟨q,hit,supp⟩:=List.mem_flatMap.mp supp
    exact (partner B.rootRows hit).choose_spec.2.positive t supp

private theorem power_codes : (cap.ends++cap.radial).all (fun p=>decide (PowerAt cap p))=true:=by decide +kernel
private theorem turn_codes : (cornersOfChain cap.chain).all (fun q=>decide (TurnAt cap q))=true:=by decide +kernel

theorem power_paid (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (L : PathMap M C rev array cap)
    (v q : ℕ) (charge : (v,q)∈cap.ends++cap.radial ∨ (∃ j : Fin 16,v=16+j.val ∧ q=1)) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r (wall v q):=by
  have unit : sqNorm (array (pin 0))=1:=(original_ring M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev 0).1
  have pay : sqNorm (array (node v))+(q:ℝ)*r^2≤1:=by
    rcases charge with mem|⟨j,rfl,rfl⟩
    · exact power_row M hB S C L (of_decide_eq_true (List.all_eq_true.mp power_codes _ mem))
    · rw [show node (16+j.val)=own j.val by simp [own,Nat.mod_eq_of_lt j.isLt],owner_coord,placed]
      have norm (p : Point) : sqNorm (reflect rev p)=sqNorm p:=by cases rev <;> simp [reflect,sqNorm]
      rw [norm];simpa using world_wall M _
  simp only [Fits,wall,SixRing.Bank.wall,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation array (diag (node v)++neg (diag (pin 0)))≤8*(0+r^2*((-(q:ℚ):ℚ):ℝ))
  dsimp only [valuation];rw [value_append,neg,value_scale]
  change valuation array (diag (node v))+(-1:ℤ)*valuation array (diag (pin 0))≤8*(0+r^2*((-(q:ℚ):ℚ):ℝ))
  rw [diagonal,diagonal,unit]
  push_cast
  nlinarith only [pay]

theorem clockwise (L : PathMap M C rev array cap) {q : Tri} (mem : q∈cornersOfChain cap.chain) :
    valuation array (triangle q)≤0:=by
  have h:=turn_row M C L (of_decide_eq_true (List.all_eq_true.mp turn_codes q mem))
  rw [show valuation array (triangle q)=4*Double.LocalLedger.turn array q from triangle_value array _ _ _]
  linarith only [h]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price OneEar.TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count

def switch (t : Fin M.diagram.B) : Fin (((original M).val).B) := M.trace_initial.symm ▸ t

private theorem inc_transfer {k : ℕ} {H J : RadialStrictVoronoiCover k radius} (eq : H=J)
    {t : Fin H.B} {z : Fin H.m} {f : H.Face} (inside : z∈H.interiorSites)
    (a : H.boundary.owner t∈f.val) (b : H.boundary.owner (H.boundary.next t)∈f.val) (c : z∈f.val) :
    let s : Fin J.B:=eq ▸ t
    let g : J.Face:=eq ▸ f
    let u : Fin J.m:=eq ▸ z
    u∈J.interiorSites ∧ J.boundary.owner s∈g.val ∧ J.boundary.owner (J.boundary.next s)∈g.val ∧ u∈g.val ∧
      J.boundary.owner s=(eq ▸ H.boundary.owner t) ∧
      J.boundary.owner (J.boundary.next s)=(eq ▸ H.boundary.owner (H.boundary.next t)) := by
  subst J
  exact ⟨inside,a,b,c,rfl,rfl⟩

theorem front_mirror (R : OneEar.FourChart.OrdinaryRods M) {t : Fin M.diagram.B} {z : Fin M.diagram.m} {f : M.diagram.Face}
    (inside : z∈M.diagram.interiorSites) (a : M.diagram.boundary.owner t∈f.val) (b : M.diagram.boundary.owner (M.diagram.boundary.next t)∈f.val)
    (c : z∈f.val) (rev : Bool) :
    let A:=placed M rev (originalSite M (M.diagram.boundary.owner t))
    let B:=placed M rev (originalSite M (M.diagram.boundary.owner (M.diagram.boundary.next t)))
    let p:=reflect rev (originalPin M (switch M t))
    sqDist (placed M rev (originalSite M z)) (A.1+B.1-p.1,A.2+B.2-p.2)≤r^2 := by
  obtain ⟨inner,l,h,mem,x,y⟩:=inc_transfer M.trace_initial.symm inside a b c
  have ox : (((original M).val).boundary.owner) (switch M t)=originalSite M (M.diagram.boundary.owner t):=x
  have oy : (((original M).val).boundary.owner) ((((original M).val).boundary.next) (switch M t))=
      originalSite M (M.diagram.boundary.owner (M.diagram.boundary.next t)):=y
  have out:=R (switch M t) (originalFace M f) (originalSite M z) inner l h mem rev
  dsimp only at out ⊢
  rw [ox,oy] at out
  exact out

variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

def names (i : Fin P.size) (n : width M P full i=3) : List M.diagram.Face :=
  [face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z),atom M P full Z.root Z.seam]++
  List.ofFn (fun j : Fin 3=>atom M P full i (j.cast n.symm))++[P.outsideFace (previous P i),P.outsideFace i]

structure CoreAmounts (z : Site→Point) (ear kernel : (((original M).val).Face)) : Prop where
  cap : 4*LongCells.Double.LocalLedger.turn z (16,17,18)=8*B15.PositiveCells.OriginalRows.originalArea M ear
  root : 4*LongCells.Double.LocalLedger.turn z (16,18,33)=8*B15.PositiveCells.OriginalRows.originalArea M kernel

theorem core_amounts {z : Site→Point} {e f : (((original M).val).Face)} (bill : Wired M z (four 0 32) 34 [e] [f]) :
    CoreAmounts M z e f := by
  have cap:=bill.capRows
  have root:=bill.rootRows
  change List.Forall₂ _ [((16,17,18),34)] [e] at cap
  change List.Forall₂ (RootBill M (z:=z)) [⟨32,(16,18,33),17⟩] [f] at root
  exact ⟨(List.forall₂_cons.mp cap).1.area,(List.forall₂_cons.mp root).1.area⟩

structure PaidFan (i : Fin P.size) (n : B15.PositiveCells.ShellFan.width M P full i=3)
    (k : ℕ) (z : Site→Point) : Prop where
  fan : FanRows k z r
  exactSum : ((selected k).map (fun f=>4*LongCells.Double.LocalLedger.turn z f)).sum=
    ((names M P full Z i n).map (fun f=>8*B15.PositiveCells.OriginalRows.originalArea M (originalFace M f))).sum
  nonnegative : ∀ f∈selected k,0≤LongCells.Double.LocalLedger.turn z f

theorem original_names (i : Fin P.size) (n : width M P full i=3) (H : Patch M P full Z i n) :
    ((names M P full Z i n).map (originalFace M)).toFinset.card=7 := by
  have source : (names M P full Z i n).toFinset=faces M P full Z i n := by
    ext f
    simp only [names,faces,List.mem_toFinset,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_ofFn,Finset.mem_insert,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,
      Finset.mem_univ,true_and]
    tauto
  have inject {k : ℕ} {A B : RadialStrictVoronoiCover k radius} (eq : A=B) :
      Function.Injective (fun f : A.Face=>(eq ▸ f : B.Face)) := by subst B;exact Function.injective_id
  let l:=names M P full Z i n
  have image : (l.map (originalFace M)).toFinset=l.toFinset.image (originalFace M) := by
    ext f;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image]
  change (l.map (originalFace M)).toFinset.card=7
  have inj : Function.Injective (originalFace M) := inject M.trace_initial.symm
  rw [image,Finset.card_image_of_injective _ inj,source,H.count]

/-- Slot numbers 35--39 are fixed by the same nonroot fan, including the
two original face witnesses. They can be attached to the four-rod chart
before the global reflection is chosen. -/
def tail (i : Fin P.size) (rev : Bool) (v : Site) : Point :=
  if v.val=35 then originalCenter M (originalSite M (P.vertex i))
  else if v.val=36 then originalCenter M (originalSite M (P.vertex (if rev then finRotate P.size i else previous P i)))
  else if v.val=37 then originalCenter M (originalSite M (P.vertex (if rev then previous P i else finRotate P.size i)))
  else if v.val=38 then originalWitness M (originalFace M (if rev then P.outsideFace i else P.outsideFace (previous P i)))
  else originalWitness M (originalFace M (if rev then P.outsideFace (previous P i) else P.outsideFace i))

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end
