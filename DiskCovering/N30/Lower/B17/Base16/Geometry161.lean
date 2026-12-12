module

public import DiskCovering.N30.Lower.B17.Base16.Geometry011
public import DiskCovering.N30.Lower.B17.Base16.Geometry160
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open Root (radius)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)
def ownerPort (u : RunPort R) := path D (R.base u.1) u.2.val

theorem port_bijection (hb : D.B=16) : Function.Bijective (ownerPort R):=by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro u v eq
    have edge (q : RunPort R) :
        (D.boundary.owner (ownerPort R q),D.boundary.owner (D.boundary.next (ownerPort R q)))
        ∈directedEdges (positiveTriangle (fanFace R q.1 q.2)):=by
      simpa only [ownAt,ownerPort,path_step,Bool.false_eq_true,ite_false] using (fan_oriented R q.1 q.2).side
    have e:=edge u
    rw [eq] at e
    exact fan_inj R hb (directed_edge_unique D.normalizedCover _ _ _ e (edge v))
  · simp [RunPort,Fintype.card_sigma,R.mass,hb]

variable {ρ : ℝ} (M : StrictModel ρ)
variable {o : Fin (((Classification.MinimumStress.original M).val).B)} {v : Fin (((Classification.MinimumStress.original M).val).m)} (L : Ring ((Classification.MinimumStress.original M).val) o v)
local notation "site" => originalCenter M
local notation "area" => B15.PositiveCells.OriginalRows.originalArea M
def shellPos (s : Fin L.K) :=site (L.shell s)
def ownerPos (s : Fin L.K) (j : ℕ) :=site (ownAt (Classification.MinimumStress.original M).val (L.base s) j)
def legCross (s : Fin L.K) (j : ℕ) :=cross (shellPos M L s) (ownerPos M L s j)
def rimCross (s : Fin L.K) (j : ℕ) :=cross (ownerPos M L s j) (ownerPos M L s (j+1))
def shellCross (s : Fin L.K) := cross (shellPos M L s) (shellPos M L (following L s))

private theorem det (a b c : Point) : orient a b c=cross a b+cross b c+cross c a:=by dsimp [orient,vsub,cross];ring
private theorem switch_cross (a b : Point) : cross a b = -cross b a:=by dsimp [cross];ring

theorem port_flux (s : Fin L.K) (j : Fin (L.count s)) : 2*area (fanFace L s j)=
    rimCross M L s j.val+legCross M L s j.val-legCross M L s (j.val+1):=by
  have tags:=source_area M (fan_oriented L s j)
  change orient (ownerPos M L s j.val) (ownerPos M L s (j.val+1)) (shellPos M L s)/2=_ at tags
  rw [det,switch_cross (ownerPos M L s (j.val+1)) (shellPos M L s)] at tags
  dsimp only [rimCross,legCross]
  linarith only [tags]

theorem tip_flux (s : Fin L.K) : 2*area (tipFace L s)=
    legCross M L s (L.count s)-legCross M L (following L s) 0-shellCross M L s:=by
  have tags:=source_area M (flank L s).1
  let t:=following L s
  have join : ownerPos M L s (L.count s)=ownerPos M L t 0:=by
    change site ((((Classification.MinimumStress.original M).val).boundary.owner) (path (Classification.MinimumStress.original M).val (L.base s) (L.count s)))=
      site ((((Classification.MinimumStress.original M).val).boundary.owner) (L.base t))
    dsimp only [t]; rw [following, L.next]
  change orient (shellPos M L s) (ownerPos M L t 0) (shellPos M L t)/2=_ at tags
  rw [det,switch_cross (ownerPos M L t 0) (shellPos M L t),switch_cross (shellPos M L t) (shellPos M L s)] at tags
  dsimp only [legCross,shellCross]
  rw [join]
  linarith only [tags]

private theorem sweepSum (g w : ℕ→ℝ) (k : ℕ) :
    (∑j : Fin k,(g j.val+w j.val-w (j.val+1)))=(∑j : Fin k,g j.val)+w 0-w k:=by
  change (∑j : Fin k,(fun j : ℕ=>g j+w j-w (j+1)) j.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun j=>g j+w j-w (j+1)) k,Fin.sum_univ_eq_sum_range g k]
  induction k with
  | zero=>simp
  | succ k ih=>rw [Finset.sum_range_succ,Finset.sum_range_succ,ih];ring

theorem strand_flux (s : Fin L.K) :
    (∑ j : Fin (L.count s),2*area (fanFace L s j))+2*area (tipFace L s)=
      (∑ j : Fin (L.count s),rimCross M L s j.val)+legCross M L s 0-legCross M L (following L s) 0-shellCross M L s:=by
  simp only [port_flux,tip_flux,sweepSum]
  ring

theorem whole_flux (hb : (((Classification.MinimumStress.original M).val).B)=16) :
    2*(∑f∈collarSet L,area f)+(∑s,shellCross M L s)=2*∑f,area f:=by
  have strands:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>strand_flux M L i)
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at strands
  have close:=Equiv.sum_comp (finRotate L.K) (fun z=>legCross M L z 0)
  change (∑s,legCross M L (following L s) 0)=_ at close
  have collar : 2*(∑f∈collarSet L,area f)=
      (∑s,∑j : Fin (L.count s),2*area (fanFace L s j))+(∑s,2*area (tipFace L s)):=by
    rw [collarSet,Finset.sum_image (source_inj L hb).injOn,Finset.mul_sum]
    change (∑u : RunPort L ⊕ Fin L.K,2*area (sourceFace L u))=_
    rw [Fintype.sum_sum_type,Fintype.sum_sigma]; rfl
  let whole (i : Fin (((Classification.MinimumStress.original M).val).B)):=cross (site ((((Classification.MinimumStress.original M).val).boundary.owner) i)) (site ((((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) i)))
  let E:=Equiv.ofBijective (ownerPort L) (port_bijection L hb)
  have completed:=E.sum_comp whole
  change (∑j : RunPort L,whole (ownerPort L j))=_ at completed
  rw [Fintype.sum_sigma] at completed
  have roll (s : Fin L.K) (j : Fin (L.count s)) : whole (ownerPort L ⟨s,j⟩)=rimCross M L s j.val:=by
    simp only [whole,ownerPort,rimCross,ownerPos,ownAt,path_step]
  simp_rw [roll] at completed
  have disc : (1/2)*∑i,whole i=∑f,area f:=B15.PositiveCells.OriginalRows.all_face_area M
  linarith only [strands,close,collar,completed,disc]

theorem inner_ledger (hb : (((Classification.MinimumStress.original M).val).B)=16) (hn : (((Classification.MinimumStress.original M).val).m)=30) :
    (∑s,shellCross M L s)/2=(∑ f∈Finset.univ\collarSet L,area f) ∧
    (∑s,shellCross M L s)/2≤(26-(L.K:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2:=by
  have flux:=whole_flux M L hb
  have partition:=Finset.sum_sdiff (Finset.subset_univ (collarSet L)) (f:=B15.PositiveCells.OriginalRows.originalArea M)
  have value : (∑s,shellCross M L s)/2=(∑ f∈Finset.univ\collarSet L,area f):=by linarith only [flux,partition]
  have bound (f : (((Classification.MinimumStress.original M).val).Face)) : area f≤(triCap:ℝ)*(optimalRadius M.count)^2:=
    (B15.PositiveCells.OriginalRows.face_upper_precise M f).trans (mul_le_mul_of_nonneg_right
      (by norm_num [B15.Annulus.tri,triCap]) (sq_nonneg _))
  have cap:=Finset.sum_le_sum (s:=Finset.univ\collarSet L) (fun i _=>bound i)
  have total:=(diagram_faces (Classification.MinimumStress.original M).val).2
  have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42:=by have h:Fintype.card (((Classification.MinimumStress.original M).val).Face)=(((Classification.MinimumStress.original M).val).faces.card):=Fintype.card_coe _;omega
  have size:=L.size
  have card : (Finset.univ\collarSet L).card=26-L.K:=by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,all,collar_size L hb];omega
  rw [Finset.sum_const,nsmul_eq_mul,card,Nat.cast_sub (by omega : L.K≤26)] at cap
  exact ⟨value,by rw [value];push_cast at cap;linarith only [cap]⟩

variable {w : Leg ((Classification.MinimumStress.original M).val)→ℝ}
def OriginalArea (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (_F : Double.PairedTen.Six M C h B f g) (R : Ring (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) B.middle),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧ Far.atEnds R ∧ Far.zeroArms R ∧ Function.Injective (sourceFace R) ∧
      Function.Bijective (ownerPort R) ∧ (collarSet R).card=16+R.K ∧ (Finset.univ\collarSet R).card=26-R.K ∧
      (∑s,shellCross M R s)/2=(∑ f∈Finset.univ\collarSet R,area f) ∧
      (∑s,shellCross M R s)/2≤(26-(R.K:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2

theorem original_area (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    OriginalArea M w:=by
  intro C six two
  obtain ⟨B,f,g,F,R,fill,ends,arms,inj,card,rest⟩:=original_collar M hn hB S A C six two
  have hb : (((Classification.MinimumStress.original M).val).B)=16:=M.trace_initial.symm ▸ hB
  exact ⟨B,f,g,F,R,fill,ends,arms,inj,port_bijection R hb,card,rest,inner_ledger M R hb (M.trace_initial.symm ▸ hn)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price LongCells.Double LongCells.Double.Source
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

def vertex (rev : Bool) (j : ℕ) := originalSite M (P.vertex (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev j))
def rimFace (rev : Bool) (j : ℕ) :=
  originalFace M (P.outsideFace (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (if rev then j+1 else j)))

def witnessSlot (size j : ℕ) := if j=0 then 38 else if j+1=size then 37 else 39+(size-3)+(j-1)

def coordinates (rev : Bool) (v : Site) : Point :=
  let site:=fun j=>originalCenter M (vertex M P T Z rev j)
  let rim:=fun j=>originalWitness M (rimFace M P T Z rev j)
  if v.val=32 then originalWitness M (originalFace M (Classification.EighteenFan.OuterPairs.atom M P T.full Z.root Z.seam))
  else if v.val=33 then site 0
  else if v.val=34 then originalWitness M (originalFace M (Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P T.full Z)))
  else if v.val=35 then site (P.size-1)
  else if v.val=36 then site 1
  else if v.val=37 then rim (P.size-1)
  else if v.val=38 then rim 0
  else if v.val<39+(P.size-3) then site (2+(v.val-39))
  else rim (1+(v.val-(39+(P.size-3))))

def originalChart (hb : (((original M).val).B)=16) (rev : Bool) :=
  circleChart M hb (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.origin M P T.full Z hb rev) rev (coordinates M P T Z rev)

private theorem inner (hb : (((original M).val).B)=16) (rev : Bool) (n : ℕ) (lo : 32≤n) (hi : n<96) :
    originalChart M P T Z hb rev (node n)=reflect rev (coordinates M P T Z rev (node n)) := by
  simp [originalChart,circleChart,node,Nat.mod_eq_of_lt hi,show ¬n<16 by omega,show ¬n<32 by omega]

theorem shellAt (hb : (((original M).val).B)=16) (rev : Bool) (j : Fin P.size) :
    originalChart M P T Z hb rev (node (shell P.size j.val))=placed M rev (vertex M P T Z rev j.val) := by
  have size:=T.sizes
  have room:=j.isLt
  by_cases zero : j.val=0
  · rw [show shell P.size j.val=33 by simp [shell,zero],inner M P T Z hb rev 33 (by decide) (by decide)]
    simp [zero,coordinates,node,placed]
  by_cases one : j.val=1
  · rw [show shell P.size j.val=36 by simp [shell,one],inner M P T Z hb rev 36 (by decide) (by decide)]
    simp [one,coordinates,node,placed]
  by_cases last : j.val+1=P.size
  · rw [show shell P.size j.val=35 by simp [shell,zero,one,last],inner M P T Z hb rev 35 (by decide) (by decide)]
    simp [coordinates,node,placed,show P.size-1=j.val by omega]
  let x:=39+(j.val-2)
  have addr : shell P.size j.val=x := by simp [shell,zero,one,last,x]
  have lo : 39≤x := by dsimp [x];omega
  have hi : x<39+(P.size-3) := by dsimp [x];omega
  have bound : x<96:=by omega
  rw [addr,inner M P T Z hb rev x (by omega) bound]
  simp [coordinates,node,Nat.mod_eq_of_lt bound,show x≠32 by omega,show x≠33 by omega,show x≠34 by omega,show x≠35 by omega,
    show x≠36 by omega,show x≠37 by omega,show x≠38 by omega,hi,show 2+(x-39)=j.val by dsimp [x];omega,placed]

theorem faceAt (hb : (((original M).val).B)=16) (rev : Bool) (j : Fin P.size) :
    originalChart M P T Z hb rev (node (witnessSlot P.size j.val))=witness M rev (rimFace M P T Z rev j.val) := by
  have size:=T.sizes
  have room:=j.isLt
  by_cases zero : j.val=0
  · rw [show witnessSlot P.size j.val=38 by simp [witnessSlot,zero],inner M P T Z hb rev 38 (by decide) (by decide)]
    simp [zero,coordinates,node,witness]
  by_cases last : j.val+1=P.size
  · rw [show witnessSlot P.size j.val=37 by simp [witnessSlot,zero,last],inner M P T Z hb rev 37 (by decide) (by decide)]
    simp [coordinates,node,witness,show P.size-1=j.val by omega]
  let x:=39+(P.size-3)+(j.val-1)
  have addr : witnessSlot P.size j.val=x := by simp [witnessSlot,zero,last,x]
  have lo : 39+(P.size-3)≤x := by dsimp [x];omega
  have bound : x<96:=by dsimp [x];omega
  rw [addr,inner M P T Z hb rev x (by omega) bound]
  simp [coordinates,node,Nat.mod_eq_of_lt bound,show x≠32 by omega,show x≠33 by omega,show x≠34 by omega,show x≠35 by omega,
    show x≠36 by omega,show x≠37 by omega,show x≠38 by omega,not_lt_of_ge lo,
    show 1+(x-(39+(P.size-3)))=j.val by dsimp [x];omega,witness]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
