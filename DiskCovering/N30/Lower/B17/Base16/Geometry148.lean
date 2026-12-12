module

public import DiskCovering.N30.Lower.B17.Base16.Geometry147
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

structure Ring {n : ℕ} (D : RadialStrictVoronoiCover n radius) (a : Fin D.B) (x : Fin D.m) where
  K : ℕ
  size : 10≤K ∧ K≤12
  shell : Fin K ↪ Fin D.m
  mark : Fin K
  at_mark : shell mark=x
  interior : ∀s,shell s∈D.interiorSites
  count : Fin K→ℕ
  width : ∀s,count s≤3
  center : count mark=3
  mass : (∑s,count s)=16
  shell_image : Finset.univ.image shell=shellSites D.center
  inner_faces : (Classification.B17Profile.SeventeenProfile.layer D D.interiorSites 3).card+K=26
  base : Fin K→Fin D.B
  origin : base mark=a
  next : ∀s,base (finRotate K s)=path D (base s) (count s)
  soo : ∀s (j : ℕ),j<count s →
    let l:=path D (base s) j
    let r:=path D (base s) (j+1)
    ∃f : D.Face,f.val={shell s,O D l,O D r} ∧ (O D l,O D r)∈directedEdges (positiveTriangle f)
  sso : ∀s,let o:=O D (base (finRotate K s))
    ∃f : D.Face,f.val={shell s,shell (finRotate K s),o} ∧ (shell (finRotate K s),shell s)∈directedEdges (positiveTriangle f)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
local notation "D" => M.diagram
local notation "full" => T.full

theorem marked {a : Fin M.diagram.B} (G : Bridge D a (path D a 3)) (hb : M.diagram.B=16) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D G 0)
    (lim : ∀s,width M P full s≤3) :
    ∃s : Fin P.size,P.vertex s=G.middle ∧ width M P full s=3 ∧ DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s=a:=by
  have face (i : Fin 3) : ∃f : M.diagram.Face,G.middle∈f.val ∧
      (O D (path D a i.val),O D (path D a (i.val+1)))∈directedEdges (positiveTriangle f):=by
    obtain ⟨f,_,_,H⟩:=six_cap D G hb false false fill i
    fin_cases i <;> exact ⟨f,H.third,H.side⟩
  have receipt (i : Fin 3) : ∃q : Port M P full,P.vertex q.1=G.middle ∧ left M P full q.1 q.2=path D a i.val ∧
      right M P full q.1 q.2=path D a (i.val+1):=by
    obtain ⟨f,hx,edge⟩:=face i
    obtain ⟨q,pos,_,l,r⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.receiver M P full f G.inside hx edge
    exact ⟨q,pos,l,r⟩
  obtain ⟨⟨s,i⟩,sx,lo,il⟩:=receipt 0
  obtain ⟨⟨t,j⟩,tx,jr,jl⟩:=receipt 1
  obtain ⟨⟨u,k⟩,ux,kr,_⟩:=receipt 2
  have st:=P.vertex.injective (sx.trans tx.symm)
  have su:=P.vertex.injective (sx.trans ux.symm)
  dsimp only at st su
  subst t;subst u
  have ij:=congrArg Fin.val (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.serial_injective M P full s (il.trans jr.symm))
  have jk:=congrArg Fin.val (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.serial_injective M P full s (jl.trans kr.symm))
  change i.val+1=j.val at ij
  change j.val+1=k.val at jk
  have K:=k.isLt
  have max:=lim s
  have size : width M P full s=3:=by omega
  have zero : i.val=0:=by omega
  have orig:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P full T.ears_le_one s i.val i.isLt.le
  change left M P full s i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset M P full s i.val) at orig
  rw [zero] at orig
  have same : left M P full s i=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P s:=by simpa [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset,path] using orig
  exact ⟨s,sx,size,same.symm.trans lo⟩

include T in
theorem walk {a : Fin M.diagram.B} (G : Bridge D a (path D a 3)) (hb : M.diagram.B=16) (hn : M.diagram.m=30)
    (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D G 0) (no : ∀e : M.diagram.Face,¬IsOwnerFace D e) : Nonempty (Ring D a G.middle):=by
  let H:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P full hb hn.le T.ears_le_one
  have unit (s : Fin P.size) (j : Fin (width M P full s)) : jump M P full s j=1:=by
    rcases H.at_step s j with ⟨one,_⟩|⟨_,ear⟩
    · exact one
    · exact (no _ ear.pure).elim
  have offset (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
      DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.offset M P full i k=k:=by
    have payment (j : ℕ) (small : j<k) : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.cost M P full i j=1:=by
      simp only [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.cost,dite_eq_left (small.trans_le fit),unit]
    change (∑j∈Finset.range k,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.cost M P full i j)=k
    calc
      _ = ∑_j∈Finset.range k,1:=Finset.sum_congr rfl (fun j hj=>payment j (Finset.mem_range.mp hj))
      _ = _:=by simp
  have fullWidth (s : Fin P.size) : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full s=width M P full s:=offset s _ le_rfl
  have lim (s : Fin P.size) : width M P full s≤3:=fullWidth s ▸ H.cap s
  obtain ⟨s,sx,three,start⟩:=marked M P T G hb fill lim
  have fullSum : (∑s,width M P full s)=16:=by simpa only [fullWidth] using H.word
  have next (v : Fin P.size) : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P (finRotate P.size v)=index M P v:=by
    unfold DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first;exact congrArg (index M P) ((finRotate P.size).symm_apply_apply v)
  have siteAt (v : Fin P.size) (j : ℕ) (h : j≤width M P full v) :
      site M P full v ⟨j,by have :=length_three M P full v;unfold width at h;omega⟩=
        path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P v) j:=by
    simpa only [offset v j h] using DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.serial_at M P full T.ears_le_one v j h
  have shell_image : Finset.univ.image P.vertex=shellSites M.diagram.center:=by
    rw [P.vertex_image,full]
    exact Finset.inter_eq_right.mpr (fun i hi=>(Finset.mem_filter.mp hi).1)
  have inner_faces : (Classification.B17Profile.SeventeenProfile.layer D M.diagram.interiorSites 3).card+P.size=26:=by
    rw [Classification.B17Profile.SeventeenProfile.core_card,←DiskCovering.N30.Lower.B17.Base16.B16.Leaf.original_block M hb hn.le]
    have partition:=T.marked.shape.partition
    have total:=T.partition
    have count:=T.marked.shape.faces
    omega
  refine ⟨⟨P.size,T.sizes,P.vertex,s,sx,fun v=>originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem v)).1,
    width M P full,lim,three,fullSum,shell_image,inner_faces,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P,start,?_,?_,?_⟩⟩
  · intro v;rw [next];exact (last_serial M P full v).symm.trans (siteAt v _ le_rfl)
  · intro v j hj
    let slot : Fin (width M P full v):=⟨j,hj⟩
    obtain ⟨labels,_,turn⟩:=atom_incidence M P full v slot
    have l : left M P full v slot=path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P v) j:=siteAt v j hj.le
    have r : right M P full v slot=path D (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first M P v) (j+1):=siteAt v _ hj
    exact ⟨atom M P full v slot,by rwa [l,r] at labels,by rwa [l,r] at turn⟩
  · intro v
    refine ⟨P.outsideFace v,?_,P.outside_edge v⟩
    rw [next,P.outside_vertices,show O M.diagram (index M P v)=P.support v from DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq _ _ _]

variable {w : Leg (original M).val→ℝ}

theorem on_original (hn : M.diagram.m=30) (hb : M.diagram.B=16) :
    let G₀:=(original M).val
    ∀ (a : Fin G₀.B) (G : Bridge G₀ a (path G₀ a 3)),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling G₀ G 0 →
      (∀e : G₀.Face,¬IsOwnerFace G₀ e) → Nonempty (Ring G₀ a G.middle):=by
  rw [show (original M).val=M.diagram from M.trace_initial]
  obtain ⟨P,T⟩:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.physical M hn hb
  intro _ a G fill no
  exact walk M P T G hb hn fill no

def OriginalRing (w : Leg (original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g,Double.PairedTen.Six M C six B f g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∧
      Nonempty (Ring (original M).val ((original M).val.boundary.next C.first) B.middle)

theorem original (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    OriginalRing M w:=by
  intro C six two
  obtain ⟨B,f,g,F,fill,_⟩:=SixRing.Bank.only_plain M hn hb S A C six two
  exact ⟨B,f,g,F,fill,on_original M hn hb _ B fill (no_outer M hn hb S A C six two)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress
open Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

theorem address {n : ℕ} {A B : RadialStrictVoronoiCover n radius} (eq : A=B) (s : Fin A.B) (j : ℕ) :
    (eq ▸ A.boundary.owner (path A s j) : Fin B.m)=B.boundary.owner (path B (eq ▸ s) j) ∧
      (eq ▸ path A s j : Fin B.B)=path B (eq ▸ s) j := by subst B;exact ⟨rfl,rfl⟩

theorem recover {n : ℕ} {A B : RadialStrictVoronoiCover n radius} (eq : A=B) (s : Fin A.B) :
    (eq.symm ▸ (eq ▸ s : Fin B.B) : Fin A.B)=s := by subst B;rfl

theorem afterFirst (hb : (((original M).val).B)=16) (s : Fin (((original M).val).B)) (j : ℕ) :
    path (original M).val ((((original M).val).boundary.next) s) j=idx M hb (s.cast hb) false (j+1:ℕ) := by
  apply Fin.ext
  simp only [path,finRotate_iterate_val,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate,finRotate_val,
    idx,order,Equiv.coe_fn_mk,Fin.val_cast,Fin.val_add,Fin.val_natCast,Nat.mod_add_mod]
  have h1 : (s.val+1+j)%(((original M).val).B)=(s.val+1+j)%16:=congrArg ((s.val+1+j)%·) hb
  rw [h1,Nat.add_mod_mod]
  congr 1
  omega

theorem trace_addresses (hb : (((original M).val).B)=16) (s : Fin (((original M).val).B)) (i : Fin P.size) (k : ℕ)
    (root : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=(M.trace_initial ▸ (((original M).val).boundary.next) s))
    (start : first M P i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) k) (j : ℕ) :
    originalSite M (rimOwner M P i j)=(((original M).val).boundary.owner) (idx M hb (s.cast hb) false (k+j+1:ℕ)) ∧
    phase M P i j=idx M hb (s.cast hb) false (k+j+1:ℕ) := by
  let a:=s.cast hb
  let q:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z
  have h_orig : switch M q=(((original M).val).boundary.next) s := by
    change (M.trace_initial.symm ▸ DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z : Fin (((original M).val).B))=_
    rw [root,recover]
  have composed : path D (first M P i) j=path D q (k+j):=by rw [start,B15.PositiveCells.ShellFan.path_add M]
  change originalSite M (M.diagram.boundary.owner (path D (first M P i) j))=_ ∧ switch M (path D (first M P i) j)=_
  rw [composed]
  have e:=address M.trace_initial.symm q (k+j)
  change originalSite M (M.diagram.boundary.owner (path D q (k+j)))=(((original M).val).boundary.owner) (path (original M).val (switch M q) (k+j)) ∧
    switch M (path D q (k+j))=path (original M).val (switch M q) (k+j) at e
  simpa only [h_orig,afterFirst M hb] using e

theorem forward_frame (hb : (((original M).val).B)=16) (s : Fin (((original M).val).B)) (y : Site→Point) (i : Fin P.size) (k : ℕ)
    (root : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=(M.trace_initial ▸ (((original M).val).boundary.next) s))
    (start : first M P i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) k) :
    Frame M P i k (circleChart M hb (s.cast hb) false y) := by
  let a:=s.cast hb
  let z:=circleChart M hb a false y
  have actual:=trace_addresses M P full Z hb s i k root start
  constructor
  · intro j _
    let t : Fin 16:=((k+j:ℕ):Fin 16)
    have tag : own (k+j)=own t.val:=by dsimp only [t];simp only [own,Fin.val_natCast,Nat.mod_mod]
    rw [tag,owner_at,(actual j).1]
    change placed M false ((((original M).val).boundary.owner) (idx M hb a false (t+1)))=_
    have up : t+1=((k+j+1:ℕ):Fin 16):=by simp [t]
    rw [up]
  · intro j _
    let t : Fin 16:=((k+j+1:ℕ):Fin 16)
    have tag : pin (k+j+1)=pin t.val:=by dsimp only [t];simp only [pin,Fin.val_natCast,Nat.mod_mod]
    rw [tag,on_pin,(actual j).2]
    rfl

theorem recoverFace {n : ℕ} {A B : RadialStrictVoronoiCover n radius} (eq : A=B) (f : A.Face) :
    (eq.symm ▸ (eq ▸ f : B.Face) : A.Face)=f := by subst B;rfl

/-- A true nonroot forward triple at starts 2--9 cannot coexist with this
single four-bar minimum. All roots, witnesses and switches are those of
the measured source; no chart or cost bound is an additional premise. -/
theorem forward_impossible {w : Leg (original M).val→ℝ} {C : DiskCovering.N30.Lower.B16.LongCells.MinimumCell M w} {ear kernel : (((original M).val).Face)} (hb : (((original M).val).B)=16)
    (R : OneEar.FourChart.OrdinaryRods M) (E : OneEar.TriplePrice.MeasuredExit M hb C ear kernel false)
    (root : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=(M.trace_initial ▸ (((original M).val).boundary.next) C.first))
    (earName : Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)=(M.trace_initial ▸ ear))
    (rootName : Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam=(M.trace_initial ▸ kernel))
    {i : Fin P.size} {n : B15.PositiveCells.ShellFan.width M P full i=3}
    (H : Patch M P full Z i n) (S : Signed M P full i n)
    (k : ℕ) (lo : 2≤k) (hi : k≤9) (start : first M P i=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) k) : False := by
  obtain ⟨a,y,eq,wired,residual,extra,excluded⟩:=E (tail M P i false)
  have named : a=C.first.cast hb:=by simpa only [Bool.false_eq_true,ite_false,add_zero] using eq
  subst a
  have extra' : ∀v : Site,35≤v.val →
      circleChart M hb (C.first.cast hb) false y v=reflect false (tail M P i false v) := by
    simpa only [Bool.false_eq_true,ite_false,add_zero] using extra
  have residual' : ∀ L : Finset (((original M).val).Face),
      valuation (circleChart M hb (C.first.cast hb) false y) (cycle own)-8*∑ f∈L,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((42-L.card:ℕ):ℝ)*(triCap:ℝ)*(optimalRadius M.count)^2 := by
    simpa only [Bool.false_eq_true,ite_false,add_zero] using residual
  have wired' : Wired M (circleChart M hb (C.first.cast hb) false y) (four 0 32) 34 [ear] [kernel] := by
    simpa only [Bool.false_eq_true,ite_false,add_zero] using wired
  have hcore : CoreAmounts M (circleChart M hb (C.first.cast hb) false y)
      (originalFace M (Classification.BoundaryFacePrices.face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)))
      (originalFace M (Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam)) := by
    apply core_amounts M
    change Wired M _ (four 0 32) 34 [M.trace_initial.symm ▸ (Classification.BoundaryFacePrices.face D _)]
      [M.trace_initial.symm ▸ (Classification.EighteenFan.OuterPairs.atom M P full Z.root Z.seam)]
    rw [earName,rootName,recoverFace,recoverFace]
    exact wired'
  apply excluded k lo hi
  simpa only [Bool.false_eq_true,ite_false,add_zero] using
    (forward_rows M P full Z H S R k _ (forward_frame M P full Z hb C.first y i k root start) extra' hcore residual').fan

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end
