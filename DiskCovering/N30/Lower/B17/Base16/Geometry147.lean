module

public import DiskCovering.N30.Lower.B17.Base16.Geometry146
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell physical)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {six : C.band=.six} {P f g} {F : Double.PairedTen.Six M C six P f g}
variable {rev : Bool} (K : SixPacket M F false rev) (hb : (original M).val.B=16)
local notation "array" => z M K hb
local notation "r" => optimalRadius M.count

theorem pay (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val P 0) {k : ℕ} {e : (((original M).val).Face)} (pure : IsOwnerFace (original M).val e)
    (affine : ∀v∈[reflected k (k+2),reflected (k+1) k],valuation array (formRod v)≤8*r^2)
    (amount : valuation array (triangle (startFace k))=8*B15.PositiveCells.OriginalRows.originalArea M e)
    (B : Wired M array cap 37 [K.faces 0,K.faces 1,K.faces 2] [K.left.face,K.right.face])
    (L : PathMap M C rev array cap) : ∀q∈bills k,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits array r q:=by
  let origin:=SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb
  have rim:=boundary_bills array r
    (fun j=>by simpa only [z,on_pin] using (original_ring M hb origin rev j).1)
    (fun j=>by
      simpa only [z,on_pin,on_owner] using And.intro
        (original_ring M hb origin rev j).2.1 (original_ring M hb origin rev j).2.2.1)
  have ref : valuation array reference=8*r^2:=rim_legs M K hb S A hB hn two (distVec 0 16) (by decide +kernel)
  obtain ⟨head,non,whole,last⟩:=areas M K hb hn fill B pure amount
  intro q mem
  rcases List.mem_append.mp mem with earlier|localRows
  · rcases List.mem_append.mp earlier with rods|unit
    · obtain ⟨v,member,rfl⟩:=List.mem_map.mp rods
      rcases List.mem_append.mp member with first|outer
      · rcases List.mem_append.mp first with pin|seed
        · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp pin
          exact rim _ (List.mem_append_left _ (List.mem_map.mpr ⟨p,hp,rfl⟩))
        · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
          simpa using seed_paid M K hb B seed
      · simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
        simpa using affine v outer
    · exact rim q (List.mem_append_right _ unit)
  simp only [Common,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at localRows
  rcases localRows with h|h|h|sign|support|other|owners|power|fixedRow|bend|h
  · subst q;exact head
  · subst q
    simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation] at non ⊢
    rw [neg,value_scale];push_cast;linarith only [non]
  · subst q;exact whole
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp sign
    simp only [Fits,negative,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [neg,value_scale]
    change (-1:ℤ)*valuation array (triangle t)≤_
    rw [show valuation array (triangle t)=4*Double.LocalLedger.turn array t from triangle_value array _ _ _]
    push_cast;linarith only [signs M K hb B (Or.inl ht)]
  · obtain ⟨t,ht,rfl⟩:=List.mem_map.mp support
    simp only [Fits,negative,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [neg,value_scale]
    change (-1:ℤ)*valuation array (triangle t)≤_
    rw [show valuation array (triangle t)=4*Double.LocalLedger.turn array t from triangle_value array _ _ _]
    push_cast;linarith only [signs M K hb B (Or.inr ht)]
  · obtain ⟨v,hit,rfl⟩:=List.mem_map.mp other
    simp only [Fits,emptyRoot,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [value_append,neg,value_scale]
    change valuation array reference+(-1:ℤ)*valuation array (formRod (distVec v.w v.opposite))≤_
    rw [ref,distVec,distance]
    push_cast;linarith only [empty_circle M K hb v hit]
  · obtain ⟨j,hit,rfl⟩:=List.mem_map.mp owners
    by_cases end' : j=0 ∨ j=3
    · rcases end' with rfl|rfl
      all_goals exact power_paid M K hb hB S L _ _ (Or.inl (by decide +kernel))
    · rw [ite_eq_right end']
      exact power_paid M K hb hB S L _ _ (Or.inr ⟨⟨j,List.mem_range.mp hit⟩,rfl,rfl⟩)
  · obtain ⟨v,hit,rfl⟩:=List.mem_map.mp power
    exact power_paid M K hb hB S L _ _ (Or.inl (List.mem_append_right _ hit))
  · obtain ⟨v,hit,rfl⟩:=List.mem_map.mp fixedRow
    have fixedLeg : valuation array (formRod v)=8*r^2:=by
      rcases List.mem_append.mp hit with pins|root
      · exact rim_legs M K hb S A hB hn two v (List.mem_of_mem_drop pins)
      · exact roots_fixed M K hb B root
    simp only [Fits,SixRing.Bank.unitRow,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,↓reduceIte,Rat.cast_zero]
    dsimp only [valuation]
    rw [value_append,neg,value_scale]
    change valuation array (formRod v)+(-1:ℤ)*valuation array reference=_
    rw [fixedLeg,ref];norm_num
  · obtain ⟨v,hit,rfl⟩:=List.mem_map.mp bend
    simp only [Fits,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
    simpa using clockwise M K hb L hit
  · subst q;exact last

def NoOuter (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w),C.band=.six → C.inside=2 →
    ∀ e : (((original M).val).Face),¬IsOwnerFace (original M).val e

/-- The two affine ear legs and all six selected faces occur on the same
minimizer. An original pure owner triangle therefore cannot coexist with
a six-rod cell of width two on this sixteen-owner circle. -/
theorem no_outer (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    NoOuter M w:=by
  intro C six two e pure
  obtain ⟨P,f,g,F,fill,reads⟩:=physical M hn hB S A C six two
  obtain ⟨i,rev,K,hb,_,_,aff,area,B,L,no⟩:=reads e pure
  exact no (pay M K hb hB hn S A two fill pure aff area B L)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns LongCells.Double LongCells.Double.Source DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price OneEar.TriplePrice
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

def rimOwner (i : Fin P.size) (d : ℕ) := O M.diagram (path M.diagram (first M P i) d)
def phase (i : Fin P.size) (d : ℕ) := switch M (path M.diagram (first M P i) d)

structure Frame (i : Fin P.size) (k : ℕ) (z : Site→Point) : Prop where
  owner : ∀ d≤3,z (own (k+d))=placed M false (originalSite M (rimOwner M P i d))
  pin : ∀ d<3,z (pin (k+d+1))=reflect false (originalPin M (phase M P i d))

theorem forward_rows {i : Fin P.size} {n : width M P full i=3} (H : Patch M P full Z i n)
    (S : Signed M P full i n) (R : OneEar.FourChart.OrdinaryRods M) (k : ℕ) (z : Site→Point)
    (F : Frame M P i k z) (ext : ∀v : Site,35≤v.val → z v=reflect false (tail M P i false v))
    (bill : CoreAmounts M z (originalFace M (face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)))
      (originalFace M (atom M P full Z.root Z.seam)))
    (resid : ∀ L : Finset (((original M).val).Face),valuation z (cycle own)-8*∑ f∈L,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((42-L.card:ℕ):ℝ)*(triCap:ℝ)*r^2) : PaidFan M P full Z i n k z := by
  let u:= P.vertex i
  let v:=P.vertex (previous P i)
  let b:=P.vertex (finRotate P.size i)
  let A:=placed M false ∘ originalSite M
  let FA:=B15.PositiveCells.OriginalRows.originalArea M ∘ originalFace M
  let ef:=face M.diagram (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)
  let rf:=atom M P full Z.root Z.seam
  let fl:=P.outsideFace (previous P i)
  let fr:=P.outsideFace i
  let mid:=fun j : Fin 3=>atom M P full i (j.cast n.symm)
  have xu : z (node 35)=A u := ext _ (by decide)
  have xv : z (node 36)=A v := ext _ (by decide)
  have xb : z (node 37)=A b := ext _ (by decide)
  have wl : z (node 38)=witness M false (originalFace M fl) := ext _ (by decide)
  have wr : z (node 39)=witness M false (originalFace M fr) := ext _ (by decide)
  have lo (j : ℕ) (h : j≤3) : z (node (wrapOwner (k+j)))=A (rimOwner M P i j):=F.owner j h
  have leftO : z (node (wrapOwner k))=A (rimOwner M P i 0) := by simpa only [Nat.add_zero] using lo 0 (by decide)
  have rightO:=lo 3 le_rfl
  have inside : u∈M.diagram.interiorSites := originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have la:=S.left false
  have ra:=S.right false
  have before : ∀ t∈corners (left k),sqDist (z (node 38)) (z (node t))≤r^2 := by
    intro t ht
    change t∈[wrapOwner k,35,36] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · rw [wl,leftO];exact la.2.2.1
    · rw [wl,xu];exact la.2.2.2.1
    · rw [wl,xv];exact la.2.2.2.2
  have after : ∀ t∈corners (right k),sqDist (z (node 39)) (z (node t))≤r^2 := by
    intro t ht
    change t∈[35,wrapOwner (k+3),37] at ht
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl
    · rw [wr,xu];exact ra.2.2.1
    · rw [wr,rightO];exact ra.2.2.2.1
    · rw [wr,xb];exact ra.2.2.2.2
  have dl : 4*LongCells.Double.LocalLedger.turn z (left k)=8*FA fl := by
    change 4*orient (z (node (wrapOwner k))) (z (node 35)) (z (node 36))=_
    rw [leftO,xu,xv]
    have h : orient (A (rimOwner M P i 0)) (A u) (A v)/2=FA fl:=la.2.1
    linarith only [h]
  have dr : 4*LongCells.Double.LocalLedger.turn z (right k)=8*FA fr := by
    change 4*orient (z (node 35)) (z (node (wrapOwner (k+3)))) (z (node 37))=_
    rw [xu,rightO,xb]
    have h : orient (A u) (A (rimOwner M P i 3)) (A b)/2=FA fr:=ra.2.1
    linarith only [h]
  have dt (j : Fin 3) : 4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+j.val),wrapOwner (k+j.val+1),35)=8*FA (mid j) := by
    change 4*orient (z (node _)) (z (node _)) (z (node 35))=_
    rw [lo j.val j.isLt.le,Nat.add_assoc,lo _ j.isLt,xu]
    have h : orient (A (rimOwner M P i j.val)) (A (rimOwner M P i (j.val+1))) (A u)/2=FA (mid j):=(S.front j false).2.1
    linarith only [h]
  have mirrored (j : ℕ) (hj : j<3) : sqDist (z (node 35)) (inward z (k+j))≤r^2 := by
    let t : Fin 3:=⟨j,hj⟩
    let pin:=path M.diagram (first M P i) j
    have labels:=H.soo t
    change (mid t).val={u,O M.diagram pin,O M.diagram (path M.diagram (first M P i) (j+1))} at labels
    rw [path_step] at labels
    have labels' : (mid t).val={u,O M.diagram pin,O M.diagram (M.diagram.boundary.next pin)} := labels
    have ordinary:=front_mirror M R (z:=u) (f:=mid t) (t:=pin) inside
      (by rw [labels'];simp) (by rw [labels'];simp) (by rw [labels'];simp) false
    rw [xu]
    change sqDist (A u) ((z (own (k+j))).1+(z (own (k+j+1))).1-(z (DiskCovering.N30.Lower.B16.Leaf.Price.pin (k+j+1))).1,
      (z (own (k+j))).2+(z (own (k+j+1))).2-(z (DiskCovering.N30.Lower.B16.Leaf.Price.pin (k+j+1))).2)≤_
    rw [F.pin j hj,F.owner j hj.le,Nat.add_assoc,F.owner _ hj]
    simpa only [rimOwner,phase,path_step,pin,A,Function.comp_def,O] using ordinary
  let list:=(names M P full Z i n).map (originalFace M)
  have length : list.length=7 := by simp [list,names]
  have size : list.toFinset.card=7 := original_names M P full Z i n H
  have pay:=resid list.toFinset
  rw [size,show 42-7=35 by decide,←sum_unique (B15.PositiveCells.OriginalRows.originalArea M) list (size.trans length.symm)] at pay
  have dt0 := dt 0
  have dt1 := dt 1
  have dt2 := dt 2
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at dt0 dt1 dt2
  have cost : ((selected k).map (fun f=>4*LongCells.Double.LocalLedger.turn z f)).sum=
      (list.map (fun f=>8*B15.PositiveCells.OriginalRows.originalArea M f)).sum := by
    change 4*LongCells.Double.LocalLedger.turn z (16,17,18)+(4*LongCells.Double.LocalLedger.turn z (16,18,33)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+0),wrapOwner (k+0+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+1),wrapOwner (k+1+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+2),wrapOwner (k+2+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (left k)+(4*LongCells.Double.LocalLedger.turn z (right k)+0))))))=_
    rw [bill.cap,bill.root,dt0,dt1,dt2,dl,dr]
    rfl
  have originalNonneg (f : M.diagram.Face) : 0≤FA f := LongCells.SixPlain.nonneg M _
  refine ⟨⟨mirrored,before,after,?_⟩,?_,?_⟩
  · rw [cost]
    push_cast at pay
    linarith only [pay]
  · simpa only [list,List.map_map,Function.comp_def] using cost
  · intro f hf
    change f∈[(16,17,18),(16,18,33),
      (wrapOwner (k+0),wrapOwner (k+0+1),35),(wrapOwner (k+1),wrapOwner (k+1+1),35),
      (wrapOwner (k+2),wrapOwner (k+2+1),35),left k,right k] at hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · linarith only [bill.cap,LongCells.SixPlain.nonneg M (originalFace M ef)]
    · linarith only [bill.root,LongCells.SixPlain.nonneg M (originalFace M rf)]
    · linarith only [dt0,originalNonneg (mid 0)]
    · linarith only [dt1,originalNonneg (mid 1)]
    · linarith only [dt2,originalNonneg (mid 2)]
    · linarith only [dl,originalNonneg fl]
    · linarith only [dr,originalNonneg fr]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end
