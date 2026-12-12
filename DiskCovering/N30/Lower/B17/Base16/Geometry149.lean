module

public import DiskCovering.N30.Lower.B17.Base16.Geometry147
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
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
local notation "D" => M.diagram
local notation "r" => optimalRadius M.count
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

structure ReverseFrame (i : Fin P.size) (k : ℕ) (z : Site→Point) : Prop where
  owner : ∀ d≤3,z (own (k+d))=placed M true (originalSite M (rimOwner M P i (3-d)))
  pin : ∀ d<3,z (pin (k+d+1))=reflect true (originalPin M (phase M P i (2-d)))

theorem reverse_rows {i : Fin P.size} {n : width M P full i=3} (H : Patch M P full Z i n)
    (S : Signed M P full i n) (R : OneEar.FourChart.OrdinaryRods M) (k : ℕ) (z : Site→Point)
    (F : ReverseFrame M P i k z) (ext : ∀v : Site,35≤v.val → z v=reflect true (tail M P i true v))
    (bill : CoreAmounts M z (originalFace M (face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)))
      (originalFace M (atom M P full Z.root Z.seam)))
    (resid : ∀ L : Finset (((original M).val).Face),valuation z (cycle own)-8*∑ f∈L,B15.PositiveCells.OriginalRows.originalArea M f ≤
      8*((42-L.card:ℕ):ℝ)*(triCap:ℝ)*r^2) : PaidFan M P full Z i n k z := by
  let u:= P.vertex i
  let v:=P.vertex (finRotate P.size i)
  let b:=P.vertex (previous P i)
  let A:=placed M true ∘ originalSite M
  let FA:=B15.PositiveCells.OriginalRows.originalArea M ∘ originalFace M
  let ef:=face D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z)
  let rf:=atom M P full Z.root Z.seam
  let fl:=P.outsideFace i
  let fr:=P.outsideFace (previous P i)
  let mid:=fun j : Fin 3=>atom M P full i (j.cast n.symm)
  have xu : z (node 35)=A u := ext _ (by decide)
  have xv : z (node 36)=A v := ext _ (by decide)
  have xb : z (node 37)=A b := ext _ (by decide)
  have wl : z (node 38)=witness M true (originalFace M fl) := ext _ (by decide)
  have wr : z (node 39)=witness M true (originalFace M fr) := ext _ (by decide)
  have lo (j : ℕ) (h : j≤3) : z (node (wrapOwner (k+j)))=A (rimOwner M P i (3-j)):=F.owner j h
  have leftO : z (node (wrapOwner k))=A (rimOwner M P i 3) := by simpa only [Nat.add_zero,Nat.sub_zero] using lo 0 (by decide)
  have rightO:=lo 3 le_rfl
  have inside : u∈M.diagram.interiorSites := originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1
  have la:=S.right true
  have ra:=S.left true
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
    have h : orient (A (rimOwner M P i 3)) (A u) (A v)/2=FA fl:=la.2.1
    linarith only [h]
  have dr : 4*LongCells.Double.LocalLedger.turn z (right k)=8*FA fr := by
    change 4*orient (z (node 35)) (z (node (wrapOwner (k+3)))) (z (node 37))=_
    rw [xu,rightO,xb]
    have h : orient (A u) (A (rimOwner M P i 0)) (A b)/2=FA fr:=ra.2.1
    linarith only [h]
  have dt (j : Fin 3) : 4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+j.val),wrapOwner (k+j.val+1),35)=8*FA (mid j.rev) := by
    change 4*orient (z (node _)) (z (node _)) (z (node 35))=_
    rw [lo j.val j.isLt.le,Nat.add_assoc,lo _ j.isLt,xu]
    have one : 3-j.val=j.rev.val+1 := by rw [Fin.val_rev];have:=j.isLt;omega
    have two : 3-(j.val+1)=j.rev.val := by rw [Fin.val_rev]
    rw [one,two]
    have h : orient (A (rimOwner M P i (j.rev.val+1))) (A (rimOwner M P i j.rev.val)) (A u)/2=FA (mid j.rev):=(S.front j.rev true).2.1
    linarith only [h]
  have mirrored (j : ℕ) (hj : j<3) : sqDist (z (node 35)) (inward z (k+j))≤r^2 := by
    let t:=(⟨j,hj⟩ : Fin 3).rev
    let pin:=path D (first M P i) t.val
    have one : 3-j=t.val+1 := by dsimp [t];omega
    have two : 3-(j+1)=t.val := by dsimp [t]
    have pinIdx : 2-j=t.val := by dsimp [t];omega
    have labels:=H.soo t
    change (mid t).val={u,O D pin,O D (path D (first M P i) (t.val+1))} at labels
    rw [path_step] at labels
    have labels' : (mid t).val={u,O D pin,O D (M.diagram.boundary.next pin)} := labels
    have ordinary:=front_mirror M R (z:=u) (f:=mid t) (t:=pin) inside
      (by rw [labels'];simp) (by rw [labels'];simp) (by rw [labels'];simp) true
    rw [xu]
    change sqDist (A u) ((z (own (k+j))).1+(z (own (k+j+1))).1-(z (DiskCovering.N30.Lower.B16.Leaf.Price.pin (k+j+1))).1,
      (z (own (k+j))).2+(z (own (k+j+1))).2-(z (DiskCovering.N30.Lower.B16.Leaf.Price.pin (k+j+1))).2)≤_
    rw [F.pin j hj,F.owner j hj.le,Nat.add_assoc,F.owner _ hj,one,two,pinIdx]
    simp only [rimOwner,phase,path_step,A,Function.comp_def,O]
    simpa only [add_comm] using ordinary
  let list:=(names M P full Z i n).map (originalFace M)
  have length : list.length=7 := by simp [list,names]
  have size : list.toFinset.card=7 := original_names M P full Z i n H
  have pay:=resid list.toFinset
  rw [size,show 42-7=35 by decide,←sum_unique (B15.PositiveCells.OriginalRows.originalArea M) list (size.trans length.symm)] at pay
  have dt0 := dt 0
  have dt1 := dt 1
  have dt2 := dt 2
  dsimp only [Fin.val_zero,Fin.val_one,Fin.val_two] at dt0 dt1 dt2
  rw [show (0 : Fin 3).rev = 2 from rfl] at dt0
  rw [show (1 : Fin 3).rev = 1 from rfl] at dt1
  rw [show (2 : Fin 3).rev = 0 from rfl] at dt2
  have cost : ((selected k).map (fun f=>4*LongCells.Double.LocalLedger.turn z f)).sum=
      (list.map (fun f=>8*B15.PositiveCells.OriginalRows.originalArea M f)).sum := by
    change 4*LongCells.Double.LocalLedger.turn z (16,17,18)+(4*LongCells.Double.LocalLedger.turn z (16,18,33)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+0),wrapOwner (k+0+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+1),wrapOwner (k+1+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (wrapOwner (k+2),wrapOwner (k+2+1),35)+
      (4*LongCells.Double.LocalLedger.turn z (left k)+(4*LongCells.Double.LocalLedger.turn z (right k)+0))))))=_
    rw [bill.cap,bill.root,dt0,dt1,dt2,dl,dr]
    change 8*FA ef+(8*FA rf+(8*FA (mid 2)+(8*FA (mid 1)+(8*FA (mid 0)+(8*FA fl+(8*FA fr+0))))))=
      8*FA ef+(8*FA rf+(8*FA (mid 0)+(8*FA (mid 1)+(8*FA (mid 2)+(8*FA fr+(8*FA fl+0))))))
    ring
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
    · linarith only [dt0,originalNonneg (mid 2)]
    · linarith only [dt1,originalNonneg (mid 1)]
    · linarith only [dt2,originalNonneg (mid 0)]
    · linarith only [dl,originalNonneg fl]
    · linarith only [dr,originalNonneg fr]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple
end
