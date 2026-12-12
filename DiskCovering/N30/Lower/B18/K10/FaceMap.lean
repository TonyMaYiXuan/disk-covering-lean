module

public import DiskCovering.N30.Lower.B18.K10.Raw
public import DiskCovering.N30.Lower.B17.FourDeep.Anchor

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter
open scoped BigOperators

/-- The first owner and the first shell of a candidate use independent cyclic labels. -/
structure Frame where
  owner : Fin 18
  rim : Fin 10
  swapDeep : Bool
  deriving Inhabited, DecidableEq

def decode (q : Frame) (v : Nat) : Site :=
  if v<36 then Sum.inl (q.owner + Fin.ofNat 18 (v-18))
  else if v<46 then shell (q.rim + Fin.ofNat 10 (v-36))
  else Sum.inr (.inr (if v=46 then q.swapDeep else !q.swapDeep))

def fits (q : Frame) (rows : List (List Nat)) (source : Finset (Finset Site)) : Bool :=
  decide (rows.length=40) && rows.all fun row =>
    row.all (fun v=>decide (18≤v ∧ v<48)) && decide ((row.map (decode q)).toFinset∈source)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

def source := DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw (DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole) (Planar.B18Actual.ActiveCycle.labels M P hk x y)
  (Planar.Deep.B18Actual.DeepArcs.near M P hk x) (Planar.Deep.B18Actual.DeepArcs.near M P hk y) (Caps.B18Actual.CapPhysical.diagonal M P hk x y)

/-- Each priced row is interpreted in the original owner/shell/deep ordering. Looking it up
in the reconstructed central disk and collar supplies the physical face and all of its legs. -/
theorem physical_mapped (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : Frame) (rows : List (List Nat)) (ok : fits q rows (source M P hk whole x y)=true) :
    ∃T : K9.Shell.B18Actual.NineSource.Table D hb rows,∀v,T.site v=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M P hk hb x y (decode q v) := by
  have parts:=Bool.and_eq_true_iff.mp ok
  have length : rows.length=40:=of_decide_eq_true parts.1
  let pattern:=source M P hk whole x y
  let I:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M P hk hb x y
  have real : pattern.image (Finset.image I)=(Finset.univ : Finset M.diagram.Face).image Subtype.val:=
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenRaw.original_rows M P hk whole hb x y hm pair edge
  let phys:=fun v : Nat=>I (decode q v)
  refine ⟨{ start := (Planar.B18Actual.RunGeometry.origin M P).cast hb+q.owner, site := phys,
            owners := ?_, count := length, range := ?_, actual := ?_ },fun _=>rfl⟩
  · intro j
    have lt : 18+j.val<36:=by omega
    have eq : Fin.ofNat 18 (18+j.val-18)=j:=by apply Fin.ext;simp [Fin.ofNat,Nat.mod_eq_of_lt j.isLt]
    change I (decode q (18+j.val))=_
    simp only [decode,ite_eq_left lt,eq]
    change M.diagram.boundary.owner ((((Planar.B18Actual.RunGeometry.origin M P).cast hb)+(q.owner+j)).cast hb.symm)=
      M.diagram.boundary.owner (((((Planar.B18Actual.RunGeometry.origin M P).cast hb)+q.owner)+j).cast hb.symm)
    rw [add_assoc]
  · intro i v hv
    have used:=List.all_eq_true.mp parts.2 _ (K9.Shell.B18Actual.NineSource.get_face i length)
    exact of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp used).1 v hv)
  · intro i
    let row:=(rows[i.val]?).getD []
    have used:=List.all_eq_true.mp parts.2 row (K9.Shell.B18Actual.NineSource.get_face i length)
    have on : (row.map (decode q)).toFinset∈pattern:=of_decide_eq_true (Bool.and_eq_true_iff.mp used).2
    have actual:=Finset.mem_image_of_mem (Finset.image I) on
    rw [real] at actual
    obtain ⟨f,_,identity⟩:=Finset.mem_image.mp actual
    refine ⟨f,?_⟩
    intro v h
    rw [identity]
    exact Finset.mem_image_of_mem I (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,h,rfl⟩))

theorem physical (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : Frame) (rows : List (List Nat)) (ok : fits q rows (source M P hk whole x y)=true) :
    Nonempty (K9.Shell.B18Actual.NineSource.Table D hb rows) :=
  let ⟨T,_⟩:=physical_mapped M P hk whole hb x y hm pair edge q rows ok
  ⟨T⟩

variable {n : ℕ} {V : RadialStrictVoronoiCover n radius} {hB : V.B=18} {rows : List (List Nat)}

/-- Cyclic transport of the exact original winding floor to table pins. -/
theorem floor (T : K9.Shell.B18Actual.NineSource.Table V hB rows) :
    (B17.FourDeep.anchorFloor:ℝ)≤(1/2)*∑i : Fin 18,cross (T.point i.val) (T.point (i+1).val) := by
  let e : Fin 18 ≃ Fin V.B := (Equiv.addLeft T.start).trans (finCongr hB.symm)
  have succ (j : Fin 18) : V.boundary.next (e j)=e (j+1):=by
    rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate V.boundary]
    change finRotate V.B ((T.start+j).cast hB.symm)=((T.start+(j+1)).cast hB.symm)
    rw [←add_assoc]
    apply Fin.ext
    simp [Fin.val_add,hB]
  have eq:=e.sum_comp (fun i=>cross (V.boundary.switch i) (V.boundary.switch (V.boundary.next i)))
  simp_rw [succ] at eq
  simp_rw [T.pin_point]
  exact (B17.FourDeep.anchor_area V (V.rho_lt.trans radius_lt_upperRadius)).trans_eq
    (congrArg (fun z : ℝ=>(1/2)*z) eq.symm)

end
end DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap
