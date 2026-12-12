module

public import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.NetworkBank
meta import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.NetworkBank
public import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Mirror
meta import DiskCovering.N30.Lower.B18.K9.Shell.Balanced.Atlas
meta import DiskCovering.N30.Lower.B18.K9.Shell.Unequal.Mirror

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Balanced.B18Actual.NineBalanced
open NetworkBank.B18Actual.NineBalanced (graph0 graph1 graph10 graph11 graph2 graph3 graph4 graph5 graph6 graph7 graph8 graph9 paid0 paid1 paid10 paid11 paid2 paid3 paid4 paid5 paid6 paid7 paid8 paid9 rows0 rows1 rows10 rows11 rows2 rows3 rows4 rows5 rows6 rows7 rows8 rows9)
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource B17.Whole.Nine.NineAnnulus.Prices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile
open scoped BigOperators

def bank : Array Planar.Phases.B18Actual.PhaseTree.Network := #[graph0, graph1, graph2, graph3, graph4, graph5, graph6, graph7, graph8, graph9, graph10, graph11]

def one (i : Fin 12) := bank[i.val]'(by simp [bank])
theorem checked (i : Fin 12) : Planar.Phases.B18Actual.PhaseTree.paid atlas.val (one i)=true := by
  fin_cases i
  · exact paid0
  · exact paid1
  · exact paid2
  · exact paid3
  · exact paid4
  · exact paid5
  · exact paid6
  · exact paid7
  · exact paid8
  · exact paid9
  · exact paid10
  · exact paid11

def sourceA (i : Fin 12) : Nat := if i.val<10 then 2 else 3
def sourceMark (i : Fin 12) : Nat := if i.val<10 then i.val else i.val-9
def pattern (i : Fin 12) := sourceFor (sourceA i) 3 (neutral (sourceMark i) 0) (fun _=>2)

theorem original_rows (i : Fin 12) : (one i).rows=pattern i := by
  fin_cases i
  · exact rows0
  · exact rows1
  · exact rows2
  · exact rows3
  · exact rows4
  · exact rows5
  · exact rows6
  · exact rows7
  · exact rows8
  · exact rows9
  · exact rows10
  · exact rows11

structure Layout where
  family : Fin 3
  mark : Fin 10
  deriving Inhabited

def a (p : Layout) : ℕ := if p.family=2 then 3 else 2
def b (p : Layout) : ℕ := if p.family=1 then 4 else 3
def rows (p : Layout) := sourceFor (a p) (b p) (neutral p.mark.val 0) (fun _=>2)
def active (p : Layout) := p.family≠2 ∨ p.mark≠0
instance (p : Layout) : Decidable (active p) := by unfold active;infer_instance

def siteOf (p : Layout) : Fin 9 := Fin.ofNat 9 (p.mark.val-1)
def index (p : Layout) : Fin 12 :=
  if p.family=0 then Fin.ofNat 12 p.mark.val else if p.family=1 then
    if p.mark=0 then 0 else Fin.ofNat 12 (1+((2-(siteOf p):Fin 9)).val)
  else if (siteOf p).val%3=0 then 10 else 11
def back (p : Layout) := decide (p.family=1 ∨ (p.family=2 ∧ (siteOf p).val%3=2))
def start (p : Layout) : Fin 9 :=
  if p.family=0 then 0 else if p.family=1 then 2 else
  let j:=siteOf p
  if j.val%3=0 then j else if j.val%3=1 then j-1 else j+1
def ownerOrigin (p : Layout) : Fin 18 := Fin.ofNat 18 (2*((start p).val + if back p then 1 else 0))
def pinOrigin (p : Layout) := if back p then ownerOrigin p-1 else ownerOrigin p
def deep (p : Layout) (j : Fin 3) : Fin 3 :=
  if p.family=0 then j else if p.family=1 then -j else
    let s:Fin 3:=Fin.ofNat 3 ((start p).val/3)
    if back p then s-1-j else s+j

def vertex (p : Layout) (v : Nat) : Nat :=
  if v<18 then (shift (pinOrigin p) (back p) (Fin.ofNat 18 v)).val
  else if v<36 then own (shift (ownerOrigin p) (back p) (Fin.ofNat 18 (v-18))).val
  else if v<45 then rim (shift (start p) (back p) (Fin.ofNat 9 (v-36)))
  else 45+(deep p (Fin.ofNat 3 (v-45))).val

def image (p : Layout) (v : Nat) :=
  if v<48 then vertex p v else
    let target:=((pattern (index p))[v-48]?).getD []
    48+((rows p).map List.toFinset).idxOf ((target.map (vertex p)).toFinset)

def fit (p : Layout) :=
  let real:=wireRows (rows p)
  let ids:=Array.ofFn (fun i : Fin 88=>image p i.val)
  (wireRows (pattern (index p))).all (fun e=>
    decide (e.1<88 ∧ e.2<88 ∧ (ids.getD e.1 99,ids.getD e.2 99)∈real))

private theorem hmatches : ∀(f : Fin 3) (m : Fin 10),active ⟨f,m⟩ → fit ⟨f,m⟩=true := by native_decide

private theorem genuine (p : Layout) (ok : active p) (e : Nat×Nat) (h : e∈wireRows (pattern (index p))) :
    (image p e.1,image p e.2)∈wireRows (rows p) := by
  have good:=hmatches p.family p.mark ok
  obtain ⟨a,b,leg⟩:=of_decide_eq_true (List.all_eq_true.mp good e h)
  simpa [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,a,b] using leg

private theorem pin_image (p : Layout) (i : Fin 18) :
    image p i.val=(shift (pinOrigin p) (back p) i).val := by
  simp [image,vertex,show i.val<48 by omega,i.isLt,Fin.ofNat,Nat.mod_eq_of_lt i.isLt]

noncomputable section

theorem frame {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (p : Layout) (ok : active p) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (rows p)) :
    Nonempty (Lenses.B18Actual.LensWindows.Frame V.rho (pattern (index p))) := by
  let s:=A.start+pinOrigin p
  obtain ⟨x,h,lo,hi⟩:=Planar.B18Actual.OriginalAngle.ordered_max V hb s (back p)
  let z:=fun v=>Planar.B18Actual.OriginalAngle.mirror (back p) (A.point (image p v))
  have points (i : Fin 18) : z i.val=boundaryPoint (x i):=by
    dsimp only [z];rw [pin_image,A.pin_point]
    have same : A.pinIndex (shift (pinOrigin p) (back p) i)=(Planar.B18Actual.OriginalAngle.shift s (back p) i).cast hb.symm:=by
      unfold DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table.pinIndex Planar.B18Actual.OriginalAngle.shift shift s
      cases back p <;> simp <;> abel
    rw [same];exact h i
  refine ⟨⟨⟨z,?_,?_,?_⟩,x,points,lo,hi⟩⟩
  · intro e leg;dsimp only [z];rw [Planar.B18Actual.OriginalAngle.mirror_dist];exact A.wire_bound (image p e.1,image p e.2) (genuine p ok e leg)
  · intro i;rw [points];exact DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint_sqNorm _
  · dsimp only [z];simp_rw [pin_image]
    exact (K10.B18Actual.TenFaceMap.floor A).trans_eq (congrArg (fun u : ℝ=>(1/2)*u)
      (circulation (pinOrigin p) (back p) (fun j=>A.point j.val)).symm)

theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (p : Layout) (ok : active p) (A : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (rows p)) : False := by
  obtain ⟨F⟩:=frame p ok A
  have real : Lenses.B18Actual.LensWindows.Frame V.rho (one (index p)).rows:=(original_rows _).symm ▸ F
  exact Planar.Phases.B18Actual.PhaseTree.excludes _ known _ (checked _) real V.radius_nonneg (V.rho_lt.trans radius_lt_upperRadius).le

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

include hb in
/-- An all-two receiver word in either unequal marking or with an original ear in
the equal marking contradicts the original 156 rods and the one true ordered pin circle. -/
theorem original (family : Fin 3) (T : Marking M P hk (a ⟨family,0⟩) (b ⟨family,0⟩))
    (few : ears M.diagram≤1) (shape : ∀i,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=2)
    (cut : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Binding) (large : cut.mark≤9) (jumps : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole cut)
    (valid : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.GoodCut cut (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole)) (paid : family≠2 ∨ cut.mark≠0) : False := by
  let mark : Fin 10:=⟨cut.mark,by omega⟩
  let p:Layout:=⟨family,mark⟩
  have real : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (neutral mark.val 0):=by
    intro i j;rw [jumps]
    by_cases atPort : cut.mark=i.val+1
    · have off:=valid i cut.offset (by simp [cutAt,atPort])
      rw [shape i] at off
      have eq : cut.offset=0:=by omega
      simp [mark,neutral,atPort,eq]
    · simp [mark,neutral,atPort]
  have legal : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape (a p) (b p):=by
    fin_cases family <;> simp [a, b, p, DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]
  let A:=original_table T whole hb legal few _ rfl rfl real
  have table : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table M.diagram hb (rows p):=by
    have hshape : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole = fun _ => 2 := funext shape
    have ha : a ⟨family, 0⟩ = a p := rfl
    have hb' : b ⟨family, 0⟩ = b p := rfl
    have hrows : rows p = sourceFor (a ⟨family, 0⟩) (b ⟨family, 0⟩) (neutral mark.val 0) (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole) := by
      rw [hshape, ha, hb']; rfl
    rw [hrows]; exact A
  exact at_table p (by simpa [active,p,mark,Fin.ext_iff] using paid) table

end
end DiskCovering.N30.Lower.B18.K9.Shell.Balanced.B18Actual.NineBalanced
