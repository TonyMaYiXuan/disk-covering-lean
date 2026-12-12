module

public import DiskCovering.N30.Lower.B18.Fans.Four.Ends
public import DiskCovering.N30.Lower.B18.K9.Shell.Annulus

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanWalk
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.BoundaryFacePrices
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B16.StarFaceGeometry K9.Shell.Ears.TwoEars.Fan TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=interiorSites M.diagram.center) (s : Fin P.size)
local notation "D" => M.diagram
local notation "w" => width M P whole s
local notation "S" => M.diagram.center (P.vertex s)

def idx (k : ℕ) : Fin M.diagram.B:=site M P whole s ⟨min k w,by
  have := length_three M P whole s
  have := Nat.min_le_right k w
  unfold width at *
  omega⟩
def loc (k : ℕ):= M.diagram.center (O D (idx M P whole s k))
def vec (k : ℕ):=vsub (loc M P whole s k) S
def theta (k : ℕ) : ℝ:=if h:k<w then angleAt (P.vertex s) (atom M P whole s ⟨k,h⟩) else 0
def areaAt (k : ℕ) : ℝ:=if h:k<w then area (atom M P whole s ⟨k,h⟩) upperRadius else 0
def totalAngle (k : ℕ) := ∑j∈Finset.range k,theta M P whole s j

theorem idx_at {k : ℕ} (hk : k≤w) : idx M P whole s k=
    site M P whole s ⟨k,by have :=length_three M P whole s;unfold width at hk;omega⟩:=by
  apply congrArg (site M P whole s)
  exact Fin.ext (Nat.min_eq_left hk)

theorem atom_data {k : ℕ} (h : k<w) :
    0<cross (vec M P whole s k) (vec M P whole s (k+1)) ∧
    theta M P whole s k=angle (vec M P whole s k) (vec M P whole s (k+1)) ∧
    areaAt M P whole s k=orient S (loc M P whole s k) (loc M P whole s (k+1))/(2*upperRadius^2):=by
  let j : Fin w:=⟨k,h⟩
  let f:=atom M P whole s j
  let a:=O D (left M P whole s j)
  let b:=O D (right M P whole s j)
  have first : idx M P whole s k=left M P whole s j:=idx_at M P whole s h.le
  have last : idx M P whole s (k+1)=right M P whole s j:=idx_at M P whole s h
  obtain ⟨labels,_,dir⟩:=atom_incidence M P whole s j
  obtain ⟨_,_,af,bf,ab,_⟩:=directed_edge_owners M.diagram.normalizedCover f dir
  have sf : P.vertex s∈f.val:=by rw [show f.val=_ from labels];simp
  have boundary (t : Fin M.diagram.B) : P.vertex s≠O D t:=by
    intro eq
    have h1 : P.vertex s ∈ originalBlock M.root := (Finset.mem_inter.mp (P.vertex_mem s)).1
    rw [eq, whole] at h1
    exact out D t h1
  have pos:=K9.Shell.Zero.B18Actual.NineZeroTurns.third D dir sf (boundary _) (boundary _)
  have ar:=named_area (r:=upperRadius) sf af bf (boundary _) (boundary _) ab
  rw [abs_of_pos pos] at ar
  simp only [vec,loc,first,last,theta,areaAt,dite_eq_left h]
  exact ⟨pos,named_angle sf af bf (boundary _) (boundary _) ab,ar⟩

theorem star_turn (nonnull : 0<w) :
    let p:=phase (vec M P whole s 0)
    ∀ k, k≤w → vec M P whole s k=polarPoint (length (vec M P whole s k)) (p+totalAngle M P whole s k):=by
  dsimp only
  intro k fit
  induction k with
  | zero=>
    simpa [totalAngle] using represented (lengths_pos_of_cross_pos (atom_data M P whole s nonnull).1).1
  | succ k ih=>
    have h:=atom_data M P whole s (show k<w by omega)
    have advance:=DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking.second_endpoint_phase h.1 (ih (by omega))
    rw [totalAngle,Finset.sum_range_succ,h.2.1,←add_assoc]
    exact advance

theorem angle_cap : 0≤totalAngle M P whole s w ∧ totalAngle M P whole s w≤2*Real.pi:=by
  let f:=atom M P whole s
  let t:=angleAt (c:=M.diagram.center) (P.vertex s)
  have sum : totalAngle M P whole s w=∑j : Fin w,t (f j):=by
    unfold totalAngle
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    exact dite_eq_left j.isLt
  have inj : Function.Injective f:=by
    intro i j same
    have a:=congrArg Fin.val ((B15.PositiveCells.ShellFan.star M P whole s).face.injective same)
    apply Fin.ext
    change i.val+1=j.val+1 at a
    omega
  rw [sum]
  refine ⟨Finset.sum_nonneg (fun j _=>lower_angle D _ _),?_⟩
  calc
    (∑ j : Fin w,t (f j))=∑e∈Finset.univ.image f,t e:=(Finset.sum_image (fun a _ b _=>@inj a b)).symm
    _≤ ∑ e : M.diagram.Face,t e:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _=>lower_angle D _ e)
    _≤2*Real.pi:=sum_angle_cap D _

theorem endpoints (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (valid : DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.Valid t) (few : ears D≤1) (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) :
    let g:=∑k∈Finset.range 4,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k)
    (t.m:ℝ)*g-t.b ≤(cross (loc M P whole s 0) (loc M P whole s w)-
      orient S (loc M P whole s 0) (loc M P whole s w))/(2*upperRadius^2)-(t.angle:ℝ)*totalAngle M P whole s w:=by
  let i:=Planar.B18Actual.RunGeometry.first M P s
  let A:=idx M P whole s 0
  let C:=idx M P whole s w
  let g:=∑k∈Finset.range 4,edgeTurn D (path D i k)
  have begin_ : A=i:=by
    rw [show A=_ from idx_at M P whole s (k:=0) (Nat.zero_le _)]
    exact first_serial M P whole s
  have finish : C=path D i 4:=by
    rw [show C=_ from idx_at M P whole s le_rfl,Planar.B18Actual.RunGeometry.serial_at M P whole few s _ le_rfl]
    change path D i (Planar.B18Actual.RunGeometry.steps M P whole s)=_
    rw [four]
  have adjacent (k : ℕ) : VoronoiAdjacent M.diagram.center (P.vertex s) (O D (idx M P whole s k)):=Planar.B18Actual.RunGeometry.serial_edge M P whole s _
  have hmem : P.vertex s ∈ Q D := originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem s)).1
  let B : Bridge D i (path D i 4):=⟨P.vertex s,hmem,
    begin_ ▸ (adjacent 0).symm,finish ▸ adjacent w⟩
  have eq := Classification.ShortSeparator.no_jump D (M.diagram.rho_lt.trans radius_lt_upperRadius) (by decide : 4≤11) B
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at eq
  rw [←Finset.sum_div] at eq
  have actual : g=DiskCovering.Geometry.Basic.SignedAngle.value (M.diagram.center (O D A)) (M.diagram.center (O D C)):=by
    rw [begin_,finish]
    have h0 : path D i 0 = i := rfl
    simpa only [g,edgeTurn,point,path_step,O,h0] using (div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp eq
  have lo : 0≤g:=Finset.sum_nonneg (fun k _=>by
    rw [edgeTurn,DiskCovering.Geometry.Basic.SignedAngle.value,ite_eq_left (Classification.OwnerEdgeGeometry.owner_gap_positive D _).le]
    exact (angle_mem_Icc _ _).1)
  have hi : g≤1.76:=calc
    _≤∑_k∈Finset.range 4,(0.44:ℝ):=Finset.sum_le_sum (fun k _=>by
      have b:=(abs_le.mp (outer_gap D (M.diagram.rho_lt.trans radius_lt_upperRadius) (path D i k))).2
      linarith only [b])
    _=1.76:=by norm_num
  have leg (k : ℕ) : length (vec M P whole s k)≤2*upperRadius:=by
    obtain ⟨_,p,hs,ho⟩:=adjacent k
    have b:=Energy.SupportCapacity.SupportCapacityGeometry.edgeLength_le_of_common_disk M.diagram.radius_nonneg
      (cell_distance_le M.diagram.covering ho) (cell_distance_le M.diagram.covering hs)
    dsimp only [Energy.SupportCapacity.SupportCapacityGeometry.edgeLength] at b
    dsimp only [vec, loc]
    linarith only [b,M.diagram.rho_lt.trans radius_lt_upperRadius]
  have positive : 0<w:=by
    by_contra b
    have e : w=0:=Nat.eq_zero_of_not_pos b
    simp only [Planar.B18Actual.RunGeometry.steps,e,Planar.B18Actual.RunGeometry.offset,Finset.range_zero,Finset.sum_empty] at four
    omega
  have cap:=angle_cap M P whole s
  have start:=represented (lengths_pos_of_cross_pos (atom_data M P whole s positive).1).1
  have end_:=star_turn M P whole s positive w le_rfl
  have paid:=DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanEnds.physical t valid D (i:=A) (j:=C) S start end_ (leg 0) (leg w) cap.1 cap.2
    (actual ▸ lo) (actual ▸ hi)
  dsimp only at paid
  rw [←actual] at paid
  exact paid

/-- All intermediate owner wedges cancel against the corresponding original
triangle areas. This is signed and valid for a retained cut as well. -/
theorem telescope (k : ℕ) (fit : k≤w) :
    (∑j∈Finset.range k,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))=
      (cross (loc M P whole s 0) (loc M P whole s k)-orient S (loc M P whole s 0) (loc M P whole s k))/(2*upperRadius^2):=by
  induction k with
  | zero=>simp [orient,cross,vsub]; ring
  | succ k ih=>
    rw [Finset.sum_range_succ,ih (by omega),(atom_data M P whole s (by omega : k<w)).2.2]
    dsimp only [orient,vsub,cross]
    ring

theorem originalAt (t : Classification.B17Profile.Switch.SeventeenProfile.Tariff) (valid : DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.Valid t) (few : ears D≤1) (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) :
    (t.m:ℝ)*(∑k∈Finset.range 4,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-t.b≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    (t.angle:ℝ)*totalAngle M P whole s w:=by
  rw [telescope M P whole s w le_rfl]
  exact endpoints M P whole s t valid few four

theorem original (few : ears D≤1) (four : Planar.B18Actual.RunGeometry.steps M P whole s=4) :
    7.59*(∑k∈Finset.range 4,edgeTurn D (path D (Planar.B18Actual.RunGeometry.first M P s) k))-5.141≤
    (∑j∈Finset.range w,(cross (loc M P whole s j) (loc M P whole s (j+1))/(2*upperRadius^2)-areaAt M P whole s j))-
    totalAngle M P whole s w/2:=by
  have h:=originalAt M P whole s DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.basic DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.basic_valid few four
  norm_num [DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanPrice.basic] at h ⊢
  linarith only [h]

end
end DiskCovering.N30.Lower.B18.Fans.Four.B18Actual.FourFanWalk
