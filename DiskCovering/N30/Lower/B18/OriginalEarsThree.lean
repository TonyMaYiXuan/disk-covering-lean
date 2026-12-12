module

public import DiskCovering.N30.Lower.B18.OriginalEarsShortPrice
public import DiskCovering.N30.Lower.Classification.EighteenEar.ThreeDeep
meta import DiskCovering.N30.Lower.B18.OriginalEarsShortPrice
meta import DiskCovering.N30.Lower.Classification.EighteenEar.ThreeDeep

@[expose] public section

namespace DiskCovering.N30.Lower.B18.OriginalEars
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length_nonneg)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi Classification.BoundaryFacePrices B16.StarFaceGeometry
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def reserveAt (r : ShortRate) (i : Fin D.B) :=
  edgeCross D i/(2*upperRadius^2)-(r.ordinary.m:ℝ)*edgeTurn D i+(r.ordinary.b:ℝ)
def fixedAt (r : ShortRate) (g : D.Face) :=
  area g upperRadius+(2*(r.ordinary.b:ℝ)-(r.cut:ℝ))
def due (r : ShortRate) (f : D.Face) :=
  chordCapacity (r.ordinary.angle:ℝ) (normalizedChord D upperRadius (Q D) f)

private theorem single_rate {r : ShortRate} (ok : r.Accept) (hU : D.rho<upperRadius) (j : Fin D.B) :
    chordCapacity (r.ordinary.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D j)≤reserveAt D r j := by
  have pay:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true r.ordinary ok.angle ok.slope ok.switch (Classification.B17Profile.Switch.SeventeenProfile.physical D j hU).some
  change (r.ordinary.m:ℝ)*edgeTurn D j-(r.ordinary.b:ℝ)≤edgeCross D j/(2*upperRadius^2)-
    chordCapacity (r.ordinary.angle:ℝ) (Classification.B17Profile.Switch.SeventeenProfile.chord D j) at pay
  dsimp only [reserveAt]
  linarith only [pay]

private theorem local_reserve {r : ShortRate} (ok : r.Accept) (hU : D.rho<upperRadius) (j : Fin D.B) :
    0≤reserveAt D r j := by
  have d0 : 0≤Classification.B17Profile.Switch.SeventeenProfile.chord D j:=div_nonneg (length_nonneg _) (by norm_num [upperRadius,upperRadiusQ])
  exact ((show 0≤Classification.B17Profile.Switch.SeventeenProfile.chord D j*(1+Real.sqrt (1-(Classification.B17Profile.Switch.SeventeenProfile.chord D j)^2))+
      (r.ordinary.angle:ℝ)*Real.arcsin (Classification.B17Profile.Switch.SeventeenProfile.chord D j) from add_nonneg (mul_nonneg d0 (by positivity))
      (mul_nonneg (Rat.cast_nonneg.mpr ok.angle) (Real.arcsin_nonneg.mpr d0))).trans (le_max_left _ _)).trans
    (single_rate D ok hU j)

theorem short_account {r : ShortRate} (ok : r.Accept) (span : MixedSpan D)
    (root : InteriorVertex D.center) (hU : D.rho<upperRadius) :
    (∑ f∈layer D (Q D) 1,due D r f)+(∑ g∈layer D (Q D) 0,fixedAt D r g)≤∑ j,reserveAt D r j:=by
  let L:=fun f : ↑(layer D (Q D) 1)=>lists D span f
  have each (f : ↑(layer D (Q D) 1)) : due D r f.val+(∑ e∈(L f).ears,fixedAt D r e)≤
      ∑ j∈(L f).edges,reserveAt D r j:=by
    rcases (L f).shape with ⟨j,eq,s,e⟩|⟨j,ear,s,e⟩
    · obtain ⟨a,b,ne⟩:=boundary_labels D j
      rw [eq] at a b
      have pair:=chord_of_pair D (Finset.mem_filter.mp f.property).2 ne a b (out D _) (out D _) upperRadius
      rw [s,e,Finset.sum_singleton,Finset.sum_empty,add_zero,due,pair]
      exact single_rate D ok hU j
    · have ne : j≠N D j:=fun h => (boundary_labels D j).2.2 (congrArg (O D) h)
      rw [s,e,Finset.sum_pair ne,Finset.sum_singleton]
      have pay:=ear_bill D ok hU f.property ear
      have pos : 0<2*upperRadius^2:=by norm_num [upperRadius,upperRadiusQ]
      have geom:=ear_identity D ear
      let A:=cross (D.center (O D j)) (D.center (O D (N D (N D j))))
      have earArea : area (face D j) upperRadius=edgeCross D j/(2*upperRadius^2)+edgeCross D (N D j)/(2*upperRadius^2)-A/(2*upperRadius^2):=by
        rw [←add_div,←sub_div]
        exact (eq_div_iff pos.ne').mpr (by simpa only [edgeCross,A,mul_comm] using geom)
      change (r.ordinary.m:ℝ)*(edgeTurn D j+edgeTurn D (N D j))-(r.cut:ℝ)≤A/(2*upperRadius^2)-due D r f.val at pay
      dsimp only [fixedAt,reserveAt]
      rw [earArea]
      linarith only [pay]
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun f _=>each f)
  rw [Finset.sum_add_distrib] at paid
  have firstSum : (∑ f : ↑(layer D (Q D) 1),due D r f.val)=∑ f∈layer D (Q D) 1,due D r f:=
    (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm
  rw [firstSum,←Finset.sum_biUnion (fun f _ g _ ne=>Classification.B17Profile.Outer.SeventeenProfile.disjoint_ears D span ne),
    ←Finset.sum_biUnion (fun f _ g _ ne=>Classification.B17Profile.Outer.SeventeenProfile.disjoint_edges D span ne),all_ears D span root] at paid
  exact paid.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>local_reserve D ok hU j))

variable {ρ : ℝ} (M : StrictModel ρ)

theorem three_tax {r : ShortRate} (ok : r.Accept) {c : ℝ}
    (support : ∀ x∈Set.Icc 0 Real.pi,B16.StarAngleSupport.faceSupport x-(r.ordinary.angle:ℝ)*x≤c)
    (hm : M.diagram.m=30) (hb : M.diagram.B=18) (three : ears M.diagram=3)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram)
    :
    coreTax M.diagram+2*Real.pi*((r.ordinary.m:ℝ)+(r.ordinary.angle:ℝ))≤
    (P.size:ℝ)*c+((layer M.diagram (Q M.diagram) 3).card:ℝ)*(12990382/10000000)+
      12*(r.ordinary.b:ℝ)+3*(r.cut:ℝ) := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have pay:=short_account D ok (independent_only M hm hb).1 M.root hU
  have ann:=annulus_at M (r.ordinary.angle:ℝ) c support (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
  dsimp only at ann
  have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
  have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
  have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
    fun f => by rw [whole]
  simp only [hl1,hl2,hnc] at ann
  have split:=layers D (fun f=>area f upperRadius)
  rw [total] at split
  have tax:=tax_area D hU
  change (layer D (Q D) 0).card=3 at three
  dsimp only [D] at pay ann split tax three
  simp only [reserveAt,Finset.sum_sub_distrib,fixedAt,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum,
    full_turns,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,three,hb,Nat.cast_ofNat] at pay
  have eq : (∑ j,edgeCross M.diagram j)=Classification.OwnerAreaBudget.flux M.diagram:=rfl
  rw [eq] at pay
  dsimp only [due] at pay
  linarith only [pay,ann,split,tax]

/-- Three independent original OOO ears contradict the full ten-shell annulus,
for every original two-deep core. -/
theorem no_three_ten (hm : M.diagram.m=30) (hb : M.diagram.B=18)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=10) : ears M.diagram≤2 :=by
  have top:=at_most_three M.diagram M.root hm.le hb (M.diagram.rho_lt.trans radius_lt_upperRadius)
  have sites:=owner_partition M.diagram
  change M.diagram.B+(Q M.diagram).card=M.diagram.m at sites
  rw [←whole] at sites
  have coreEq:=core_card M.diagram (Q M.diagram)
  have fc : (layer M.diagram (Q M.diagram) 3).card+P.size=22:=by
    have orig:=Classification.PhysicalRim.original_counts M.diagram M.root M.deep
      (fun z h=>by rw [whole];exact (Finset.mem_sdiff.mp h).1) (by omega) P
    have faces:=orig.1
    rw [coreEq,←whole]
    omega
  by_contra! bad
  have three : ears M.diagram=3:=by omega
  have H:=three_tax M three_accepted shell_bound hm hb three P whole
  have tax:=tax_nonnegative M.diagram
  have core : (layer M.diagram (Q M.diagram) 3).card=12:=by omega
  rw [core,size] at H
  norm_num [threeRate,sheet] at H
  linarith only [H,tax,Real.pi_gt_d6]

def nineRate : ShortRate := ⟨⟨10.053,2.35902,0.301⟩,0.992,2.54055,3.70666⟩

private theorem nine_checked : nineRate.Accept:=by
  exact ⟨by norm_num [nineRate],by norm_num [nineRate],by norm_num [nineRate],by native_decide,by native_decide,by native_decide⟩

private theorem nine_support (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) :
    B16.StarAngleSupport.faceSupport x-0.301*x≤1.001 := by
  have h:=B16.StarAngleSupport.check_sound (k:=-0.301) (cap:=1.001) 18 (a:=0) (b:=3.142)
    (x:=x) (by native_decide) (by norm_num;exact ⟨hx.1,by linarith only [hx.2,Real.pi_lt_d6]⟩)
  norm_num at h
  linarith only [h]

/-- In the three-ear nine-shell case the original area left for the entire core
already falls short of even a single ordinary five-star area deficit. -/
theorem three_nine_six (hm : M.diagram.m=30) (hb : M.diagram.B=18) (three : ears M.diagram=3)
    (P : Data M.diagram.center (originalBlock M.root)) (whole : originalBlock M.root=Q M.diagram)
    (size : P.size=9) {x y z : Fin M.diagram.m} (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (deep : deepSites M.diagram.center={x,y,z}) :
    (neighbors M.diagram.center x).card=6 ∧ (neighbors M.diagram.center y).card=6 ∧
      (neighbors M.diagram.center z).card=6 ∧ ∃ f : M.diagram.Face,f.val=deepSites M.diagram.center := by
  let D:=M.diagram
  have sites:=owner_partition D
  change D.B+(Q M.diagram).card=D.m at sites
  rw [←whole] at sites
  have faces:=(Classification.PhysicalRim.original_counts D M.root M.deep
    (fun v hv=>by rw [whole];exact (Finset.mem_sdiff.mp hv).1) (by dsimp only [D] at sites; omega) P).1
  have fc : (layer D (Q D) 3).card=13:=by rw [core_card,←whole]; dsimp only [D] at sites faces ⊢; omega
  have account:=three_tax M nine_checked nine_support hm hb three P whole
  rw [fc,size] at account
  norm_num [nineRate] at account
  have small : coreTax D<0.270 := by linarith only [account,Real.pi_gt_d6]
  have floor (v : Fin D.m) (hv : v∈deepSites D.center) : 6≤(neighbors D.center v).card:=by
    have four:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points v
      (mem_interiorSites.mp (Finset.mem_sdiff.mp hv).1)
    have credit:=star_le_core D hv
    by_contra! low
    rcases (show (neighbors D.center v).card=4 ∨ (neighbors D.center v).card=5 by omega) with h|h
    all_goals rw [h] at credit;norm_num [Classification.B16.Individual.StarPayments.credit] at credit;linarith only [small,credit]
  have fx:=floor x (by rw [deep];simp)
  have fy:=floor y (by rw [deep];simp)
  have fz:=floor z (by rw [deep];simp)
  dsimp only [D] at fx fy fz
  rcases Classification.EighteenEar.graph M P hm hb size whole xy xz yz deep with ⟨_,path⟩|⟨_,tri,face⟩
  · omega
  · exact ⟨by omega,by omega,by omega,face⟩

end
end DiskCovering.N30.Lower.B18.OriginalEars
