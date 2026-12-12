module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes
public import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.Sources.TwelveSourceTable
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.Certificates.Sources.TwelveSourceTable

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveNear
open Root (radius)
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def pay (a b c d : ℚ) : Bool :=
  let f:=OneDeep.Eleven.Scalar.feeBisect a b c d 15 0 1
  OneDeep.Eleven.Scalar.feeCut a b c d f &&
  match OneDeep.Eleven.Scalar.charges c d DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings,OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
  | some x,some y => Certificates.Sources.TwelveSourceTable.keys.any fun r=>
    decide ((r.1:ℚ)/65536≤c ∧ c<(r.1:ℚ)/65536+1/256 ∧
      (47733/200000:ℚ)*f+x+y+(164433/500000:ℚ)*r.2≤4088/10000)
  | _,_ => false

theorem checked : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes.check pay 10 (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q (OneDeep.Eleven.Scalar.Q-3)
    (2+Classification.UnifiedKernels.StarPackets.E) = true := by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem endpoint (z : Fin M.diagram.m) (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    (i : Fin P.size) (adj : P.vertex i∈neighbors M.diagram.center z) (rod : ownerRadius M o≤rad M P i+2) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w*fee M P o i+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P i+
      (beta OneDeep.Eleven.Scalar.Q (ownerRadius M o)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation.cap M P z i≤4088/10000 := by
  let O:=ownerRadius M o
  let t:=rad M P i
  let Z:=scaledSite M.diagram z
  let S:=scaledSite M.diagram (P.vertex i)
  have ob:=owner_range M o
  have tb:=Leaves.Eleven.LeafEleven.shell_range M P i
  have op : 0<O := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : 0<((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) ob.1
  have tp : 0<t := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : 0<((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) tb.1
  have reach:=neighbor_range M.diagram z (P.vertex i) adj
  have tri:=length_vsub_triangle S Z (0,0)
  rw [length_vsub_zero,length_vsub_zero] at tri
  have limit : t≤((2+Classification.UnifiedKernels.StarPackets.E:ℚ):ℝ) := by
    change length S≤_
    have zr:=z_bound M single
    change length Z≤E at zr
    change 0<length (vsub S Z) ∧ length (vsub S Z)≤2 at reach
    have lim : length S≤2+E := by linarith only [zr,tri,reach.2]
    simpa [Classification.UnifiedKernels.StarPackets.E,E] using lim
  refine DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes.sound rod ?_ 10 ob ⟨tb.1,limit⟩ checked
  intro a b c d oh th valid
  let f:=OneDeep.Eleven.Scalar.feeBisect a b c d 15 0 1
  have pair:=Bool.and_eq_true_iff.mp valid
  have fh:=OneDeep.Eleven.Scalar.feeCut_sound oh th pair.1
  cases hs : OneDeep.Eleven.Scalar.charges c d DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings with
  | none => simp [pay,hs] at valid
  | some x =>
    cases ho : OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
    | none => simp [pay,hs,ho] at valid
    | some y =>
      obtain ⟨r,mem,cond⟩:=List.any_eq_true.mp (by simpa only [hs,ho] using pair.2)
      have p : (r.1:ℚ)/65536≤c ∧ c<(r.1:ℚ)/65536+1/256 ∧
          (47733/200000:ℚ)*f+x+y+(164433/500000:ℚ)*r.2≤4088/10000 := of_decide_eq_true cond
      obtain ⟨s,good,id,val⟩:=Certificates.Sources.TwelveSourceTable.find_source r mem
      have low : (s.radius:ℝ)≤(c:ℝ) := by
        have l : s.radius≤c := by
          unfold Classification.UnifiedKernels.StarPackets.Source.radius
          rw [id]
          exact p.1
        exact_mod_cast l
      have sh:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveSource.neighbor_cap M P single i adj s good (low.trans th.1)
      rw [val] at sh
      have shell:=OneDeep.Eleven.Scalar.charges_sound tp th DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings hs
      have own:=OneDeep.Eleven.Scalar.charges_sound op oh DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner ho
      rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings_eq] at shell
      rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.owner_eq] at own
      have cap : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w*(f:ℝ)+(x:ℝ)+(y:ℝ)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu*(r.2:ℝ)≤4088/10000 := by
        have hc := (Rat.cast_le (K:=ℝ)).mpr p.2.2
        unfold DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu
        push_cast at hc
        exact hc
      have pos : 0≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w]
      have mp : 0≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu]
      exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left fh pos) shell) own)
        (mul_le_mul_of_nonneg_left sh mp)).trans cap

theorem neighbor_owner (z : Fin M.diagram.m) (single : deepSites M.diagram.center={z}) (o : Fin M.diagram.B)
    (nn : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors=1) (ee : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior=0)
    (mixed : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed=0) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  let O:=ownerRadius M o
  let lim:=(4088/10000:ℝ)-(beta OneDeep.Eleven.Scalar.Q O+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o)
  have t0 : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o=0 := by simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta,nn,ee,mixed,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta]
  have e0 : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o=0 := by simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta,nn,ee,mixed,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta]
  have width:=OneDeep.EdgeGroups.group_count M.diagram P z o
  change DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior+
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed=_ at width
  rw [nn,ee,mixed] at width
  have count : (B16.OneDeep.edges M.diagram P o).card=1 := by omega
  have each (i : Fin P.size) : 0≤leg M P o i-spoke M P z o i := by
    by_cases hit : P.vertex i∈neighbors M.diagram.center z <;>
      simp [leg,spoke,OneDeep.GroupWindow.share,hit]
  have same : (∑i,(leg M P o i-spoke M P z o i))=0 := by
    rw [Finset.sum_sub_distrib,total_legs,total_spokes,nn,mixed,count]
    norm_num
  refine le_trans (owner_le M P z o (near:=lim) (far:=lim) ?_) ?_
  · intro i positive
    have hit : P.vertex i∈neighbors M.diagram.center z := by
      by_contra no
      have zero:=Finset.single_le_sum (s:=Finset.univ) (fun j _=>each j) (Finset.mem_univ i)
      rw [same,show spoke M P z o i=0 from by simp [spoke,OneDeep.GroupWindow.share,no]] at zero
      linarith only [zero,positive]
    have h : 0<OneDeep.GroupWindow.legs M.diagram P o i := by
      dsimp only [leg] at positive
      exact_mod_cast positive
    have link:=OneDeep.GroupWindow.owner_rod M.diagram P i o h
    let S:=scaledSite M.diagram (P.vertex i)
    let C:=scaledSite M.diagram (M.diagram.boundary.owner o)
    have tri:=length_vsub_triangle C S (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap C S] at tri
    have rod : O≤OneDeep.Eleven.rad M P i+2 := by
      change length C≤length S+2
      change length (vsub S C)≤2 at link
      linarith only [tri,link]
    have charge:=endpoint M P z single o i hit rod
    rw [t0,e0]
    simp only [ite_eq_left hit,sub_zero]
    dsimp only [lim,O]
    linarith only [charge]
  · change _ ≤ (377/2000:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors+
      (19/100:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior+(37/200:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed+2203/10000
    rw [t0,e0,nn,ee,mixed]
    dsimp only [lim,O]
    norm_num

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveNear
