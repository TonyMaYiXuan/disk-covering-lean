module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
public import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices
meta import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
meta import DiskCovering.N30.Lower.B17.Leaves.Eleven.LeafEleven

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.N30.Lower.B17.OneDeep OneDeep.Eleven
open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

abbrev Pay := ℚ → ℚ → ℚ → ℚ → Bool

/-- Only charged rods admit boxes separated by at most two radii. Clip both ends
before price lookup and before subdividing. -/
def check (pay : Pay) : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | depth,a,b,c,d =>
    let h:=min b (d+2)
    let l:=max c (a-2)
    if decide (d+2<a) || pay a h l d then true
    else match depth with
      | 0 => false
      | n+1 =>
        if h-a≥d-l then
          let mid:=(a+h)/2
          check pay n a mid l d && check pay n mid h l d
        else
          let mid:=(l+d)/2
          check pay n a h l mid && check pay n a h mid d

theorem sound {pay : Pay} {o t : ℝ} {result : Prop}
    (rod : o≤t+2) (localPay : ∀ {a b c d : ℚ},
      o∈Set.Icc (a:ℝ) (b:ℝ) → t∈Set.Icc (c:ℝ) (d:ℝ) → pay a b c d=true → result)
    (n : ℕ) {a b c d : ℚ} (ob : o∈Set.Icc (a:ℝ) (b:ℝ))
    (tb : t∈Set.Icc (c:ℝ) (d:ℝ)) (ok : check pay n a b c d=true) : result := by
  have cut {a d : ℚ} (lo : (a:ℝ)≤o) (hi : t≤d) : decide (d+2<a)=false := by
    apply decide_eq_false
    intro h
    have v : (d:ℝ)+2<a := by exact_mod_cast h
    linarith only [rod,lo,hi,v]
  induction n generalizing a b c d with
  | zero =>
    have yes : pay a (min b (d+2)) (max c (a-2)) d=true := by
      simpa [check,cut ob.1 tb.2] using ok
    refine localPay (a:=a) (b:=min b (d+2)) (c:=max c (a-2)) (d:=d) ?_ ?_ yes
    · refine ⟨ob.1,?_⟩
      push_cast
      exact le_min ob.2 (by linarith only [rod,tb.2])
    · refine ⟨?_,tb.2⟩
      push_cast
      exact max_le tb.1 (by linarith only [ob.1,rod])
  | succ n ih =>
    have hi : o≤((min b (d+2):ℚ):ℝ) := by
      push_cast; exact le_min ob.2 (by linarith only [rod,tb.2])
    have lo : (((max c (a-2)):ℚ):ℝ)≤t := by
      push_cast; exact max_le tb.1 (by linarith only [ob.1,rod])
    simp only [check,cut ob.1 tb.2,Bool.false_or] at ok
    split at ok
    next yes => exact localPay ⟨ob.1,hi⟩ ⟨lo,tb.2⟩ yes
    next =>
      split at ok
      next =>
        have halves:=Bool.and_eq_true_iff.mp ok
        rcases le_total o ((((a+min b (d+2))/2:ℚ):ℝ)) with h|h
        · exact ih ⟨ob.1,h⟩ ⟨lo,tb.2⟩ halves.1
        · exact ih ⟨h,hi⟩ ⟨lo,tb.2⟩ halves.2
      next =>
        have halves:=Bool.and_eq_true_iff.mp ok
        rcases le_total t ((((max c (a-2)+d)/2:ℚ):ℝ)) with h|h
        · exact ih ⟨ob.1,hi⟩ ⟨lo,h⟩ halves.1
        · exact ih ⟨ob.1,hi⟩ ⟨h,tb.2⟩ halves.2

def exterior (a b c d : ℚ) : Bool :=
  let fee:=OneDeep.Eleven.Scalar.feeBisect a b c d 15 0 1
  OneDeep.Eleven.Scalar.feeCut a b c d fee &&
  match OneDeep.Eleven.Scalar.charges c d DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings, OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
  | some shell,some owner => decide ((47733/200000:ℚ)*fee+shell+owner≤4103/10000)
  | _,_ => false

theorem exterior_checked : check exterior 16 (OneDeep.Eleven.Scalar.Q-1) OneDeep.Eleven.Scalar.Q (OneDeep.Eleven.Scalar.Q-3) OneDeep.Eleven.Scalar.Q=true := by
  native_decide

theorem exterior_sound {o t : ℝ} (rod : o≤t+2)
    (ob : o∈Set.Icc (((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) (OneDeep.Eleven.Scalar.Q:ℝ))
    (tb : t∈Set.Icc (((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) (OneDeep.Eleven.Scalar.Q:ℝ)) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w*endpointFee o t+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.phi t+
      (beta OneDeep.Eleven.Scalar.Q o+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.phi o)≤4103/10000 := by
  refine sound rod ?_ 16 ob tb exterior_checked
  intro a b c d oh th valid
  let f:=OneDeep.Eleven.Scalar.feeBisect a b c d 15 0 1
  have pair:=Bool.and_eq_true_iff.mp valid
  have fee:=OneDeep.Eleven.Scalar.feeCut_sound oh th pair.1
  cases hs : OneDeep.Eleven.Scalar.charges c d DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings with
  | none => simp [exterior,hs] at valid
  | some x =>
    cases ho : OneDeep.Eleven.Scalar.charges a b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner with
    | none => simp [exterior,hs,ho] at valid
    | some y =>
      have target : (47733/200000:ℚ)*f+x+y≤4103/10000 := by
        simpa only [hs,ho,decide_eq_true_eq] using pair.2
      have tp : 0<t := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : 0<((OneDeep.Eleven.Scalar.Q-3:ℚ):ℝ)) tb.1
      have op : 0<o := lt_of_lt_of_le (by norm_num [OneDeep.Eleven.Scalar.Q] : 0<((OneDeep.Eleven.Scalar.Q-1:ℚ):ℝ)) ob.1
      have shell:=OneDeep.Eleven.Scalar.charges_sound tp th DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings hs
      have owner:=OneDeep.Eleven.Scalar.charges_sound op oh DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.withOwner ho
      rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.rings_eq] at shell
      rw [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.owner_eq] at owner
      have cap : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w*(f:ℝ)+(x:ℝ)+(y:ℝ)≤4103/10000 := by
        have hc := (Rat.cast_le (K:=ℝ)).mpr target
        unfold DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w
        push_cast at hc
        exact hc
      have pos : 0≤DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w := by norm_num [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w]
      exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left fee pos) shell) owner).trans cap

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
open DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
/-- A true owner with one EE edge is charged using its own shell radii over the full disk. -/
theorem exterior_owner (z : Fin M.diagram.m) (o : Fin M.diagram.B)
    (nn : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors=0)
    (ee : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior=1)
    (mixed : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed=0) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o≤
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.price M P z o := by
  let O:=ownerRadius M o
  let limit:=(4103/10000:ℝ)-(beta OneDeep.Eleven.Scalar.Q O+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o)
  have noStar : (∑i,spoke M P z o i)=0 := by rw [total_spokes,nn,mixed];norm_num
  have theta0 : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o=0 := by
    simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta,nn,ee,mixed,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.theta]
  have eta0 : DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o=0 := by
    simp [DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta,nn,ee,mixed,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelvePrices.eta]
  refine le_trans (owner_le M P z o (near:=limit) (far:=limit) ?_) ?_
  · intro i positive
    have nnleg : P.vertex i∉neighbors M.diagram.center z := by
      intro h
      have one := Finset.single_le_sum (s:=Finset.univ) (f:=spoke M P z o)
        (fun j _=>show 0≤spoke M P z o j from Nat.cast_nonneg _) (Finset.mem_univ i)
      rw [noStar] at one
      have eq : spoke M P z o i=leg M P o i := by
        simp only [spoke,leg,OneDeep.GroupWindow.share,ite_eq_left h]
      linarith only [positive,one,eq]
    have h0 : 0<OneDeep.GroupWindow.legs M.diagram P o i := by
      dsimp only [leg] at positive
      exact_mod_cast positive
    have link:=OneDeep.GroupWindow.owner_rod M.diagram P i o h0
    let S:=scaledSite M.diagram (P.vertex i)
    let C:=scaledSite M.diagram (M.diagram.boundary.owner o)
    have tri:=length_vsub_triangle C S (0,0)
    rw [length_vsub_zero,length_vsub_zero,length_vsub_swap C S] at tri
    have rod : O≤OneDeep.Eleven.rad M P i+2 := by
      change length C≤length S+2
      change length (vsub S C)≤2 at link
      linarith only [link,tri]
    have localPay:=exterior_sound rod (OneDeep.Eleven.owner_range M o) (Leaves.Eleven.LeafEleven.shell_range M P i)
    simp only [theta0,ite_eq_right nnleg]
    change (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w-0)*OneDeep.Eleven.endpointFee O (OneDeep.Eleven.rad M P i)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.phi (OneDeep.Eleven.rad M P i)+0≤
      4103/10000-(beta OneDeep.Eleven.Scalar.Q O+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.phi O)
    linarith only [localPay]
  · change _ ≤ (377/2000:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors+
      (19/100:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior+
      (37/200:ℝ)*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed+2203/10000
    rw [theta0,eta0,nn,ee,mixed]
    dsimp only [limit,O,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi,ownerRadius]
    norm_num

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveBoxes
