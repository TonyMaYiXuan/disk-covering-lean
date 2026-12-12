module

public import DiskCovering.N30.Lower.B18.K10.Degrees.Bill
public import DiskCovering.N30.Lower.B18.Fans.Three.Gain
public import DiskCovering.N30.Lower.B18.Planar.MeasuredRing
meta import DiskCovering.N30.Lower.B18.K10.Degrees.Data
meta import DiskCovering.N30.Lower.B18.K10.Degrees.Bill
meta import DiskCovering.N30.Lower.B18.Fans.Three.Gain
meta import DiskCovering.N30.Lower.B18.Planar.MeasuredRing

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeScore
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeData
open scoped BigOperators Classical

def skipped (W : Word) (i : Fin 10) := Finset.univ.filter fun j : Fin (W.width i)=>W.skip i j
def earned (W : Word) (i : Fin 10) :=
  let n:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i
  let c:=(skipped W i).card
  if n=4 then 12462 else if n=3 ∧ c=0 then 2374 else 5636*c
def score (W : Word) := ∑i,earned W i
private theorem checked : ∀(a b : Fin 8),1≤a.val → a.val≤b.val → 2≤b.val → a.val+b.val≤8 →
    let p:=chosen a.val b.val
    let coeff:ℚ:=8.09+((px p:ℚ)+(py p:ℚ))/10000
    0<coeff ∧ DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill.mass (R:=ℚ) p (a.val+3) (b.val+3) ≤
      coeff*(2*3.141592)-18*1.5968+(limit a.val b.val:ℚ)/10000:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole

theorem paid (i : Fin 10) (hb : M.diagram.B=18) (few : ears D≤1) :
    (earned W i:ℝ)/10000≤Fans.Four.B18Actual.FourFanGain.received M P whole (shellIdx M P hk i) few:=by
  let s:=shellIdx M P hk i
  let E:=skipped W i
  have stepped : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i=Planar.B18Actual.RunGeometry.steps M P whole s:=
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.true_offset M P hk whole (mixed_span M P whole few) i _
  by_cases big : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i=4
  · rw [earned,ite_eq_left big]
    have h:=Fans.Four.B18Actual.FourFanGain.four M P whole s hb few (stepped.symm.trans big)
    norm_num at h ⊢;exact h
  by_cases triple : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.steps W i=3 ∧ E.card=0
  · have zero : E=∅:=Finset.card_eq_zero.mp triple.2
    have single (j : Fin (width M P whole s)) : jump M P whole s j=1:=by
      rcases jump_shape M P whole few s j with ⟨one,_,_⟩|⟨two,_,_⟩
      · exact one
      · let j' : Fin ((DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M P hk whole).width i) := j
        have mem : j' ∈ E := by
          unfold E skipped
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j', decide_eq_true two⟩
        rw [zero] at mem;exact (Finset.notMem_empty _ mem).elim
    rw [earned,ite_eq_right big,ite_eq_left triple]
    have h:=Fans.Three.B18Actual.ThreeFanGain.strong M P whole s hb few (stepped.symm.trans triple.1) single
    norm_num at h ⊢;exact h
  have fallback:=Fans.Four.B18Actual.FourFanGain.outside M P whole s (few:=few)
  let F : Finset (Fin (width M P whole s)) := Finset.univ.filter (fun j => jump M P whole s j = 2)
  have hcard : F.card = E.card := by
    change (Finset.univ.filter (fun j : Fin (width M P whole s) => jump M P whole s j = 2)).card =
      (Finset.univ.filter (fun j : Fin (width M P whole s) => decide (jump M P whole s j = 2) = true)).card
    congr 1
  have hsum : (∑ j : Fin (width M P whole s), if jump M P whole s j = 2 then Fans.Four.B18Actual.FourFanGain.bonus else 0) =
      (E.card : ℝ) * Fans.Four.B18Actual.FourFanGain.bonus := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
  rw [hsum] at fallback
  rw [earned,ite_eq_right big,ite_eq_right triple]
  dsimp only [Fans.Four.B18Actual.FourFanGain.bonus,E] at fallback
  push_cast;linarith only [fallback]

theorem lower (hb : M.diagram.B=18) (few : ears D≤1) :
    (score W:ℝ)/10000≤∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few:=by
  have q:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>paid M P hk whole i hb few)
  have reindex : (∑i : Fin 10,Fans.Four.B18Actual.FourFanGain.received M P whole (shellIdx M P hk i) few)=
      ∑s,Fans.Four.B18Actual.FourFanGain.received M P whole s few:=
    (finCongr hk.symm).sum_comp (fun s=>Fans.Four.B18Actual.FourFanGain.received M P whole s few)
  simpa only [score,Nat.cast_sum,Finset.sum_div,reindex] using q

theorem original (hm : M.diagram.m=30) (hb : M.diagram.B=18) (few : ears D≤1)
    {x y : Fin M.diagram.m} (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    {a b : Nat} (a1 : 1≤a) (ab : a≤b) (b2 : 2≤b) (sz : a+b≤8)
    (dx : (neighbors M.diagram.center x).card=a+3) (dy : (neighbors M.diagram.center y).card=b+3) :
    (score W:Int)<limit a b:=by
  let p:=chosen a b
  let c:=8.09+((px p:ℝ)+(py p:ℝ))/10000
  obtain ⟨pos,budget⟩:=checked ⟨a,by omega⟩ ⟨b,by omega⟩ a1 ab b2 sz
  have upper:=DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill.account M P hk whole p hm hb pair edge
  rw [dx,dy] at upper
  have outer:=Fans.Four.B18Actual.FourFanGain.inner M P whole hb few
  have earned:=lower M P hk whole hb few
  have c0 : 0<c:=by
    have h : ((0:ℚ):ℝ)<((8.09+((px p:ℚ)+(py p:ℚ))/10000:ℚ):ℝ):=Rat.cast_lt.mpr pos
    dsimp only [c,p]; push_cast at h; norm_num at h ⊢; linarith only [h]
  have r : DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill.mass (R:=ℝ) p (a+3) (b+3) ≤ c*(2*3.141592)-18*1.5968+(limit a b:ℝ)/10000:=by
    have h : ((DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill.mass (R:=ℚ) p (a+3) (b+3):ℚ):ℝ)≤
        (((8.09+((px p:ℚ)+(py p:ℚ))/10000)*(2*3.141592)-18*1.5968+(limit a b:ℚ)/10000:ℚ):ℝ):=Rat.cast_le.mpr budget
    dsimp only [c,p,DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill.mass] at h ⊢
    push_cast at h; norm_num at h ⊢; linarith only [h]
  have turn:=mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left Real.pi_gt_d6 (by norm_num : (0:ℝ)<2)) c0
  have g : (score W:ℝ)<(limit a b:ℝ):=by
    dsimp only [rate,c] at upper r turn
    linarith only [earned,outer,upper,turn,r]
  exact_mod_cast g

end
end DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeScore
