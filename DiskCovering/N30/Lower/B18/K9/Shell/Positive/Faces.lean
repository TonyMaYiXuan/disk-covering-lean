module

public import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Prices
public import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Star
meta import DiskCovering.N30.Lower.B18.K9.Shell.Positive.Prices
meta import DiskCovering.N30.Lower.B18.K9.Shell.Equal.Star

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length_vsub_swap)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.Dominant Classification.EighteenFan.Dominant.Triangle
open Classification.EighteenFan.OuterPairs B16.StarFaceGeometry Ears.NinePath.Ring
open Equal.B18Actual.NineEqualChart Equal.B18Actual.NineEqualOriginal Zero.B18Actual.NineDual Dual.B18Actual.NineDual DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineDual
open scoped BigOperators

def row (port : Bool) (u : Pose) (r : Fin 22) := DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositivePrices.rows port (faceAt u r)
def key (r : Fin 22) (j : Fin 3) : Fin 21×Fin 21 :=
  let a:=raw r (j+1)
  let b:=raw r (j+2)
  (min a b,max a b)
def wire (port : Bool) (u : Pose) (r : Fin 22) (j : Fin 3) := edge (row port u r) (cornerAt u r j)
def weight (port : Bool) (u : Pose) (i : Fin 12) : Int :=
  ∑j : Fin 12,if mapped u (Fin.ofNat 21 j.val)=Fin.ofNat 21 i.val then DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositivePrices.rates port j else 0
def coefficient (port : Bool) (u : Pose) (r : Fin 22) (j : Fin 3) : Int :=
  if (raw r j).val<12 then weight port u (Fin.ofNat 12 (raw r j).val) else -5500
def bill (port : Bool) (u : Pose) (r : Fin 22) : Ears.NinePath.Ring.Faces.Row :=
  let a:=coefficient port u r
  let e:=wire port u r
  let R:=row port u r
  ⟨a 0,e 0,a 1,e 1,a 2,e 2,R.raw,R.fare⟩
def mass (port : Bool) (u : Pose) := ∑r : Fin 22,(row port u r).fare
private theorem corner_weight : ∀ (port : Bool) (u : Pose) (r : Fin 22) (j : Fin 3),
    coefficient port u r j = angle (row port u r) (cornerAt u r j) := by
  native_decide

theorem accepted (port : Bool) (u : Pose) (r : Fin 22) :
    Ears.NinePath.Ring.Faces.check (bill port u r) = true := by
  have h : bill port u r = Equal.B18Actual.NineEqualChart.reindex (row port u r) (cornerAt u r) := by
    simp only [bill, Equal.B18Actual.NineEqualChart.reindex, wire, corner_weight]
  rw [h]
  exact check_reindex (row port u r) (Equiv.ofBijective _ (corner_bijective u r))
    (DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositivePrices.checked port (faceAt u r))

theorem net : ∀(port : Bool) (u : Pose) (e : Fin 21×Fin 21),
    ∑r : Fin 22,∑j : Fin 3,(if key r j=e then wire port u r j else 0)=0:=by native_decide
theorem bound : ∀(p : Bool) (u : Pose),
    let c : ℚ:=((∑v,weight p u v:ℤ):ℚ)/10000
    0<8.65+c ∧ (mass p u:ℚ)/1000000<(8.65+c)*(2*3.141592)-18*1.829+(if p then 2.575 else 2.078):=by native_decide
theorem shell_weight : ∀(p : Bool) (u : Pose) (v : Fin 9),
    weight p u (Fin.ofNat 12 v.val)=if p ∧ v=sh u 0 then -4500 else 0:=by native_decide

noncomputable section
variable {ρ : ℝ} {M : StrictModel ρ} {P : Data M.diagram.center (originalBlock M.root)} {hk : P.size=9}
variable (T : Marking M P hk 3 3) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram

def edgeCost (p : Bool) (u : Pose) (r : Fin 22) :=
  ∑j,rate (wire p u r j)*squared T whole (key r j).1 (key r j).2/4

theorem all_edges (p : Bool) (u : Pose) : (∑r,edgeCost T whole p u r)=0:=by
  let X:=fun e : Fin 21×Fin 21=>squared T whole e.1 e.2/40000
  let F:=fun (e : Fin 21×Fin 21) (r : Fin 22) (j : Fin 3)=>if key r j=e then wire p u r j else 0
  have each (r : Fin 22) (j : Fin 3) :
      rate (wire p u r j)*squared T whole (key r j).1 (key r j).2/4=∑e,(F e r j:ℝ)*X e:=by
    rw [Finset.sum_eq_single (key r j)]
    · simp only [F,ite_true,rate,X];ring
    · intro e _ no;simp only [F,ite_eq_right (Ne.symm no),Int.cast_zero,zero_mul]
    · simp
  simp only [edgeCost,each]
  simp_rw [Finset.sum_comm (s:=(Finset.univ : Finset (Fin 3))) (t:=(Finset.univ : Finset (Fin 21×Fin 21)))]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp only [←Finset.sum_mul]
  change (∑r,∑j,(F e r j:ℝ))*X e=0
  have zero : (∑r,∑j,(F e r j:ℝ))=0:=by exact_mod_cast net p u e
  rw [zero,zero_mul]

theorem side (r : Fin 22) (j : Fin 3) : squared T whole (key r j).1 (key r j).2=
    TwoEars.Fan.Zero.sideSq D (here T whole r (j+1)) (here T whole r (j+2)):=by
  let a:=raw r (j+1)
  let b:=raw r (j+2)
  change squared T whole (min a b) (max a b)=squared T whole a b
  rcases le_total a b with lt|gt
  · rw [min_eq_left lt,max_eq_right lt]
  · rw [min_eq_right gt,max_eq_left gt,symmetric T whole b a]

theorem cost_split (p : Bool) (u : Pose) (few : ears D≤1) (r : Fin 22) :
    (∑j,rate (coefficient p u r j)*ang T whole r j)=
      (∑v,rate (weight p u v)*angleAt (siteAt T v) (actual T whole r))-0.55*boundary T whole r:=by
  let z:=raw r
  have one (j : Fin 3) :
      rate (coefficient p u r j)*ang T whole r j =
      (∑v : Fin 12,rate (weight p u v)*(if z j=Fin.ofNat 21 v.val then ang T whole r j else 0))-
      0.55*(if 12≤(z j).val then ang T whole r j else 0):=by
    unfold coefficient
    by_cases h : (z j).val<12
    · let v : Fin 12:=⟨(z j).val,h⟩
      have eq : z j=Fin.ofNat 21 v.val:=Fin.ext (by simp [v,Fin.ofNat,Nat.mod_eq_of_lt (z j).isLt])
      rw [Finset.sum_eq_single v]
      · simp only [z] at h
        have hv : Fin.ofNat 12 (raw r j).val = v := Fin.ext (Nat.mod_eq_of_lt h)
        rw [ite_eq_left h, ite_eq_right (show ¬12≤(z j).val by dsimp only [z]; omega), eq, ite_eq_left rfl, hv, mul_zero, sub_zero]
      · intro i _ diff
        have ne : z j≠Fin.ofNat 21 i.val:=fun x=>diff (Fin.ext (by
          have h':=congrArg Fin.val (eq.symm.trans x)
          simpa [Fin.ofNat,Nat.mod_eq_of_lt (show v.val<21 by omega),Nat.mod_eq_of_lt (show i.val<21 by omega)] using h'.symm))
        rw [ite_eq_right ne, mul_zero]
      · simp
    · have ne (i : Fin 12) : z j≠Fin.ofNat 21 i.val:=fun x=>h (by
        have q:=congrArg Fin.val x
        simp [Fin.ofNat,Nat.mod_eq_of_lt (show i.val<21 by omega)] at q;omega)
      simp only [show ¬(raw r j).val<12 from h,ite_false,ite_eq_left (Nat.le_of_not_gt h),ne,
        mul_zero,Finset.sum_const_zero,zero_sub]
      norm_num [rate]
  simp_rw [one]
  dsimp only [z]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_comm]
  simp_rw [←Finset.mul_sum,summed_corner T whole few r]
  rfl

theorem one (hm : M.diagram.m=30) (hb : M.diagram.B=18) (p : Bool) (u : Pose) (r : Fin 22) :
    (area (actual T whole r) upperRadius-0.55*boundary T whole r)+(∑v,rate (weight p u v)*angleAt (siteAt T v) (actual T whole r))+
      edgeCost T whole p u r ≤ ((row p u r).fare:ℝ)/1000000:=by
  have few:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineEars.at_most_one M hm hb
  have A:=mounted T whole few r
  let v:=here T whole r
  have ne (a b : Fin 3) (diff : a≠b) : v a≠v b:=fun eq=>diff (A.2 eq)
  have paid:=Ears.NinePath.Ring.Faces.paid D (M.diagram.rho_lt.trans radius_lt_upperRadius) (bill p u r) (accepted p u r)
    (actual T whole r) (A.1 0) (A.1 1) (A.1 2) (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
  have rev (i j : Fin 3) : TwoEars.Fan.Zero.sideSq D (v i) (v j)=TwoEars.Fan.Zero.sideSq D (v j) (v i):=by
    dsimp only [TwoEars.Fan.Zero.sideSq];rw [length_vsub_swap]
  have sumprice:=cost_split T whole p u few r
  unfold edgeCost
  simp_rw [side T whole]
  rw [Fin.sum_univ_three] at sumprice ⊢
  dsimp only [bill] at paid
  change area (actual T whole r) upperRadius+rate (coefficient p u r 0)*ang T whole r 0+
    rate (coefficient p u r 1)*ang T whole r 1+rate (coefficient p u r 2)*ang T whole r 2+
    (rate (wire p u r 0)*TwoEars.Fan.Zero.sideSq D (v 2) (v 1)+
     rate (wire p u r 1)*TwoEars.Fan.Zero.sideSq D (v 0) (v 2)+
     rate (wire p u r 2)*TwoEars.Fan.Zero.sideSq D (v 1) (v 0))/4≤_ at paid
  rw [rev 2 1,rev 0 2,rev 1 0] at paid
  dsimp only [v] at paid
  simp only [show (0+1:Fin 3)=1 by decide, show (0+2:Fin 3)=2 by decide,
    show (1+1:Fin 3)=2 by decide, show (1+2:Fin 3)=0 by decide,
    show (2+1:Fin 3)=0 by decide, show (2+2:Fin 3)=1 by decide]
  linarith only [paid,sumprice]

theorem boundary_sum (hm : M.diagram.m=30) (hb : M.diagram.B=18) (few : ears D≤1) :
    ∑r,boundary T whole r=∑f∈layer D (Q D) 2,sector D (Finset.univ\Q D) f:=by
  let e:=rimEquiv T whole hm hb (by decide) few
  have ext : (∑i : Fin 9,sector D (Finset.univ\Q D) (outside T whole i))=∑f∈layer D (Q D) 2,sector D (Finset.univ\Q D) f:=
    (e.sum_comp (fun f=>sector D (Finset.univ\Q D) f.val)).trans (Finset.sum_subtype _ (fun _=>Iff.rfl) _).symm
  rw [Fin.sum_univ_add (a:=13) (b:=9),←ext]
  have nr : ∀(i : Fin 13) (j : Fin 3),¬12≤(raw (Fin.castAdd 9 i) j).val:=by decide +kernel
  have rr : ∀(i : Fin 9) (j : Fin 3),12≤(raw (Fin.natAdd 13 i) j).val ↔ j=2:=by decide +kernel
  simp [boundary,nr,rr,ang,actual,(on_rim T whole _).2.2,outside_sector T whole few]

end
end DiskCovering.N30.Lower.B18.K9.Shell.Positive.B18Actual.NinePositiveFaces
