module

public import DiskCovering.N30.Lower.B18.Planar.Deep.AngleData
public import DiskCovering.N30.Lower.B18.Caps.Force.Closure

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepProjection
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Lenses.B18Actual.LensCells Lenses.B18Actual.PairLens Lenses.Pair.B18Actual.PairLens DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepAngles
open Exact.Root.IntegerDifferenceClosure

def rays (ring : Fans.B18Actual.FanChart.Ring) :=
  (List.finRange 10).map fun i=>(⟨Fans.B18Actual.FanChart.endAt ((Fans.B18Actual.FanChart.prefix ring i.val:Int)-1),
    Fans.B18Actual.FanChart.endAt (Fans.B18Actual.FanChart.prefix ring (i.val+1)),36+i.val,3⟩ : Lens)
def aperture (M : Matrix) (t : Lens) := (lower M t.first t.last).toNat/1000
def angle (M : Matrix) (near : Bool) (t : Lens) :=
  (if near then nearBand else farBand).getD (aperture M t) 501

def reaches (fs : List (List Nat)) (M : Matrix) (v : Nat) (near : Bool) (s : Lens) :=
  decide (s.legs=3 ∧ v∈K8.B18Actual.EightPath.reaches fs s.site 2 ∧ 0≤lower M s.first s.last ∧
    upper M s.first s.last≤500000 ∧ aperture M s≤226 ∧ angle M near s≠501) && Lenses.B18Actual.LensDisk.contacts fs s
def cap2 (M : Matrix) (a b : Lens) :=
  min (upper M a.first b.first+upper M a.last b.last) (upper M a.first b.last+upper M a.last b.first)
def pair (M : Matrix) (near : Bool) (a b : Lens) :=
  let r : Int:=(angle M near a+angle M near b)*2000
  decide (r< -cap2 M b a ∧ cap2 M a b<2000000-r)
def triple (M : Matrix) (a b c : Lens) :=
  decide (cap2 M a b<1000000 ∧ cap2 M b c<1000000 ∧ 2000000+cap2 M c a<1000000)
def forbidden (fs : List (List Nat)) (M : Matrix) (v : Nat) (near : Bool) (rs : List Lens) :=
  let live:=rs.filter (reaches fs M v near)
  live.any (fun a=>angle M near a==0) ||
    live.any (fun a=>live.any (fun b=>pair M near a b)) ||
    live.any (fun a=>live.any (fun b=>live.any (fun c=>triple M a b c)))

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {fs : List (List Nat)}

private theorem delta (M : Matrix) (clock : End→ℝ) (B : Bounds M clock) (a b : Lens) :
    2000000*(mid clock b-mid clock a)≤(cap2 M a b:ℝ) := by
  rw [cap2,Int.cast_min,Int.cast_add,Int.cast_add]
  dsimp [mid]
  exact le_min (by linarith only [B a.first b.first,B a.last b.last])
    (by linarith only [B a.first b.last,B a.last b.first])

private theorem projected (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (M : Matrix) (B : Bounds M (time F.phase))
    (v : Nat) (near : Bool) (limit : length (F.measure.point v)≤(cap near:ℝ)) (s : Lens)
    (live : reaches fs M v near s=true) :
    0<angle M near s ∧ ∃k : Int,|mid (time F.phase) s-DiskCovering.Geometry.CentralPatch.DiskRayCone.center (F.measure.point v)-k|
       ≤(angle M near s:ℝ)/1000 ∧ |mid (time F.phase) s-DiskCovering.Geometry.CentralPatch.DiskRayCone.center (F.measure.point v)-k|<1/4 := by
  obtain ⟨inputs,hits⟩:=Bool.and_eq_true_iff.mp live
  obtain ⟨legs,seen,lo,hi,aMax,present⟩:=of_decide_eq_true inputs
  obtain ⟨e1,e2⟩:=of_decide_eq_true hits
  let a:=aperture M s
  have cert : DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepAngles.check a near (angle M near s)=true:=by
    cases near
    · exact farBand_correct ⟨a,Nat.lt_succ_of_le aMax⟩
    · exact nearBand_correct ⟨a,Nat.lt_succ_of_le aMax⟩
  have pay:=(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp cert).1).2
  let clock:=time F.phase
  have small:=V.rho_lt.trans radius_lt_upperRadius
  have charges (k : Nat) : (k:ℝ)*V.rho≤k*upperRadius:=mul_le_mul_of_nonneg_left small.le (by positivity)
  have pins (j : End) : F.measure.point j.pin.val=boundaryPoint (clock j/1000000):=by
    have ratio : clock j/1000000=F.phase j.pin+(j.turns:ℝ):=by unfold clock time;ring
    rw [ratio,boundaryPoint_int_shift,F.pins]
  have A : At (F.measure.point s.site) (mid clock s) (half clock s) (3*upperRadius):=by
    have plus : mid clock s+half clock s=clock s.last/1000000:=by dsimp [mid,half,width];ring
    have minus : mid clock s-half clock s=clock s.first/1000000:=by dsimp [mid,half,width];ring
    apply lens_on F.measure V.radius_nonneg (k:=3) (legs ▸ e2) (legs ▸ e1) (charges 3) (plus.symm ▸ pins s.last) (minus.symm ▸ pins s.first)
  have dist:=(K8.B18Actual.EightPath.distance F.measure V.radius_nonneg s.site 2 v seen).trans (charges 2)
  have lowVal : (lower M s.first s.last:ℝ)≤clock s.last-clock s.first:=by
    unfold lower;push_cast;linarith only [B s.last s.first]
  have highVal : clock s.last-clock s.first≤500000:=(B s.first s.last).trans (by exact_mod_cast hi)
  have round : ((a:Nat):Int)*1000≤lower M s.first s.last:=by
    unfold a aperture
    have quo:=Nat.div_mul_le_self (lower M s.first s.last).toNat 1000
    omega
  have scaled : (a:ℝ)*1000≤(lower M s.first s.last:ℝ):=by exact_mod_cast round
  apply direction cert present _ _ limit (axial aMax pay (F.measure.point s.site) (F.measure.point v)
    (mid clock s) (half clock s) A _ _ dist)
  · dsimp [Lenses.Grid.B18Actual.LensGrid.turn,half,width];push_cast;linarith only [scaled,lowVal]
  · dsimp [half,width];linarith only [highVal]

theorem permits (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (M : Matrix) (B : Bounds M (time F.phase))
    (v : Nat) (near : Bool) (limit : length (F.measure.point v)≤(cap near:ℝ)) (rs : List Lens) :
    forbidden fs M v near rs=false := by
  apply Bool.eq_false_iff.mpr
  intro contra
  rw [forbidden] at contra
  obtain either|trip:=Bool.or_eq_true_iff.mp contra
  · obtain single|two:=Bool.or_eq_true_iff.mp either
    · obtain ⟨i,seen,e⟩:=List.any_eq_true.mp single
      have pos:=(projected F M B v near limit i (List.mem_filter.mp seen).2).1
      have zero : angle M near i=0:=beq_iff_eq.mp e
      omega
    · obtain ⟨a,first,again⟩:=List.any_eq_true.mp two
      obtain ⟨b,second,pass⟩:=List.any_eq_true.mp again
      obtain ⟨_,i,A,_⟩:=projected F M B v near limit a (List.mem_filter.mp first).2
      obtain ⟨_,j,C,_⟩:=projected F M B v near limit b (List.mem_filter.mp second).2
      rw [pair] at pass
      obtain ⟨low,high⟩:=of_decide_eq_true pass
      have x : ((angle M near a:ℝ)+angle M near b)*2000< -(cap2 M b a:ℝ):=by
        have h' := (Int.cast_lt (R:=ℝ)).mpr low
        push_cast at h'
        exact h'
      have y : (cap2 M a b:ℝ)<2000000-((angle M near a:ℝ)+angle M near b)*2000:=by
        have h' := (Int.cast_lt (R:=ℝ)).mpr high
        push_cast at h'
        exact h'
      exact pair_gap A C (by linarith only [x,delta M _ B b a]) (by linarith only [y,delta M _ B a b])
  · obtain ⟨a,first,rest⟩:=List.any_eq_true.mp trip
    obtain ⟨b,second,again⟩:=List.any_eq_true.mp rest
    obtain ⟨c,third,good⟩:=List.any_eq_true.mp again
    obtain ⟨_,i,_,A⟩:=projected F M B v near limit a (List.mem_filter.mp first).2
    obtain ⟨_,j,_,C⟩:=projected F M B v near limit b (List.mem_filter.mp second).2
    obtain ⟨_,k,_,E⟩:=projected F M B v near limit c (List.mem_filter.mp third).2
    rw [triple] at good
    obtain ⟨ab,bc,ca⟩:=of_decide_eq_true good
    have x : (cap2 M a b:ℝ)<1000000:=by exact_mod_cast ab
    have y : (cap2 M b c:ℝ)<1000000:=by exact_mod_cast bc
    have z : 2000000+(cap2 M c a:ℝ)<1000000:=by exact_mod_cast ca
    exact triple_gap A C E (by linarith only [x,delta M _ B a b])
       (by linarith only [y,delta M _ B b c]) (by linarith only [z,delta M _ B c a])

end
end DiskCovering.N30.Lower.B18.Planar.Deep.B18Actual.DeepProjection
